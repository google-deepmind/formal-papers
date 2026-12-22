/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceLinearized
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Difference-Quotient Energy Estimates and `H¹` Directional Derivatives

On a ball where a `C¹` weak solution `v` of `-div(ρ A_G(∇v)) = f` has nondegenerate gradient
`c₀ ≤ ‖∇v‖ ≤ M_v`, directional difference quotients along any direction `e` in which `ρ` and `G`
are Lipschitz satisfy uniform interior `L²` gradient bounds, yielding `∂_e v ∈ H¹_loc`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

variable {n : ℕ}

/-! ### 1. Translation Measurability, Cutoff, and Compact-Support Test Extension -/

section CutoffAndExtension

/-- Translation preserves `AEStronglyMeasurable` when the shifted domain stays inside `t`. -/
lemma aestronglyMeasurable_comp_add_right_of_subset {β : Type*} [TopologicalSpace β]
    {s t : Set (EuclideanSpace ℝ (Fin (n + 1)))} {v : EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → β}
    (hg : AEStronglyMeasurable g (volume.restrict t))
    (hshift : ∀ x ∈ s, x + v ∈ t) :
    AEStronglyMeasurable (fun x ↦ g (x + v)) (volume.restrict s) := by
  have hqmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x + v)
      (volume.restrict s) (volume.restrict t) := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x + v) :=
      (continuous_id.add continuous_const).measurable
    refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hAm hA ↦ ?_⟩
    rw [Measure.map_apply hm hAm, Measure.restrict_apply (hm hAm)]
    rw [Measure.restrict_apply hAm] at hA
    have hsub : (fun x ↦ x + v) ⁻¹' A ∩ s ⊆ (fun x ↦ x + v) ⁻¹' (A ∩ t) := fun x ⟨hxA, hxs⟩ ↦
      ⟨hxA, hshift x hxs⟩
    have hzero : volume ((fun x ↦ x + v) ⁻¹' (A ∩ t)) = 0 := by
      rw [measure_preimage_add_right volume v (A ∩ t)]
      exact hA
    exact measure_mono_null hsub hzero
  exact hg.comp_quasiMeasurePreserving hqmp

/-- Smooth cutoff equal to `1` on `closedBall x₀ r₁`, compactly supported in `ball x₀ r₂`,
valued in `[0, 1]`, with `‖∇η‖ ≤ 4 / (r₂ - r₁)`. -/
private lemma exists_smooth_cutoff {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₁ r₂ : ℝ}
    (_hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ η : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ EqOn η 1 (closedBall x₀ r₁) ∧
      HasCompactSupport η ∧ tsupport η ⊆ ball x₀ r₂ ∧
      ∀ x, ‖∇ η x‖ ≤ 4 / (r₂ - r₁) := by
  let mid : ℝ := (r₁ + r₂) / 2
  have h1m : r₁ < mid := by dsimp only [mid]; linarith
  have hm2 : mid < r₂ := by dsimp only [mid]; linarith
  let K : ℝ≥0 := Real.toNNReal (4 / (r₂ - r₁))
  have hKval : (K : ℝ) = 4 / (r₂ - r₁) := Real.coe_toNNReal _ (by positivity)
  have hK : (mid - r₁)⁻¹ < (K : ℝ) := by
    rw [hKval, show mid - r₁ = (r₂ - r₁) / 2 by dsimp only [mid]; ring, inv_div]
    exact div_lt_div_of_pos_right (by norm_num) (sub_pos.mpr h12)
  obtain ⟨η, hη_cd, hη01, hη1, hη_supp, hη_lip⟩ :=
    exists_contDiff_cutoff_closedBall_lipschitzWith x₀ h1m hK
  have hts : tsupport η ⊆ closedBall x₀ mid :=
    closure_minimal (hη_supp.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨η, hη_cd, fun x ↦ hη01 (mem_range_self x), hη1,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ mid)
      (hη_supp.trans ball_subset_closedBall),
    hts.trans (closedBall_subset_ball hm2), fun x ↦ ?_⟩
  have hg := hasGradientAt_iff_hasFDerivAt.mp (hη_cd.differentiable (by simp) x).hasGradientAt
  have hng : ‖∇ η x‖ = ‖fderiv ℝ η x‖ := by
    rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).norm_map (∇ η x),
      hg.fderiv]
  rw [hng, ← hKval]
  exact norm_fderiv_le_of_lipschitz ℝ hη_lip

/-- Extending a divergence-form weak equation with `L²` flux and `L²` RHS from test functions
to any compactly supported `C¹` function on `ball x₀ R`. -/
lemma weak_eq_test_contDiffOn {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : MemLp g 2 (volume.restrict (ball x₀ R)))
    (hf : MemLp f 2 (volume.restrict (ball x₀ R)))
    (heq : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ =
        ∫ x in ball x₀ R, f x * φ x)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hw_cd : ContDiff ℝ 1 w) (hw_cpt : HasCompactSupport w) (hw_ts : tsupport w ⊆ ball x₀ R) :
    ∫ x in ball x₀ R, ⟪g x, ∇ w x⟫_ℝ = ∫ x in ball x₀ R, f x * w x := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ R, isOpen_ball⟩
  have hw_lp : MemLp w 2 (volume.restrict (Ω : Set _)) :=
    (hw_cd.continuous.memLp_of_hasCompactSupport hw_cpt).restrict _
  have hgw_lp : MemLp (∇ w) 2 (volume.restrict (Ω : Set _)) :=
    (hw_cpt.memLp_gradient hw_cd).restrict _
  obtain ⟨W, hW_val, hW_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume) (Omega := Ω) (p := 2)
      hw_cd.contDiffOn hw_lp hgw_lp
  have hW_mem : W ∈ w1p0Submodule volume Ω 2 :=
    W1p.mem_w1p0Submodule_of_isCompact (by simp) hw_cpt hw_ts (by
      filter_upwards [hW_val] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK])
  let G_lp := hg.toLp g
  let F_lp := hf.toLp f
  let L₁ : W1p volume Ω 2 → ℝ := fun U ↦ inner ℝ G_lp (W1p.gradient U)
  let L₂ : W1p volume Ω 2 → ℝ := fun U ↦ inner ℝ F_lp (W1p.value U)
  have hL₁_eq : ∀ U : W1p volume Ω 2,
      L₁ U = ∫ x in ball x₀ R, ⟪g x, W1p.gradient U x⟫_ℝ := fun U ↦ by
    dsimp only [L₁]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  have hL₂_eq : ∀ U : W1p volume Ω 2,
      L₂ U = ∫ x in ball x₀ R, f x * W1p.value U x := fun U ↦ by
    dsimp only [L₂]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hclosed : IsClosed {U : W1p volume Ω 2 | L₁ U = L₂ U} :=
    isClosed_eq (continuous_const.inner W1p.gradient.continuous)
      (continuous_const.inner W1p.value.continuous)
  have hsub := w1p0Submodule_subset_of_isClosed hclosed fun φ ↦ by
    change L₁ (W1p.ofTestFunctionₗ volume Ω 2 φ) = L₂ (W1p.ofTestFunctionₗ volume Ω 2 φ)
    rw [hL₁_eq, hL₂_eq]
    have h1 : ∫ x in ball x₀ R, ⟪g x, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ =
        ∫ x in ball x₀ R, ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
      rw [W1p.gradient_ofTestFunctionₗ]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
      rw [hx]
    have h2 : ∫ x in ball x₀ R, f x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x =
        ∫ x in ball x₀ R, f x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ]
        with x hx
      rw [hx]
    rw [h1, h2]
    exact heq φ
  have hW_eq : L₁ W = L₂ W := hsub hW_mem
  rw [hL₁_eq, hL₂_eq] at hW_eq
  calc ∫ x in ball x₀ R, ⟪g x, ∇ w x⟫_ℝ
      = ∫ x in ball x₀ R, ⟪g x, W1p.gradient W x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [hW_grad] with x hx
        rw [hx]
    _ = ∫ x in ball x₀ R, f x * W1p.value W x := hW_eq
    _ = ∫ x in ball x₀ R, f x * w x := by
        refine integral_congr_ae ?_
        filter_upwards [hW_val] with x hx
        rw [hx]

/-- `L¹` difference-quotient bound for a compactly supported `C¹` function:
`∫ |h⁻¹ * (w (y - h • e) - w y)| ≤ ∫ ‖∇ w‖`. -/
private lemma integral_abs_diffQuot_le_integral_norm_gradient
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {e : EuclideanSpace ℝ (Fin (n + 1))}
    (he : ‖e‖ = 1) (hw : ContDiff ℝ 1 w) (hw_cpt : HasCompactSupport w)
    {h : ℝ} (hh : h ≠ 0) :
    ∫ y, |h⁻¹ * (w (y - h • e) - w y)| ≤ ∫ x, ‖∇ w x‖ := by
  have hgw_cont : Continuous (∇ w) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp
      (hw.continuous_fderiv one_ne_zero)
  have hpt : ∀ y, |h⁻¹ * (w (y - h • e) - w y)| ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖∇ w (y - (t * h) • e)‖ := fun y ↦ by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ w (y - (s * h) • e))
          (⟪∇ w (y - (t * h) • e), (-h) • e⟫_ℝ) t := fun t _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ y - (s * h) • e) ((-h) • e) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s * h) • e) (h • e) t := by
          simpa only [one_mul] using ((hasDerivAt_id' t).mul_const h).smul_const e
        simpa only [neg_smul] using h1.const_sub y
      have hd_f := (hw.differentiable one_ne_zero (y - (t * h) • e)).hasFDerivAt
      have hfderiv : fderiv ℝ w (y - (t * h) • e) =
          (InnerProductSpace.toDual ℝ _) (∇ w (y - (t * h) • e)) :=
        (hasGradientAt_iff_hasFDerivAt.mp
          (hw.differentiable one_ne_zero (y - (t * h) • e)).hasGradientAt).fderiv
      simpa only [Function.comp_def, hfderiv, InnerProductSpace.toDual_apply_apply] using
        hd_f.comp_hasDerivAt t harg
    have hcont_i : Continuous (fun t : ℝ ↦ ⟪∇ w (y - (t * h) • e), (-h) • e⟫_ℝ) :=
      (hgw_cont.comp (continuous_const.sub
        ((continuous_id.mul continuous_const).smul continuous_const))).inner continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_i.intervalIntegrable 0 1)
    have hsub : w (y - h • e) - w y =
        (-h) * ∫ t in (0 : ℝ)..1, ⟪∇ w (y - (t * h) • e), e⟫_ℝ := by
      have h1 : w (y - h • e) - w y =
          ∫ t in (0 : ℝ)..1, ⟪∇ w (y - (t * h) • e), (-h) • e⟫_ℝ := by
        simpa using hftc.symm
      rw [h1]
      simp_rw [inner_smul_right]
      rw [intervalIntegral.integral_const_mul]
    have hcancel : h⁻¹ * (w (y - h • e) - w y) =
        -(∫ t in (0 : ℝ)..1, ⟪∇ w (y - (t * h) • e), e⟫_ℝ) := by
      rw [hsub, ← mul_assoc, mul_neg, inv_mul_cancel₀ hh]; ring
    rw [hcancel, abs_neg, ← Real.norm_eq_abs]
    have hcont_e : Continuous (fun t : ℝ ↦ ⟪∇ w (y - (t * h) • e), e⟫_ℝ) :=
      (hgw_cont.comp (continuous_const.sub
        ((continuous_id.mul continuous_const).smul continuous_const))).inner continuous_const
    have hcont_n : Continuous (fun t : ℝ ↦ ‖∇ w (y - (t * h) • e)‖) :=
      (hgw_cont.comp (continuous_const.sub
        ((continuous_id.mul continuous_const).smul continuous_const))).norm
    calc ‖∫ t in (0 : ℝ)..1, ⟪∇ w (y - (t * h) • e), e⟫_ℝ‖
        ≤ ∫ t in (0 : ℝ)..1, ‖⟪∇ w (y - (t * h) • e), e⟫_ℝ‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖∇ w (y - (t * h) • e)‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_e.norm.intervalIntegrable 0 1) (hcont_n.intervalIntegrable 0 1) fun t _ ↦ ?_
          rw [Real.norm_eq_abs]
          simpa [he] using abs_real_inner_le_norm (∇ w (y - (t * h) • e)) e
      _ = ∫ t in Ioc (0 : ℝ) 1, ‖∇ w (y - (t * h) • e)‖ :=
          intervalIntegral.integral_of_le zero_le_one
  have hjoint : Integrable
      (Function.uncurry fun (y : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) ↦
        ‖∇ w (y - (t * h) • e)‖)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        ‖∇ w (p.1 - (p.2 * h) • e)‖ :=
      (hgw_cont.comp (continuous_fst.sub
        ((continuous_snd.mul continuous_const).smul continuous_const))).norm
    obtain ⟨R₀, hR₀⟩ := hw_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
    let K : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
      closedBall 0 (R₀ + |h|) ×ˢ Icc (0 : ℝ) 1
    have hK_cpt : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
    have hzero : ∀ᵐ p ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))),
        p ∉ K → ‖∇ w (p.1 - (p.2 * h) • e)‖ = 0 := by
      have hae : ∀ᵐ p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ
          ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))), p.2 ∈ Ioc (0 : ℝ) 1 := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
        exact Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc
      filter_upwards [hae] with p hp hpK
      have hp1 : p.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ + |h|) := fun h1 ↦
        hpK ⟨h1, Ioc_subset_Icc_self hp⟩
      have hnot : p.1 - (p.2 * h) • e ∉ tsupport w := fun hmem ↦ by
        have hle : ‖p.1 - (p.2 * h) • e‖ ≤ R₀ := by simpa using hR₀ hmem
        have htr : ‖p.1‖ ≤ ‖p.1 - (p.2 * h) • e‖ + ‖(p.2 * h) • e‖ := by
          simpa [sub_add_cancel] using norm_add_le (p.1 - (p.2 * h) • e) ((p.2 * h) • e)
        have hsm : ‖(p.2 * h) • e‖ ≤ |h| := by
          rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hp.1]
          exact mul_le_of_le_one_left (abs_nonneg h) hp.2
        exact hp1 (by simp only [mem_closedBall, dist_zero_right]; linarith)
      rw [gradient_of_notMem_tsupport hnot, norm_zero]
    have hfin : (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) K < ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_closedBall_lt_top
        ((Measure.restrict_apply_le (Ioc (0 : ℝ) 1) (Icc (0 : ℝ) 1)).trans_lt measure_Icc_lt_top)
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.mono' (integrable_indicator_iff hK_cpt.measurableSet |>.mpr
      (integrableOn_const (C := M) hfin.ne)) hcont.aestronglyMeasurable ?_
    filter_upwards [hzero] with p hp
    by_cases hpK : p ∈ K
    · rw [indicator_of_mem hpK]
      exact hM p hpK
    · rw [indicator_of_notMem hpK]
      dsimp only [Function.uncurry]
      rw [hp hpK, norm_zero]
  have h_lhs_int : Integrable (fun y ↦ |h⁻¹ * (w (y - h • e) - w y)|) volume := by
    have hcont : Continuous (fun y ↦ |h⁻¹ * (w (y - h • e) - w y)|) :=
      (continuous_const.mul ((hw.continuous.comp (continuous_id.sub continuous_const)).sub
        hw.continuous)).abs
    have hcpt : HasCompactSupport (fun y ↦ |h⁻¹ * (w (y - h • e) - w y)|) := by
      have h1 : HasCompactSupport (fun y ↦ w (y - h • e)) :=
        hw_cpt.comp_homeomorph (Homeomorph.subRight (h • e))
      exact ((h1.sub hw_cpt).mul_left).comp_left abs_zero
    exact hcont.integrable_of_hasCompactSupport hcpt
  calc ∫ y, |h⁻¹ * (w (y - h • e) - w y)|
      ≤ ∫ y, ∫ t in Ioc (0 : ℝ) 1, ‖∇ w (y - (t * h) • e)‖ :=
        integral_mono h_lhs_int hjoint.integral_prod_left hpt
    _ = ∫ t in Ioc (0 : ℝ) 1, ∫ y, ‖∇ w (y - (t * h) • e)‖ :=
        integral_integral_swap hjoint
    _ = ∫ _t in Ioc (0 : ℝ) 1, ∫ x, ‖∇ w x‖ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        exact integral_sub_right_eq_self (fun x ↦ ‖∇ w x‖) ((t * h) • e)
    _ = ∫ x, ‖∇ w x‖ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]
        simp

end CutoffAndExtension

/-! ### 2. Uniform `L²` Difference-Quotient Energy Estimate -/

section EnergyEstimate

/-- Pointwise bound `|h⁻¹ * (v (x + h • e) - v x)| ≤ M_v` from a gradient bound on a ball. -/
lemma abs_diffQuot_le_of_contDiffOn {x₀ e x : EuclideanSpace ℝ (Fin (n + 1))}
    {R M_v h : ℝ} (he : ‖e‖ = 1) (hh : h ≠ 0)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ y ∈ ball x₀ R, ‖∇ v y‖ ≤ M_v)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + (t * h) • e ∈ ball x₀ R) :
    |h⁻¹ * (v (x + h • e) - v x)| ≤ M_v := by
  have hgv_cont : ContinuousOn (∇ v) (ball x₀ R) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ v (x + (s * h) • e))
        (⟪∇ v (x + (t * h) • e), h • e⟫_ℝ) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have harg : HasDerivAt (fun s : ℝ ↦ x + (s * h) • e) (h • e) t := by
      simpa only [one_mul] using
        (((hasDerivAt_id' t).mul_const h).smul_const e).const_add x
    have hd_f := ((hv_cd.contDiffAt (isOpen_ball.mem_nhds (hseg t ht))).differentiableAt
      one_ne_zero).hasFDerivAt
    have hfderiv : fderiv ℝ v (x + (t * h) • e) =
        (InnerProductSpace.toDual ℝ _) (∇ v (x + (t * h) • e)) :=
      (hasGradientAt_iff_hasFDerivAt.mp
        ((hv_cd.contDiffAt (isOpen_ball.mem_nhds (hseg t ht))).differentiableAt
          one_ne_zero).hasGradientAt).fderiv
    simpa only [Function.comp_def, hfderiv, InnerProductSpace.toDual_apply_apply] using
      hd_f.comp_hasDerivAt t harg
  have hcont_i : ContinuousOn (fun t : ℝ ↦ ⟪∇ v (x + (t * h) • e), h • e⟫_ℝ) (Icc 0 1) :=
    (hgv_cont.comp (continuous_const.add
      ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn hseg).inner
      continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_i.intervalIntegrable_of_Icc zero_le_one)
  have hvsub : v (x + h • e) - v x = h * ∫ t in (0 : ℝ)..1, ⟪∇ v (x + (t * h) • e), e⟫_ℝ := by
    have h1 : v (x + h • e) - v x =
        ∫ t in (0 : ℝ)..1, ⟪∇ v (x + (t * h) • e), h • e⟫_ℝ := by
      simpa using hftc.symm
    rw [h1]; simp_rw [inner_smul_right]; rw [intervalIntegral.integral_const_mul]
  rw [hvsub, ← mul_assoc, inv_mul_cancel₀ hh, one_mul, ← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..1, ⟪∇ v (x + (t * h) • e), e⟫_ℝ‖
      ≤ ∫ t in (0 : ℝ)..1, ‖⟪∇ v (x + (t * h) • e), e⟫_ℝ‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, M_v := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((((hgv_cont.comp (continuous_const.add
            ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn hseg).inner
            continuousOn_const).norm).intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun t ht ↦ ?_
        rw [Real.norm_eq_abs]
        calc |⟪∇ v (x + (t * h) • e), e⟫_ℝ| ≤ ‖∇ v (x + (t * h) • e)‖ * ‖e‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ M_v := by rw [he, mul_one]; exact hgv_b _ (hseg t ht)
    _ = M_v := by rw [intervalIntegral.integral_const]; simp

/-- Pointwise coercivity-minus-error lower bound for the flux difference quotient tested against
`∇(η² d_h)`. -/
private lemma flux_diffQuot_pointwise_lower {p m_ρ M_ρ L_ρ m_G M_G L_G c₀ M_v C_η h : ℝ}
    (hp : 1 < p) (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v) (_hCη : 0 ≤ C_η) (hh : h ≠ 0)
    {ρ₁ ρ₂ ηx dh : ℝ} {T₁ T₂ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {ξ₁ ξ₂ gηx : EuclideanSpace ℝ (Fin (n + 1))}
    (hρ₁ : m_ρ ≤ ρ₁ ∧ ρ₁ ≤ M_ρ) (hρd : |ρ₂ - ρ₁| ≤ L_ρ * |h|)
    (hS₁ : T₁.toLinearMap.IsSymmetric) (hS₂ : T₂.toLinearMap.IsSymmetric)
    (hT₁ : ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪T₁ ξ, ξ⟫_ℝ ∧ ⟪T₁ ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hT₂ : ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪T₂ ξ, ξ⟫_ℝ ∧ ⟪T₂ ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hTd : ‖T₂ - T₁‖ ≤ L_G * |h|)
    (hξ₁ : c₀ ≤ ‖ξ₁‖ ∧ ‖ξ₁‖ ≤ M_v) (hξ₂ : c₀ ≤ ‖ξ₂‖ ∧ ‖ξ₂‖ ≤ M_v)
    (hξd : ‖ξ₂ - ξ₁‖ < c₀ / 2)
    (hη : 0 ≤ ηx ∧ ηx ≤ 1) (hgη : ‖gηx‖ ≤ C_η) (hdh : |dh| ≤ M_v) :
    let a := m_G * (c₀ / 2) ^ 2
    let b := M_G * M_v ^ 2
    let lam₀ := m_ρ * (min 1 (p - 1) * min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * m_G)
    let Lam₀ := M_ρ * ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G)
    let C_B := L_ρ * (max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v) +
      M_ρ * (|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) * M_G * M_v ^ 3 +
        max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_v) * L_G
    let gdh := h⁻¹ • (ξ₂ - ξ₁)
    lam₀ * (ηx * ‖gdh‖) ^ 2 - (Lam₀ * (2 * M_v * C_η) + C_B) * (ηx * ‖gdh‖) -
        C_B * (2 * M_v * C_η) ≤
      ⟪h⁻¹ • (ρ₂ • metricPLaplaceVec p T₂ ξ₂ - ρ₁ • metricPLaplaceVec p T₁ ξ₁),
        ηx ^ 2 • gdh + (2 * ηx * dh) • gηx⟫_ℝ := by
  intro a b lam₀ Lam₀ C_B gdh
  have ha : 0 < a := mul_pos hmG (sq_pos_of_pos (half_pos hc₀))
  have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
  have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
  have hMv0 : 0 ≤ M_v := hc₀.le.trans hcM
  have hab : a ≤ b :=
    mul_le_mul hMG (pow_le_pow_left₀ (half_pos hc₀).le (by linarith) 2) (sq_nonneg _) hMG0
  have hR2 : 0 ≤ max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) :=
    le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
  have hR4 : 0 ≤ max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) :=
    le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
  have hLam₀ : 0 ≤ Lam₀ := mul_nonneg hMρ0 (mul_nonneg (mul_nonneg (by positivity) hR2) hMG0)
  have hCB : 0 ≤ C_B := by dsimp only [C_B]; positivity
  have hseg_v : ∀ t ∈ Icc (0 : ℝ) 1,
      c₀ / 2 ≤ ‖(1 - t) • ξ₁ + t • ξ₂‖ ∧ ‖(1 - t) • ξ₁ + t • ξ₂‖ ≤ M_v := fun t ht ↦ by
    have hrew : (1 - t) • ξ₁ + t • ξ₂ = ξ₁ + t • (ξ₂ - ξ₁) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    constructor
    · rw [hrew]
      have hrev := norm_sub_norm_le ξ₁ (-(t • (ξ₂ - ξ₁)))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at hrev
      have ht_le : t * ‖ξ₂ - ξ₁‖ ≤ c₀ / 2 :=
        (mul_le_mul ht.2 hξd.le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      linarith [hξ₁.1]
    · calc ‖(1 - t) • ξ₁ + t • ξ₂‖
          ≤ ‖(1 - t) • ξ₁‖ + ‖t • ξ₂‖ := norm_add_le _ _
        _ = (1 - t) * ‖ξ₁‖ + t * ‖ξ₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * M_v + t * M_v :=
            add_le_add (mul_le_mul_of_nonneg_left hξ₁.2 (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left hξ₂.2 ht.1)
        _ = M_v := by ring
  obtain ⟨hsec_lo, hsec_hi⟩ := metricPLaplaceVec_secant_bounds hp hmG hMG (half_pos hc₀)
    (by linarith) hS₁ (fun ξ ↦ (hT₁ ξ).1) (fun ξ ↦ (hT₁ ξ).2) hseg_v
  let A_h := ρ₁ • (h⁻¹ • (metricPLaplaceVec p T₁ ξ₂ - metricPLaplaceVec p T₁ ξ₁))
  let B_h := h⁻¹ • (ρ₂ • metricPLaplaceVec p T₂ ξ₂ - ρ₁ • metricPLaplaceVec p T₁ ξ₂)
  have hsplit_F : h⁻¹ • (ρ₂ • metricPLaplaceVec p T₂ ξ₂ - ρ₁ • metricPLaplaceVec p T₁ ξ₁) =
      A_h + B_h := by
    dsimp only [A_h, B_h]
    rw [smul_comm ρ₁ h⁻¹, ← smul_add]
    congr 1; rw [smul_sub]; abel
  have hA_lo : lam₀ * ‖gdh‖ ^ 2 ≤ ⟪A_h, gdh⟫_ℝ := by
    dsimp only [A_h, gdh]
    rw [inner_smul_left, inner_smul_left, inner_smul_right, conj_trivial, conj_trivial,
      norm_smul, mul_pow, Real.norm_eq_abs, abs_inv]
    have h1 : lam₀ * ((|h|⁻¹) ^ 2 * ‖ξ₂ - ξ₁‖ ^ 2) =
        (h⁻¹) ^ 2 * (m_ρ * ((min 1 (p - 1) * min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * m_G) *
          ‖ξ₂ - ξ₁‖ ^ 2)) := by
      dsimp only [lam₀]; rw [inv_pow, inv_pow, sq_abs]; ring
    rw [h1]
    have h2 : (h⁻¹) ^ 2 * (ρ₁ * ⟪metricPLaplaceVec p T₁ ξ₂ - metricPLaplaceVec p T₁ ξ₁,
        ξ₂ - ξ₁⟫_ℝ) =
        ρ₁ * (h⁻¹ * (h⁻¹ * ⟪metricPLaplaceVec p T₁ ξ₂ - metricPLaplaceVec p T₁ ξ₁,
          ξ₂ - ξ₁⟫_ℝ)) := by ring
    rw [← h2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hρ₁.1 hsec_lo ?_ (hmρ.le.trans hρ₁.1))
      (sq_nonneg _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (lt_min zero_lt_one (sub_pos.mpr hp)).le
      (lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (ha.trans_le hab) _)).le) hmG.le)
      (sq_nonneg _)
  have hA_hi : ‖A_h‖ ≤ Lam₀ * ‖gdh‖ := by
    dsimp only [A_h, gdh]
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hmρ.le.trans hρ₁.1),
      Real.norm_eq_abs, abs_inv]
    calc ρ₁ * (|h|⁻¹ * ‖metricPLaplaceVec p T₁ ξ₂ - metricPLaplaceVec p T₁ ξ₁‖)
        ≤ M_ρ * (|h|⁻¹ * (((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G) *
            ‖ξ₂ - ξ₁‖)) := by gcongr; exact hρ₁.2
      _ = Lam₀ * (|h|⁻¹ * ‖ξ₂ - ξ₁‖) := by dsimp only [Lam₀]; ring
  have hB_hi : ‖B_h‖ ≤ C_B := by
    have hBsp : ρ₂ • metricPLaplaceVec p T₂ ξ₂ - ρ₁ • metricPLaplaceVec p T₁ ξ₂ =
        (ρ₂ - ρ₁) • metricPLaplaceVec p T₂ ξ₂ +
          ρ₁ • (metricPLaplaceVec p T₂ ξ₂ - metricPLaplaceVec p T₁ ξ₂) := by
      rw [sub_smul, smul_sub]; abel
    have hmet := norm_metricPLaplaceVec_sub_metric_le (p := p) hmG hMG (half_pos hc₀)
      (by linarith) hS₁ hS₂ (fun ξ ↦ (hT₁ ξ).1) (fun ξ ↦ (hT₁ ξ).2)
      (fun ξ ↦ (hT₂ ξ).1) (fun ξ ↦ (hT₂ ξ).2) (by linarith [hξ₂.1]) hξ₂.2
    have hvec_norm : ‖metricPLaplaceVec p T₂ ξ₂‖ ≤
        max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v := by
      have hq_lo : a ≤ ⟪T₂ ξ₂, ξ₂⟫_ℝ :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hc₀).le (by linarith [hξ₂.1]) 2)
          hmG.le).trans (hT₂ ξ₂).1
      have hq_hi : ⟪T₂ ξ₂, ξ₂⟫_ℝ ≤ b :=
        (hT₂ ξ₂).2.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ₂.2 2) hMG0)
      have hr := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq_lo hq_hi).2
      have hGop : ‖T₂‖ ≤ M_G :=
        opNorm_le_of_isSymmetric_quadratic_le hmG hMG hS₂ (fun ξ ↦ (hT₂ ξ).1) (fun ξ ↦ (hT₂ ξ).2)
      rw [metricPLaplaceVec_def, norm_smul,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos (ha.trans_le hq_lo) _).le]
      calc ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2) * ‖T₂ ξ₂‖
          ≤ max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * (M_G * M_v) := by
            gcongr
            exact (T₂.le_opNorm _).trans (mul_le_mul hGop hξ₂.2 (norm_nonneg _) hMG0)
        _ = max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v := by ring
    dsimp only [B_h]
    rw [hBsp, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |h|⁻¹ * ‖(ρ₂ - ρ₁) • metricPLaplaceVec p T₂ ξ₂ +
            ρ₁ • (metricPLaplaceVec p T₂ ξ₂ - metricPLaplaceVec p T₁ ξ₂)‖
        ≤ |h|⁻¹ * (‖(ρ₂ - ρ₁) • metricPLaplaceVec p T₂ ξ₂‖ +
            ‖ρ₁ • (metricPLaplaceVec p T₂ ξ₂ - metricPLaplaceVec p T₁ ξ₂)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = |h|⁻¹ * (|ρ₂ - ρ₁| * ‖metricPLaplaceVec p T₂ ξ₂‖ +
            ρ₁ * ‖metricPLaplaceVec p T₂ ξ₂ - metricPLaplaceVec p T₁ ξ₂‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hmρ.le.trans hρ₁.1)]
      _ ≤ |h|⁻¹ * ((L_ρ * |h|) * (max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v) +
            M_ρ * ((|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) * M_G * M_v ^ 3 +
              max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_v) * (L_G * |h|))) := by
          gcongr
          · exact hρ₁.2
          · exact hmet.trans (mul_le_mul_of_nonneg_left hTd (by positivity))
      _ = C_B := by
          have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
          dsimp only [C_B]
          field_simp [habs]
  have hA_exp : ⟪A_h, ηx ^ 2 • gdh + (2 * ηx * dh) • gηx⟫_ℝ =
      ηx ^ 2 * ⟪A_h, gdh⟫_ℝ + (2 * ηx * dh) * ⟪A_h, gηx⟫_ℝ := by
    rw [inner_add_right, inner_smul_right A_h gdh, inner_smul_right A_h gηx]
  rw [hsplit_F, inner_add_left, hA_exp]
  have hη0 : 0 ≤ ηx := hη.1
  have hterm1 : lam₀ * (ηx * ‖gdh‖) ^ 2 ≤ ηx ^ 2 * ⟪A_h, gdh⟫_ℝ := by
    rw [mul_pow]
    calc lam₀ * (ηx ^ 2 * ‖gdh‖ ^ 2) = ηx ^ 2 * (lam₀ * ‖gdh‖ ^ 2) := by ring
      _ ≤ ηx ^ 2 * ⟪A_h, gdh⟫_ℝ := mul_le_mul_of_nonneg_left hA_lo (sq_nonneg _)
  have hterm2 : |(2 * ηx * dh) * ⟪A_h, gηx⟫_ℝ| ≤ Lam₀ * (2 * M_v * C_η) * (ηx * ‖gdh‖) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hη0]
    calc 2 * ηx * |dh| * |⟪A_h, gηx⟫_ℝ|
        ≤ 2 * ηx * M_v * ((Lam₀ * ‖gdh‖) * C_η) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdh (by positivity))
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul hA_hi hgη (norm_nonneg _)
              (by positivity))) (abs_nonneg _) (by positivity)
      _ = Lam₀ * (2 * M_v * C_η) * (ηx * ‖gdh‖) := by ring
  have hterm3 : |⟪B_h, ηx ^ 2 • gdh + (2 * ηx * dh) • gηx⟫_ℝ| ≤
      C_B * (ηx * ‖gdh‖) + C_B * (2 * M_v * C_η) := by
    have hnw : ‖ηx ^ 2 • gdh + (2 * ηx * dh) • gηx‖ ≤ ηx * ‖gdh‖ + 2 * M_v * C_η := by
      calc ‖ηx ^ 2 • gdh + (2 * ηx * dh) • gηx‖
          ≤ ‖ηx ^ 2 • gdh‖ + ‖(2 * ηx * dh) • gηx‖ := norm_add_le _ _
        _ = ηx ^ 2 * ‖gdh‖ + 2 * ηx * |dh| * ‖gηx‖ := by
            rw [norm_smul (ηx ^ 2) gdh, norm_smul (2 * ηx * dh) gηx,
              Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos two_pos, abs_of_nonneg hη.1]
        _ ≤ ηx * ‖gdh‖ + 2 * M_v * C_η := by
            have hsq_le : ηx ^ 2 ≤ ηx := by nlinarith [hη.1, hη.2]
            have h1 : ηx ^ 2 * ‖gdh‖ ≤ ηx * ‖gdh‖ :=
              mul_le_mul_of_nonneg_right hsq_le (norm_nonneg _)
            have h2 : 2 * ηx * |dh| * ‖gηx‖ ≤ 2 * 1 * M_v * C_η :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hη.2 two_pos.le) hdh
                (abs_nonneg _) (by positivity)) hgη (norm_nonneg _) (by positivity)
            linarith
    calc |⟪B_h, ηx ^ 2 • gdh + (2 * ηx * dh) • gηx⟫_ℝ|
        ≤ ‖B_h‖ * ‖ηx ^ 2 • gdh + (2 * ηx * dh) • gηx‖ := abs_real_inner_le_norm _ _
      _ ≤ C_B * (ηx * ‖gdh‖ + 2 * M_v * C_η) := mul_le_mul hB_hi hnw (norm_nonneg _) hCB
      _ = C_B * (ηx * ‖gdh‖) + C_B * (2 * M_v * C_η) := by ring
  linarith [neg_abs_le ((2 * ηx * dh) * ⟪A_h, gηx⟫_ℝ),
    neg_abs_le ⟪B_h, ηx ^ 2 • gdh + (2 * ηx * dh) • gηx⟫_ℝ]

/-- Difference-quotient testing identity for a divergence-form weak equation on `ball x₀ R`
against any `C¹` compactly supported test function `w` with `tsupport w ⊆ ball x₀ r₂`. -/
lemma diffQuot_weak_identity
    {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₂ h : ℝ} (h2R : r₂ < R) (hh : h ≠ 0) (hh_rad : |h| < R - r₂)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF_lp : MemLp F 2 (volume.restrict (ball x₀ R)))
    (hf_lp : MemLp f 2 (volume.restrict (ball x₀ R)))
    (hv_sol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ =
        ∫ x in ball x₀ R, f x * φ x)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hw_cd : ContDiff ℝ 1 w) (hw_cpt : HasCompactSupport w) (hw_ts : tsupport w ⊆ ball x₀ r₂) :
    IntegrableOn (fun x ↦ ⟪h⁻¹ • (F (x + h • e) - F x), ∇ w x⟫_ℝ) (ball x₀ r₂) volume ∧
    IntegrableOn (fun y ↦ f y * (h⁻¹ * (w (y - h • e) - w y))) (ball x₀ R) volume ∧
    ∫ x in ball x₀ r₂, ⟪h⁻¹ • (F (x + h • e) - F x), ∇ w x⟫_ℝ =
      ∫ y in ball x₀ R, f y * (h⁻¹ * (w (y - h • e) - w y)) := by
  let w' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ w (y - h • e)
  have hw'_cd : ContDiff ℝ 1 w' := hw_cd.comp (contDiff_id.sub contDiff_const)
  have hw'_cpt : HasCompactSupport w' := hw_cpt.comp_homeomorph (Homeomorph.subRight (h • e))
  have hw'_ts : tsupport w' ⊆ ball x₀ R := fun y hy ↦ by
    have hsub_s : Function.support w' ⊆ (fun z ↦ z - h • e) ⁻¹' tsupport w :=
      fun z hz ↦ subset_closure hz
    have hsub : y - h • e ∈ tsupport w :=
      (closure_minimal hsub_s (isClosed_closure.preimage (continuous_id.sub continuous_const))) hy
    have hmem : y - h • e ∈ ball x₀ r₂ := hw_ts hsub
    rw [mem_ball, dist_eq_norm] at hmem ⊢
    calc ‖y - x₀‖ = ‖(y - h • e - x₀) + h • e‖ := by abel_nf
      _ ≤ ‖y - h • e - x₀‖ + ‖h • e‖ := norm_add_le _ _
      _ = ‖y - h • e - x₀‖ + |h| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      _ < r₂ + (R - r₂) := add_lt_add hmem hh_rad
      _ = R := by ring
  have hgw' : ∀ y, ∇ w' y = ∇ w (y - h • e) := fun y ↦ by
    have hd_w := hw_cd.differentiable one_ne_zero (y - h • e)
    have hcomp := (hd_w.hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (h • e))).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hcomp_f : fderiv ℝ w' y = fderiv ℝ w (y - h • e) := hcomp.fderiv
    have hf1 : fderiv ℝ w (y - h • e) = (InnerProductSpace.toDual ℝ _) (∇ w (y - h • e)) :=
      (hasGradientAt_iff_hasFDerivAt.mp hd_w.hasGradientAt).fderiv
    have hf2 : fderiv ℝ w' y = (InnerProductSpace.toDual ℝ _) (∇ w' y) :=
      (hasGradientAt_iff_hasFDerivAt.mp hcomp.differentiableAt.hasGradientAt).fderiv
    exact (InnerProductSpace.toDual ℝ _).injective (by rw [← hf2, hcomp_f, hf1])
  have heq1 := weak_eq_test_contDiffOn hF_lp hf_lp hv_sol hw_cd hw_cpt
    (hw_ts.trans (ball_subset_ball h2R.le))
  have heq2 := weak_eq_test_contDiffOn hF_lp hf_lp hv_sol hw'_cd hw'_cpt hw'_ts
  have hshift_F : ∫ y in ball x₀ R, ⟪F y, ∇ w' y⟫_ℝ =
      ∫ x in ball x₀ r₂, ⟪F (x + h • e), ∇ w x⟫_ℝ := by
    have h1 : ∫ y in ball x₀ R, ⟪F y, ∇ w' y⟫_ℝ = ∫ y, ⟪F y, ∇ w' y⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [gradient_of_notMem_tsupport (fun hm ↦ hy (hw'_ts hm)), inner_zero_right]
    have h2 : ∫ x in ball x₀ r₂, ⟪F (x + h • e), ∇ w x⟫_ℝ =
        ∫ x, ⟪F (x + h • e), ∇ w x⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [gradient_of_notMem_tsupport (fun hm ↦ hx (hw_ts hm)), inner_zero_right]
    rw [h1, h2]
    simpa only [hgw', add_sub_cancel_right] using
      (integral_add_right_eq_self (fun y ↦ ⟪F y, ∇ w (y - h • e)⟫_ℝ) (h • e)).symm
  have hrestrict_F : ∫ x in ball x₀ R, ⟪F x, ∇ w x⟫_ℝ =
      ∫ x in ball x₀ r₂, ⟪F x, ∇ w x⟫_ℝ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [gradient_of_notMem_tsupport (fun hm ↦
        hx ((hw_ts.trans (ball_subset_ball h2R.le)) hm)), inner_zero_right]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [gradient_of_notMem_tsupport (fun hm ↦ hx (hw_ts hm)), inner_zero_right])]
  have hint_F1 : IntegrableOn (fun x ↦ ⟪F (x + h • e), ∇ w x⟫_ℝ) (ball x₀ r₂) volume := by
    have hcomp : IntegrableOn (fun y ↦ ⟪F y, ∇ w' y⟫_ℝ) (ball x₀ R) volume :=
      hF_lp.integrable_inner ((hw'_cpt.memLp_gradient hw'_cd).restrict _)
    have hsupp : Function.support (fun y ↦ ⟪F y, ∇ w' y⟫_ℝ) ⊆ ball x₀ R := fun y hy ↦ by
      by_contra hyR
      exact Function.mem_support.mp hy
        (by rw [gradient_of_notMem_tsupport (fun hm ↦ hyR (hw'_ts hm)), inner_zero_right])
    have hcomp_all : Integrable (fun y ↦ ⟪F y, ∇ w' y⟫_ℝ) volume :=
      (integrableOn_iff_integrable_of_support_subset hsupp).mp hcomp
    exact ((hcomp_all.comp_add_right (h • e)).congr (Eventually.of_forall fun x ↦ by
      simp [hgw'])).integrableOn
  have hint_F0 : IntegrableOn (fun x ↦ ⟪F x, ∇ w x⟫_ℝ) (ball x₀ r₂) volume :=
    (hF_lp.mono_measure (Measure.restrict_mono (ball_subset_ball h2R.le) le_rfl)).integrable_inner
      ((hw_cpt.memLp_gradient hw_cd).restrict _)
  have hint_f2 : IntegrableOn (fun y ↦ f y * w' y) (ball x₀ R) volume :=
    hf_lp.integrable_mul
      ((hw'_cd.continuous.memLp_of_hasCompactSupport (p := 2) hw'_cpt).restrict _)
  have hint_f1 : IntegrableOn (fun y ↦ f y * w y) (ball x₀ R) volume :=
    hf_lp.integrable_mul ((hw_cd.continuous.memLp_of_hasCompactSupport (p := 2) hw_cpt).restrict _)
  have hint_lhs : IntegrableOn (fun x ↦ ⟪h⁻¹ • (F (x + h • e) - F x), ∇ w x⟫_ℝ)
      (ball x₀ r₂) volume :=
    ((hint_F1.sub hint_F0).const_mul h⁻¹).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; rw [inner_smul_left, conj_trivial, inner_sub_left])
  have hint_rhs : IntegrableOn (fun y ↦ f y * (h⁻¹ * (w' y - w y))) (ball x₀ R) volume :=
    ((hint_f2.sub hint_f1).const_mul h⁻¹).congr
      (Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  refine ⟨hint_lhs, hint_rhs, ?_⟩
  have hL : ∫ x in ball x₀ r₂, ⟪h⁻¹ • (F (x + h • e) - F x), ∇ w x⟫_ℝ =
      h⁻¹ * ((∫ x in ball x₀ r₂, ⟪F (x + h • e), ∇ w x⟫_ℝ) -
        (∫ x in ball x₀ r₂, ⟪F x, ∇ w x⟫_ℝ)) := by
    rw [← integral_sub hint_F1 hint_F0, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_left, conj_trivial, inner_sub_left]
  have hR : ∫ y in ball x₀ R, f y * (h⁻¹ * (w' y - w y)) =
      h⁻¹ * ((∫ y in ball x₀ R, f y * w' y) - (∫ y in ball x₀ R, f y * w y)) := by
    rw [← integral_sub hint_f2 hint_f1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; ring)
  have _ := hh
  rw [hL, hR, ← hshift_F, ← hrestrict_F, heq2, heq1]

private lemma diffQuot_rhs_bound
    {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₂ h M_f : ℝ} (hh : h ≠ 0) (hMf : 0 ≤ M_f)
    {f w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hfb : ∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f)
    (hw_cd : ContDiff ℝ 1 w) (hw_cpt : HasCompactSupport w) (hw_ts : tsupport w ⊆ ball x₀ r₂)
    (hint_rhs : IntegrableOn (fun y ↦ f y * (h⁻¹ * (w (y - h • e) - w y))) (ball x₀ R) volume) :
    ∫ y in ball x₀ R, f y * (h⁻¹ * (w (y - h • e) - w y)) ≤
      M_f * ∫ x in ball x₀ r₂, ‖∇ w x‖ := by
  let w' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ w (y - h • e)
  have hw'_cd : ContDiff ℝ 1 w' := hw_cd.comp (contDiff_id.sub contDiff_const)
  have hw'_cpt : HasCompactSupport w' := hw_cpt.comp_homeomorph (Homeomorph.subRight (h • e))
  have h1 : ∫ y in ball x₀ R, f y * (h⁻¹ * (w' y - w y)) ≤
      ∫ y in ball x₀ R, M_f * |h⁻¹ * (w' y - w y)| := by
    have hint_abs : IntegrableOn (fun y ↦ M_f * |h⁻¹ * (w' y - w y)|) (ball x₀ R) volume :=
      ((continuous_const.mul ((continuous_const.mul
        (hw'_cd.continuous.sub hw_cd.continuous)).abs)).integrable_of_hasCompactSupport
        (((hw'_cpt.sub hw_cpt).mul_left).comp_left abs_zero |>.mul_left)).integrableOn
    refine integral_mono_ae hint_rhs hint_abs ?_
    filter_upwards [hfb] with y hy
    exact (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _))
  have h2 : ∫ y in ball x₀ R, M_f * |h⁻¹ * (w' y - w y)| ≤ M_f * ∫ x, ‖∇ w x‖ := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hMf
    have hint_a : Integrable (fun y ↦ |h⁻¹ * (w' y - w y)|) volume :=
      ((continuous_const.mul
        (hw'_cd.continuous.sub hw_cd.continuous)).abs).integrable_of_hasCompactSupport
        (((hw'_cpt.sub hw_cpt).mul_left).comp_left abs_zero)
    exact (setIntegral_le_integral hint_a (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans
      (integral_abs_diffQuot_le_integral_norm_gradient he hw_cd hw_cpt hh)
  have h3 : ∫ x, ‖∇ w x‖ = ∫ x in ball x₀ r₂, ‖∇ w x‖ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [gradient_of_notMem_tsupport fun hm ↦ hx (hw_ts hm), norm_zero]).symm
  exact h1.trans (h2.trans (by rw [h3]))

private lemma diffQuot_cutoff_props
    {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₂ r₃ h M_v C_η : ℝ} (h23 : r₂ < r₃) (h3R : r₃ < R) (hh : h ≠ 0) (hhl_23 : |h| < r₃ - r₂)
    (hCη0 : 0 ≤ C_η)
    {v η : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_hi : ∀ x ∈ ball x₀ R, ‖∇ v x‖ ≤ M_v)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη_cpt : HasCompactSupport η) (hη_ts : tsupport η ⊆ ball x₀ r₂)
    (hη_grad : ∀ x, ‖∇ η x‖ ≤ C_η) :
    let d_h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ h⁻¹ * (v (x + h • e) - v x)
    let w_h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ (η x) ^ 2 * d_h x
    tsupport w_h ⊆ ball x₀ r₂ ∧ HasCompactSupport w_h ∧ ContDiff ℝ 1 w_h ∧
    (∀ x ∈ ball x₀ r₂, ∇ d_h x = h⁻¹ • (∇ v (x + h • e) - ∇ v x)) ∧
    (∀ x ∈ ball x₀ r₂, ∇ w_h x = (η x) ^ 2 • ∇ d_h x + (2 * η x * d_h x) • ∇ η x) ∧
    (∀ x ∈ ball x₀ r₂, |d_h x| ≤ M_v) ∧
    IntegrableOn (fun x ↦ η x * ‖∇ d_h x‖) (ball x₀ r₂) volume ∧
    IntegrableOn (fun x ↦ (η x * ‖∇ d_h x‖) ^ 2) (ball x₀ r₂) volume ∧
    ∫ x in ball x₀ r₂, ‖∇ w_h x‖ ≤
      ∫ x in ball x₀ r₂, (η x * ‖∇ d_h x‖ + 2 * M_v * C_η) := by
  intro d_h w_h
  have h2R : r₂ < R := h23.trans h3R
  have hshift_in_r3 : ∀ x ∈ ball x₀ r₂, x + h • e ∈ ball x₀ r₃ := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x + h • e - x₀‖ = ‖(x - x₀) + h • e‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖h • e‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |h| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      _ < r₂ + (r₃ - r₂) := add_lt_add hx hhl_23
      _ = r₃ := by ring
  have hd_cd : ContDiffOn ℝ 1 d_h (ball x₀ r₂) :=
    contDiffOn_const.mul ((hv_cd.comp (contDiffOn_id.add contDiffOn_const)
      fun x hx ↦ ball_subset_ball h3R.le (hshift_in_r3 x hx)).sub
      (hv_cd.mono (ball_subset_ball h2R.le)))
  have hw_ts : tsupport w_h ⊆ ball x₀ r₂ :=
    (closure_mono fun x hx ↦ Function.mem_support.mpr fun h0 ↦
      Function.mem_support.mp hx (by simp [w_h, h0])).trans hη_ts
  have hw_cpt : HasCompactSupport w_h :=
    hη_cpt.of_isClosed_subset isClosed_closure
      (closure_mono fun x hx ↦ Function.mem_support.mpr fun h0 ↦
        Function.mem_support.mp hx (by simp [w_h, h0]))
  have hw_cd : ContDiff ℝ 1 w_h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball x₀ r₂
    · exact ((hη_cd.pow 2).contDiffAt.of_le (by simp)).mul
        (hd_cd.contDiffAt (isOpen_ball.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx (hw_ts hmem))
  have hgd : ∀ x ∈ ball x₀ r₂, ∇ d_h x = h⁻¹ • (∇ v (x + h • e) - ∇ v x) := fun x hx ↦ by
    have hd1 := (hv_cd.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball h3R.le (hshift_in_r3 x hx)))).differentiableAt one_ne_zero
    have hd2 := (hv_cd.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball h2R.le hx))).differentiableAt one_ne_zero
    have h1' := (hd1.hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (h • e))).congr_fderiv (ContinuousLinearMap.comp_id _)
    have h3 := (h1'.sub hd2.hasFDerivAt).const_mul h⁻¹
    have h3_f : fderiv ℝ d_h x = h⁻¹ • (fderiv ℝ v (x + h • e) - fderiv ℝ v x) := h3.fderiv
    have hf1 : fderiv ℝ v (x + h • e) = (InnerProductSpace.toDual ℝ _) (∇ v (x + h • e)) :=
      (hasGradientAt_iff_hasFDerivAt.mp hd1.hasGradientAt).fderiv
    have hf2 : fderiv ℝ v x = (InnerProductSpace.toDual ℝ _) (∇ v x) :=
      (hasGradientAt_iff_hasFDerivAt.mp hd2.hasGradientAt).fderiv
    have hfd : fderiv ℝ d_h x = (InnerProductSpace.toDual ℝ _) (∇ d_h x) :=
      (hasGradientAt_iff_hasFDerivAt.mp h3.differentiableAt.hasGradientAt).fderiv
    exact (InnerProductSpace.toDual ℝ _).injective
      (by rw [← hfd, h3_f, hf1, hf2, map_smul, map_sub])
  have hgw : ∀ x ∈ ball x₀ r₂,
      ∇ w_h x = (η x) ^ 2 • ∇ d_h x + (2 * η x * d_h x) • ∇ η x := fun x hx ↦ by
    have hη_d := hη_cd.differentiable (by simp) x
    have hd_d := (hd_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
    have hη2_g : HasFDerivAt (fun y ↦ (η y) ^ 2) ((2 * η x) • fderiv ℝ η x) x := by
      refine ((hasDerivAt_pow 2 (η x)).comp_hasFDerivAt x hη_d.hasFDerivAt).congr_fderiv ?_
      ext u
      simp only [smul_apply, smul_eq_mul, Nat.cast_ofNat]
      ring
    have hw_f := hη2_g.mul hd_d.hasFDerivAt
    have hw_f' : fderiv ℝ w_h x =
        (η x) ^ 2 • fderiv ℝ d_h x + d_h x • ((2 * η x) • fderiv ℝ η x) := hw_f.fderiv
    have hfη : fderiv ℝ η x = (InnerProductSpace.toDual ℝ _) (∇ η x) :=
      (hasGradientAt_iff_hasFDerivAt.mp hη_d.hasGradientAt).fderiv
    have hfd : fderiv ℝ d_h x = (InnerProductSpace.toDual ℝ _) (∇ d_h x) :=
      (hasGradientAt_iff_hasFDerivAt.mp hd_d.hasGradientAt).fderiv
    have hfw : fderiv ℝ w_h x = (InnerProductSpace.toDual ℝ _) (∇ w_h x) :=
      (hasGradientAt_iff_hasFDerivAt.mp hw_f.differentiableAt.hasGradientAt).fderiv
    refine (InnerProductSpace.toDual ℝ _).injective ?_
    rw [← hfw, hw_f']
    ext u
    simp only [add_apply, smul_apply, hfη, hfd, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_smul_left, conj_trivial, smul_eq_mul]
    ring
  have hd_bound : ∀ x ∈ ball x₀ r₂, |d_h x| ≤ M_v := fun x hx ↦
    abs_diffQuot_le_of_contDiffOn he hh hv_cd hgv_hi fun t ht ↦ by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      calc ‖x + (t * h) • e - x₀‖ = ‖(x - x₀) + (t * h) • e‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖(t * h) • e‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + t * |h| := by
            rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
        _ ≤ ‖x - x₀‖ + |h| := by nlinarith [ht.2, abs_nonneg h]
        _ < r₂ + (r₃ - r₂) := add_lt_add hx hhl_23
        _ < R := by linarith
  let _ : IsFiniteMeasure (volume.restrict (ball x₀ r₂)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hgd_cont : ContinuousOn (∇ d_h) (ball x₀ r₂) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hd_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hint_X : IntegrableOn (fun x ↦ η x * ‖∇ d_h x‖) (ball x₀ r₂) volume := by
    have hcont : ContinuousOn (fun x ↦ η x * ‖∇ d_h x‖) (ball x₀ r₂) :=
      hη_cd.continuous.continuousOn.mul hgd_cont.norm
    obtain ⟨K₀, hK₀⟩ := hη_cpt.exists_bound_of_continuousOn (hcont.mono hη_ts)
    refine Integrable.mono' (integrable_const (max K₀ 0))
      (hcont.aestronglyMeasurable measurableSet_ball)
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x _ ↦ ?_))
    by_cases hxm : x ∈ tsupport η
    · exact (hK₀ x hxm).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hxm, zero_mul, norm_zero]; exact le_max_right _ _
  have hint_X2 : IntegrableOn (fun x ↦ (η x * ‖∇ d_h x‖) ^ 2) (ball x₀ r₂) volume := by
    have hcont : ContinuousOn (fun x ↦ (η x * ‖∇ d_h x‖) ^ 2) (ball x₀ r₂) :=
      (hη_cd.continuous.continuousOn.mul hgd_cont.norm).pow 2
    obtain ⟨K₀, hK₀⟩ := hη_cpt.exists_bound_of_continuousOn (hcont.mono hη_ts)
    refine Integrable.mono' (integrable_const (max K₀ 0))
      (hcont.aestronglyMeasurable measurableSet_ball)
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x _ ↦ ?_))
    by_cases hxm : x ∈ tsupport η
    · exact (hK₀ x hxm).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hxm, zero_mul, zero_pow two_ne_zero, norm_zero]
      exact le_max_right _ _
  have hnw_le : ∫ x in ball x₀ r₂, ‖∇ w_h x‖ ≤
      ∫ x in ball x₀ r₂, (η x * ‖∇ d_h x‖ + 2 * M_v * C_η) := by
    have hgw_cpt : HasCompactSupport (∇ w_h) :=
      HasCompactSupport.of_support_subset_isCompact hw_cpt fun x hx ↦
        by_contra fun hn ↦ Function.mem_support.mp hx (gradient_of_notMem_tsupport hn)
    have hint_nw : IntegrableOn (fun x ↦ ‖∇ w_h x‖) (ball x₀ r₂) volume :=
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hw_cd.continuous_fderiv one_ne_zero)).norm.integrable_of_hasCompactSupport
          (hgw_cpt.comp_left norm_zero)).integrableOn
    refine integral_mono_ae hint_nw
      (Integrable.add hint_X (integrableOn_const measure_ball_lt_top.ne))
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ ?_))
    dsimp only
    rw [hgw x hx]
    have hη0 := (hη01 x).1
    have hη1' := (hη01 x).2
    have hMv0 : 0 ≤ M_v := (abs_nonneg _).trans (hd_bound x hx)
    calc ‖(η x) ^ 2 • ∇ d_h x + (2 * η x * d_h x) • ∇ η x‖
        ≤ ‖(η x) ^ 2 • ∇ d_h x‖ + ‖(2 * η x * d_h x) • ∇ η x‖ := norm_add_le _ _
      _ = (η x) ^ 2 * ‖∇ d_h x‖ + 2 * η x * |d_h x| * ‖∇ η x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
            abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hη0]
      _ ≤ η x * ‖∇ d_h x‖ + 2 * M_v * C_η := by
          have h1' : (η x) ^ 2 * ‖∇ d_h x‖ ≤ η x * ‖∇ d_h x‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
          have h2' : 2 * η x * |d_h x| * ‖∇ η x‖ ≤ 2 * 1 * M_v * C_η :=
            mul_le_mul
              (mul_le_mul (by linarith) (hd_bound x hx) (abs_nonneg _) (by positivity))
              (hη_grad x) (norm_nonneg _) (by positivity)
          have _ := hCη0
          linarith
  exact ⟨hw_ts, hw_cpt, hw_cd, hgd, hgw, hd_bound, hint_X, hint_X2, hnw_le⟩

private lemma diffQuot_young_L2 {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₂ : ℝ}
    {lam₀ Lam₀ C_B M_f M_v C_η : ℝ} (hlam₀ : 0 < lam₀)
    {X : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hint_X : IntegrableOn X (ball x₀ r₂) volume)
    (hint_X2 : IntegrableOn (fun x ↦ (X x) ^ 2) (ball x₀ r₂) volume)
    (hcomb : ∫ x in ball x₀ r₂,
        (lam₀ * (X x) ^ 2 - (Lam₀ * (2 * M_v * C_η) + C_B) * X x - C_B * (2 * M_v * C_η)) ≤
      M_f * ∫ x in ball x₀ r₂, (X x + 2 * M_v * C_η)) :
    let C_lin := Lam₀ * (2 * M_v * C_η) + C_B + M_f
    let C_con := (C_B + M_f) * (2 * M_v * C_η)
    (lam₀ / 2) * ∫ x in ball x₀ r₂, (X x) ^ 2 ≤
      (C_lin ^ 2 / (2 * lam₀) + C_con) * volume.real (ball x₀ r₂) := by
  intro C_lin C_con
  have hint_sub1 : IntegrableOn (fun x ↦ lam₀ * (X x) ^ 2 -
      (Lam₀ * (2 * M_v * C_η) + C_B) * X x) (ball x₀ r₂) volume :=
    Integrable.sub (hint_X2.const_mul lam₀) (hint_X.const_mul _)
  have hlin_L : ∫ x in ball x₀ r₂,
      (lam₀ * (X x) ^ 2 - (Lam₀ * (2 * M_v * C_η) + C_B) * X x - C_B * (2 * M_v * C_η)) =
      lam₀ * (∫ x in ball x₀ r₂, (X x) ^ 2) -
        (Lam₀ * (2 * M_v * C_η) + C_B) * (∫ x in ball x₀ r₂, X x) -
        C_B * (2 * M_v * C_η) * volume.real (ball x₀ r₂) := by
    rw [integral_sub hint_sub1 (integrableOn_const measure_ball_lt_top.ne),
      integral_sub (hint_X2.const_mul lam₀) (hint_X.const_mul _),
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
    ring
  have hlin_R : M_f * ∫ x in ball x₀ r₂, (X x + 2 * M_v * C_η) =
      M_f * (∫ x in ball x₀ r₂, X x) + M_f * (2 * M_v * C_η) * volume.real (ball x₀ r₂) := by
    rw [integral_add hint_X (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, smul_eq_mul]
    ring
  rw [hlin_L, hlin_R] at hcomb
  have hYoung : C_lin * (∫ x in ball x₀ r₂, X x) ≤
      (lam₀ / 2) * (∫ x in ball x₀ r₂, (X x) ^ 2) +
        C_lin ^ 2 / (2 * lam₀) * volume.real (ball x₀ r₂) := by
    have hpw : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        C_lin * X x ≤ (lam₀ / 2) * (X x) ^ 2 + C_lin ^ 2 / (2 * lam₀) := fun x ↦ by
      have hsq : 0 ≤ (√(lam₀ / 2) * X x - C_lin / (2 * √(lam₀ / 2))) ^ 2 := sq_nonneg _
      have hrt : √(lam₀ / 2) ^ 2 = lam₀ / 2 := Real.sq_sqrt (half_pos hlam₀).le
      have hrt_ne : √(lam₀ / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos hlam₀)).ne'
      have hexp : (√(lam₀ / 2) * X x - C_lin / (2 * √(lam₀ / 2))) ^ 2 =
          (lam₀ / 2) * (X x) ^ 2 - C_lin * X x + C_lin ^ 2 / (2 * lam₀) := by
        field_simp [hrt_ne, hlam₀.ne']
        rw [show √(lam₀ / 2) ^ 2 = lam₀ / 2 from hrt]; ring
      linarith
    calc C_lin * (∫ x in ball x₀ r₂, X x)
        = ∫ x in ball x₀ r₂, C_lin * X x := (integral_const_mul _ _).symm
      _ ≤ ∫ x in ball x₀ r₂, ((lam₀ / 2) * (X x) ^ 2 + C_lin ^ 2 / (2 * lam₀)) :=
          integral_mono (hint_X.const_mul _)
            (Integrable.add (hint_X2.const_mul _) (integrableOn_const measure_ball_lt_top.ne)) hpw
      _ = (lam₀ / 2) * (∫ x in ball x₀ r₂, (X x) ^ 2) +
            C_lin ^ 2 / (2 * lam₀) * volume.real (ball x₀ r₂) := by
          rw [integral_add (hint_X2.const_mul _) (integrableOn_const measure_ball_lt_top.ne),
            integral_const_mul, setIntegral_const, smul_eq_mul]; ring
  dsimp only [C_lin, C_con] at hYoung ⊢
  linarith

/-- Uniform `L²` bound on directional difference quotients of `∇v` on any strictly smaller ball. -/
lemma exists_uniform_L2_diffQuot_gradient_bound
    {p : ℝ} (hp : 1 < p) {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h2R : r₂ < R)
    {m_ρ M_ρ L_ρ m_G M_G L_G c₀ M_v M_f : ℝ}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v) (hMf : 0 ≤ M_f)
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρm : AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)))
    (hGm : AEStronglyMeasurable G (volume.restrict (ball x₀ R)))
    (hfm : AEStronglyMeasurable f (volume.restrict (ball x₀ R)))
    (hρb : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hρl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → |ρ (x + h • e) - ρ x| ≤ L_ρ * |h|)
    (hGl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → ‖G (x + h • e) - G x‖ ≤ L_G * |h|)
    (hfb : ∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f)
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, c₀ ≤ ‖∇ v x‖ ∧ ‖∇ v x‖ ≤ M_v)
    (hv_sol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪ρ x • metricPLaplaceVec p (G x) (∇ v x),
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h : ℝ, h ≠ 0 → |h| < h₀ →
      ∫ x in ball x₀ r₁, ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2 ≤ C := by
  let r₃ := (r₂ + R) / 2
  have h23 : r₂ < r₃ := by dsimp only [r₃]; linarith
  have h3R : r₃ < R := by dsimp only [r₃]; linarith
  have hgv_cont : ContinuousOn (∇ v) (ball x₀ R) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have huc : UniformContinuousOn (∇ v) (closedBall x₀ r₃) :=
    (isCompact_closedBall x₀ r₃).uniformContinuousOn_of_continuous
      (hgv_cont.mono (closedBall_subset_ball h3R))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (c₀ / 2) (half_pos hc₀)
  let h₀ := min δ (min (r₃ - r₂) (R - r₃))
  have hh₀ : 0 < h₀ := lt_min hδ0 (lt_min (sub_pos.mpr h23) (sub_pos.mpr h3R))
  obtain ⟨η, hη_cd, hη01, hη1, hη_cpt, hη_ts, hη_grad⟩ := exists_smooth_cutoff (x₀ := x₀) hr₁ h12
  let C_η : ℝ := 4 / (r₂ - r₁)
  have hCη0 : 0 ≤ C_η := by dsimp only [C_η]; positivity
  let F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ ρ x • metricPLaplaceVec p (G x) (∇ v x)
  let a := m_G * (c₀ / 2) ^ 2
  let b := M_G * M_v ^ 2
  have ha : 0 < a := mul_pos hmG (sq_pos_of_pos (half_pos hc₀))
  have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
  have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
  have hMv0 : 0 ≤ M_v := hc₀.le.trans hcM
  have hab : a ≤ b :=
    mul_le_mul hMG (pow_le_pow_left₀ (half_pos hc₀).le (by linarith) 2) (sq_nonneg _) hMG0
  have hR2 : 0 ≤ max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) :=
    le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
  have hR4 : 0 ≤ max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) :=
    le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
  let _ : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hF_lp : MemLp F 2 (volume.restrict (ball x₀ R)) := by
    refine MemLp.of_bound (hρm.smul (aestronglyMeasurable_metricPLaplaceVec hGm
        (hgv_cont.aestronglyMeasurable measurableSet_ball)))
      (M_ρ * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v)
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ ?_))
    have hq_lo : a ≤ ⟪G x (∇ v x), ∇ v x⟫_ℝ :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (half_pos hc₀).le (by linarith [(hgv_b x hx).1]) 2) hmG.le).trans
          (hGe x hx _).1
    have hq_hi : ⟪G x (∇ v x), ∇ v x⟫_ℝ ≤ b :=
      (hGe x hx _).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hgv_b x hx).2 2) hMG0)
    have hr := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq_lo hq_hi).2
    have hGop : ‖G x‖ ≤ M_G :=
      opNorm_le_of_isSymmetric_quadratic_le hmG hMG (hGs x hx) (fun ξ ↦ (hGe x hx ξ).1)
        (fun ξ ↦ (hGe x hx ξ).2)
    have hGξ : ‖G x (∇ v x)‖ ≤ M_G * M_v :=
      ((G x).le_opNorm _).trans (mul_le_mul hGop (hgv_b x hx).2 (norm_nonneg _) hMG0)
    dsimp only [F]; rw [metricPLaplaceVec_def, norm_smul, norm_smul,
      Real.norm_of_nonneg (hmρ.le.trans (hρb x hx).1),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (ha.trans_le hq_lo) _).le]
    calc ρ x * (⟪G x (∇ v x), ∇ v x⟫_ℝ ^ ((p - 2) / 2) * ‖G x (∇ v x)‖)
        ≤ M_ρ * (max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * (M_G * M_v)) :=
          mul_le_mul (hρb x hx).2 (mul_le_mul hr hGξ (norm_nonneg _) hR2)
            (mul_nonneg (Real.rpow_nonneg (ha.trans_le hq_lo).le _) (norm_nonneg _)) hMρ0
      _ = M_ρ * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v := by ring
  have hf_lp : MemLp f 2 (volume.restrict (ball x₀ R)) :=
    MemLp.of_bound hfm M_f (hfb.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  let lam₀ := m_ρ * (min 1 (p - 1) * min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * m_G)
  let Lam₀ := M_ρ * ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G)
  let C_B := L_ρ * (max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v) +
    M_ρ * (|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) * M_G * M_v ^ 3 +
      max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_v) * L_G
  let C_lin := Lam₀ * (2 * M_v * C_η) + C_B + M_f
  let C_con := (C_B + M_f) * (2 * M_v * C_η)
  have hlam₀ : 0 < lam₀ := mul_pos hmρ (mul_pos (mul_pos (lt_min zero_lt_one (sub_pos.mpr hp))
    (lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (ha.trans_le hab) _))) hmG)
  have hLam₀ : 0 ≤ Lam₀ := mul_nonneg hMρ0 (mul_nonneg (mul_nonneg (by positivity) hR2) hMG0)
  have hCB : 0 ≤ C_B := by dsimp only [C_B]; positivity
  have hClin : 0 ≤ C_lin := by dsimp only [C_lin]; positivity
  have hCcon : 0 ≤ C_con := by dsimp only [C_con]; positivity
  refine ⟨h₀, hh₀, (C_lin ^ 2 / (2 * lam₀) + C_con) * volume.real (ball x₀ r₂) / (lam₀ / 2),
    by positivity, fun h hh hh0 ↦ ?_⟩
  have hhl_δ : |h| < δ := hh0.trans_le (min_le_left _ _)
  have hhl_23 : |h| < r₃ - r₂ := hh0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_rad : |h| < R - r₂ := hhl_23.trans (by linarith)
  have hshift_in_r3 : ∀ x ∈ ball x₀ r₂, x + h • e ∈ ball x₀ r₃ := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x + h • e - x₀‖ = ‖(x - x₀) + h • e‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖h • e‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |h| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      _ < r₂ + (r₃ - r₂) := add_lt_add hx hhl_23
      _ = r₃ := by ring
  let d_h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ h⁻¹ * (v (x + h • e) - v x)
  let w_h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ (η x) ^ 2 * d_h x
  obtain ⟨hw_ts, hw_cpt, hw_cd, hgd, hgw, hd_bound, hint_X, hint_X2, hnw_le⟩ :=
    diffQuot_cutoff_props he h23 h3R hh hhl_23 hCη0 hv_cd (fun x hx ↦ (hgv_b x hx).2)
      hη_cd hη01 hη_cpt hη_ts hη_grad
  obtain ⟨hint_lhs, hint_rhs, hdiff_eq⟩ :=
    diffQuot_weak_identity he h2R hh hh_rad hF_lp hf_lp hv_sol hw_cd hw_cpt hw_ts
  have hRHS_le : ∫ y in ball x₀ R, f y * (h⁻¹ * (w_h (y - h • e) - w_h y)) ≤
      M_f * ∫ x in ball x₀ r₂, (η x * ‖∇ d_h x‖ + 2 * M_v * C_η) :=
    (diffQuot_rhs_bound he hh hMf hfb hw_cd hw_cpt hw_ts hint_rhs).trans
      (mul_le_mul_of_nonneg_left hnw_le hMf)
  have hpt_lower : ∀ x ∈ ball x₀ r₂,
      lam₀ * (η x * ‖∇ d_h x‖) ^ 2 - (Lam₀ * (2 * M_v * C_η) + C_B) * (η x * ‖∇ d_h x‖) -
          C_B * (2 * M_v * C_η) ≤
        ⟪h⁻¹ • (F (x + h • e) - F x), ∇ w_h x⟫_ℝ := fun x hx ↦ by
    have hxR : x ∈ ball x₀ R := ball_subset_ball h2R.le hx
    have hx3 : x + h • e ∈ ball x₀ r₃ := hshift_in_r3 x hx
    have hxR' : x + h • e ∈ ball x₀ R := ball_subset_ball h3R.le hx3
    have hdv : ‖∇ v (x + h • e) - ∇ v x‖ < c₀ / 2 := by
      have hdist_x : dist (x + h • e) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
        exact hhl_δ
      simpa [dist_eq_norm] using hδ (x + h • e) (ball_subset_closedBall hx3)
        x (ball_subset_closedBall (ball_subset_ball h23.le hx)) hdist_x
    rw [hgw x hx, hgd x hx]
    exact flux_diffQuot_pointwise_lower hp hmρ hMρ hLρ hmG hMG hLG hc₀ hcM hCη0 hh
      (hρb x hxR) (hρl x hxR h hxR') (hGs x hxR) (hGs _ hxR') (hGe x hxR) (hGe _ hxR')
      (hGl x hxR h hxR') (hgv_b x hxR) (hgv_b _ hxR') hdv (hη01 x) (hη_grad x) (hd_bound x hx)
  have hint_sub2 : IntegrableOn (fun x ↦ lam₀ * (η x * ‖∇ d_h x‖) ^ 2 -
      (Lam₀ * (2 * M_v * C_η) + C_B) * (η x * ‖∇ d_h x‖) - C_B * (2 * M_v * C_η))
      (ball x₀ r₂) volume :=
    Integrable.sub (Integrable.sub (hint_X2.const_mul lam₀) (hint_X.const_mul _))
      (integrableOn_const measure_ball_lt_top.ne)
  have hcomb : ∫ x in ball x₀ r₂,
      (lam₀ * (η x * ‖∇ d_h x‖) ^ 2 - (Lam₀ * (2 * M_v * C_η) + C_B) * (η x * ‖∇ d_h x‖) -
        C_B * (2 * M_v * C_η)) ≤
      M_f * ∫ x in ball x₀ r₂, (η x * ‖∇ d_h x‖ + 2 * M_v * C_η) :=
    (integral_mono_ae hint_sub2 hint_lhs
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hpt_lower))).trans
      (hdiff_eq.le.trans hRHS_le)
  have hI_X2 := diffQuot_young_L2 hlam₀ hint_X hint_X2 hcomb
  have hfin : ∫ x in ball x₀ r₁, ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2 ≤
      ∫ x in ball x₀ r₂, (η x * ‖∇ d_h x‖) ^ 2 := by
    have hsub : ball x₀ r₁ ⊆ ball x₀ r₂ := ball_subset_ball h12.le
    calc ∫ x in ball x₀ r₁, ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2
        = ∫ x in ball x₀ r₁, (η x * ‖∇ d_h x‖) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
          rw [hgd x (hsub hx), hη1 (ball_subset_closedBall hx), Pi.one_apply, one_mul]
      _ ≤ ∫ x in ball x₀ r₂, (η x * ‖∇ d_h x‖) ^ 2 :=
          setIntegral_mono_set hint_X2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
            hsub.eventuallySubset
  exact hfin.trans ((le_div_iff₀' (half_pos hlam₀)).mpr hI_X2)

end EnergyEstimate

/-! ### 3. Assembly of `∂_e v ∈ H¹` from Difference-Quotient Bounds -/

section SobolevAssembly

/-- From a uniform `L²` difference-quotient bound for `∇v` along `e` on `ball x₀ r₁`,
assemble `W_e ∈ H¹(ball x₀ r₁)` representing `⟪∇v ·, e⟫_ℝ` whose gradient components are the
weak `e`-derivatives of `∂_j v`. -/
lemma exists_w1p_lineDeriv_of_diffQuot_bound
    {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ M_v h₀ C : ℝ}
    (he : ‖e‖ = 1) (h1R : r₁ < R) (hh₀ : 0 < h₀) (hC : 0 ≤ C)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, ‖∇ v x‖ ≤ M_v)
    (hdiff : ∀ h : ℝ, h ≠ 0 → |h| < h₀ →
      ∫ x in ball x₀ r₁, ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2 ≤ C) :
    let Ω₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
    ∃ W_e : W1p volume Ω₁ 2,
      (W1p.value W_e : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict (ball x₀ r₁)]
        (fun x ↦ ⟪∇ v x, e⟫_ℝ) ∧
      ∀ j : Fin (n + 1),
        HasWeakLineDerivOn volume Ω₁ (fun x ↦ ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)
          (fun x ↦ ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ) e := by
  intro Ω₁
  have hgv_cont : ContinuousOn (∇ v) (ball x₀ R) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hsub : ball x₀ r₁ ⊆ ball x₀ R := ball_subset_ball h1R.le
  let _ : IsFiniteMeasure (volume.restrict (ball x₀ r₁)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hweak_v : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      HasWeakLineDerivOn volume Ω₁ v (fun x ↦ ⟪∇ v x, w⟫_ℝ) w := fun w ↦ by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hv_cd.continuousOn.mono hsub |>.locallyIntegrableOn measurableSet_ball)
      (((hgv_cont.mono hsub).inner continuousOn_const).locallyIntegrableOn measurableSet_ball)
      fun x hx ↦ ?_
    have hg := hasGradientAt_iff_hasFDerivAt.mp
      ((hv_cd.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).differentiableAt
        one_ne_zero).hasGradientAt
    simpa only [InnerProductSpace.toDual_apply_apply] using hg.hasLineDerivAt w
  have hex_g : ∀ j : Fin (n + 1), ∃ g : Lp ℝ 2 (volume.restrict (Ω₁ : Set _)),
      HasWeakLineDerivOn volume Ω₁ (fun x ↦ ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ) g e := by
    intro j
    let ej : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single j 1
    have hej : ‖ej‖ = 1 := by simp [ej]
    have huj_loc : LocallyIntegrableOn (fun x ↦ ⟪∇ v x, ej⟫_ℝ) Ω₁ volume :=
      ((hgv_cont.mono hsub).inner continuousOn_const).locallyIntegrableOn measurableSet_ball
    obtain ⟨g, -, hg⟩ := exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
      (μ := volume) (Ω := Ω₁) huj_loc e (Real.sqrt_nonneg C) fun K hK _hKcpt ↦ by
        refine (eventually_nhdsWithin_iff.mpr ?_).frequently
        refine Metric.eventually_nhds_iff.mpr ⟨min h₀ (R - r₁), lt_min hh₀ (sub_pos.mpr h1R),
          fun h hh_dist hh_ne ↦ ?_⟩
        have hh_abs : |h| < min h₀ (R - r₁) := by simpa [Real.dist_eq] using hh_dist
        have hh0' : |h| < h₀ := hh_abs.trans_le (min_le_left _ _)
        have hhR : |h| < R - r₁ := hh_abs.trans_le (min_le_right _ _)
        have hshift_R : ∀ x ∈ ball x₀ r₁, x + h • e ∈ ball x₀ R := fun x hx ↦ by
          rw [mem_ball, dist_eq_norm] at hx ⊢
          calc ‖x + h • e - x₀‖ = ‖(x - x₀) + h • e‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖h • e‖ := norm_add_le _ _
            _ = ‖x - x₀‖ + |h| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
            _ < r₁ + (R - r₁) := add_lt_add hx hhR
            _ = R := by ring
        have hmono := eLpNorm_mono_measure (f := fun x ↦ h⁻¹ * (⟪∇ v (x + h • e), ej⟫_ℝ -
            ⟪∇ v x, ej⟫_ℝ)) (p := 2) (Measure.restrict_mono_set volume hK)
        refine hmono.trans ?_
        have hq_cont : ContinuousOn (fun x ↦ h⁻¹ • (∇ v (x + h • e) - ∇ v x)) (ball x₀ r₁) :=
          (continuousOn_const (c := h⁻¹)).smul
            ((hgv_cont.comp (continuous_id.add continuous_const).continuousOn hshift_R).sub
              (hgv_cont.mono hsub))
        have hq_int : IntegrableOn (fun x ↦ ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2)
            (ball x₀ r₁) volume := by
          refine Integrable.mono' (integrable_const ((|h|⁻¹ * (2 * M_v)) ^ 2))
            (hq_cont.norm.pow 2 |>.aestronglyMeasurable measurableSet_ball)
            ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ ?_))
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ‖∇ v (x + h • e) - ∇ v x‖ ≤ ‖∇ v (x + h • e)‖ + ‖∇ v x‖ := norm_sub_le _ _
            _ ≤ M_v + M_v := add_le_add (hgv_b _ (hshift_R x hx)) (hgv_b _ (hsub hx))
            _ = 2 * M_v := by ring
        have hlint_le : ∫⁻ x in ball x₀ r₁,
            ‖h⁻¹ * (⟪∇ v (x + h • e), ej⟫_ℝ - ⟪∇ v x, ej⟫_ℝ)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal C := by
          have hpt : ∀ x ∈ ball x₀ r₁,
              ‖h⁻¹ * (⟪∇ v (x + h • e), ej⟫_ℝ - ⟪∇ v x, ej⟫_ℝ)‖ₑ ^ (2 : ℝ) ≤
                ENNReal.ofReal (‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2) := fun x _ ↦ by
            rw [← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
              Real.rpow_two, Real.norm_eq_abs, sq_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            have heq : h⁻¹ * (⟪∇ v (x + h • e), ej⟫_ℝ - ⟪∇ v x, ej⟫_ℝ) =
                ⟪h⁻¹ • (∇ v (x + h • e) - ∇ v x), ej⟫_ℝ := by
              rw [inner_smul_left, conj_trivial, inner_sub_left]
            rw [heq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by simpa [hej] using abs_real_inner_le_norm (h⁻¹ • (∇ v (x + h • e) - ∇ v x)) ej) 2
          calc ∫⁻ x in ball x₀ r₁,
                  ‖h⁻¹ * (⟪∇ v (x + h • e), ej⟫_ℝ - ⟪∇ v x, ej⟫_ℝ)‖ₑ ^ (2 : ℝ)
              ≤ ∫⁻ x in ball x₀ r₁, ENNReal.ofReal (‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2) :=
                setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall hpt)
            _ = ENNReal.ofReal (∫ x in ball x₀ r₁, ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2) :=
                (ofReal_integral_eq_lintegral_ofReal hq_int
                  (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
            _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hdiff h hh_ne hh0')
        have hq_ej_meas : AEStronglyMeasurable
            (fun x ↦ h⁻¹ * (⟪∇ v (x + h • e), ej⟫_ℝ - ⟪∇ v x, ej⟫_ℝ))
            (volume.restrict (Ω₁ : Set _)) :=
          ((hq_cont.inner (continuousOn_const (c := ej))).congr fun x _ ↦ by
            simp only [inner_smul_left, conj_trivial, inner_sub_left]).aestronglyMeasurable
              measurableSet_ball
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hq_ej_meas]
        simp only [eLpNorm', ENNReal.toReal_ofNat, one_div]
        calc (∫⁻ x in ball x₀ r₁,
                ‖h⁻¹ * (⟪∇ v (x + h • e), ej⟫_ℝ - ⟪∇ v x, ej⟫_ℝ)‖ₑ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ)
            ≤ (ENNReal.ofReal C) ^ (2⁻¹ : ℝ) :=
              ENNReal.rpow_le_rpow hlint_le (by positivity)
          _ = ENNReal.ofReal (√C) := by
              rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hC (by positivity), one_div]
    exact ⟨g, hg⟩
  choose g hg using hex_g
  have hu_lp : MemLp (fun x ↦ ⟪∇ v x, e⟫_ℝ) 2 (volume.restrict (Ω₁ : Set _)) :=
    MemLp.of_bound (((hgv_cont.mono hsub).inner continuousOn_const).aestronglyMeasurable
      measurableSet_ball) M_v ((ae_restrict_iff' measurableSet_ball).mpr
        (Eventually.of_forall fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (by rw [he, mul_one]; exact hgv_b x (hsub hx))))
  let uLp : Lp ℝ 2 (volume.restrict (Ω₁ : Set _)) := hu_lp.toLp (fun x ↦ ⟪∇ v x, e⟫_ℝ)
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hcomm_u : ∀ j : Fin (n + 1),
      HasWeakLineDerivOn volume Ω₁ uLp (g j) (EuclideanSpace.single j 1) := fun j ↦
    ((hweak_v (EuclideanSpace.single j 1)).comm (hg j) (hweak_v e)).congr_ae hu_lp.coeFn_toLp.symm
  obtain ⟨W_e, hW_val⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b uLp 0 fun j ↦ by
    refine ⟨g j, ?_⟩
    rw [Wkp.value_zero]
    have hbj : b j = EuclideanSpace.single j 1 := by simp [b]
    rw [hbj]
    exact hcomm_u j
  have hW_val' : W1p.value W_e = uLp := (Wkp.value_one W_e).symm.trans hW_val
  refine ⟨W_e, ?_, fun j ↦ ?_⟩
  · rw [hW_val']
    exact hu_lp.coeFn_toLp
  · have hW_ej : HasWeakLineDerivOn volume Ω₁ uLp
        (fun x ↦ ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ)
        (EuclideanSpace.single j 1) := by
      simpa only [hW_val', innerSL_apply_apply] using
        (W1p.hasWeakFDerivOn W_e).hasWeakLineDerivOn (EuclideanSpace.single j 1)
    exact (hg j).congr_ae_deriv ((hcomm_u j).ae_eq hW_ej)

end SobolevAssembly

end TauCeti.PDE

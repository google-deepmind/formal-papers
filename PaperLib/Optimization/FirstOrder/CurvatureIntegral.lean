/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.GlobalCurvature

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated Curvature Bounds, Tangent Estimates, and Shifted Quadratic Approximations

Continuation of `PaperLib.Optimization.FirstOrder.GlobalCurvature`: first-order tangent and
Bregman inequalities for the Global Curvature Bound $\hat{\mu}_f$, regularity, convexity, and
square-root concavity of $\hat{\sigma}_f$, Nesterov's shifted upper quadratic approximation
$|f(x) - f(y) - \langle g(y), x - y \rangle| \le \delta_f^+(r) + \frac{1}{2} L_f(r) \|x - y\|^2$,
monotonicity of $\delta_f^+$ and antitonicity of $L_f$, and explicit quadratic/linear witnesses.

## Main declarations

- **First-order tangent & Bregman bounds**:
  `Optimization.abs_sub_sub_le_globalCurvatureBound`,
  `Optimization.abs_sub_apply_sub_le_two_mul_globalCurvatureBound`,
  `Optimization.continuousOn_globalCurvatureBound_div`,
  `Optimization.intervalIntegrable_globalCurvatureBound_div`,
  `Optimization.globalCurvatureIntegral_eq_unit_interval`,
  `Optimization.abs_sub_sub_le_two_mul_globalCurvatureIntegral`.
- **Properties of $\hat{\sigma}_f$ and $\delta_f^+$**:
  `Optimization.globalCurvatureIntegral_nonneg`,
  `Optimization.globalCurvatureIntegral_monotoneOn`,
  `Optimization.tendsto_globalCurvatureIntegral_div_zero`,
  `Optimization.globalCurvatureIntegral_smul_ge`,
  `Optimization.globalCurvatureBound_le_two_mul_globalCurvatureIntegral`,
  `Optimization.convexOn_globalCurvatureIntegral`,
  `Optimization.globalCurvatureIntegral_le_globalCurvatureBound`,
  `Optimization.globalCurvatureDelta_nonneg`,
  `Optimization.globalCurvatureDelta_le_globalCurvatureIntegral`,
  `Optimization.globalCurvatureDelta_le_globalCurvatureBound`,
  `Optimization.strictMonoOn_globalCurvatureIntegral`,
  `Optimization.tendsto_globalCurvatureIntegral_atTop`.
- **Square-root concavity, tangent bound, & shifted quadratic approximation**:
  `Optimization.concaveOn_globalCurvatureIntegral_sqrt`,
  `Optimization.globalCurvatureIntegral_le_tangent`,
  `Optimization.abs_sub_sub_le_globalCurvatureDelta_add_scale`,
  `Optimization.abs_bregmanDivergence_le_globalCurvatureDelta_add_scale`,
  `Optimization.le_of_add_sq_step`,
  `Optimization.globalCurvatureDelta_monotoneOn`,
  `Optimization.globalCurvatureScale_antitoneOn`.
- **Non-vacuity & sharpness witnesses**:
  `Optimization.globalCurvatureIntegral_clm_eq_zero`,
  `Optimization.globalCurvatureDelta_clm_eq_zero`,
  `Optimization.globalCurvatureScale_clm_eq_zero`,
  `Optimization.globalCurvatureBound_half_norm_sq`,
  `Optimization.hasGlobalCurvatureDom_half_norm_sq`,
  `Optimization.globalCurvatureIntegral_half_norm_sq`,
  `Optimization.globalCurvatureDelta_half_norm_sq`,
  `Optimization.globalCurvatureScale_half_norm_sq`.

## References

* Yurii Nesterov, *Universal Complexity Bounds for Universal Gradient Methods in Nonlinear
  Optimization*, arXiv:2509.20902 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

section Helpers

private lemma globalCurvatureBound_eq_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] (f : E → ℝ) (D : Set E) (t : ℝ) :
    globalCurvatureBound f D t = 0 := by
  rw [globalCurvatureBound_def]
  refine le_antisymm (Real.sSup_le (fun d hd ↦ ?_) le_rfl)
    (Real.sSup_nonneg fun d hd ↦ globalCurvatureSet_nonneg hd)
  rcases hd with ⟨x, _, y, _, α, _, _, rfl⟩
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  have hc : α • x + (1 - α) • x = x := by module
  have hn : α * f x + (1 - α) * f x - f x = 0 := by ring
  rw [hc, hn, abs_zero, zero_div]

private lemma globalCurvatureIntegral_eq_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] (f : E → ℝ) (D : Set E) (r : ℝ) :
    globalCurvatureIntegral f D r = 0 := by
  simp [globalCurvatureIntegral_def, globalCurvatureBound_eq_zero_of_subsingleton]

private lemma not_isBounded_univ_of_nontrivial' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] : ¬ Bornology.IsBounded (univ : Set E) := by
  intro hbd
  rw [Metric.isBounded_iff] at hbd
  obtain ⟨C, hC⟩ := hbd
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hle := hC (mem_univ (((max C 0 + 1) / ‖u‖) • u)) (mem_univ 0)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hnu.ne'] at hle
  linarith [le_max_left C 0]

private lemma mem_curvatureDomain_univ_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    r ∈ curvatureDomain (univ : Set E) :=
  ⟨hr, fun hbd ↦ absurd hbd not_isBounded_univ_of_nontrivial'⟩

end Helpers

section IntegrandAndTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First-order tangent error bound**: if `HasGlobalCurvatureDom f D`, `x, y ∈ D`, and `f` has
Fréchet derivative `g` within `D` at `x`, then
`|f y - f x - g (y - x)| ≤ globalCurvatureBound f D ‖y - x‖`. -/
theorem abs_sub_sub_le_globalCurvatureBound {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {g : StrongDual ℝ E} {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hgx : HasFDerivWithinAt f g D x) :
    |f y - f x - g (y - x)| ≤ globalCurvatureBound f D ‖y - x‖ := by
  rcases eq_or_ne x y with rfl | _
  · simp
  · have hline_x : HasDerivWithinAt (fun u : ℝ ↦ x + u • (y - x)) (y - x) (Icc 0 1) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Icc (0 : ℝ) 1)).smul_const (y - x)).const_add x
    have hgx' : HasFDerivWithinAt f g D (x + (0 : ℝ) • (y - x)) := by simpa using hgx
    have hcomp : HasDerivWithinAt (fun u : ℝ ↦ f (x + u • (y - x))) (g (y - x)) (Icc 0 1) 0 := by
      simpa [Function.comp_def] using
        hgx'.comp_hasDerivWithinAt 0 hline_x fun u hu ↦ h.convex.add_smul_sub_mem hx hy hu
    have hline : HasDerivWithinAt (fun u : ℝ ↦ f (x + u • (y - x))) (g (y - x)) (Ioi 0) 0 :=
      hcomp.mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    have hslope : Tendsto (slope (fun u : ℝ ↦ f (x + u • (y - x))) 0) (𝓝[>] 0) (𝓝 (g (y - x))) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hline
    have hlimL : Tendsto
        (fun u : ℝ ↦ |f y - f x - slope (fun s : ℝ ↦ f (x + s • (y - x))) 0 u|)
        (𝓝[>] 0) (𝓝 |f y - f x - g (y - x)|) :=
      (tendsto_const_nhds.sub hslope).abs
    have hlimR : Tendsto (fun u : ℝ ↦ (1 - u) * globalCurvatureBound f D ‖y - x‖)
        (𝓝[>] 0) (𝓝 (globalCurvatureBound f D ‖y - x‖)) := by
      have h1 : Tendsto (fun u : ℝ ↦ (1 - u) * globalCurvatureBound f D ‖y - x‖)
          (𝓝 (0 : ℝ)) (𝓝 ((1 - 0) * globalCurvatureBound f D ‖y - x‖)) :=
        (continuousAt_const.sub continuousAt_id).mul continuousAt_const
      simpa only [sub_zero, one_mul] using h1.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine le_of_tendsto_of_tendsto hlimL hlimR ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hα : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hu.2, sub_lt_self 1 hu.1⟩
    have hcomb := abs_convex_comb_sub_le_globalCurvatureBound h hx hy hα
    have hpt : (1 - u) • x + (1 - (1 - u)) • y = x + u • (y - x) := by module
    rw [hpt, norm_sub_rev] at hcomb
    have hlhs : u * |f y - f x - slope (fun s : ℝ ↦ f (x + s • (y - x))) 0 u| =
        |(1 - u) * f x + (1 - (1 - u)) * f y - f (x + u • (y - x))| := by
      simp only [slope_def_field, sub_zero, zero_smul, add_zero]
      have heq : u * (f y - f x - (f (x + u • (y - x)) - f x) / u) =
          (1 - u) * f x + (1 - (1 - u)) * f y - f (x + u • (y - x)) := by
        field_simp [hu.1.ne']; ring
      calc u * |f y - f x - (f (x + u • (y - x)) - f x) / u|
          = |u| * |f y - f x - (f (x + u • (y - x)) - f x) / u| := by rw [abs_of_pos hu.1]
        _ = |u * (f y - f x - (f (x + u • (y - x)) - f x) / u)| := (abs_mul _ _).symm
        _ = |(1 - u) * f x + (1 - (1 - u)) * f y - f (x + u • (y - x))| := by rw [heq]
    have hrhs : u * ((1 - u) * globalCurvatureBound f D ‖y - x‖) =
        (1 - u) * (1 - (1 - u)) * globalCurvatureBound f D ‖y - x‖ := by ring
    have hmul : u * |f y - f x - slope (fun s : ℝ ↦ f (x + s • (y - x))) 0 u| ≤
        u * ((1 - u) * globalCurvatureBound f D ‖y - x‖) := by
      rw [hlhs, hrhs]; exact hcomb
    exact le_of_mul_le_mul_left hmul hu.1

/-- **Symmetrized gradient-difference bound**: for `x, y ∈ D`,
`|(gx - gy) (x - y)| ≤ 2 * globalCurvatureBound f D ‖x - y‖`. -/
theorem abs_sub_apply_sub_le_two_mul_globalCurvatureBound {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {gx gy : StrongDual ℝ E} {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hgx : HasFDerivWithinAt f gx D x)
    (hgy : HasFDerivWithinAt f gy D y) :
    |(gx - gy) (x - y)| ≤ 2 * globalCurvatureBound f D ‖x - y‖ := by
  have hid : (gx - gy) (x - y) = (f y - f x - gx (y - x)) + (f x - f y - gy (x - y)) := by
    have hyx : y - x = -(x - y) := by abel
    rw [sub_apply, hyx, map_neg]; ring
  have h1 := abs_sub_sub_le_globalCurvatureBound h hx hy hgx
  have h2 := abs_sub_sub_le_globalCurvatureBound h hy hx hgy
  rw [norm_sub_rev] at h1
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

/-- Continuity of `τ ↦ globalCurvatureBound f D τ / τ` on `curvatureDomain D` (with `0 / 0 = 0`
matching the right limit at `τ = 0`). -/
theorem continuousOn_globalCurvatureBound_div {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) :
    ContinuousOn (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) (curvatureDomain D) := by
  intro t₀ ht₀
  rcases ht₀.1.eq_or_lt with h0 | ht₀_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (h.tendsto_div_zero (Metric.ball_mem_nhds 0 hε))
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rw [← h0, globalCurvatureBound_zero, zero_div]
    rcases ht.1.eq_or_lt with ht0 | ht_pos
    · simpa [← ht0] using hε
    · have hmem : t ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 :=
        ⟨by simpa [← h0] using hdist, ht_pos⟩
      have hb : globalCurvatureBound f D t / t ∈ Metric.ball (0 : ℝ) ε := hball hmem
      simpa using hb
  · exact ((continuousOn_globalCurvatureBound h t₀ ht₀).div continuousWithinAt_id
      ht₀_pos.ne')

/-- Interval integrability of `τ ↦ globalCurvatureBound f D τ / τ` on `[0, r]` for every
`r ∈ curvatureDomain D`. -/
theorem intervalIntegrable_globalCurvatureBound_div {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {r : ℝ} (hr : r ∈ curvatureDomain D) :
    IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) volume 0 r := by
  have hsub : uIcc 0 r ⊆ curvatureDomain D := by
    rw [uIcc_of_le hr.1]
    exact fun τ hτ ↦ mem_curvatureDomain_of_le hτ.1 hτ.2 hr
  exact ((continuousOn_globalCurvatureBound_div h).mono hsub).intervalIntegrable

private lemma continuousOn_globalCurvatureBound_div_mul {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D)
    {s : ℝ} (hs : s ∈ curvatureDomain D) :
    ContinuousOn (fun τ : ℝ ↦ globalCurvatureBound f D (τ * s) / τ) (Icc 0 1) := by
  have heq : ∀ τ ∈ Icc (0 : ℝ) 1,
      globalCurvatureBound f D (τ * s) / τ = s * (globalCurvatureBound f D (τ * s) / (τ * s)) := by
    intro τ _
    by_cases hτ : τ = 0
    · subst hτ; simp
    · by_cases hs0 : s = 0
      · subst hs0; simp
      · field_simp [hτ, hs0]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.mul ((continuousOn_globalCurvatureBound_div h).comp
    (continuousOn_id.mul continuousOn_const) fun τ hτ ↦ ?_)
  exact mul_mem_curvatureDomain hs hτ.1 hτ.2

private lemma intervalIntegrable_globalCurvatureBound_div_mul {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D)
    {s : ℝ} (hs : s ∈ curvatureDomain D) :
    IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D (τ * s) / τ) volume 0 1 :=
  (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
    continuousOn_globalCurvatureBound_div_mul h hs).intervalIntegrable

/-- Scaled unit-interval representation
`globalCurvatureIntegral f D r = ∫ τ in 0..1, globalCurvatureBound f D (τ * r) / τ`
for all `r ≥ 0`. -/
theorem globalCurvatureIntegral_eq_unit_interval {f : E → ℝ} {D : Set E} {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureIntegral f D r =
      ∫ τ in (0 : ℝ)..1, globalCurvatureBound f D (τ * r) / τ := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [globalCurvatureIntegral_def]
  · rw [globalCurvatureIntegral_def]
    have hcongr : ∫ τ in (0 : ℝ)..1, globalCurvatureBound f D (τ * r) / τ =
        ∫ τ in (0 : ℝ)..1, (globalCurvatureBound f D (τ * r) / (τ * r)) * r := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      by_cases hτ : τ = 0
      · subst hτ; simp
      · field_simp [hτ, hr_pos.ne']
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ ↦ globalCurvatureBound f D u / u) (a := (0 : ℝ)) (b := 1) hr_pos.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    rw [hcongr, intervalIntegral.integral_mul_const, hcomp, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hr_pos.ne', one_mul]

/-- **Integrated tangent error bound**: for `x, y ∈ D`,
`|f y - f x - g x (y - x)| ≤ 2 * globalCurvatureIntegral f D ‖x - y‖`. -/
theorem abs_sub_sub_le_two_mul_globalCurvatureIntegral {f : E → ℝ} {g : E → StrongDual ℝ E}
    {D : Set E} (h : HasGlobalCurvatureDom f D)
    (hf' : ∀ z ∈ D, HasFDerivWithinAt f (g z) D z) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    |f y - f x - g x (y - x)| ≤ 2 * globalCurvatureIntegral f D ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | _
  · simp
  · let r : ℝ := ‖x - y‖
    have hr_mem : r ∈ curvatureDomain D := norm_sub_mem_curvatureDomain hx hy
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • (y - x) ∈ D := fun τ hτ ↦
      h.convex.add_smul_sub_mem hx hy hτ
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ ↦ f (x + s • (y - x)) - s * g x (y - x))
          ((g (x + τ • (y - x)) - g x) (y - x)) (Icc 0 1) τ := by
      intro τ hτ
      have hline : HasDerivWithinAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) (Icc 0 1) τ := by
        simpa using ((hasDerivWithinAt_id τ (Icc (0 : ℝ) 1)).smul_const (y - x)).const_add x
      have hcomp : HasDerivWithinAt (fun s : ℝ ↦ f (x + s • (y - x)))
          (g (x + τ • (y - x)) (y - x)) (Icc 0 1) τ := by
        simpa [Function.comp_def] using
          HasFDerivWithinAt.comp_hasDerivWithinAt τ (hf' _ (hmem τ hτ)) hline hmem
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ s * g x (y - x)) (g x (y - x)) (Icc 0 1) τ := by
        simpa using (hasDerivWithinAt_id τ (Icc (0 : ℝ) 1)).mul_const (g x (y - x))
      simpa only [sub_apply] using hcomp.fun_sub hlin
    let ψ : ℝ → ℝ := fun s ↦ f (x + s • (y - x)) - s * g x (y - x)
    let ψ' : ℝ → ℝ := fun s ↦ (g (x + s • (y - x)) - g x) (y - x)
    let bound : ℝ → ℝ := fun s ↦ 2 * (globalCurvatureBound f D (s * r) / s)
    have hbound_int : IntervalIntegrable bound volume 0 1 :=
      (intervalIntegrable_globalCurvatureBound_div_mul h hr_mem).const_mul 2
    have hae : deriv ψ =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] ψ' := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      have hne1 : ∀ᵐ τ ∂volume, τ ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hne1] with τ hτne hτ
      rw [uIoc_of_le zero_le_one] at hτ
      exact ((hseg τ (Ioc_subset_Icc_self hτ)).hasDerivAt
        (Icc_mem_nhds hτ.1 (lt_of_le_of_ne hτ.2 hτne))).deriv
    have hpt_bd : ∀ τ ∈ Icc (0 : ℝ) 1, |ψ' τ| ≤ bound τ := by
      intro τ hτ
      rcases hτ.1.eq_or_lt with rfl | hτ_pos
      · simp [ψ', bound]
      · have hz : x + τ • (y - x) ∈ D := hmem τ hτ
        have hstep := abs_sub_apply_sub_le_two_mul_globalCurvatureBound h hz hx
          (hf' _ hz) (hf' _ hx)
        have hdiff : (x + τ • (y - x)) - x = τ • (y - x) := by module
        have hnorm : ‖τ • (y - x)‖ = τ * r := by
          rw [norm_smul, Real.norm_of_nonneg hτ_pos.le, norm_sub_rev]
        rw [hdiff, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hτ_pos.le, hnorm] at hstep
        dsimp only [ψ', bound]
        rw [mul_div_assoc', le_div_iff₀ hτ_pos, mul_comm _ τ]
        exact hstep
    have hψ'_int : IntervalIntegrable ψ' volume 0 1 := by
      refine hbound_int.mono_fun ((aestronglyMeasurable_deriv ψ _).congr hae) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun τ hτ ↦ ?_
      rw [uIoc_of_le zero_le_one] at hτ
      exact (Real.norm_eq_abs _ ▸ hpt_bd τ (Ioc_subset_Icc_self hτ)).trans (le_abs_self _)
    have hftc : ∫ τ in (0 : ℝ)..1, ψ' τ = f y - f x - g x (y - x) := by
      have hcont : ContinuousOn ψ (Icc 0 1) := fun τ hτ ↦ (hseg τ hτ).continuousWithinAt
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        zero_le_one hcont (fun τ hτ ↦ (hseg τ (Ioo_subset_Icc_self hτ)).hasDerivAt
          (Icc_mem_nhds hτ.1 hτ.2)) hψ'_int
      have hψ0 : ψ 0 = f x := by simp [ψ]
      have hψ1 : ψ 1 = f y - g x (y - x) := by simp [ψ]
      rw [h1, hψ1, hψ0]; ring
    rw [← hftc]
    calc |∫ τ in (0 : ℝ)..1, ψ' τ|
        ≤ ∫ τ in (0 : ℝ)..1, |ψ' τ| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ τ in (0 : ℝ)..1, bound τ :=
          intervalIntegral.integral_mono_on zero_le_one hψ'_int.abs hbound_int hpt_bd
      _ = 2 * globalCurvatureIntegral f D r := by
          change ∫ τ in (0 : ℝ)..1, 2 * (globalCurvatureBound f D (τ * r) / τ) = _
          rw [intervalIntegral.integral_const_mul,
            ← globalCurvatureIntegral_eq_unit_interval hr_mem.1]

end IntegrandAndTangent

section IntegralProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegativity of `globalCurvatureIntegral f D r` for `0 ≤ r`. -/
theorem globalCurvatureIntegral_nonneg (f : E → ℝ) (D : Set E) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ globalCurvatureIntegral f D r := by
  rw [globalCurvatureIntegral_def]
  exact intervalIntegral.integral_nonneg hr fun τ hτ ↦
    div_nonneg (globalCurvatureBound_nonneg f D τ) hτ.1

/-- Monotonicity of `globalCurvatureIntegral f D` on `curvatureDomain D`. -/
theorem globalCurvatureIntegral_monotoneOn {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) :
    MonotoneOn (globalCurvatureIntegral f D) (curvatureDomain D) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [globalCurvatureIntegral_def, globalCurvatureIntegral_def]
  have hint₂ := intervalIntegrable_globalCurvatureBound_div h hr₂
  have hint₁ : IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) volume 0 r₁ :=
    intervalIntegrable_globalCurvatureBound_div h hr₁
  have hint₁₂ : IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) volume r₁ r₂ :=
    hint₂.mono_set (by
      rw [uIcc_of_le hr₂.1, uIcc_of_le hle]; exact Icc_subset_Icc_left hr₁.1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₁₂
  have hnonneg : 0 ≤ ∫ τ in r₁..r₂, globalCurvatureBound f D τ / τ :=
    intervalIntegral.integral_nonneg hle fun τ hτ ↦
      div_nonneg (globalCurvatureBound_nonneg f D τ) (hr₁.1.trans hτ.1)
  linarith

/-- Small-radius limit `globalCurvatureIntegral f D r / r → 0` as `r → 0⁺`. -/
theorem tendsto_globalCurvatureIntegral_div_zero {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) :
    Tendsto (fun r : ℝ ↦ globalCurvatureIntegral f D r / r) (𝓝[>] 0) (𝓝 0) := by
  by_cases hzero : ∃ R : ℝ, 0 < R ∧ R ∈ curvatureDomain D
  · obtain ⟨R, hR_pos, hR_mem⟩ := hzero
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp h.tendsto_div_zero (ε / 2) (half_pos hε)
    refine ⟨min δ R, lt_min hδ hR_pos, fun r hr_pos hr_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_pos.le] at hr_dist
    have hr_lt_δ : r < δ := hr_dist.trans_le (min_le_left _ _)
    have hr_le_R : r ≤ R := (hr_dist.trans_le (min_le_right _ _)).le
    have hr_mem : r ∈ curvatureDomain D := mem_curvatureDomain_of_le hr_pos.le hr_le_R hR_mem
    have hint : IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) volume 0 r :=
      intervalIntegrable_globalCurvatureBound_div h hr_mem
    have hmono : globalCurvatureIntegral f D r ≤ ∫ _τ in (0 : ℝ)..r, (ε / 2) := by
      rw [globalCurvatureIntegral_def]
      refine intervalIntegral.integral_mono_on hr_pos.le hint intervalIntegrable_const
        fun τ hτ ↦ ?_
      rcases hτ.1.eq_or_lt with rfl | hτ_pos
      · simp [(half_pos hε).le]
      · have hτ_dist : dist τ 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ_pos.le]
          exact hτ.2.trans_lt hr_lt_δ
        have hb := hball hτ_pos hτ_dist
        rw [Real.dist_eq, sub_zero] at hb
        exact (le_abs_self _).trans hb.le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hnn : 0 ≤ globalCurvatureIntegral f D r / r :=
      div_nonneg (globalCurvatureIntegral_nonneg f D hr_pos.le) hr_pos.le
    have hle : globalCurvatureIntegral f D r / r ≤ ε / 2 := (div_le_iff₀ hr_pos).2 (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · push Not at hzero
    have hbd : Bornology.IsBounded D ∧ Metric.diam D = 0 := by
      by_cases hbd : Bornology.IsBounded D
      · refine ⟨hbd, le_antisymm ?_ Metric.diam_nonneg⟩
        by_contra hpos
        exact hzero (Metric.diam D) (not_le.1 hpos) ⟨Metric.diam_nonneg, fun _ ↦ le_rfl⟩
      · exfalso
        exact hzero 1 zero_lt_one ⟨zero_le_one, fun hc ↦ absurd hc hbd⟩
    have hμ0 : ∀ τ : ℝ, globalCurvatureBound f D τ = 0 := by
      intro τ
      rw [globalCurvatureBound_def]
      refine le_antisymm (Real.sSup_le (fun d hd ↦ ?_) le_rfl)
        (Real.sSup_nonneg fun d hd ↦ globalCurvatureSet_nonneg hd)
      rcases hd with ⟨x, hx, y, hy, α, _, _, rfl⟩
      have hdist : dist x y ≤ 0 := hbd.2 ▸ Metric.dist_le_diam_of_mem hbd.1 hx hy
      have heq : x = y := dist_le_zero.1 hdist
      subst heq
      have hc : α • x + (1 - α) • x = x := by module
      have hn : α * f x + (1 - α) * f x - f x = 0 := by ring
      rw [hc, hn, abs_zero, zero_div]
    have hzero_fun : (fun r : ℝ ↦ globalCurvatureIntegral f D r / r) = 0 := by
      ext r
      simp [globalCurvatureIntegral_def, hμ0]
    rw [hzero_fun]
    exact tendsto_const_nhds

/-- **Quadratic lower scaling for `σ̂_f`**: for `r ∈ curvatureDomain D` and `β ∈ [0, 1]`,
`β ^ 2 * globalCurvatureIntegral f D r ≤ globalCurvatureIntegral f D (β * r)`. -/
theorem globalCurvatureIntegral_smul_ge {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {r β : ℝ} (hr : r ∈ curvatureDomain D)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    β ^ 2 * globalCurvatureIntegral f D r ≤ globalCurvatureIntegral f D (β * r) := by
  have hβr : β * r ∈ curvatureDomain D := mul_mem_curvatureDomain hr hβ₀ hβ₁
  rw [globalCurvatureIntegral_eq_unit_interval hr.1,
    globalCurvatureIntegral_eq_unit_interval hβr.1,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_globalCurvatureBound_div_mul h hr).const_mul (β ^ 2))
    (intervalIntegrable_globalCurvatureBound_div_mul h hβr) fun τ hτ ↦ ?_
  rcases hτ.1.eq_or_lt with rfl | hτ_pos
  · simp
  · have hτr : τ * r ∈ curvatureDomain D := mul_mem_curvatureDomain hr hτ.1 hτ.2
    have hsmul := globalCurvatureBound_smul_ge h hτr hβ₀ hβ₁
    rw [show β * (τ * r) = τ * (β * r) by ring] at hsmul
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hsmul hτ_pos.le

/-- **Comparison `μ̂_f(r) ≤ 2 σ̂_f(r)`**: for every `r ∈ curvatureDomain D`,
`globalCurvatureBound f D r ≤ 2 * globalCurvatureIntegral f D r`. -/
theorem globalCurvatureBound_le_two_mul_globalCurvatureIntegral {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {r : ℝ} (hr : r ∈ curvatureDomain D) :
    globalCurvatureBound f D r ≤ 2 * globalCurvatureIntegral f D r := by
  have hhalf : (1 / 2 : ℝ) * globalCurvatureBound f D r ≤ globalCurvatureIntegral f D r := by
    rw [globalCurvatureIntegral_eq_unit_interval hr.1]
    have hlin : (1 / 2 : ℝ) * globalCurvatureBound f D r =
        ∫ τ in (0 : ℝ)..1, τ * globalCurvatureBound f D r := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
    rw [hlin]
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuous_id.continuousOn.mul continuousOn_const).intervalIntegrable
      (intervalIntegrable_globalCurvatureBound_div_mul h hr) fun τ hτ ↦ ?_
    rcases hτ.1.eq_or_lt with rfl | hτ_pos
    · simp
    · have hsmul := globalCurvatureBound_smul_ge h hr hτ.1 hτ.2
      rw [le_div_iff₀ hτ_pos]
      calc (τ * globalCurvatureBound f D r) * τ
          = τ ^ 2 * globalCurvatureBound f D r := by ring
        _ ≤ globalCurvatureBound f D (τ * r) := hsmul
  linarith

/-- **Convexity of `σ̂_f`**: when `D = Set.univ` and `f` is convex on `E`,
`globalCurvatureIntegral f Set.univ` is convex on `[0, ∞)`. -/
theorem convexOn_globalCurvatureIntegral {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) :
    ConvexOn ℝ (Ici 0) (globalCurvatureIntegral f univ) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨convex_Ici 0, fun x _ y _ t₁ t₂ _ _ _ ↦ ?_⟩
    simp [globalCurvatureIntegral_eq_zero_of_subsingleton]
  · refine ⟨convex_Ici 0, fun x hx y hy t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
    have hphi_mono : MonotoneOn (fun τ : ℝ ↦ globalCurvatureBound f univ τ / τ) (Ici 0) := by
      intro τ₁ hτ₁ τ₂ hτ₂ hle
      rcases hτ₁.eq_or_lt with rfl | hτ₁_pos
      · simp [div_nonneg (globalCurvatureBound_nonneg f univ τ₂) hτ₂]
      · have hτ₂_pos : 0 < τ₂ := hτ₁_pos.trans_le hle
        have hsmul := globalCurvatureBound_smul_le_of_convexOn h hconv hτ₂_pos.le
          (div_pos hτ₁_pos hτ₂_pos).le ((div_le_one hτ₂_pos).2 hle)
        rw [div_mul_cancel₀ _ hτ₂_pos.ne'] at hsmul
        rw [div_le_div_iff₀ hτ₁_pos hτ₂_pos]
        nlinarith [show (τ₁ / τ₂) * globalCurvatureBound f univ τ₂ * τ₂ =
            τ₁ * globalCurvatureBound f univ τ₂ by field_simp [hτ₂_pos.ne']]
    have hstep : ∀ ⦃a b s₁ s₂ : ℝ⦄, 0 ≤ a → a ≤ b → 0 ≤ s₁ → 0 ≤ s₂ → s₁ + s₂ = 1 →
        globalCurvatureIntegral f univ (s₁ * a + s₂ * b) ≤
          s₁ * globalCurvatureIntegral f univ a + s₂ * globalCurvatureIntegral f univ b := by
      intro a b s₁ s₂ ha hab hs₁ hs₂ hs
      let c : ℝ := s₁ * a + s₂ * b
      have hac : a ≤ c := by nlinarith
      have hcb : c ≤ b := by nlinarith
      have hc0 : 0 ≤ c := ha.trans hac
      have hb0 : 0 ≤ b := hc0.trans hcb
      have hint_b := intervalIntegrable_globalCurvatureBound_div h
        (mem_curvatureDomain_univ_of_nontrivial hb0)
      have hint_a : IntervalIntegrable (fun τ ↦ globalCurvatureBound f univ τ / τ) volume 0 a :=
        intervalIntegrable_globalCurvatureBound_div h (mem_curvatureDomain_univ_of_nontrivial ha)
      have hint_c : IntervalIntegrable (fun τ ↦ globalCurvatureBound f univ τ / τ) volume 0 c :=
        intervalIntegrable_globalCurvatureBound_div h (mem_curvatureDomain_univ_of_nontrivial hc0)
      have hint_ac : IntervalIntegrable (fun τ ↦ globalCurvatureBound f univ τ / τ) volume a c :=
        hint_b.mono_set (by rw [uIcc_of_le hb0, uIcc_of_le hac]; exact Icc_subset_Icc ha hcb)
      have hint_cb : IntervalIntegrable (fun τ ↦ globalCurvatureBound f univ τ / τ) volume c b :=
        hint_b.mono_set (by rw [uIcc_of_le hb0, uIcc_of_le hcb]; exact Icc_subset_Icc hc0 le_rfl)
      have hsub_ac : globalCurvatureIntegral f univ c - globalCurvatureIntegral f univ a =
          ∫ τ in a..c, globalCurvatureBound f univ τ / τ := by
        rw [globalCurvatureIntegral_def, globalCurvatureIntegral_def,
          ← intervalIntegral.integral_add_adjacent_intervals hint_a hint_ac]
        ring
      have hsub_cb : globalCurvatureIntegral f univ b - globalCurvatureIntegral f univ c =
          ∫ τ in c..b, globalCurvatureBound f univ τ / τ := by
        rw [globalCurvatureIntegral_def, globalCurvatureIntegral_def,
          ← intervalIntegral.integral_add_adjacent_intervals hint_c hint_cb]
        ring
      have hupp : globalCurvatureIntegral f univ c - globalCurvatureIntegral f univ a ≤
          (c - a) * (globalCurvatureBound f univ c / c) := by
        rw [hsub_ac]
        have hcon : (c - a) * (globalCurvatureBound f univ c / c) =
            ∫ _τ in a..c, (globalCurvatureBound f univ c / c) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [hcon]
        refine intervalIntegral.integral_mono_on hac hint_ac intervalIntegrable_const fun τ hτ ↦ ?_
        exact hphi_mono (ha.trans hτ.1) hc0 hτ.2
      have hlow : (b - c) * (globalCurvatureBound f univ c / c) ≤
          globalCurvatureIntegral f univ b - globalCurvatureIntegral f univ c := by
        rw [hsub_cb]
        have hcon : (b - c) * (globalCurvatureBound f univ c / c) =
            ∫ _τ in c..b, (globalCurvatureBound f univ c / c) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [hcon]
        refine intervalIntegral.integral_mono_on hcb intervalIntegrable_const hint_cb fun τ hτ ↦ ?_
        exact hphi_mono hc0 (hc0.trans hτ.1) hτ.1
      have hbal : s₁ * (c - a) = s₂ * (b - c) := by dsimp only [c]; nlinarith
      have h1 := mul_le_mul_of_nonneg_left hupp hs₁
      have h2 := mul_le_mul_of_nonneg_left hlow hs₂
      have hmid : s₁ * ((c - a) * (globalCurvatureBound f univ c / c)) =
          s₂ * ((b - c) * (globalCurvatureBound f univ c / c)) := by
        rw [← mul_assoc, hbal, mul_assoc]
      have hsum_c : (s₁ + s₂) * globalCurvatureIntegral f univ c =
          globalCurvatureIntegral f univ c := by
        rw [hs, one_mul]
      linarith [h1, h2, hmid, hsum_c]
    simp only [smul_eq_mul]
    rcases le_total x y with hxy | hyx
    · exact hstep hx hxy ht₁ ht₂ ht
    · rw [add_comm (t₁ * x) (t₂ * y),
        add_comm (t₁ * globalCurvatureIntegral f univ x) (t₂ * globalCurvatureIntegral f univ y)]
      exact hstep hy hyx ht₂ ht₁ (by linarith)

/-- **Convex upper comparison `σ̂_f(r) ≤ μ̂_f(r)`**: when `D = Set.univ` and `f` is convex on `E`,
`globalCurvatureIntegral f Set.univ r ≤ globalCurvatureBound f Set.univ r` for all `r ≥ 0`. -/
theorem globalCurvatureIntegral_le_globalCurvatureBound {f : E → ℝ}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureIntegral f univ r ≤ globalCurvatureBound f univ r := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [globalCurvatureIntegral_eq_zero_of_subsingleton,
      globalCurvatureBound_eq_zero_of_subsingleton]
  · rw [globalCurvatureIntegral_eq_unit_interval hr]
    have hconst : globalCurvatureBound f univ r =
        ∫ _τ in (0 : ℝ)..1, globalCurvatureBound f univ r := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    conv_rhs => rw [hconst]
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_globalCurvatureBound_div_mul h
        (mem_curvatureDomain_univ_of_nontrivial hr))
      intervalIntegrable_const fun τ hτ ↦ ?_
    rcases hτ.1.eq_or_lt with rfl | hτ_pos
    · simpa using globalCurvatureBound_nonneg f univ r
    · rw [div_le_iff₀ hτ_pos, mul_comm _ τ]
      exact globalCurvatureBound_smul_le_of_convexOn h hconv hr hτ.1 hτ.2

/-- Nonnegativity of the inexactness offset `globalCurvatureDelta f D r` on `curvatureDomain D`. -/
theorem globalCurvatureDelta_nonneg {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {r : ℝ} (hr : r ∈ curvatureDomain D) :
    0 ≤ globalCurvatureDelta f D r := by
  rw [globalCurvatureDelta_def]
  linarith [globalCurvatureBound_le_two_mul_globalCurvatureIntegral h hr]

/-- Under global convexity on `E`,
`globalCurvatureDelta f Set.univ r ≤ globalCurvatureIntegral f Set.univ r`. -/
theorem globalCurvatureDelta_le_globalCurvatureIntegral {f : E → ℝ}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureDelta f univ r ≤ globalCurvatureIntegral f univ r := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [globalCurvatureDelta_def, globalCurvatureIntegral_eq_zero_of_subsingleton,
      globalCurvatureBound_eq_zero_of_subsingleton]
  · rw [globalCurvatureDelta_def]
    linarith [globalCurvatureBound_le_two_mul_globalCurvatureIntegral h
      (mem_curvatureDomain_univ_of_nontrivial hr),
      globalCurvatureIntegral_le_globalCurvatureBound h hconv hr]

/-- Under global convexity on `E`,
`globalCurvatureDelta f Set.univ r ≤ globalCurvatureBound f Set.univ r`. -/
theorem globalCurvatureDelta_le_globalCurvatureBound {f : E → ℝ}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureDelta f univ r ≤ globalCurvatureBound f univ r :=
  (globalCurvatureDelta_le_globalCurvatureIntegral h hconv hr).trans
    (globalCurvatureIntegral_le_globalCurvatureBound h hconv hr)

/-- Strict monotonicity of `globalCurvatureIntegral f D` on `curvatureDomain D` whenever
`globalCurvatureBound f D` is not identically zero on `curvatureDomain D`. -/
theorem strictMonoOn_globalCurvatureIntegral {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D)
    (hne : ∃ t₀ ∈ curvatureDomain D, 0 < globalCurvatureBound f D t₀) :
    StrictMonoOn (globalCurvatureIntegral f D) (curvatureDomain D) := by
  obtain ⟨t₀, ht₀, hμ₀⟩ := hne
  intro r₁ hr₁ r₂ hr₂ hlt
  let m : ℝ := (r₁ + r₂) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith [hr₁.1]
  have hm_lt : m < r₂ := by dsimp only [m]; linarith
  have hr₁_lt_m : r₁ < m := by dsimp only [m]; linarith
  have hm_mem : m ∈ curvatureDomain D := mem_curvatureDomain_of_le hm_pos.le hm_lt.le hr₂
  have hμm : 0 < globalCurvatureBound f D m := globalCurvatureBound_pos_of_pos h ht₀ hμ₀ hm_pos
  have hr₂_pos : 0 < r₂ := hm_pos.trans hm_lt
  have hint₂ := intervalIntegrable_globalCurvatureBound_div h hr₂
  have hint₁ : IntervalIntegrable (fun τ ↦ globalCurvatureBound f D τ / τ) volume 0 r₁ :=
    intervalIntegrable_globalCurvatureBound_div h hr₁
  have hint₁₂ : IntervalIntegrable (fun τ ↦ globalCurvatureBound f D τ / τ) volume r₁ r₂ :=
    hint₂.mono_set (by
      rw [uIcc_of_le hr₂.1, uIcc_of_le hlt.le]; exact Icc_subset_Icc_left hr₁.1)
  have hint_m : IntervalIntegrable (fun τ ↦ globalCurvatureBound f D τ / τ) volume m r₂ :=
    hint₂.mono_set (by
      rw [uIcc_of_le hr₂.1, uIcc_of_le hm_lt.le]; exact Icc_subset_Icc hm_pos.le le_rfl)
  have hint_r₁m : IntervalIntegrable (fun τ ↦ globalCurvatureBound f D τ / τ) volume r₁ m :=
    hint₂.mono_set (by
      rw [uIcc_of_le hr₂.1, uIcc_of_le hr₁_lt_m.le]; exact Icc_subset_Icc hr₁.1 hm_lt.le)
  have h1 : 0 ≤ ∫ τ in r₁..m, globalCurvatureBound f D τ / τ :=
    intervalIntegral.integral_nonneg hr₁_lt_m.le fun τ hτ ↦
      div_nonneg (globalCurvatureBound_nonneg f D τ) (hr₁.1.trans hτ.1)
  have h2 : (r₂ - m) * (globalCurvatureBound f D m / r₂) ≤
      ∫ τ in m..r₂, globalCurvatureBound f D τ / τ := by
    have hcon : (r₂ - m) * (globalCurvatureBound f D m / r₂) =
        ∫ _τ in m..r₂, (globalCurvatureBound f D m / r₂) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hcon]
    refine intervalIntegral.integral_mono_on hm_lt.le intervalIntegrable_const hint_m fun τ hτ ↦ ?_
    have hτ_pos : 0 < τ := hm_pos.trans_le hτ.1
    have hτ_mem : τ ∈ curvatureDomain D := mem_curvatureDomain_of_le hτ_pos.le hτ.2 hr₂
    exact div_le_div₀ (globalCurvatureBound_nonneg f D τ)
      (h.monotoneOn hm_mem hτ_mem hτ.1) hτ_pos hτ.2
  have hpos_rhs : 0 < (r₂ - m) * (globalCurvatureBound f D m / r₂) :=
    mul_pos (sub_pos.2 hm_lt) (div_pos hμm hr₂_pos)
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₁₂
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals hint_r₁m hint_m
  rw [globalCurvatureIntegral_def, globalCurvatureIntegral_def]
  linarith [hadd1, hadd2, h1, h2, hpos_rhs]

/-- Divergence to `+∞` as `r → ∞` of `globalCurvatureIntegral f D` when `D` is unbounded and
`globalCurvatureBound f D` is not identically zero. -/
theorem tendsto_globalCurvatureIntegral_atTop {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) (hD_unb : ¬ Bornology.IsBounded D)
    (hne : ∃ t₀ ∈ curvatureDomain D, 0 < globalCurvatureBound f D t₀) :
    Tendsto (globalCurvatureIntegral f D) atTop atTop := by
  obtain ⟨t₀, ht₀, hμ₀⟩ := hne
  have ht₀_pos : 0 < t₀ := by
    by_contra hle
    have : globalCurvatureBound f D t₀ ≤ 0 :=
      (h.mono (not_lt.1 hle)).trans_eq (globalCurvatureBound_zero f D)
    linarith
  have hlog : Tendsto (fun r : ℝ ↦ globalCurvatureBound f D t₀ * Real.log (r / t₀)) atTop atTop :=
    Tendsto.const_mul_atTop hμ₀
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const ht₀_pos))
  refine tendsto_atTop_mono' atTop ?_ hlog
  refine eventually_atTop.2 ⟨t₀, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := ht₀_pos.trans_le hr
  have hr_mem : r ∈ curvatureDomain D := ⟨hr_pos.le, fun hbd ↦ absurd hbd hD_unb⟩
  have hint_r := intervalIntegrable_globalCurvatureBound_div h hr_mem
  have hint_t₀ : IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) volume 0 t₀ :=
    intervalIntegrable_globalCurvatureBound_div h ht₀
  have hint_t₀r : IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) volume t₀ r :=
    hint_r.mono_set (by
      rw [uIcc_of_le hr_pos.le, uIcc_of_le hr]; exact Icc_subset_Icc_left ht₀_pos.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_t₀ hint_t₀r
  have h0 : 0 ≤ globalCurvatureIntegral f D t₀ := globalCurvatureIntegral_nonneg f D ht₀_pos.le
  have hinv_int : IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D t₀ * τ⁻¹)
      volume t₀ r := by
    have hcont : ContinuousOn (fun τ : ℝ ↦ globalCurvatureBound f D t₀ * τ⁻¹) (uIcc t₀ r) := by
      refine continuousOn_const.mul (continuousOn_id.inv₀ fun τ hτ ↦ ?_)
      rw [uIcc_of_le hr] at hτ
      exact (ht₀_pos.trans_le hτ.1).ne'
    exact hcont.intervalIntegrable
  have hlow : globalCurvatureBound f D t₀ * Real.log (r / t₀) ≤
      ∫ τ in t₀..r, globalCurvatureBound f D τ / τ := by
    rw [← integral_inv_of_pos ht₀_pos hr_pos, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr hinv_int hint_t₀r fun τ hτ ↦ ?_
    have hτ_pos : 0 < τ := ht₀_pos.trans_le hτ.1
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h.mono hτ.1) (inv_nonneg.2 hτ_pos.le)
  dsimp only
  rw [globalCurvatureIntegral_def, ← hsplit]
  rw [globalCurvatureIntegral_def] at h0
  linarith

end IntegralProperties

section SqrtConcavityAndApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integral_sqrt_sub_eq {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb_mem : Real.sqrt b ∈ curvatureDomain D) :
    ∫ u in a..b, globalCurvatureBound f D (Real.sqrt u) / (2 * u) =
      globalCurvatureIntegral f D (Real.sqrt b) - globalCurvatureIntegral f D (Real.sqrt a) := by
  let R : ℝ := Real.sqrt b
  have hR_pos : 0 < R := Real.sqrt_pos.2 (ha.trans_le hab)
  let clamp : ℝ → ℝ := fun τ ↦ min (max τ 0) R
  let φ_ext : ℝ → ℝ := fun τ ↦ globalCurvatureBound f D (clamp τ) / clamp τ
  have hclamp_cont : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ curvatureDomain D := fun τ ↦
    mem_curvatureDomain_of_le (le_min (le_max_right _ _) hR_pos.le) (min_le_right _ _) hb_mem
  have hφ_cont : Continuous φ_ext :=
    (continuousOn_globalCurvatureBound_div h).comp_continuous hclamp_cont hclamp_mem
  have hσ_eq : ∀ r ∈ Icc (0 : ℝ) R, globalCurvatureIntegral f D r = ∫ τ in (0 : ℝ)..r, φ_ext τ := by
    intro r hr
    rw [globalCurvatureIntegral_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.1] at hτ
    have hce : clamp τ = τ := by
      dsimp only [clamp]
      rw [max_eq_left hτ.1, min_eq_left (hτ.2.trans hr.2)]
    dsimp only [φ_ext]
    rw [hce]
  have hderiv : ∀ u ∈ Ioo a b,
      HasDerivAt (fun x : ℝ ↦ globalCurvatureIntegral f D (Real.sqrt x))
        (globalCurvatureBound f D (Real.sqrt u) / (2 * u)) u := by
    intro u hu
    have hu_pos : 0 < u := ha.trans hu.1
    have hru_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu_pos
    have hru_lt : Real.sqrt u < R := Real.sqrt_lt_sqrt hu_pos.le hu.2
    have hderiv_ext : HasDerivAt (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, φ_ext τ)
        (φ_ext (Real.sqrt u)) (Real.sqrt u) :=
      (hφ_cont.integral_hasStrictDerivAt 0 (Real.sqrt u)).hasDerivAt
    have hev : globalCurvatureIntegral f D =ᶠ[𝓝 (Real.sqrt u)]
        (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, φ_ext τ) := by
      filter_upwards [Ioo_mem_nhds hru_pos hru_lt] with r hr
      exact hσ_eq r ⟨hr.1.le, hr.2.le⟩
    have hderiv_σ : HasDerivAt (globalCurvatureIntegral f D)
        (globalCurvatureBound f D (Real.sqrt u) / Real.sqrt u) (Real.sqrt u) := by
      have hce : clamp (Real.sqrt u) = Real.sqrt u := by
        dsimp only [clamp]; rw [max_eq_left hru_pos.le, min_eq_left hru_lt.le]
      have hd1 := hderiv_ext.congr_of_eventuallyEq hev
      dsimp only [φ_ext] at hd1
      rwa [hce] at hd1
    have hcomp := hderiv_σ.comp u (Real.hasDerivAt_sqrt hu_pos.ne')
    have hder : globalCurvatureBound f D (Real.sqrt u) / Real.sqrt u * (1 / (2 * Real.sqrt u)) =
        globalCurvatureBound f D (Real.sqrt u) / (2 * u) := by
      calc globalCurvatureBound f D (Real.sqrt u) / Real.sqrt u * (1 / (2 * Real.sqrt u))
          = globalCurvatureBound f D (Real.sqrt u) / (2 * (Real.sqrt u * Real.sqrt u)) := by
              field_simp [hru_pos.ne']
        _ = globalCurvatureBound f D (Real.sqrt u) / (2 * u) := by
              rw [Real.mul_self_sqrt hu_pos.le]
    rw [← hder]
    exact hcomp
  have hcont : ContinuousOn (fun x : ℝ ↦ globalCurvatureIntegral f D (Real.sqrt x)) (Icc a b) := by
    have hcont_σ : ContinuousOn (globalCurvatureIntegral f D) (Icc 0 R) := by
      have hprim : Continuous (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, φ_ext τ) :=
        intervalIntegral.continuous_primitive (fun s t ↦ hφ_cont.intervalIntegrable s t) 0
      exact hprim.continuousOn.congr fun r hr ↦ hσ_eq r hr
    refine hcont_σ.comp Real.continuous_sqrt.continuousOn fun u hu ↦ ?_
    exact ⟨Real.sqrt_nonneg u, Real.sqrt_le_sqrt hu.2⟩
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ globalCurvatureBound f D (Real.sqrt u) / (2 * u)) volume a b := by
    have hcont_i : ContinuousOn (fun u : ℝ ↦ globalCurvatureBound f D (Real.sqrt u) / (2 * u))
        (Icc a b) := by
      refine ContinuousOn.div ?_ (continuousOn_const.mul continuousOn_id) fun u hu ↦ ?_
      · refine (continuousOn_globalCurvatureBound h).comp Real.continuous_sqrt.continuousOn
          fun u hu ↦ ?_
        exact mem_curvatureDomain_of_le (Real.sqrt_nonneg u) (Real.sqrt_le_sqrt hu.2) hb_mem
      · exact mul_ne_zero two_ne_zero (ha.trans_le hu.1).ne'
    exact (uIcc_of_le hab ▸ hcont_i).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint

private lemma intervalIntegrable_sqrt_slope {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb_mem : Real.sqrt b ∈ curvatureDomain D) :
    IntervalIntegrable (fun u : ℝ ↦ globalCurvatureBound f D (Real.sqrt u) / (2 * u))
      volume a b := by
  have hcont_i : ContinuousOn (fun u : ℝ ↦ globalCurvatureBound f D (Real.sqrt u) / (2 * u))
      (Icc a b) := by
    refine ContinuousOn.div ?_ (continuousOn_const.mul continuousOn_id) fun u hu ↦ ?_
    · refine (continuousOn_globalCurvatureBound h).comp Real.continuous_sqrt.continuousOn
        fun u hu ↦ ?_
      exact mem_curvatureDomain_of_le (Real.sqrt_nonneg u) (Real.sqrt_le_sqrt hu.2) hb_mem
    · exact mul_ne_zero two_ne_zero (ha.trans_le hu.1).ne'
  exact (uIcc_of_le hab ▸ hcont_i).intervalIntegrable

private lemma continuousOn_globalCurvatureIntegral_Icc {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D)
    {R : ℝ} (hR : R ∈ curvatureDomain D) :
    ContinuousOn (globalCurvatureIntegral f D) (Icc 0 R) := by
  let clamp : ℝ → ℝ := fun τ ↦ min (max τ 0) R
  let φ_ext : ℝ → ℝ := fun τ ↦ globalCurvatureBound f D (clamp τ) / clamp τ
  have hclamp_cont : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ curvatureDomain D := fun τ ↦
    mem_curvatureDomain_of_le (le_min (le_max_right _ _) hR.1) (min_le_right _ _) hR
  have hφ_cont : Continuous φ_ext :=
    (continuousOn_globalCurvatureBound_div h).comp_continuous hclamp_cont hclamp_mem
  have hprim : Continuous (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, φ_ext τ) :=
    intervalIntegral.continuous_primitive (fun s t ↦ hφ_cont.intervalIntegrable s t) 0
  refine hprim.continuousOn.congr fun r hr ↦ ?_
  rw [globalCurvatureIntegral_def]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hr.1] at hτ
  have hce : clamp τ = τ := by
    dsimp only [clamp]; rw [max_eq_left hτ.1, min_eq_left (hτ.2.trans hr.2)]
  dsimp only [φ_ext]; rw [hce]

private lemma antitoneOn_sqrt_slope {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D) :
    AntitoneOn (fun u : ℝ ↦ globalCurvatureBound f D (Real.sqrt u) / (2 * u))
      {u : ℝ | 0 < u ∧ Real.sqrt u ∈ curvatureDomain D} := by
  intro u₁ hu₁ u₂ hu₂ hle
  have hru₁_pos : 0 < Real.sqrt u₁ := Real.sqrt_pos.2 hu₁.1
  have hru₂_pos : 0 < Real.sqrt u₂ := Real.sqrt_pos.2 hu₂.1
  set β : ℝ := Real.sqrt u₁ / Real.sqrt u₂
  have hβ₀ : 0 ≤ β := div_nonneg hru₁_pos.le hru₂_pos.le
  have hβ₁ : β ≤ 1 := (div_le_one hru₂_pos).2 (Real.sqrt_le_sqrt hle)
  have hβ_mul : β * Real.sqrt u₂ = Real.sqrt u₁ := div_mul_cancel₀ _ hru₂_pos.ne'
  have hsmul := globalCurvatureBound_smul_ge h hu₂.2 hβ₀ hβ₁
  rw [hβ_mul] at hsmul
  have hβ_sq : β ^ 2 = u₁ / u₂ := by
    dsimp only [β]
    rw [div_pow, Real.sq_sqrt hu₁.1.le, Real.sq_sqrt hu₂.1.le]
  rw [hβ_sq] at hsmul
  rw [div_le_div_iff₀ (mul_pos two_pos hu₂.1) (mul_pos two_pos hu₁.1)]
  have hm := mul_le_mul_of_nonneg_left hsmul (mul_pos two_pos hu₂.1).le
  have hcancel : 2 * u₂ * (u₁ / u₂ * globalCurvatureBound f D (Real.sqrt u₂)) =
      2 * u₁ * globalCurvatureBound f D (Real.sqrt u₂) := by
    field_simp [hu₂.1.ne']
  linarith [hcancel]

/-- **Square-root concavity of `σ̂_f`**: the function
`τ ↦ globalCurvatureIntegral f D (Real.sqrt τ)` is concave on
`{τ : ℝ | 0 ≤ τ ∧ Real.sqrt τ ∈ curvatureDomain D}`. -/
theorem concaveOn_globalCurvatureIntegral_sqrt {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) :
    ConcaveOn ℝ {τ : ℝ | 0 ≤ τ ∧ Real.sqrt τ ∈ curvatureDomain D}
      (fun τ : ℝ ↦ globalCurvatureIntegral f D (Real.sqrt τ)) := by
  let Γ₁ : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ Real.sqrt τ ∈ curvatureDomain D}
  have hconv_Γ₁ : Convex ℝ Γ₁ := by
    intro τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hτ₁.1) (mul_nonneg hb hτ₂.1), ?_⟩
    simp only [smul_eq_mul]
    have hle_max : a * τ₁ + b * τ₂ ≤ max τ₁ τ₂ := by
      rcases le_total τ₁ τ₂ with h12 | h21
      · rw [max_eq_right h12]
        have hmul := mul_le_mul_of_nonneg_left h12 ha
        linarith [show a * τ₂ + b * τ₂ = τ₂ by rw [← add_mul, hab, one_mul]]
      · rw [max_eq_left h21]
        have hmul := mul_le_mul_of_nonneg_left h21 hb
        linarith [show a * τ₁ + b * τ₁ = τ₁ by rw [← add_mul, hab, one_mul]]
    have hmax_mem : Real.sqrt (max τ₁ τ₂) ∈ curvatureDomain D := by
      rcases le_total τ₁ τ₂ with h12 | h21
      · rw [max_eq_right h12]; exact hτ₂.2
      · rw [max_eq_left h21]; exact hτ₁.2
    exact mem_curvatureDomain_of_le (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hle_max) hmax_mem
  have hant := antitoneOn_sqrt_slope h
  have hstep_pos : ∀ ⦃a b s₁ s₂ : ℝ⦄, 0 < a → a ≤ b → Real.sqrt b ∈ curvatureDomain D →
      0 ≤ s₁ → 0 ≤ s₂ → s₁ + s₂ = 1 →
      s₁ * globalCurvatureIntegral f D (Real.sqrt a) +
          s₂ * globalCurvatureIntegral f D (Real.sqrt b) ≤
        globalCurvatureIntegral f D (Real.sqrt (s₁ * a + s₂ * b)) := by
    intro a b s₁ s₂ ha hab hb_mem hs₁ hs₂ hs
    let c : ℝ := s₁ * a + s₂ * b
    have hac : a ≤ c := by nlinarith
    have hcb : c ≤ b := by nlinarith
    have hc_pos : 0 < c := ha.trans_le hac
    have hc_mem : Real.sqrt c ∈ curvatureDomain D :=
      mem_curvatureDomain_of_le (Real.sqrt_nonneg c) (Real.sqrt_le_sqrt hcb) hb_mem
    have hint_ac := intervalIntegrable_sqrt_slope h ha hac hc_mem
    have hint_cb := intervalIntegrable_sqrt_slope h hc_pos hcb hb_mem
    have hlow : (c - a) * (globalCurvatureBound f D (Real.sqrt c) / (2 * c)) ≤
        globalCurvatureIntegral f D (Real.sqrt c) - globalCurvatureIntegral f D (Real.sqrt a) := by
      rw [← integral_sqrt_sub_eq h ha hac hc_mem]
      have hcon : (c - a) * (globalCurvatureBound f D (Real.sqrt c) / (2 * c)) =
          ∫ _u in a..c, (globalCurvatureBound f D (Real.sqrt c) / (2 * c)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hcon]
      refine intervalIntegral.integral_mono_on hac intervalIntegrable_const hint_ac fun u hu ↦ ?_
      have hu_pos : 0 < u := ha.trans_le hu.1
      have hu_mem : Real.sqrt u ∈ curvatureDomain D :=
        mem_curvatureDomain_of_le (Real.sqrt_nonneg u) (Real.sqrt_le_sqrt hu.2) hc_mem
      exact hant ⟨hu_pos, hu_mem⟩ ⟨hc_pos, hc_mem⟩ hu.2
    have hupp :
        globalCurvatureIntegral f D (Real.sqrt b) - globalCurvatureIntegral f D (Real.sqrt c) ≤
          (b - c) * (globalCurvatureBound f D (Real.sqrt c) / (2 * c)) := by
      rw [← integral_sqrt_sub_eq h hc_pos hcb hb_mem]
      have hcon : (b - c) * (globalCurvatureBound f D (Real.sqrt c) / (2 * c)) =
          ∫ _u in c..b, (globalCurvatureBound f D (Real.sqrt c) / (2 * c)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hcon]
      refine intervalIntegral.integral_mono_on hcb hint_cb intervalIntegrable_const fun u hu ↦ ?_
      have hu_pos : 0 < u := hc_pos.trans_le hu.1
      have hu_mem : Real.sqrt u ∈ curvatureDomain D :=
        mem_curvatureDomain_of_le (Real.sqrt_nonneg u) (Real.sqrt_le_sqrt hu.2) hb_mem
      exact hant ⟨hc_pos, hc_mem⟩ ⟨hu_pos, hu_mem⟩ hu.1
    have hbal : s₁ * (c - a) = s₂ * (b - c) := by dsimp only [c]; nlinarith
    have h1 := mul_le_mul_of_nonneg_left hlow hs₁
    have h2 := mul_le_mul_of_nonneg_left hupp hs₂
    have hmid : s₁ * ((c - a) * (globalCurvatureBound f D (Real.sqrt c) / (2 * c))) =
        s₂ * ((b - c) * (globalCurvatureBound f D (Real.sqrt c) / (2 * c))) := by
      rw [← mul_assoc, hbal, mul_assoc]
    have hsum_c : (s₁ + s₂) * globalCurvatureIntegral f D (Real.sqrt c) =
        globalCurvatureIntegral f D (Real.sqrt c) := by
      rw [hs, one_mul]
    linarith [h1, h2, hmid, hsum_c]
  have hstep_le : ∀ ⦃a b s₁ s₂ : ℝ⦄, 0 ≤ a → a ≤ b → Real.sqrt b ∈ curvatureDomain D →
      0 ≤ s₁ → 0 ≤ s₂ → s₁ + s₂ = 1 →
      s₁ * globalCurvatureIntegral f D (Real.sqrt a) +
          s₂ * globalCurvatureIntegral f D (Real.sqrt b) ≤
        globalCurvatureIntegral f D (Real.sqrt (s₁ * a + s₂ * b)) := by
    intro a b s₁ s₂ ha hab hb_mem hs₁ hs₂ hs
    rcases ha.eq_or_lt with rfl | ha_pos
    · rcases eq_or_lt_of_le hab with rfl | hb_pos
      · simp
      · have hcont : ContinuousOn (fun u : ℝ ↦ globalCurvatureIntegral f D (Real.sqrt u))
            (Icc 0 b) :=
          (continuousOn_globalCurvatureIntegral_Icc h hb_mem).comp Real.continuous_sqrt.continuousOn
            fun u hu ↦ ⟨Real.sqrt_nonneg u, Real.sqrt_le_sqrt hu.2⟩
        have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 b] 0 := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hb_pos]
          exact nhdsWithin_mono 0 Ioo_subset_Icc_self
        have ha0 : Tendsto (fun a' : ℝ ↦ globalCurvatureIntegral f D (Real.sqrt a'))
            (𝓝[>] 0) (𝓝 (globalCurvatureIntegral f D (Real.sqrt 0))) :=
          (hcont 0 ⟨le_rfl, hb_pos.le⟩).tendsto.mono_left hle_nhds
        have hlimL : Tendsto (fun a' : ℝ ↦ s₁ * globalCurvatureIntegral f D (Real.sqrt a') +
            s₂ * globalCurvatureIntegral f D (Real.sqrt b)) (𝓝[>] 0)
            (𝓝 (s₁ * globalCurvatureIntegral f D (Real.sqrt 0) +
              s₂ * globalCurvatureIntegral f D (Real.sqrt b))) :=
          (tendsto_const_nhds.mul ha0).add tendsto_const_nhds
        have hlimR : Tendsto
            (fun a' : ℝ ↦ globalCurvatureIntegral f D (Real.sqrt (s₁ * a' + s₂ * b)))
            (𝓝[>] 0) (𝓝 (globalCurvatureIntegral f D (Real.sqrt (s₁ * 0 + s₂ * b)))) := by
          have hs2b : s₁ * 0 + s₂ * b ∈ Icc (0 : ℝ) b := by
            rw [mul_zero, zero_add]
            exact ⟨mul_nonneg hs₂ hb_pos.le, mul_le_of_le_one_left hb_pos.le (by linarith)⟩
          have hc0 := (hcont _ hs2b).tendsto
          have hlin : Tendsto (fun a' : ℝ ↦ s₁ * a' + s₂ * b) (𝓝[>] 0)
              (𝓝[Icc 0 b] (s₁ * 0 + s₂ * b)) := by
            rw [tendsto_nhdsWithin_iff]
            have hcont_lin : ContinuousAt (fun a' : ℝ ↦ s₁ * a' + s₂ * b) 0 :=
              (continuous_const.mul continuous_id).add continuous_const |>.continuousAt
            refine ⟨hcont_lin.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [Ioo_mem_nhdsGT hb_pos] with a' ha'
            exact ⟨by nlinarith [ha'.1, ha'.2, hs₁, hs₂], by nlinarith [ha'.1, ha'.2, hs₁, hs₂, hs]⟩
          exact hc0.comp hlin
        refine le_of_tendsto_of_tendsto hlimL hlimR ?_
        filter_upwards [Ioo_mem_nhdsGT hb_pos] with a' ha'
        exact hstep_pos ha'.1 ha'.2.le hb_mem hs₁ hs₂ hs
    · exact hstep_pos ha_pos hab hb_mem hs₁ hs₂ hs
  refine ⟨hconv_Γ₁, fun x hx y hy s₁ s₂ hs₁ hs₂ hs ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hstep_le hx.1 hxy hy.2 hs₁ hs₂ hs
  · rw [add_comm (s₁ * x) (s₂ * y),
      add_comm (s₁ * globalCurvatureIntegral f D (Real.sqrt x))
        (s₂ * globalCurvatureIntegral f D (Real.sqrt y))]
    exact hstep_le hy.1 hyx hx.2 hs₂ hs₁ (by linarith)

/-- **Quadratic tangent upper bound on `σ̂_f`**: for `r, t ∈ curvatureDomain D` with `0 < r`,
`globalCurvatureIntegral f D t ≤ globalCurvatureIntegral f D r -
  (1 / 2) * globalCurvatureBound f D r + (1 / 2) * (t / r) ^ 2 * globalCurvatureBound f D r`. -/
theorem globalCurvatureIntegral_le_tangent {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {r t : ℝ} (hr : r ∈ curvatureDomain D)
    (ht : t ∈ curvatureDomain D) (hr_pos : 0 < r) :
    globalCurvatureIntegral f D t ≤
      globalCurvatureIntegral f D r - (1 / 2 : ℝ) * globalCurvatureBound f D r +
        (1 / 2 : ℝ) * (t / r) ^ 2 * globalCurvatureBound f D r := by
  rcases ht.1.eq_or_lt with h0 | ht_pos
  · rw [← h0, globalCurvatureIntegral_zero, zero_div, zero_pow two_ne_zero, mul_zero, zero_mul,
      add_zero]
    have hcomp := globalCurvatureBound_le_two_mul_globalCurvatureIntegral h hr
    linarith
  · have hant := antitoneOn_sqrt_slope h
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hrr : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr_pos.le
    have htt : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht_pos.le
    have hr_sq_mem : Real.sqrt (r ^ 2) ∈ curvatureDomain D := hrr.symm ▸ hr
    have ht_sq_mem : Real.sqrt (t ^ 2) ∈ curvatureDomain D := htt.symm ▸ ht
    have hslope_r : globalCurvatureBound f D (Real.sqrt (r ^ 2)) / (2 * r ^ 2) =
        globalCurvatureBound f D r / (2 * r ^ 2) := by rw [hrr]
    have halg : (t ^ 2 - r ^ 2) * (globalCurvatureBound f D r / (2 * r ^ 2)) =
        -(1 / 2 : ℝ) * globalCurvatureBound f D r +
          (1 / 2 : ℝ) * (t / r) ^ 2 * globalCurvatureBound f D r := by
      field_simp [hr_pos.ne']
      ring
    rcases le_total r t with hrt | htr
    · have hle2 : r ^ 2 ≤ t ^ 2 := by nlinarith
      have hint := intervalIntegrable_sqrt_slope h hr2_pos hle2 ht_sq_mem
      have hsub := integral_sqrt_sub_eq h hr2_pos hle2 ht_sq_mem
      rw [hrr, htt] at hsub
      have hmono : globalCurvatureIntegral f D t - globalCurvatureIntegral f D r ≤
          (t ^ 2 - r ^ 2) * (globalCurvatureBound f D r / (2 * r ^ 2)) := by
        rw [← hsub]
        have hcon : (t ^ 2 - r ^ 2) * (globalCurvatureBound f D r / (2 * r ^ 2)) =
            ∫ _u in (r ^ 2)..(t ^ 2), (globalCurvatureBound f D r / (2 * r ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [hcon]
        refine intervalIntegral.integral_mono_on hle2 hint intervalIntegrable_const fun u hu ↦ ?_
        have hu_pos : 0 < u := hr2_pos.trans_le hu.1
        have hu_mem : Real.sqrt u ∈ curvatureDomain D :=
          mem_curvatureDomain_of_le (Real.sqrt_nonneg u)
            ((Real.sqrt_le_sqrt hu.2).trans_eq htt) ht
        rw [← hslope_r]
        exact hant ⟨hr2_pos, hr_sq_mem⟩ ⟨hu_pos, hu_mem⟩ hu.1
      linarith
    · have hle2 : t ^ 2 ≤ r ^ 2 := by nlinarith
      have hint := intervalIntegrable_sqrt_slope h ht2_pos hle2 hr_sq_mem
      have hsub := integral_sqrt_sub_eq h ht2_pos hle2 hr_sq_mem
      rw [hrr, htt] at hsub
      have hmono : (r ^ 2 - t ^ 2) * (globalCurvatureBound f D r / (2 * r ^ 2)) ≤
          globalCurvatureIntegral f D r - globalCurvatureIntegral f D t := by
        rw [← hsub]
        have hcon : (r ^ 2 - t ^ 2) * (globalCurvatureBound f D r / (2 * r ^ 2)) =
            ∫ _u in (t ^ 2)..(r ^ 2), (globalCurvatureBound f D r / (2 * r ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [hcon]
        refine intervalIntegral.integral_mono_on hle2 intervalIntegrable_const hint fun u hu ↦ ?_
        have hu_pos : 0 < u := ht2_pos.trans_le hu.1
        have hu_mem : Real.sqrt u ∈ curvatureDomain D :=
          mem_curvatureDomain_of_le (Real.sqrt_nonneg u)
            ((Real.sqrt_le_sqrt hu.2).trans_eq hrr) hr
        rw [← hslope_r]
        exact hant ⟨hu_pos, hu_mem⟩ ⟨hr2_pos, hr_sq_mem⟩ hu.2
      linarith

/-- **Shifted upper quadratic approximation**: for any `r ∈ curvatureDomain D` with `0 < r` and
`x, y ∈ D`, `|f x - f y - g y (x - y)| ≤ globalCurvatureDelta f D r +
  (1 / 2) * globalCurvatureScale f D r * ‖x - y‖ ^ 2`. -/
theorem abs_sub_sub_le_globalCurvatureDelta_add_scale {f : E → ℝ} {g : E → StrongDual ℝ E}
    {D : Set E} (h : HasGlobalCurvatureDom f D)
    (hf' : ∀ z ∈ D, HasFDerivWithinAt f (g z) D z) {r : ℝ} (hr : r ∈ curvatureDomain D)
    (hr_pos : 0 < r) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    |f x - f y - g y (x - y)| ≤
      globalCurvatureDelta f D r + (1 / 2 : ℝ) * globalCurvatureScale f D r * ‖x - y‖ ^ 2 := by
  have h1 := abs_sub_sub_le_two_mul_globalCurvatureIntegral h hf' hy hx
  have hmem : ‖y - x‖ ∈ curvatureDomain D := norm_sub_mem_curvatureDomain hy hx
  have htan := globalCurvatureIntegral_le_tangent h hr hmem hr_pos
  have hnorm_eq : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  rw [hnorm_eq] at h1 htan
  rw [globalCurvatureDelta_def, globalCurvatureScale_def]
  have halg : 2 * ((1 / 2 : ℝ) * (‖x - y‖ / r) ^ 2 * globalCurvatureBound f D r) =
      (1 / 2 : ℝ) * (2 * globalCurvatureBound f D r / r ^ 2) * ‖x - y‖ ^ 2 := by
    field_simp [hr_pos.ne']
  linarith

/-- Bregman-divergence form of `abs_sub_sub_le_globalCurvatureDelta_add_scale`:
if `f` is Fréchet differentiable on `D`, then for all `r ∈ curvatureDomain D` (`0 < r`) and
`x, y ∈ D`,
`|bregmanDivergence f x y| ≤ globalCurvatureDelta f D r +
  (1 / 2) * globalCurvatureScale f D r * ‖x - y‖ ^ 2`. -/
theorem abs_bregmanDivergence_le_globalCurvatureDelta_add_scale {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) (hf' : ∀ z ∈ D, DifferentiableAt ℝ f z)
    {r : ℝ} (hr : r ∈ curvatureDomain D) (hr_pos : 0 < r) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    |bregmanDivergence f x y| ≤
      globalCurvatureDelta f D r + (1 / 2 : ℝ) * globalCurvatureScale f D r * ‖x - y‖ ^ 2 := by
  have hstep := abs_sub_sub_le_globalCurvatureDelta_add_scale h
    (fun z hz ↦ (hf' z hz).hasFDerivAt.hasFDerivWithinAt) hr hr_pos hx hy
  rwa [(hf' y hy).hasFDerivAt.bregmanDivergence_eq x]

/-- **Discrete quadratic-perturbation monotonicity lemma**: if `Γ` is convex and
`ψ (s + α) ≥ ψ s - a * α ^ 2` for `s ∈ Γ`, `r₀ ≤ s`, `α ∈ [0, b]`, with `s + α ∈ Γ`, then
`ψ r₀ ≤ ψ r` for all `r ∈ Γ` with `r₀ ≤ r`. -/
theorem le_of_add_sq_step {ψ : ℝ → ℝ} {Γ : Set ℝ} (hΓ : Convex ℝ Γ) {r₀ r : ℝ}
    (hr₀ : r₀ ∈ Γ) (hr : r ∈ Γ) (hle : r₀ ≤ r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hstep : ∀ s ∈ Γ, r₀ ≤ s → ∀ α ∈ Icc (0 : ℝ) b, s + α ∈ Γ →
      ψ s - a * α ^ 2 ≤ ψ (s + α)) :
    ψ r₀ ≤ ψ r := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((r - r₀) / b) (a * (r - r₀) ^ 2 / ε))
    have hN_pos : 0 < (N : ℝ) := lt_of_le_of_lt (le_trans (div_nonneg (mul_nonneg ha.le
      (sq_nonneg _)) hε.le) (le_max_right _ _)) hN
    let α : ℝ := (r - r₀) / (N : ℝ)
    have hα_pos : 0 < α := div_pos (sub_pos.2 hlt) hN_pos
    have hα_le_b : α ≤ b := by
      have h1 : (r - r₀) / b < (N : ℝ) := (le_max_left _ _).trans_lt hN
      rw [div_lt_iff₀ hb] at h1
      rw [div_le_iff₀ hN_pos]
      nlinarith
    have hmem_k : ∀ k ≤ N, r₀ + (k : ℝ) * α ∈ Γ := by
      intro k hk
      have hk_le : (k : ℝ) ≤ N := by exact_mod_cast hk
      have ht_nn : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hN_pos.le
      have ht_le : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).2 hk_le
      have hcomb : (1 - (k : ℝ) / (N : ℝ)) • r₀ + ((k : ℝ) / (N : ℝ)) • r = r₀ + (k : ℝ) * α := by
        dsimp only [α]
        simp only [smul_eq_mul]
        field_simp [hN_pos.ne']
        ring
      rw [← hcomb]
      exact hΓ hr₀ hr (sub_nonneg.2 ht_le) ht_nn (sub_add_cancel 1 _)
    have hind : ∀ k : ℕ, k ≤ N → ψ r₀ - (k : ℝ) * (a * α ^ 2) ≤ ψ (r₀ + (k : ℝ) * α) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have ihk := ih (Nat.le_of_succ_le hk)
        have hstepk := hstep (r₀ + (k : ℝ) * α) (hmem_k k (Nat.le_of_succ_le hk))
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hα_pos.le))
          α ⟨hα_pos.le, hα_le_b⟩ (by
            have : (r₀ + (k : ℝ) * α) + α = r₀ + ((k + 1 : ℕ) : ℝ) * α := by push_cast; ring
            rw [this]; exact hmem_k (k + 1) hk)
        have heq_pt : (r₀ + (k : ℝ) * α) + α = r₀ + ((k + 1 : ℕ) : ℝ) * α := by push_cast; ring
        have heq_rhs : ψ r₀ - ((k + 1 : ℕ) : ℝ) * (a * α ^ 2) =
            (ψ r₀ - (k : ℝ) * (a * α ^ 2)) - a * α ^ 2 := by push_cast; ring
        rw [heq_pt] at hstepk
        rw [heq_rhs]
        linarith
    have hN_res := hind N le_rfl
    have hpt_N : r₀ + (N : ℝ) * α = r := by dsimp only [α]; field_simp [hN_pos.ne']; ring
    rw [hpt_N] at hN_res
    have hsmall : (N : ℝ) * (a * α ^ 2) < ε := by
      have h1 : a * (r - r₀) ^ 2 / ε < (N : ℝ) := (le_max_right _ _).trans_lt hN
      rw [div_lt_iff₀ hε] at h1
      have heq : (N : ℝ) * (a * α ^ 2) * (N : ℝ) = a * (r - r₀) ^ 2 := by
        dsimp only [α]; field_simp [hN_pos.ne']
      exact lt_of_mul_lt_mul_right (by nlinarith) hN_pos.le
    linarith

/-- **Monotonicity of `δ_f^+`**: under `HasGlobalCurvatureDom f D`, `globalCurvatureDelta f D` is
nondecreasing on `curvatureDomain D`. -/
theorem globalCurvatureDelta_monotoneOn {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) :
    MonotoneOn (globalCurvatureDelta f D) (curvatureDomain D) := by
  intro r₀ hr₀ r₁ hr₁ hle
  rcases hr₀.1.eq_or_lt with h0 | hr₀_pos
  · rw [← h0, globalCurvatureDelta_zero]
    exact globalCurvatureDelta_nonneg h hr₁
  · let Γ : Set ℝ := curvatureDomain D ∩ Icc r₀ r₁
    have hΓ_conv : Convex ℝ Γ := (convex_curvatureDomain D).inter (convex_Icc r₀ r₁)
    let a : ℝ := (2 / (r₀ * r₀) + 1 / r₀ ^ 2) * globalCurvatureBound f D r₁ + 1
    have hμ_nn1 : 0 ≤ globalCurvatureBound f D r₁ := globalCurvatureBound_nonneg f D r₁
    have ha_pos : 0 < a := by positivity
    refine le_of_add_sq_step hΓ_conv ⟨hr₀, le_rfl, hle⟩ ⟨hr₁, hle, le_rfl⟩ hle ha_pos
      zero_lt_one fun r hr _ α hα hadd ↦ ?_
    rcases hα.1.eq_or_lt with rfl | hα_pos
    · simp
    · have hr_pos : 0 < r := hr₀_pos.trans_le hr.2.1
      have hra_pos : 0 < r + α := by linarith
      have hint_ra := intervalIntegrable_globalCurvatureBound_div h hadd.1
      have hint_r : IntervalIntegrable (fun τ ↦ globalCurvatureBound f D τ / τ) volume 0 r :=
        intervalIntegrable_globalCurvatureBound_div h hr.1
      have hint_sub : IntervalIntegrable (fun τ ↦ globalCurvatureBound f D τ / τ)
          volume r (r + α) :=
        hint_ra.mono_set (by
          rw [uIcc_of_le hra_pos.le, uIcc_of_le (by linarith : r ≤ r + α)]
          exact Icc_subset_Icc hr_pos.le le_rfl)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_r hint_sub
      have hσ_diff : globalCurvatureIntegral f D (r + α) - globalCurvatureIntegral f D r =
          ∫ τ in r..(r + α), globalCurvatureBound f D τ / τ := by
        rw [globalCurvatureIntegral_def, globalCurvatureIntegral_def, ← hsplit]; ring
      have hlow_int : α * (globalCurvatureBound f D r / (r + α)) ≤
          globalCurvatureIntegral f D (r + α) - globalCurvatureIntegral f D r := by
        rw [hσ_diff]
        have hcon : α * (globalCurvatureBound f D r / (r + α)) =
            ∫ _τ in r..(r + α), (globalCurvatureBound f D r / (r + α)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hcon]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_sub
          fun τ hτ ↦ ?_
        have hτ_pos : 0 < τ := hr_pos.trans_le hτ.1
        have hτ_mem : τ ∈ curvatureDomain D := mem_curvatureDomain_of_le hτ_pos.le hτ.2 hadd.1
        exact div_le_div₀ (globalCurvatureBound_nonneg f D τ)
          (h.monotoneOn hr.1 hτ_mem hτ.1) hτ_pos hτ.2
      have hμ_smul := globalCurvatureBound_smul_ge h hadd.1 (div_pos hr_pos hra_pos).le
        ((div_le_one hra_pos).2 (by linarith))
      rw [div_mul_cancel₀ _ hra_pos.ne'] at hμ_smul
      have hμ_upp : globalCurvatureBound f D (r + α) ≤
          ((r + α) / r) ^ 2 * globalCurvatureBound f D r := by
        have hpos_sq : 0 < (r / (r + α)) ^ 2 := sq_pos_of_pos (div_pos hr_pos hra_pos)
        have hmul := mul_le_mul_of_nonneg_left hμ_smul (sq_nonneg ((r + α) / r))
        have hcancel : ((r + α) / r) ^ 2 * ((r / (r + α)) ^ 2 * globalCurvatureBound f D (r + α)) =
            globalCurvatureBound f D (r + α) := by
          field_simp [hr_pos.ne', hra_pos.ne']
        linarith
      have hdiff_δ : globalCurvatureDelta f D (r + α) - globalCurvatureDelta f D r ≥
          2 * (α * (globalCurvatureBound f D r / (r + α))) -
            (((r + α) / r) ^ 2 - 1) * globalCurvatureBound f D r := by
        rw [globalCurvatureDelta_def, globalCurvatureDelta_def]
        linarith
      have hcoef : 2 * (α * (globalCurvatureBound f D r / (r + α))) -
            (((r + α) / r) ^ 2 - 1) * globalCurvatureBound f D r =
          -(α ^ 2 * (2 / (r * (r + α)) + 1 / r ^ 2) * globalCurvatureBound f D r) := by
        field_simp [hr_pos.ne', hra_pos.ne']
        ring
      have hcoeff_bd : (2 / (r * (r + α)) + 1 / r ^ 2) * globalCurvatureBound f D r ≤ a := by
        have h1 : 2 / (r * (r + α)) ≤ 2 / (r₀ * r₀) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hr₀_pos hr₀_pos)
            (mul_le_mul hr.2.1 (by linarith [hr.2.1, hα_pos]) hr₀_pos.le hr_pos.le)
        have h2 : 1 / r ^ 2 ≤ 1 / r₀ ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hr₀_pos)
            (sq_le_sq' (by linarith [hr.2.1]) hr.2.1)
        have hμ_le : globalCurvatureBound f D r ≤ globalCurvatureBound f D r₁ :=
          h.monotoneOn hr.1 hr₁ hr.2.2
        have hsum : 2 / (r * (r + α)) + 1 / r ^ 2 ≤ 2 / (r₀ * r₀) + 1 / r₀ ^ 2 := add_le_add h1 h2
        have hprod := mul_le_mul hsum hμ_le (globalCurvatureBound_nonneg f D r) (by positivity)
        dsimp only [a]; linarith
      have hmul_α : α ^ 2 * ((2 / (r * (r + α)) + 1 / r ^ 2) * globalCurvatureBound f D r) ≤
          a * α ^ 2 := by
        rw [mul_comm a (α ^ 2)]
        exact mul_le_mul_of_nonneg_left hcoeff_bd (sq_nonneg α)
      linarith

/-- **Antitonicity of `L_f`**: under `HasGlobalCurvatureDom f D`, `globalCurvatureScale f D` is
antitone on `curvatureDomain D ∩ Ioi 0`. -/
theorem globalCurvatureScale_antitoneOn {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) :
    AntitoneOn (globalCurvatureScale f D) (curvatureDomain D ∩ Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hr₁_pos : 0 < r₁ := hr₁.2
  have hr₂_pos : 0 < r₂ := hr₂.2
  have hsmul := globalCurvatureBound_smul_ge h hr₂.1 (div_pos hr₁_pos hr₂_pos).le
    ((div_le_one hr₂_pos).2 hle)
  rw [div_mul_cancel₀ _ hr₂_pos.ne'] at hsmul
  rw [globalCurvatureScale_def, globalCurvatureScale_def]
  rw [div_le_div_iff₀ (sq_pos_of_pos hr₂_pos) (sq_pos_of_pos hr₁_pos)]
  have hm := mul_le_mul_of_nonneg_left hsmul (mul_pos two_pos (sq_pos_of_pos hr₂_pos)).le
  have hcancel : 2 * r₂ ^ 2 * ((r₁ / r₂) ^ 2 * globalCurvatureBound f D r₂) =
      2 * globalCurvatureBound f D r₂ * r₁ ^ 2 := by
    field_simp [hr₂_pos.ne']
  linarith [hcancel]

end SqrtConcavityAndApproximation

section Witnesses

/-- `globalCurvatureIntegral ℓ D r = 0` for any continuous linear functional `ℓ`. -/
@[simp]
theorem globalCurvatureIntegral_clm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (D : Set E) (r : ℝ) :
    globalCurvatureIntegral ℓ D r = 0 := by
  simp [globalCurvatureIntegral_def]

/-- `globalCurvatureDelta ℓ D r = 0` for any continuous linear functional `ℓ`. -/
@[simp]
theorem globalCurvatureDelta_clm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (D : Set E) (r : ℝ) :
    globalCurvatureDelta ℓ D r = 0 := by
  simp [globalCurvatureDelta_def]

/-- `globalCurvatureScale ℓ D r = 0` for any continuous linear functional `ℓ`. -/
@[simp]
theorem globalCurvatureScale_clm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (D : Set E) (r : ℝ) :
    globalCurvatureScale ℓ D r = 0 := by
  simp [globalCurvatureScale_def]

section InnerProductWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a real inner product space `H`, `x ↦ (1 / 2) * ‖x‖ ^ 2` satisfies
`HasGlobalCurvatureDom` on `Set.univ`. -/
theorem hasGlobalCurvatureDom_half_norm_sq :
    HasGlobalCurvatureDom (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) univ := by
  refine hasGlobalCurvatureDom_of_holderGrad convex_univ univ_nonempty
    (fun x _ ↦ (hasFDerivAt_half_norm_sq x).hasFDerivWithinAt) zero_le_one zero_le_one
    (fun x _ y _ ↦ ?_) (Or.inl zero_lt_one)
  rw [Real.rpow_one, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left, Real.norm_eq_abs]
  exact abs_real_inner_le_norm (x - y) v

/-- On any nontrivial real inner product space `H`, the quadratic model `f x = (1 / 2) * ‖x‖ ^ 2`
satisfies `globalCurvatureBound f Set.univ r = (1 / 2) * r ^ 2` for all `r ≥ 0`. -/
theorem globalCurvatureBound_half_norm_sq [Nontrivial H] {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureBound (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) univ r = (1 / 2 : ℝ) * r ^ 2 := by
  have hmem_le : ∀ d ∈ globalCurvatureSet (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) univ r,
      d ≤ (1 / 2 : ℝ) * r ^ 2 := by
    rintro d ⟨x, _, y, _, α, hα, hxy, rfl⟩
    have hcomb : α * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + (1 - α) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
        (1 / 2 : ℝ) * ‖α • x + (1 - α) • y‖ ^ 2 =
        (1 / 2 : ℝ) * (α * (1 - α)) * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hα.1.le,
        Real.norm_of_nonneg (sub_nonneg.2 hα.2.le), inner_smul_left, inner_smul_right,
        norm_sub_sq_real]
      simp only [conj_trivial]
      ring
    have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
    have hquot : |α * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + (1 - α) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
        (1 / 2 : ℝ) * ‖α • x + (1 - α) • y‖ ^ 2| / (α * (1 - α)) =
        (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
      calc |α * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + (1 - α) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
              (1 / 2 : ℝ) * ‖α • x + (1 - α) • y‖ ^ 2| / (α * (1 - α))
          = ((α * (1 - α)) * ((1 / 2 : ℝ) * ‖x - y‖ ^ 2)) / (α * (1 - α)) := by
              rw [hcomb, abs_of_nonneg (by positivity)]; ring
        _ = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := mul_div_cancel_left₀ _ hprod.ne'
    have hsq : ‖x - y‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - y)]) hxy
    linarith
  have hbdd : BddAbove (globalCurvatureSet (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) univ r) :=
    ⟨(1 / 2 : ℝ) * r ^ 2, hmem_le⟩
  refine le_antisymm ?_ ?_
  · rw [globalCurvatureBound_def]
    exact Real.sSup_le hmem_le (by positivity)
  · obtain ⟨u, hu⟩ := exists_ne (0 : H)
    have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
    let x₀ : H := (r / ‖u‖) • u
    have hx₀_norm : ‖x₀ - 0‖ ≤ r := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (div_nonneg hr hnu.le),
        div_mul_cancel₀ _ hnu.ne']
    have hle := le_globalCurvatureBound hbdd (mem_univ x₀) (mem_univ (0 : H))
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1) hx₀_norm
    have hcomb0 : |(1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖x₀‖ ^ 2) +
          (1 - 1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖(0 : H)‖ ^ 2) -
          (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • x₀ + (1 - 1 / 2 : ℝ) • (0 : H)‖ ^ 2| /
          ((1 / 2 : ℝ) * (1 - 1 / 2)) = (1 / 2 : ℝ) * r ^ 2 := by
      dsimp only [x₀]
      rw [smul_zero, add_zero, smul_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr hnu.le),
        Real.norm_of_nonneg (by positivity),
        norm_zero, div_mul_cancel₀ _ hnu.ne']
      have hhalf : (1 / 2 : ℝ) * (r / ‖u‖) * ‖u‖ = (1 / 2 : ℝ) * r := by
        field_simp [hnu.ne']
      rw [hhalf]
      have hin : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * r ^ 2) +
          (1 - 1 / 2 : ℝ) * ((1 / 2 : ℝ) * (0 : ℝ) ^ 2) -
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * r) ^ 2 = (1 / 8 : ℝ) * r ^ 2 := by ring
      rw [hin, abs_of_nonneg (by positivity)]
      ring
    linarith [hle, hcomb0]

/-- On any nontrivial real inner product space `H`, `f x = (1 / 2) * ‖x‖ ^ 2` satisfies
`globalCurvatureIntegral f Set.univ r = (1 / 4) * r ^ 2` for all `r ≥ 0`. -/
theorem globalCurvatureIntegral_half_norm_sq [Nontrivial H] {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureIntegral (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) univ r = (1 / 4 : ℝ) * r ^ 2 := by
  rw [globalCurvatureIntegral_def]
  have hcongr : ∫ τ in (0 : ℝ)..r,
      globalCurvatureBound (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) univ τ / τ =
      ∫ τ in (0 : ℝ)..r, (1 / 2 : ℝ) * τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr] at hτ
    rw [globalCurvatureBound_half_norm_sq hτ.1]
    by_cases hτ0 : τ = 0
    · subst hτ0; simp
    · field_simp [hτ0]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- On any nontrivial real inner product space `H`, `f x = (1 / 2) * ‖x‖ ^ 2` satisfies
`globalCurvatureDelta f Set.univ r = 0` for all `r ≥ 0`. -/
theorem globalCurvatureDelta_half_norm_sq [Nontrivial H] {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureDelta (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) univ r = 0 := by
  rw [globalCurvatureDelta_def, globalCurvatureIntegral_half_norm_sq hr,
    globalCurvatureBound_half_norm_sq hr]
  ring

/-- On any nontrivial real inner product space `H`, `f x = (1 / 2) * ‖x‖ ^ 2` satisfies
`globalCurvatureScale f Set.univ r = 1` for all `r > 0`. -/
theorem globalCurvatureScale_half_norm_sq [Nontrivial H] {r : ℝ} (hr : 0 < r) :
    globalCurvatureScale (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) univ r = 1 := by
  rw [globalCurvatureScale_def, globalCurvatureBound_half_norm_sq hr.le]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  field_simp [hr2]

end InnerProductWitness

end Witnesses

end Optimization

end

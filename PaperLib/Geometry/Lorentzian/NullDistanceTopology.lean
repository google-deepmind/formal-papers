/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.NullWickComparison

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Topology, Definiteness, and Completeness of the Null Distance

Topological and metric properties of the Sormani--Vega null distance `nullDist` on time-oriented
Lorentzian manifolds, together with global anti-Lipschitz completeness and `h`-steep product
spacetime witnesses:

* **Local topology control & definiteness (`[SoVe, Thm. 4.6]`)**:
  `TauCeti.Manifold.eventually_nullDist_lt`, `TauCeti.Manifold.tendsto_nullDist_of_tendsto`,
  `TauCeti.Manifold.continuous_nullDist`,
  `TauCeti.Manifold.exists_ball_subset_of_isLocallyAntiLipschitzTimeFunction`,
  `TauCeti.Manifold.nullDist_eq_zero_iff_of_isLocallyAntiLipschitz`,
  `TauCeti.Manifold.nullDistRel_antisymm_of_isLocallyAntiLipschitz`,
  `TauCeti.Manifold.tendsto_of_nullDist_tendsto`,
  `TauCeti.Manifold.tendsto_iff_nullDist_tendsto`,
  `TauCeti.Manifold.exists_ball_subset_of_nullDist_definite`,
  `TauCeti.Manifold.tendsto_of_nullDist_tendsto_of_definite`,
  `TauCeti.Manifold.tendsto_iff_nullDist_tendsto_of_definite`, and `TauCeti.Manifold.NullDistSpace`
  with `TauCeti.Manifold.nullDistSpaceHomeomorph`.
* **Global anti-Lipschitz completeness (`[AlBu, Thm. 1.6]`, `[BuGH, Thm. 1.1]`)**:
  `TauCeti.Manifold.dist_le_tau_sub_of_isHSteepTemporalFunction`,
  `TauCeti.Manifold.mul_dist_le_nullDist_of_global_antiLip`,
  `TauCeti.Manifold.isLocallyAntiLipschitzTimeFunction_of_isHSteepTemporalFunction`,
  `TauCeti.Manifold.cauchySeq_withMetric_of_cauchy_nullDist`,
  `TauCeti.Manifold.exists_tendsto_nullDist_of_global_antiLip`,
  `TauCeti.Manifold.completeSpace_nullDistSpace_of_global_antiLip`, and
  `TauCeti.Manifold.completeSpace_nullDistSpace_of_isHSteepTemporalFunction`.
* **Product spacetime and Minkowski witnesses**:
  `TauCeti.Manifold.lorentzProd_snd_isHSteepTemporalFunction`,
  `TauCeti.Manifold.lorentzProd_exists_complete_isHSteepTemporalFunction`, and
  `TauCeti.Manifold.minkowski_exists_complete_isHSteepTemporalFunction`.

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Local Topology Control and Definiteness of `nullDist` -/

section NullDistTopology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

private theorem exists_futureCausal_chart_ball_local [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g) (z : X) :
    ∃ (r δ : ℝ) (T₀ : E), 0 < r ∧ 0 < δ ∧
      (∀ y ∈ ball (extChartAt I z z) r, y ∈ (extChartAt I z).target) ∧
      (∀ y ∈ ball (extChartAt I z z) r, ∀ w ∈ ball T₀ δ,
        IsFutureCausalVector τ_or ((extChartAt I z).symm y)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y w)) := by
  let T : E → E := fun y ↦ (trivializationAt E (fun x : X ↦ TangentSpace I x) z
    (TotalSpace.mk' E ((extChartAt I z).symm y) (τ_or ((extChartAt I z).symm y)))).2
  have hp₀ : (extChartAt I z).symm (extChartAt I z z) = z :=
    (extChartAt I z).left_inv (mem_extChartAt_source z)
  have hT_eq (y : E) (hy : y ∈ (extChartAt I z).target) :
      (trivializationAt E (fun x : X ↦ TangentSpace I x) z).symm ((extChartAt I z).symm y) (T y) =
        τ_or ((extChartAt I z).symm y) :=
    (trivializationAt E (fun x : X ↦ TangentSpace I x) z).symm_apply_apply_mk
      (by simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I z).map_target hy) (τ_or ((extChartAt I z).symm y))
  have hT_cont : ContinuousAt T (extChartAt I z z) := by
    have hψ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I z).symm (extChartAt I z z) :=
      (contMDiffWithinAt_extChartAt_symm_target_self (I := I) z).contMDiffAt
        (extChartAt_target_mem_nhds (I := I) z)
    have h2 := ((FiberBundle.continuousAt_totalSpace E _).mp
      (τ_or.contMDiff.continuous.continuousAt.comp hψ.continuousAt)).2
    dsimp only [Function.comp_apply] at h2; rwa [hp₀] at h2
  have hB_cont : ContinuousAt (g.chartMetric z) (extChartAt I z z) :=
    (g.contDiffAt_chartMetric (mem_extChartAt_source z)
      (by rw [I.range_eq_univ, interior_univ]; trivial)).continuousAt
  have hneg : g.chartMetric z (extChartAt I z z) (T (extChartAt I z z))
      (T (extChartAt I z z)) < 0 := by
    have hm := mem_of_mem_nhds (extChartAt_target_mem_nhds (I := I) z)
    rw [g.chartMetric_apply hm, hT_eq _ hm, hp₀]; exact τ_or.timelike z
  have hp₁ : ContinuousAt Prod.fst (extChartAt I z z, T (extChartAt I z z)) := continuousAt_fst
  have hp₂ : ContinuousAt Prod.snd (extChartAt I z z, T (extChartAt I z z)) := continuousAt_snd
  have hev : ∀ᶠ p : E × E in 𝓝 (extChartAt I z z, T (extChartAt I z z)),
      p.1 ∈ (extChartAt I z).target ∧ g.chartMetric z p.1 p.2 p.2 < 0 ∧
        g.chartMetric z p.1 (T p.1) p.2 < 0 :=
    Filter.Eventually.and (hp₁.preimage_mem_nhds (extChartAt_target_mem_nhds (I := I) z))
      (Filter.Eventually.and
        ((((hB_cont.comp (f := Prod.fst) hp₁).clm_apply hp₂).clm_apply hp₂).eventually
          (gt_mem_nhds hneg))
        ((((hB_cont.comp (f := Prod.fst) hp₁).clm_apply
          (hT_cont.comp (f := Prod.fst) hp₁)).clm_apply hp₂).eventually (gt_mem_nhds hneg)))
  rw [nhds_prod_eq] at hev
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨r, hr, hr_b⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨δ, hδ, hδ_b⟩ := Metric.mem_nhds_iff.mp hU₂
  refine ⟨r, δ, T (extChartAt I z z), hr, hδ,
    fun y hy ↦ (hU (hr_b hy) (hδ_b (mem_ball_self hδ))).1, fun y hy w hw ↦ ?_⟩
  have hprop := (hU (hr_b hy) (hδ_b hw)).2; have hy_t := (hU (hr_b hy) (hδ_b hw)).1
  have hsymm := TangentBundle.symmL_trivializationAt (I := I) (by
    simpa only [extChartAt_source] using (extChartAt I z).map_target hy_t)
  rw [I.range_eq_univ, mfderivWithin_univ, (extChartAt I z).right_inv hy_t] at hsymm
  have hmfd : mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y w =
      (trivializationAt E (fun x : X ↦ TangentSpace I x) z).symm
        ((extChartAt I z).symm y) w :=
    (DFunLike.congr_fun hsymm.symm w).trans (Trivialization.symmL_apply _ (by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I z).map_target hy_t) w)
  rw [isFutureCausalVector_iff, hmfd, ← g.chartMetric_apply hy_t w w, ← hT_eq y hy_t,
    ← g.chartMetric_apply hy_t (T y) w]
  exact ⟨hprop.1.le, hprop.2⟩

private theorem lipCausalLe_segment_of_futureCausal
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {ψ : E → X} {p₀ y w : E} {r s : ℝ} (hs : 0 < s)
    (hψ : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ (ball p₀ r))
    (hseg : ∀ t ∈ Icc (0 : ℝ) s, y + t • w ∈ ball p₀ r)
    (hfc : ∀ t ∈ Icc (0 : ℝ) s,
      IsFutureCausalVector τ_or (ψ (y + t • w)) (mfderiv 𝓘(ℝ, E) I ψ (y + t • w) w)) :
    LipCausalLe τ_or (ψ y) (ψ (y + s • w)) := by
  let γ : ℝ → X := fun t ↦ ψ (y + t • w)
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 s) :=
    hψ.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn) hseg
  refine (lipCausalLe_iff τ_or _ _).mpr (Or.inr ⟨γ, 0, s,
    (IsFutureCausalCurveOn.of_contMDiffOn hs hγ_sm fun t ht ↦ ?_).isLipFutureCausalCurveOn,
    by simp [γ], rfl⟩)
  have hψ_at : MDifferentiableAt 𝓘(ℝ, E) I ψ (y + t • w) :=
    (hψ.contMDiffAt (isOpen_ball.mem_nhds (hseg t ht))).mdifferentiableAt (by simp)
  have hd : HasDerivAt (fun t' : ℝ ↦ y + t' • w) w t := by
    simpa using ((hasDerivAt_id' t).smul_const w).const_add y
  have hcv : curveVelocityWithin I γ (Icc 0 s) t = mfderiv 𝓘(ℝ, E) I ψ (y + t • w) w := by
    change curveVelocityWithin I (ψ ∘ fun t' ↦ y + t' • w) (Icc 0 s) t = _
    rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hs t ht)
      (hψ_at.comp t hd.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt,
      curveVelocityWithin_univ]
    exact hψ_at.curveVelocity_comp_mfderiv hd
  rw [hcv]; exact hfc t ht

/-- **Local upper control of `nullDist`**: for any time function `τ` on a boundaryless
time-oriented manifold, `nullDist τ_or τ z y → 0` as `y → z`. -/
theorem eventually_nullDist_lt [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) (z : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, nullDist τ_or τ z y < ε := by
  obtain ⟨r, δ, T₀, hr, hδ, htgt, hfc⟩ := exists_futureCausal_chart_ball_local τ_or z
  let p₀ : E := extChartAt I z z; let ψ : E → X := (extChartAt I z).symm
  have hψ_sm : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ (ball p₀ r) := (contMDiffOn_extChartAt_symm z).mono htgt
  have hψ_p₀ : ψ p₀ = z := (extChartAt I z).left_inv (mem_extChartAt_source z)
  have hψ_at : ContinuousAt ψ p₀ :=
    hψ_sm.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hτ_ψ : ContinuousAt (fun t : ℝ ↦ τ (ψ (p₀ + t • T₀))) 0 :=
    (hτ.continuous.continuousAt.comp (by simpa using hψ_at)).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have ht_ev : ∀ᶠ t : ℝ in 𝓝 0,
      |t| * ‖T₀‖ < r / 2 ∧ |τ (ψ (p₀ + t • T₀)) - τ z| < ε / 4 := by
    refine Filter.Eventually.and (((continuous_abs.mul continuous_const).tendsto' 0 0
      (by simp)).eventually (gt_mem_nhds (by positivity))) ?_
    have h0 : τ (ψ (p₀ + (0 : ℝ) • T₀)) = τ z := by simp [hψ_p₀]
    exact (Metric.tendsto_nhds.mp hτ_ψ.tendsto (ε / 4) (by positivity)).mono fun t ht ↦ by
      rwa [h0, Real.dist_eq] at ht
  obtain ⟨ρ, hρ, hρ_mem⟩ := Metric.mem_nhds_iff.mp ht_ev
  let s : ℝ := min (ρ / 2) 1; have hs_pos : 0 < s := by positivity
  have hmem := hρ_mem (mem_ball_zero_iff.mpr (by
    rw [Real.norm_of_nonneg hs_pos.le]; exact (min_le_left _ _).trans_lt (half_lt_self hρ)))
  have hs_norm : s * ‖T₀‖ < r / 2 := by simpa [abs_of_pos hs_pos] using hmem.1
  let m₀ : E := p₀ + s • T₀; let m : X := ψ m₀
  have hm₀_ball : m₀ ∈ ball p₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
    linarith
  have hzm : LipCausalLe τ_or z m := by
    have hseg : ∀ t ∈ Icc (0 : ℝ) s, p₀ + t • T₀ ∈ ball p₀ r := fun t ht ↦
      (convex_ball p₀ r).segment_subset (mem_ball_self hr) hm₀_ball
        ⟨1 - t / s, t / s, sub_nonneg.mpr ((div_le_one hs_pos).mpr ht.2),
          div_nonneg ht.1 hs_pos.le, by ring, by
          rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ hs_pos.ne']; abel⟩
    simpa only [hψ_p₀] using lipCausalLe_segment_of_futureCausal hs_pos hψ_sm hseg
      fun t ht ↦ hfc _ (hseg t ht) T₀ (mem_ball_self hδ)
  have hball_y : ∀ᶠ y in 𝓝 p₀,
      y ∈ ball p₀ (min (r / 2) (s * δ)) ∧ |τ (ψ y) - τ z| < ε / 4 :=
    Filter.Eventually.and (ball_mem_nhds p₀ (lt_min (by positivity) (by positivity)))
      ((Metric.tendsto_nhds.mp (hτ.continuous.continuousAt.comp hψ_at).tendsto
        (ε / 4) (by positivity)).mono fun y hy ↦ by
        change dist (τ (ψ y)) (τ (ψ p₀)) < ε / 4 at hy; rwa [hψ_p₀, Real.dist_eq] at hy)
  filter_upwards [(continuousAt_extChartAt (I := I) z).tendsto.eventually hball_y,
    extChartAt_source_mem_nhds (I := I) z] with x ⟨hx_ball, hx_τ⟩ hx_src
  let y : E := extChartAt I z x; have hψy : ψ y = x := (extChartAt I z).left_inv hx_src
  let w : E := T₀ + s⁻¹ • (p₀ - y)
  have hw_ball : w ∈ ball T₀ δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), ← dist_eq_norm]
    have hy_d : dist p₀ y < s * δ := by
      rw [dist_comm]; exact (mem_ball.mp hx_ball).trans_le (min_le_right _ _)
    calc s⁻¹ * dist p₀ y < s⁻¹ * (s * δ) := by gcongr
      _ = δ := inv_mul_cancel_left₀ hs_pos.ne' δ
  have hsum : y + s • w = m₀ := by
    dsimp [w, m₀]; rw [smul_add, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; abel
  have hseg_y : ∀ t ∈ Icc (0 : ℝ) s, y + t • w ∈ ball p₀ r := fun t ht ↦
    (convex_ball p₀ r).segment_subset
      (ball_subset_ball ((min_le_left _ _).trans (half_le_self hr.le)) hx_ball) hm₀_ball
      ⟨1 - t / s, t / s, sub_nonneg.mpr ((div_le_one hs_pos).mpr ht.2),
        div_nonneg ht.1 hs_pos.le, by ring, by
        calc (1 - t / s) • y + (t / s) • m₀
            = y + (t / s) • (m₀ - y) := by rw [sub_smul, one_smul, smul_sub]; abel
          _ = y + t • w := by
            rw [← hsum, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs_pos.ne']⟩
  have hym : LipCausalLe τ_or x m := by
    simpa only [hψy, hsum] using lipCausalLe_segment_of_futureCausal hs_pos hψ_sm hseg_y
      fun t ht ↦ hfc _ (hseg_y t ht) w hw_ball
  have hne1 : nullEDist τ_or τ z m ≠ ⊤ := by
    rw [nullEDist_eq_ofReal_sub_of_lipCausalLe hτ hzm]; exact ENNReal.ofReal_ne_top
  have hne2 : nullEDist τ_or τ m x ≠ ⊤ := by
    rw [nullEDist_comm, nullEDist_eq_ofReal_sub_of_lipCausalLe hτ hym]; exact ENNReal.ofReal_ne_top
  have htri := nullDist_triangle_of_ne_top τ_or τ hne1 hne2
  rw [nullDist_eq_sub_of_lipCausalLe hτ hzm, nullDist_comm τ_or τ m x,
    nullDist_eq_sub_of_lipCausalLe hτ hym] at htri
  have h1 : τ m - τ z < ε / 4 := (le_abs_self _).trans_lt hmem.2
  have h2 : τ z - τ x < ε / 4 := by
    change |τ (ψ y) - τ z| < ε / 4 at hx_τ
    rw [hψy, abs_sub_comm] at hx_τ; exact (le_abs_self _).trans_lt hx_τ
  linarith

/-- If `u` converges to `x` in the manifold topology, then `nullDist τ_or τ x (u a) → 0`. -/
theorem tendsto_nullDist_of_tendsto [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) {α : Type*} {F : Filter α}
    {u : α → X} {x : X} (hu : Tendsto u F (𝓝 x)) :
    Tendsto (fun a ↦ nullDist τ_or τ x (u a)) F (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hu.eventually (eventually_nullDist_lt hτ x hε)] with a ha
  have hnn : 0 ≤ nullDist τ_or τ x (u a) := by rw [nullDist_def]; exact ENNReal.toReal_nonneg
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using ha

/-- On a preconnected finite-dimensional boundaryless manifold, `nullDist` is jointly continuous
for any time function `τ`. -/
theorem continuous_nullDist [FiniteDimensional ℝ E] [I.Boundaryless] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) :
    Continuous fun p : X × X ↦ nullDist τ_or τ p.1 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε; rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (eventually_nullDist_lt hτ x₀ (half_pos hε))
    (eventually_nullDist_lt hτ y₀ (half_pos hε))] with ⟨x, y⟩ ⟨hx, hy⟩
  change nullDist τ_or τ x₀ x < ε / 2 at hx; change nullDist τ_or τ y₀ y < ε / 2 at hy
  change |nullDist τ_or τ x y - nullDist τ_or τ x₀ y₀| < ε
  have t1 := nullDist_triangle τ_or τ hτ x x₀ y; have t2 := nullDist_triangle τ_or τ hτ x₀ y₀ y
  have t3 := nullDist_triangle τ_or τ hτ x₀ x y₀; have t4 := nullDist_triangle τ_or τ hτ x y y₀
  rw [nullDist_comm τ_or τ x x₀] at t1; rw [nullDist_comm τ_or τ y y₀] at t4
  rw [abs_lt]; constructor <;> linarith

private theorem mul_dist_le_nullLength_of_mapsTo
    [FiniteDimensional ℝ E] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) {U : Set X} {C : ℝ} (hC : 0 < C)
    (hanti :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      ∀ p ∈ U, ∀ q ∈ U, LipCausalLe τ_or p q →
        (1 / C) * dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) ≤ τ q - τ p)
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b)
    (hmaps : MapsTo β (Icc a b) U) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
    (1 / C) * dist (WithMetric.toWithMetric h (β a)) (WithMetric.toWithMetric h (β b)) ≤
      nullLength τ β a b := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  have hC_nn : 0 ≤ (1 / C) := div_nonneg zero_le_one hC.le
  refine hβ.induction_on (P := fun u v ↦
      nullELength τ β u v ≠ ⊤ → MapsTo β (Icc u v) U →
        (1 / C) * dist (WithMetric.toWithMetric h (β u)) (WithMetric.toWithMetric h (β v)) ≤
          nullLength τ β u v) ?_ ?_
    (nullELength_ne_top_of_isLipPiecewiseCausalCurveOn hτ hβ) hmaps
  · rintro u v (hf | hp) _ huv_maps
    · have hsub := hanti (β u) (huv_maps (left_mem_Icc.mpr hf.lt.le))
        (β v) (huv_maps (right_mem_Icc.mpr hf.lt.le))
        ((lipCausalLe_iff τ_or _ _).mpr (Or.inr ⟨β, u, v, hf, rfl, rfl⟩))
      rwa [nullLength_eq_sub_of_isLipFutureCausalCurveOn hτ hf]
    · have hsub := hanti (β v) (huv_maps (right_mem_Icc.mpr hp.lt.le))
        (β u) (huv_maps (left_mem_Icc.mpr hp.lt.le))
        ((lipCausalLe_iff τ_or _ _).mpr (Or.inr ⟨_, u, v, hp.reverse, by simp, by simp⟩))
      have hle : 0 ≤ τ (β u) - τ (β v) := (mul_nonneg hC_nn dist_nonneg).trans hsub
      have hlen : nullLength τ β u v = τ (β u) - τ (β v) := by
        rw [nullLength_def, nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn hτ hp,
          abs_sub_comm, abs_of_nonneg hle, ENNReal.toReal_ofReal hle]
      rwa [dist_comm, ← hlen] at hsub
  · intro u v w huv hvw ih₁ ih₂ hne huw_maps
    obtain ⟨hne1, hne2⟩ := ENNReal.add_ne_top.mp
      ((nullELength_add_of_mem_Icc τ β huv.le hvw.le).symm ▸ hne)
    rw [← nullLength_add_of_mem_Icc τ β huv.le hvw.le hne]
    have htri := mul_le_mul_of_nonneg_left (dist_triangle (WithMetric.toWithMetric h (β u))
      (WithMetric.toWithMetric h (β v)) (WithMetric.toWithMetric h (β w))) hC_nn
    rw [mul_add] at htri
    exact htri.trans (add_le_add (ih₁ hne1 (huw_maps.mono_left (Icc_subset_Icc_right hvw.le)))
      (ih₂ hne2 (huw_maps.mono_left (Icc_subset_Icc_left huv.le))))

/-- **`[SoVe, Thm. 4.6]` (local neighborhood containment)**: for any locally anti-Lipschitz time
function `τ`, every manifold neighborhood of `x` contains a `nullDist`-ball around `x`. -/
theorem exists_ball_subset_of_isLocallyAntiLipschitzTimeFunction
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ r > 0, {y : X | nullDist τ_or τ x y < r} ⊆ U := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  obtain ⟨htf, hloc⟩ := (isLocallyAntiLipschitzTimeFunction_iff τ_or h τ).mp hτ
  obtain ⟨U₁, hU₁, C, hC, hanti⟩ := hloc x
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp <|
    (WithMetric.continuous_ofWithMetric (g := h)).continuousAt.preimage_mem_nhds (inter_mem hU₁ hU)
  let r₀ : ℝ := R / 2; have hr₀ : 0 < r₀ := half_pos hR
  have hclosed_sub :
      closedBall (WithMetric.toWithMetric h x) r₀ ⊆ WithMetric.ofWithMetric ⁻¹' (U₁ ∩ U) :=
    (closedBall_subset_ball (half_lt_self hR)).trans hR_sub
  refine ⟨r₀ / C, div_pos hr₀ hC_pos, fun y hy ↦ ?_⟩
  have hy_dist : dist (WithMetric.toWithMetric h x) (WithMetric.toWithMetric h y) < r₀ := by
    by_contra hnot; push Not at hnot
    have hxy : x ≠ y := by rintro rfl; simp only [dist_self] at hnot; linarith
    have hlow : ENNReal.ofReal (r₀ / C) ≤ nullEDist τ_or τ x y := by
      rw [nullEDist_eq_iInf_of_ne τ_or τ hxy]
      refine le_iInf fun β ↦ le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hβ ↦
        le_iInf fun ha ↦ le_iInf fun hb ↦ ?_
      let f : ℝ → ℝ := fun t ↦ dist (WithMetric.toWithMetric h x) (WithMetric.toWithMetric h (β t))
      have hf_cont : ContinuousOn f (Icc a b) :=
        (continuous_const.dist WithMetric.continuous_toWithMetric).comp_continuousOn hβ.continuousOn
      let S : Set ℝ := Icc a b ∩ f ⁻¹' Ici r₀
      have hS_ne : S.Nonempty := ⟨b, right_mem_Icc.mpr hβ.lt.le, by simpa [f, hb] using hnot⟩
      have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
        (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
      let sStar : ℝ := sInf S
      have hsStar_mem : sStar ∈ S := hS_comp.sInf_mem hS_ne
      have hsStar_lt : a < sStar := lt_of_le_of_ne hsStar_mem.1.1 fun heq ↦ by
        have := hsStar_mem.2; simp only [mem_preimage, mem_Ici, f, ← heq, ha, dist_self] at this
        linarith
      have hfsStar : f sStar = r₀ := by
        refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) hsStar_mem.2
        obtain ⟨V, hV_open, hsStar_V, hV_sub⟩ :=
          mem_nhdsWithin.mp ((hf_cont sStar hsStar_mem.1).eventually (Ioi_mem_nhds hgt))
        obtain ⟨δ₁, hδ₁, hball_V⟩ := Metric.isOpen_iff.mp hV_open sStar hsStar_V
        let d : ℝ := min (δ₁ / 2) ((sStar - a) / 2)
        have hd_pos : 0 < d := lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hsStar_lt))
        have hd_mem : sStar - d ∈ V ∩ Icc a b := ⟨hball_V (mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [min_le_left (δ₁ / 2) ((sStar - a) / 2)])),
          by linarith [min_le_right (δ₁ / 2) ((sStar - a) / 2)],
          (sub_le_self sStar hd_pos.le).trans hsStar_mem.1.2⟩
        linarith [csInf_le hS_comp.bddBelow ⟨hd_mem.2, (hV_sub hd_mem : r₀ < f (sStar - d)).le⟩]
      have hmaps : MapsTo β (Icc a sStar) U₁ := fun t ht ↦ by
        have hft : f t ≤ r₀ := ht.2.eq_or_lt.elim (fun h ↦ h ▸ hfsStar.le) fun hlt ↦
          le_of_not_gt fun hgt ↦ (csInf_le hS_comp.bddBelow
            ⟨⟨ht.1, ht.2.trans hsStar_mem.1.2⟩, hgt.le⟩).not_gt hlt
        exact (hclosed_sub (mem_closedBall.mpr (by simpa [f, dist_comm] using hft))).1
      have hr₀_le : r₀ / C ≤ nullLength τ β a sStar := by
        simpa [f, ha, hfsStar, div_eq_mul_inv, mul_comm] using
          mul_dist_le_nullLength_of_mapsTo htf hC_pos hanti
            (hβ.mono le_rfl hsStar_lt hsStar_mem.1.2) hmaps
      have hne_tot := nullELength_ne_top_of_isLipPiecewiseCausalCurveOn htf hβ
      have hlen_mono : nullELength τ β a sStar ≤ nullELength τ β a b := by
        rw [← nullELength_add_of_mem_Icc τ β hsStar_lt.le hsStar_mem.1.2]; exact le_self_add
      rw [← ENNReal.ofReal_toReal hne_tot]
      exact ENNReal.ofReal_le_ofReal (hr₀_le.trans (ENNReal.toReal_mono hne_tot hlen_mono))
    have hlow_real : r₀ / C ≤ nullDist τ_or τ x y := by
      have h1 := ENNReal.toReal_mono (nullEDist_ne_top τ_or τ htf x y) hlow
      rwa [ENNReal.toReal_ofReal (div_nonneg hr₀.le hC_pos.le)] at h1
    exact (mem_ofPred.mp hy).not_ge hlow_real
  exact (hclosed_sub (mem_closedBall.mpr (by rw [dist_comm]; exact hy_dist.le))).2

/-- **`[SoVe, Thm. 4.6]` (definiteness)**: for any locally anti-Lipschitz time function `τ`,
`nullDist τ_or τ x y = 0` iff `x = y`. -/
theorem nullDist_eq_zero_iff_of_isLocallyAntiLipschitz
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ) (x y : X) :
    nullDist τ_or τ x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun heq ↦ heq ▸ nullDist_self τ_or τ x⟩
  obtain ⟨r, hr, hsub⟩ := exists_ball_subset_of_isLocallyAntiLipschitzTimeFunction hτ
    (isOpen_compl_singleton.mem_nhds hne)
  exact hsub (show y ∈ {z : X | nullDist τ_or τ x z < r} by simpa [h0] using hr) rfl

/-- Extended definiteness: for any locally anti-Lipschitz time function `τ`,
`nullEDist τ_or τ x y = 0` iff `x = y`. -/
theorem nullEDist_eq_zero_iff_of_isLocallyAntiLipschitz
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ) (x y : X) :
    nullEDist τ_or τ x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ (nullDist_eq_zero_iff_of_isLocallyAntiLipschitz hτ x y).mp ?_,
    fun heq ↦ heq ▸ nullEDist_self τ_or τ x⟩
  rw [nullDist_def, h0, ENNReal.toReal_zero]

/-- Antisymmetry of `nullDistRel` for any locally anti-Lipschitz time function `τ`. -/
theorem nullDistRel_antisymm_of_isLocallyAntiLipschitz
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    {x y : X} (hxy : nullDistRel τ_or τ x y) (hyx : nullDistRel τ_or τ y x) : x = y := by
  have h1 := hxy.le_time; have h2 := hyx.le_time
  exact (nullDist_eq_zero_iff_of_isLocallyAntiLipschitz hτ x y).mp
    (by rw [((nullDistRel_iff τ_or τ x y).mp hxy).2]; linarith)

/-- Convergence in `nullDist` implies convergence in the manifold topology for any locally
anti-Lipschitz time function `τ`. -/
theorem tendsto_of_nullDist_tendsto
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    {α : Type*} {F : Filter α} {u : α → X} {x : X}
    (hu : Tendsto (fun a ↦ nullDist τ_or τ x (u a)) F (𝓝 0)) :
    Tendsto u F (𝓝 x) := by
  rw [_root_.tendsto_nhds]; intro U hU hxU
  obtain ⟨r, hr, hsub⟩ :=
    exists_ball_subset_of_isLocallyAntiLipschitzTimeFunction hτ (hU.mem_nhds hxU)
  filter_upwards [(Metric.tendsto_nhds.mp hu) r hr] with a ha
  have hnn : 0 ≤ nullDist τ_or τ x (u a) := by rw [nullDist_def]; exact ENNReal.toReal_nonneg
  exact hsub (show nullDist τ_or τ x (u a) < r by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using ha)

/-- A filter converges in the manifold topology iff it converges in `nullDist` for any locally
anti-Lipschitz time function `τ`. -/
theorem tendsto_iff_nullDist_tendsto
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    {α : Type*} {F : Filter α} {u : α → X} {x : X} :
    Tendsto u F (𝓝 x) ↔ Tendsto (fun a ↦ nullDist τ_or τ x (u a)) F (𝓝 0) :=
  ⟨tendsto_nullDist_of_tendsto hτ.isTimeFunction, tendsto_of_nullDist_tendsto hτ⟩

/-- **Definiteness implies manifold topology** (`[thm1(1)]`): for any time function `τ` on a
preconnected finite-dimensional boundaryless Hausdorff manifold whose null distance is definite
(`nullDist τ_or τ x y = 0 → x = y`), every manifold neighborhood of `x` contains a `nullDist`-ball
around `x`. -/
theorem exists_ball_subset_of_nullDist_definite
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    (hdef : ∀ x y : X, nullDist τ_or τ x y = 0 → x = y)
    {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ r > 0, {y : X | nullDist τ_or τ x y < r} ⊆ U := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hV_open, hxV, hV_sub, hV_comp⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hU₀_open (singleton_subset_iff.mpr hxU₀)
  by_cases hne : (frontier V).Nonempty
  · have hfr_comp : IsCompact (frontier V) :=
      hV_comp.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hcont : ContinuousOn (fun y : X ↦ nullDist τ_or τ x y) (frontier V) :=
      ((continuous_nullDist hτ).comp (Continuous.prodMk_right x)).continuousOn
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hfr_comp.exists_isMinOn hne hcont
    have hz₀_nmem : z₀ ∉ V := by
      have h1 := hz₀_mem; rw [hV_open.frontier_eq] at h1; exact h1.2
    have hxz₀ : x ≠ z₀ := fun h ↦ hz₀_nmem (h ▸ hxV (mem_singleton x))
    have hδ_pos : 0 < nullDist τ_or τ x z₀ :=
      lt_of_le_of_ne (by rw [nullDist_def]; exact ENNReal.toReal_nonneg)
        fun h ↦ hxz₀ (hdef x z₀ h.symm)
    refine ⟨nullDist τ_or τ x z₀, hδ_pos, fun q hq ↦ ?_⟩
    suffices hqV : q ∈ V from hU₀_sub (hV_sub (subset_closure hqV))
    by_contra hq_nmem
    have hxq : x ≠ q := fun h ↦ hq_nmem (h ▸ hxV (mem_singleton x))
    have hlow : ENNReal.ofReal (nullDist τ_or τ x z₀) ≤ nullEDist τ_or τ x q := by
      rw [nullEDist_eq_iInf_of_ne τ_or τ hxq]
      refine le_iInf fun β ↦ le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hβ ↦
        le_iInf fun ha ↦ le_iInf fun hb ↦ ?_
      let S : Set ℝ := Icc a b ∩ β ⁻¹' Vᶜ
      have hS_ne : S.Nonempty := ⟨b, right_mem_Icc.mpr hβ.lt.le, by simpa [hb] using hq_nmem⟩
      have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
        (hβ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hV_open.isClosed_compl)
        inter_subset_left
      let sStar : ℝ := sInf S
      have hsStar_mem : sStar ∈ S := hS_comp.sInf_mem hS_ne
      have hsStar_lt : a < sStar := lt_of_le_of_ne hsStar_mem.1.1 fun heq ↦
        hsStar_mem.2 (by simpa [← heq, ha] using hxV (mem_singleton x))
      have hsStar_fr : β sStar ∈ frontier V := by
        rw [hV_open.frontier_eq]
        refine ⟨?_, hsStar_mem.2⟩
        have : (𝓝[Ico a sStar] sStar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico hsStar_lt.ne]; exact ⟨hsStar_lt.le, le_rfl⟩)
        have htend : Tendsto β (𝓝[Ico a sStar] sStar) (𝓝 (β sStar)) :=
          (hβ.continuousOn sStar hsStar_mem.1).mono
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hsStar_mem.1.2))
        refine mem_closure_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        by_contra ht_nmem
        exact (csInf_le hS_comp.bddBelow
          ⟨⟨ht.1, ht.2.le.trans hsStar_mem.1.2⟩, ht_nmem⟩).not_gt ht.2
      have hmin : nullDist τ_or τ x z₀ ≤ nullDist τ_or τ x (β sStar) := hz₀_min hsStar_fr
      have h_ed_star : nullEDist τ_or τ x (β sStar) ≤ nullELength τ β a sStar :=
        nullEDist_le_nullELength (hβ.mono le_rfl hsStar_lt hsStar_mem.1.2) ha rfl
      have hlen_mono : nullELength τ β a sStar ≤ nullELength τ β a b := by
        rw [← nullELength_add_of_mem_Icc τ β hsStar_lt.le hsStar_mem.1.2]; exact le_self_add
      calc ENNReal.ofReal (nullDist τ_or τ x z₀)
          ≤ ENNReal.ofReal (nullDist τ_or τ x (β sStar)) := ENNReal.ofReal_le_ofReal hmin
        _ = nullEDist τ_or τ x (β sStar) := by
            rw [nullDist_def, ENNReal.ofReal_toReal (nullEDist_ne_top τ_or τ hτ x (β sStar))]
        _ ≤ nullELength τ β a sStar := h_ed_star
        _ ≤ nullELength τ β a b := hlen_mono
    have hlow_real : nullDist τ_or τ x z₀ ≤ nullDist τ_or τ x q := by
      have h1 := ENNReal.toReal_mono (nullEDist_ne_top τ_or τ hτ x q) hlow
      rwa [ENNReal.toReal_ofReal hδ_pos.le] at h1
    exact (mem_ofPred.mp hq).not_ge hlow_real
  · have hfr_empty : frontier V = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hcl_sub : closure V ⊆ V := by
      have hsub : closure V \ V = ∅ := by rwa [← hV_open.frontier_eq]
      exact sdiff_eq_empty.mp hsub
    have hclopen : IsClopen V := ⟨isClosed_of_closure_subset hcl_sub, hV_open⟩
    have hV_univ : V = univ := hclopen.eq_univ ⟨x, hxV (mem_singleton x)⟩
    refine ⟨1, zero_lt_one, fun q _ ↦ ?_⟩
    exact hU₀_sub (hV_sub (hV_univ ▸ subset_closure (mem_univ q)))

/-- Under definiteness of `nullDist`, convergence in `nullDist` implies convergence in the
manifold topology. -/
theorem tendsto_of_nullDist_tendsto_of_definite
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    (hdef : ∀ x y : X, nullDist τ_or τ x y = 0 → x = y)
    {α : Type*} {F : Filter α} {u : α → X} {x : X}
    (hu : Tendsto (fun a ↦ nullDist τ_or τ x (u a)) F (𝓝 0)) :
    Tendsto u F (𝓝 x) := by
  rw [_root_.tendsto_nhds]; intro U hU hxU
  obtain ⟨r, hr, hsub⟩ := exists_ball_subset_of_nullDist_definite hτ hdef (hU.mem_nhds hxU)
  filter_upwards [(Metric.tendsto_nhds.mp hu) r hr] with a ha
  have hnn : 0 ≤ nullDist τ_or τ x (u a) := by rw [nullDist_def]; exact ENNReal.toReal_nonneg
  exact hsub (show nullDist τ_or τ x (u a) < r by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using ha)

/-- Under definiteness of `nullDist`, a filter converges in the manifold topology iff it
converges in `nullDist`. -/
theorem tendsto_iff_nullDist_tendsto_of_definite
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    (hdef : ∀ x y : X, nullDist τ_or τ x y = 0 → x = y)
    {α : Type*} {F : Filter α} {u : α → X} {x : X} :
    Tendsto u F (𝓝 x) ↔ Tendsto (fun a ↦ nullDist τ_or τ x (u a)) F (𝓝 0) :=
  ⟨tendsto_nullDist_of_tendsto hτ, tendsto_of_nullDist_tendsto_of_definite hτ hdef⟩

end NullDistTopology

section NullDistSpaceSection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A copy of `X` carrying the Sormani--Vega null distance induced by `(τ_or, τ)`. -/
@[ext]
structure NullDistSpace {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) where
  /-- Construct a point of `NullDistSpace τ_or τ` from a point of `X`. -/
  toNullDist (τ_or) (τ) ::
  /-- The underlying point of `X`. -/
  ofNullDist : X

namespace NullDistSpace

variable {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
  {τ_or : TimeOrientation g} {τ : X → ℝ}

/-- The tautological equivalence `NullDistSpace τ_or τ ≃ X`. -/
@[expose] def equiv (τ_or : TimeOrientation g) (τ : X → ℝ) : NullDistSpace τ_or τ ≃ X where
  toFun := ofNullDist; invFun := toNullDist τ_or τ; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem ofNullDist_toNullDist (x : X) : (toNullDist τ_or τ x).ofNullDist = x := rfl

@[simp] theorem toNullDist_ofNullDist (x : NullDistSpace τ_or τ) :
    toNullDist τ_or τ x.ofNullDist = x := rfl

theorem ofNullDist_injective : Function.Injective (ofNullDist : NullDistSpace τ_or τ → X) :=
  (equiv τ_or τ).injective

@[simp] theorem ofNullDist_inj {x y : NullDistSpace τ_or τ} :
    x.ofNullDist = y.ofNullDist ↔ x = y := ofNullDist_injective.eq_iff

/-- The pseudometric space structure on `NullDistSpace τ_or τ` induced by a time function `τ`
on a preconnected finite-dimensional boundaryless manifold. -/
@[expose, instance_reducible]
def pseudoMetricSpace [FiniteDimensional ℝ E] [I.Boundaryless] [PreconnectedSpace X]
    (hτ : IsTimeFunction τ_or τ) : PseudoMetricSpace (NullDistSpace τ_or τ) :=
  let _ : PseudoEMetricSpace (NullDistSpace τ_or τ) :=
    { edist := fun x y ↦ nullEDist τ_or τ x.ofNullDist y.ofNullDist
      edist_self := fun x ↦ nullEDist_self τ_or τ x.ofNullDist
      edist_comm := fun x y ↦ nullEDist_comm τ_or τ x.ofNullDist y.ofNullDist
      edist_triangle := fun x y z ↦
        nullEDist_triangle τ_or τ x.ofNullDist y.ofNullDist z.ofNullDist }
  PseudoEMetricSpace.toPseudoMetricSpace fun x y ↦
    nullEDist_ne_top τ_or τ hτ x.ofNullDist y.ofNullDist

/-- The metric space structure on `NullDistSpace τ_or τ` induced by a locally anti-Lipschitz
time function `τ`. -/
@[expose, instance_reducible]
def metricSpace [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ) : MetricSpace (NullDistSpace τ_or τ) :=
  { toPseudoMetricSpace := pseudoMetricSpace hτ.isTimeFunction
    eq_of_dist_eq_zero := fun h0 ↦
      ofNullDist_injective ((nullDist_eq_zero_iff_of_isLocallyAntiLipschitz hτ _ _).mp h0) }

end NullDistSpace

theorem nullDistSpace_dist [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [PreconnectedSpace X] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (x y : NullDistSpace τ_or τ) :
    let _ := NullDistSpace.metricSpace hτ
    dist x y = nullDist τ_or τ x.ofNullDist y.ofNullDist := rfl

/-- **`[SoVe, Thm. 4.6]`**: for any locally anti-Lipschitz time function `τ`, `NullDistSpace τ_or τ`
with the null-distance metric topology is homeomorphic to `X`. -/
@[expose] def nullDistSpaceHomeomorph [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [PreconnectedSpace X] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ) :
    let _ := NullDistSpace.metricSpace hτ
    NullDistSpace τ_or τ ≃ₜ X := by
  dsimp only; let _ := NullDistSpace.metricSpace hτ
  exact
    { toEquiv := NullDistSpace.equiv τ_or τ
      continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦ by
        apply tendsto_of_nullDist_tendsto hτ
        dsimp only [NullDistSpace.equiv]
        have hcont : Continuous (fun y : NullDistSpace τ_or τ ↦ dist x y) :=
          continuous_const.dist continuous_id
        simpa only [Function.comp_def, nullDistSpace_dist hτ, dist_self,
          nullDist_self] using (hcont.continuousAt (x := x)).tendsto
      continuous_invFun := continuous_iff_continuousAt.mpr fun x ↦ by
        rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
        dsimp only [NullDistSpace.equiv]
        filter_upwards [eventually_nullDist_lt hτ.isTimeFunction x hε] with y hy
        simpa only [Function.comp_def, dist_comm, nullDistSpace_dist hτ,
          NullDistSpace.ofNullDist_toNullDist] using hy }

@[simp]
theorem coe_nullDistSpaceHomeomorph [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [PreconnectedSpace X] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ) :
    let _ := NullDistSpace.metricSpace hτ
    ⇑(nullDistSpaceHomeomorph hτ) = NullDistSpace.ofNullDist := rfl

end NullDistSpaceSection

/-! ### 2. Global Anti-Lipschitz Bounds and Completeness (`[AlBu, Thm. 1.6]`) -/

section GlobalAntiLipschitzCompleteness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Along any Lipschitz causal pair `p ≤ q`, an `h`-steep temporal function `τ` satisfies
`d_h(p, q) ≤ τ q - τ p`. -/
theorem dist_le_tau_sub_of_isHSteepTemporalFunction [I.Boundaryless] [T2Space X]
    [PreconnectedSpace X] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsHSteepTemporalFunction τ_or h τ) {p q : X} (hpq : LipCausalLe τ_or p q) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
    dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) ≤ τ q - τ p := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  rcases (lipCausalLe_iff τ_or p q).mp hpq with rfl | ⟨γ, a, b, hγ, ha, hb⟩; · simp
  let α : ℝ → WithMetric h := WithMetric.toWithMetric h ∘ γ
  obtain ⟨K, hlip⟩ := hγ.isLocalLipschitzCurveOn.lipschitzOnWith_withMetric h
  have hdist_le := dist_le_toReal_pathELength_of_lipschitzOnWith h hγ.lt.le hlip
  have hτ₁ : ContMDiff I 𝓘(ℝ, ℝ) 1 τ := hτ.isTemporalFunction.contMDiff.of_le (by simp)
  have hac := hγ.isLocalLipschitzCurveOn.absolutelyContinuousOnInterval_comp hγ.lt.le hτ₁
  have hint : IntegrableOn (deriv (τ ∘ γ)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.lt.le).mp hac.intervalIntegrable_deriv
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      ‖mfderiv 𝓘(ℝ, ℝ) I α t 1‖ₑ ≤ ENNReal.ofReal (deriv (τ ∘ γ) t) ∧ 0 ≤ deriv (τ ∘ γ) t := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        hγ.isLocalLipschitzCurveOn.ae_mdifferentiableAt_Icc,
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        (hγ.isLocalLipschitzCurveOn.ae_hasDerivAt_comp hτ₁),
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2] with t hmd hderiv ⟨_, hfc⟩
    have hnorm : ‖mfderiv 𝓘(ℝ, ℝ) I α t 1‖ₑ =
        ENNReal.ofReal (Real.sqrt (h.inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) := by
      have hm : mfderiv 𝓘(ℝ, ℝ) I α t 1 =
          mfderiv I I (WithMetric.toWithMetric h) (γ t) (curveVelocity I γ t) := by
        rw [mfderiv_comp t (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt hmd,
          ContinuousLinearMap.comp_apply, curveVelocity_apply]; rfl
      rw [← ofReal_norm, norm_eq_sqrt_real_inner, WithMetric.inner_def (g := h), hm]
      change ENNReal.ofReal (Real.sqrt (h.inner (γ t)
        (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric h (γ t))
          (mfderiv I I (WithMetric.toWithMetric h) (γ t) (curveVelocity I γ t)))
        (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric h (γ t))
          (mfderiv I I (WithMetric.toWithMetric h) (γ t) (curveVelocity I γ t))))) = _
      rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hsteep := ((isHSteepTemporalFunction_iff τ_or h τ).mp hτ).2 (γ t) (curveVelocity I γ t) hfc
    have hd' : deriv (τ ∘ γ) t = mvfderiv I τ (γ t) (curveVelocity I γ t) := hderiv.deriv
    rw [← hd'] at hsteep
    exact ⟨hnorm ▸ ENNReal.ofReal_le_ofReal hsteep, (Real.sqrt_nonneg _).trans hsteep⟩
  have hftc : ∫ t in Ioc a b, deriv (τ ∘ γ) t = τ q - τ p := by
    rw [← intervalIntegral.integral_of_le hγ.lt.le, hac.integral_deriv_eq_sub, Function.comp_apply,
      Function.comp_apply, ha, hb]
  have hnonneg : 0 ≤ τ q - τ p := hftc ▸ integral_nonneg_of_ae (hae.mono fun _ h ↦ h.2)
  have hpath_le : pathELength I α a b ≤ ENNReal.ofReal (τ q - τ p) := by
    rw [pathELength_eq_lintegral_mfderiv_Icc, ← restrict_Ioc_eq_restrict_Icc]
    refine (lintegral_mono_ae (hae.mono fun _ h ↦ h.1)).trans_eq ?_
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun _ h ↦ h.2), hftc]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpath_le
  rw [ENNReal.toReal_ofReal hnonneg] at hreal
  simpa only [α, Function.comp_apply, ha, hb] using hdist_le.trans hreal

/-- Extended global anti-Lipschitz lower bound on `nullEDist`. -/
theorem ofReal_mul_dist_le_nullEDist_of_global_antiLip [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    {c : ℝ} (hc : 0 ≤ c)
    (hanti :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      ∀ p q : X, LipCausalLe τ_or p q →
        c * dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) ≤ τ q - τ p)
    (x y : X) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
    ENNReal.ofReal (c * dist (WithMetric.toWithMetric h x) (WithMetric.toWithMetric h y)) ≤
      nullEDist τ_or τ x y := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  by_cases hxy : x = y; · subst hxy; simp
  rw [nullEDist_eq_iInf_of_ne τ_or τ hxy]
  refine le_iInf fun β ↦ le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hβ ↦
    le_iInf fun ha ↦ le_iInf fun hb ↦ ?_
  have hind : ENNReal.ofReal
      (c * dist (WithMetric.toWithMetric h (β a)) (WithMetric.toWithMetric h (β b))) ≤
      nullELength τ β a b := by
    refine hβ.induction_on (P := fun u v ↦
        ENNReal.ofReal
          (c * dist (WithMetric.toWithMetric h (β u)) (WithMetric.toWithMetric h (β v))) ≤
          nullELength τ β u v) ?_ ?_
    · rintro u v (hf | hp)
      · have hle := hanti (β u) (β v)
          ((lipCausalLe_iff τ_or _ _).mpr (Or.inr ⟨β, u, v, hf, rfl, rfl⟩))
        exact (ENNReal.ofReal_le_ofReal (hle.trans (le_abs_self _))).trans
          (ofReal_abs_sub_le_nullELength τ β hf.lt.le)
      · have hle := hanti (β v) (β u)
          ((lipCausalLe_iff τ_or _ _).mpr (Or.inr ⟨_, u, v, hp.reverse, by simp, by simp⟩))
        rw [dist_comm] at hle
        exact (ENNReal.ofReal_le_ofReal (hle.trans
          (by rw [abs_sub_comm]; exact le_abs_self _))).trans
          (ofReal_abs_sub_le_nullELength τ β hp.lt.le)
    · intro u v w huv hvw ih₁ ih₂
      have htri : c * dist (WithMetric.toWithMetric h (β u)) (WithMetric.toWithMetric h (β w)) ≤
          c * dist (WithMetric.toWithMetric h (β u)) (WithMetric.toWithMetric h (β v)) +
            c * dist (WithMetric.toWithMetric h (β v)) (WithMetric.toWithMetric h (β w)) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hc
      calc ENNReal.ofReal
            (c * dist (WithMetric.toWithMetric h (β u)) (WithMetric.toWithMetric h (β w)))
          ≤ ENNReal.ofReal
              (c * dist (WithMetric.toWithMetric h (β u)) (WithMetric.toWithMetric h (β v)) +
                c * dist (WithMetric.toWithMetric h (β v)) (WithMetric.toWithMetric h (β w))) :=
            ENNReal.ofReal_le_ofReal htri
        _ = ENNReal.ofReal
              (c * dist (WithMetric.toWithMetric h (β u)) (WithMetric.toWithMetric h (β v))) +
            ENNReal.ofReal
              (c * dist (WithMetric.toWithMetric h (β v)) (WithMetric.toWithMetric h (β w))) :=
            ENNReal.ofReal_add (mul_nonneg hc dist_nonneg) (mul_nonneg hc dist_nonneg)
        _ ≤ nullELength τ β u v + nullELength τ β v w := add_le_add ih₁ ih₂
        _ = nullELength τ β u w := nullELength_add_of_mem_Icc τ β huv.le hvw.le
  simpa only [ha, hb] using hind

/-- Global anti-Lipschitz lower bound on `nullDist`: if `c * d_h(p, q) ≤ τ q - τ p` for all
causal pairs `p ≤ q` (`0 ≤ c`), then `c * d_h(x, y) ≤ nullDist τ_or τ x y` for all `x, y`. -/
theorem mul_dist_le_nullDist_of_global_antiLip [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) {c : ℝ} (hc : 0 ≤ c)
    (hanti :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      ∀ p q : X, LipCausalLe τ_or p q →
        c * dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) ≤ τ q - τ p)
    (x y : X) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
    c * dist (WithMetric.toWithMetric h x) (WithMetric.toWithMetric h y) ≤ nullDist τ_or τ x y := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  have h1 := ENNReal.toReal_mono (nullEDist_ne_top τ_or τ hτ x y)
    (ofReal_mul_dist_le_nullEDist_of_global_antiLip hc hanti x y)
  rwa [ENNReal.toReal_ofReal (mul_nonneg hc dist_nonneg)] at h1

/-- Any `h`-steep temporal function is a time function. -/
theorem IsHSteepTemporalFunction.isTimeFunction [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsHSteepTemporalFunction τ_or h τ) : IsTimeFunction τ_or τ := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  refine (isTimeFunction_iff τ_or τ).mpr
    ⟨hτ.isTemporalFunction.contMDiff.continuous, fun p q hpq hne ↦ ?_⟩
  have hd : 0 < dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) :=
    dist_pos.mpr fun heq ↦ hne (WithMetric.toWithMetric_injective h heq)
  linarith [dist_le_tau_sub_of_isHSteepTemporalFunction hτ hpq]

/-- A globally anti-Lipschitz time function (`c > 0`) is locally anti-Lipschitz. -/
theorem isLocallyAntiLipschitzTimeFunction_of_global_antiLip [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) {c : ℝ} (hc : 0 < c)
    (hanti :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      ∀ p q : X, LipCausalLe τ_or p q →
        c * dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) ≤ τ q - τ p) :
    IsLocallyAntiLipschitzTimeFunction τ_or h τ := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  refine (isLocallyAntiLipschitzTimeFunction_iff τ_or h τ).mpr
    ⟨hτ, fun _ ↦ ⟨univ, Filter.univ_mem, max 1 c⁻¹, le_max_left _ _, fun p _ q _ hpq ↦ ?_⟩⟩
  have h1 : 1 / max 1 c⁻¹ ≤ c := by
    rw [one_div]; exact inv_le_of_inv_le₀ hc (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_right h1 dist_nonneg).trans (hanti p q hpq)

/-- Every `h`-steep temporal function is locally anti-Lipschitz. -/
theorem isLocallyAntiLipschitzTimeFunction_of_isHSteepTemporalFunction
    [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsHSteepTemporalFunction τ_or h τ) : IsLocallyAntiLipschitzTimeFunction τ_or h τ :=
  isLocallyAntiLipschitzTimeFunction_of_global_antiLip hτ.isTimeFunction zero_lt_one
    fun p q hpq ↦ by simpa only [one_mul] using dist_le_tau_sub_of_isHSteepTemporalFunction hτ hpq

/-- Under global anti-Lipschitzness (`c > 0`), any `nullDist`-Cauchy sequence is Cauchy in
`WithMetric h`. -/
theorem cauchySeq_withMetric_of_cauchy_nullDist [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) {c : ℝ} (hc : 0 < c)
    (hanti :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      ∀ p q : X, LipCausalLe τ_or p q →
        c * dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) ≤ τ q - τ p)
    {u : ℕ → X} (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, nullDist τ_or τ (u m) (u n) < ε) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
    CauchySeq (fun n ↦ WithMetric.toWithMetric h (u n)) := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := hu (c * ε) (mul_pos hc hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hle := mul_dist_le_nullDist_of_global_antiLip hτ hc.le hanti (u m) (u n)
  have hlt := hN m hm n hn; nlinarith

/-- **`[AlBu, Thm. 1.6]` (sequence form)**: if `(WithMetric h)` is complete and `τ` is globally
anti-Lipschitz with constant `c > 0`, every `nullDist`-Cauchy sequence converges in `X` and in
`nullDist`. -/
theorem exists_tendsto_nullDist_of_global_antiLip [I.Boundaryless] [T2Space X]
    [PreconnectedSpace X] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hcomp :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      CompleteSpace (WithMetric h))
    (hτ : IsTimeFunction τ_or τ) {c : ℝ} (hc : 0 < c)
    (hanti :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      ∀ p q : X, LipCausalLe τ_or p q →
        c * dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) ≤ τ q - τ p)
    {u : ℕ → X} (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, nullDist τ_or τ (u m) (u n) < ε) :
    ∃ p : X, Tendsto u atTop (𝓝 p) ∧ Tendsto (fun n ↦ nullDist τ_or τ p (u n)) atTop (𝓝 0) := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  have : CompleteSpace (WithMetric h) := hcomp
  obtain ⟨pw, hpw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_withMetric_of_cauchy_nullDist hτ hc hanti hu)
  have hu_tend : Tendsto u atTop (𝓝 pw.ofWithMetric) := by
    simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
      (WithMetric.continuous_ofWithMetric (g := h)).continuousAt.tendsto.comp hpw
  exact ⟨pw.ofWithMetric, hu_tend, tendsto_nullDist_of_tendsto hτ hu_tend⟩

/-- **`[AlBu, Thm. 1.6]`**: if `(WithMetric h)` is complete and `τ` is globally anti-Lipschitz with
constant `c > 0`, then `NullDistSpace τ_or τ` is a complete metric space. -/
theorem completeSpace_nullDistSpace_of_global_antiLip [I.Boundaryless] [T2Space X]
    [PreconnectedSpace X] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hcomp :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      CompleteSpace (WithMetric h))
    (hτ : IsTimeFunction τ_or τ) {c : ℝ} (hc : 0 < c)
    (hanti :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      ∀ p q : X, LipCausalLe τ_or p q →
        c * dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) ≤ τ q - τ p) :
    let hlat := isLocallyAntiLipschitzTimeFunction_of_global_antiLip hτ hc hanti
    let _ := NullDistSpace.metricSpace hlat
    CompleteSpace (NullDistSpace τ_or τ) := by
  intro hlat _
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      nullDist τ_or τ (u m).ofNullDist (u n).ofNullDist < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa only [nullDistSpace_dist hlat] using hN m hm n hn⟩
  obtain ⟨p, -, hp_null⟩ := exists_tendsto_nullDist_of_global_antiLip hcomp hτ hc hanti hu'
  refine ⟨NullDistSpace.toNullDist τ_or τ p, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_null ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ nullDist τ_or τ p (u n).ofNullDist := by
    rw [nullDist_def]; exact ENNReal.toReal_nonneg
  simpa only [dist_comm (u n), nullDistSpace_dist hlat, NullDistSpace.ofNullDist_toNullDist,
    Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hN n hn

/-- **`[BuGH, Thm. 1.1 / Sec. 4]`**: if `(WithMetric h)` is complete and `τ` is an `h`-steep
temporal function, then `NullDistSpace τ_or τ` is a complete metric space. -/
theorem completeSpace_nullDistSpace_of_isHSteepTemporalFunction [I.Boundaryless] [T2Space X]
    [PreconnectedSpace X] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hcomp :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      CompleteSpace (WithMetric h))
    (hτ : IsHSteepTemporalFunction τ_or h τ) :
    let hlat := isLocallyAntiLipschitzTimeFunction_of_isHSteepTemporalFunction hτ
    let _ := NullDistSpace.metricSpace hlat
    CompleteSpace (NullDistSpace τ_or τ) :=
  completeSpace_nullDistSpace_of_global_antiLip hcomp hτ.isTimeFunction zero_lt_one
    fun p q hpq ↦ by simpa only [one_mul] using dist_le_tau_sub_of_isHSteepTemporalFunction hτ hpq

end GlobalAntiLipschitzCompleteness

/-! ### 3. Complete `h`-Steep Temporal Witnesses on Product Spacetimes -/

section ProductWitnesses

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_prod_snd (p : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    mvfderiv (I.prod 𝓘(ℝ, ℝ)) (Prod.snd : M × ℝ → ℝ) p v =
      NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_snd,
    tangentSpaceProdEquiv_apply]
  rfl

/-- The coordinate projection `τ(x, t) = t` on a Lorentzian product spacetime
`(M × ℝ, g_M ⊕ (-dt²), ∂_t)` is a smooth temporal function. -/
theorem isTemporalFunction_lorentzProd_snd
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    IsTemporalFunction (lorentzProdTimeOrientation g_M) (Prod.snd : M × ℝ → ℝ) := by
  refine (isTemporalFunction_iff _ _).mpr ⟨contMDiff_snd, fun p ↦ ?_⟩
  have heq : -lorentzGrad (lorentzProdMetric g_M) Prod.snd p =
      lorentzProdTimeOrientation g_M p := by
    rw [← neg_neg (lorentzProdTimeOrientation g_M p)]
    congr 1
    refine ((eq_lorentzGrad_iff (lorentzProdMetric g_M) Prod.snd p
      (-lorentzProdTimeOrientation g_M p)).mpr fun v ↦ ?_).symm
    rw [map_neg, neg_apply, lorentzProdMetric_timeOrientation_apply, neg_neg, mvfderiv_prod_snd]
  rw [heq]; exact (lorentzProdTimeOrientation g_M).isFutureTimelikeVector_self p

private theorem temporalLapse_lorentzProd_snd
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : M × ℝ) :
    temporalLapse (lorentzProdMetric g_M) Prod.snd p = 1 := by
  have heq : lorentzGrad (lorentzProdMetric g_M) Prod.snd p =
      -lorentzProdTimeOrientation g_M p := by
    refine ((eq_lorentzGrad_iff (lorentzProdMetric g_M) Prod.snd p
      (-lorentzProdTimeOrientation g_M p)).mpr fun v ↦ ?_).symm
    rw [map_neg, neg_apply, lorentzProdMetric_timeOrientation_apply, neg_neg, mvfderiv_prod_snd]
  have h1 : lorentzProdMetric g_M p (-lorentzProdTimeOrientation g_M p)
      (-lorentzProdTimeOrientation g_M p) = -1 := by
    rw [lorentzProdMetric_apply, map_neg, tangentSpaceProdEquiv_lorentzProdTimeOrientation,
      Prod.fst_neg, Prod.snd_neg]
    simp
  rw [temporalLapse_def, heq, h1]; norm_num

/-- The Wick metric of `τ(x, t) = t` on `(M × ℝ, g_M ⊕ (-dt²), ∂_t)` is the Riemannian product
metric `g_M ⊕ dt²`. -/
theorem wickMetric_lorentzProd_snd_inner
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    (wickMetric (isLorentzianMetric_lorentzProdMetric g_M)
        (isTemporalFunction_lorentzProd_snd g_M)).inner p v w =
      g_M.inner p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 +
        NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 := by
  rw [wickMetric_inner, temporalLapse_lorentzProd_snd, lorentzProdMetric_apply,
    mvfderiv_prod_snd, mvfderiv_prod_snd]
  ring

private theorem dist_map_le_mul_of_inner_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [T2Space M] [PreconnectedSpace M] [T2Space N] [PreconnectedSpace N]
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    {f : M → N} (hf : ContMDiff I J 1 f) {K : ℝ} (hK : 0 < K)
    (hinner : ∀ (x : M) (v : TangentSpace I x),
      g₂.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ K ^ 2 * g₁.inner x v v)
    (p q : M) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric g₁)
    let _ := MetricSpace.ofRiemannianMetric J (WithMetric g₂)
    dist (WithMetric.toWithMetric g₂ (f p)) (WithMetric.toWithMetric g₂ (f q)) ≤
      K * dist (WithMetric.toWithMetric g₁ p) (WithMetric.toWithMetric g₁ q) := by
  dsimp only
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric g₁)
  let _ := MetricSpace.ofRiemannianMetric J (WithMetric g₂)
  rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist J,
    IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]
  have hed : riemannianEDist J (WithMetric.toWithMetric g₂ (f p))
      (WithMetric.toWithMetric g₂ (f q)) ≤
      ENNReal.ofReal K *
        riemannianEDist I (WithMetric.toWithMetric g₁ p) (WithMetric.toWithMetric g₁ q) := by
    have hK_ne : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK).ne'
    calc riemannianEDist J (WithMetric.toWithMetric g₂ (f p)) (WithMetric.toWithMetric g₂ (f q))
        = ENNReal.ofReal K * (riemannianEDist J (WithMetric.toWithMetric g₂ (f p))
            (WithMetric.toWithMetric g₂ (f q)) / ENNReal.ofReal K) :=
          (ENNReal.mul_div_cancel hK_ne ENNReal.ofReal_ne_top).symm
      _ ≤ ENNReal.ofReal K * riemannianEDist I (WithMetric.toWithMetric g₁ p)
            (WithMetric.toWithMetric g₁ q) := by
          refine mul_le_mul_of_nonneg_left
            (le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_) (by positivity)
          refine ENNReal.div_le_of_le_mul' ?_
          let γ₂ : ℝ → WithMetric g₂ :=
            WithMetric.toWithMetric g₂ ∘ f ∘ WithMetric.ofWithMetric ∘ γ
          have hγ₂_sm : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ₂ (Icc 0 1) :=
            ((WithMetric.contMDiff_toWithMetric (k := 1)).comp
              (hf.comp (WithMetric.contMDiff_ofWithMetric (k := 1)))).comp_contMDiffOn hγ
          refine (riemannianEDist_le_pathELength hγ₂_sm
            (by change WithMetric.toWithMetric g₂ (f (γ 0).ofWithMetric) = _; rw [hγ0])
            (by change WithMetric.toWithMetric g₂ (f (γ 1).ofWithMetric) = _; rw [hγ1])
            zero_le_one).trans ?_
          rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
            ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
          have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
            (hγ.mdifferentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).mdifferentiableAt
              (Icc_mem_nhds ht.1 ht.2)
          have hmd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ₂ t :=
            ((WithMetric.contMDiff_toWithMetric (k := 1)).mdifferentiable one_ne_zero _).comp t
              ((hf.mdifferentiable one_ne_zero _).comp t
                ((WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt.comp t hmd))
          set v : TangentSpace I (γ t) := curveVelocity I γ t
          set v₀ : TangentSpace I (γ t).ofWithMetric :=
            mfderiv I I WithMetric.ofWithMetric (γ t) v
          have hv₂ : mfderiv J J WithMetric.ofWithMetric (γ₂ t) (curveVelocity J γ₂ t) =
              mfderiv I J f (γ t).ofWithMetric v₀ := by
            have h1 := mfderiv_comp t
              (WithMetric.hasMFDerivAt_ofWithMetric (γ₂ t)).mdifferentiableAt hmd₂
            have h2 := mfderiv_comp t (hf.mdifferentiable one_ne_zero _)
              ((WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt.comp t hmd)
            have h3 := mfderiv_comp t
              (WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt hmd
            have hfun :
                (mfderiv J J WithMetric.ofWithMetric (γ₂ t)).comp (mfderiv 𝓘(ℝ, ℝ) J γ₂ t) 1 =
                ((mfderiv I J f (γ t).ofWithMetric).comp
                  ((mfderiv I I WithMetric.ofWithMetric (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t))) 1 :=
              DFunLike.congr_fun (h1.symm.trans (h2.trans (by rw [h3]; rfl))) 1
            rw [curveVelocity_apply (I := J)]; dsimp only [v₀, v]; rw [curveVelocity_apply (I := I)]
            exact hfun
          have hn₂ : ‖mfderiv 𝓘(ℝ, ℝ) J γ₂ t 1‖ₑ = ENNReal.ofReal ‖curveVelocity J γ₂ t‖ :=
            (congrArg (‖·‖ₑ) (curveVelocity_apply (I := J)).symm).trans (ofReal_norm _).symm
          have hn₁ : ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ = ENNReal.ofReal ‖v‖ :=
            (congrArg (‖·‖ₑ) (curveVelocity_apply (I := I)).symm).trans (ofReal_norm _).symm
          rw [hn₂, hn₁, ← ENNReal.ofReal_mul hK.le]
          refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ (mul_nonneg hK.le (norm_nonneg _)))
          rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            WithMetric.inner_def (g := g₂), WithMetric.inner_def (g := g₁), hv₂]
          exact hinner (γ t).ofWithMetric v₀
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (riemannianEDist_ne_top I _ _)) hed
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at hreal

private theorem completeSpace_withMetric_rescale_const [T2Space M] [PreconnectedSpace M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric g₀)
      CompleteSpace (WithMetric g₀))
    {c : ℝ} (hc : 0 < c) :
    let g_R := g₀.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    CompleteSpace (WithMetric g_R) := by
  intro g_R _
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric g₀)
  have : CompleteSpace (WithMetric g₀) := hcomp
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let K : ℝ := (Real.sqrt c)⁻¹; have hK : 0 < K := inv_pos.mpr (Real.sqrt_pos.mpr hc)
  have hdist_le := dist_map_le_mul_of_inner_le g_R g₀ (f := id) contMDiff_id hK fun x v ↦ by
    rw [mfderiv_id, ContinuousLinearMap.id_apply, Bundle.ContMDiffRiemannianMetric.rescale_inner,
      show K ^ 2 = c⁻¹ by dsimp [K]; rw [inv_pow, Real.sq_sqrt hc.le]]
    have hne : c ≠ 0 := hc.ne'; field_simp [hne]; rfl
  have hcau₀ : CauchySeq (fun n ↦ WithMetric.toWithMetric g₀ (u n).ofWithMetric) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / K) (div_pos hε hK)
      refine ⟨N, fun m hm n hn ↦ (hdist_le (u m).ofWithMetric (u n).ofWithMetric).trans_lt ?_⟩
      simpa [mul_div_cancel₀ _ hK.ne'] using mul_lt_mul_of_pos_left (hN m hm n hn) hK
  obtain ⟨pw, hpw⟩ := cauchySeq_tendsto_of_complete hcau₀
  exact ⟨WithMetric.toWithMetric g_R pw.ofWithMetric, by
    simpa only [Function.comp_def, WithMetric.toWithMetric_ofWithMetric] using
      (WithMetric.continuous_toWithMetric (g := g_R)).continuousAt.tendsto.comp
        (by simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
          (WithMetric.continuous_ofWithMetric (g := g₀)).continuousAt.tendsto.comp hpw)⟩

/-- If `(M, g_M)` is complete, then the Wick metric `g_M ⊕ dt²` on `M × ℝ` is complete. -/
theorem completeSpace_withMetric_wickMetric_lorentzProd
    [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
      CompleteSpace (WithMetric g_M)) :
    let g_W := wickMetric (isLorentzianMetric_lorentzProdMetric g_M)
      (isTemporalFunction_lorentzProd_snd g_M)
    let _ := MetricSpace.ofRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (WithMetric g_W)
    CompleteSpace (WithMetric g_W) := by
  intro g_W _
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
  have : CompleteSpace (WithMetric g_M) := hcomp
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hdist_fst := dist_map_le_mul_of_inner_le g_W g_M (f := Prod.fst)
    (contMDiff_fst.of_le le_top) zero_lt_one fun p v ↦ by
      rw [one_pow, one_mul, mfderiv_fst, wickMetric_lorentzProd_snd_inner,
        tangentSpaceProdEquiv_apply]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
  have hdist_snd (p q : M × ℝ) :
      |(p.2 : ℝ) - q.2| ≤ dist (WithMetric.toWithMetric g_W p) (WithMetric.toWithMetric g_W q) := by
    have hbound (x : WithMetric g_W) (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x) :
        ‖mvfderiv (I.prod 𝓘(ℝ, ℝ)) (Prod.snd ∘ WithMetric.ofWithMetric) x v‖ₑ ≤
          (1 : ℝ≥0) * ‖v‖ₑ := by
      rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, ENNReal.coe_one, one_mul,
        Real.eNorm_eq_ofReal_abs, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal
        ((abs_mvfderiv_le_wick_norm (isLorentzianMetric_lorentzProdMetric g_M)
          (isTemporalFunction_lorentzProd_snd g_M) x.ofWithMetric _).trans_eq ?_)
      rw [norm_eq_sqrt_real_inner, WithMetric.inner_def (g := g_W) x v v]
    have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist
      ((contMDiff_snd.of_le le_top).comp (WithMetric.contMDiff_ofWithMetric (k := 1)))
      one_ne_zero hbound (WithMetric.toWithMetric g_W p) (WithMetric.toWithMetric g_W q)
    rw [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := I.prod 𝓘(ℝ, ℝ)),
      edist_dist, edist_dist, Real.dist_eq] at hed
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal dist_nonneg,
      Function.comp_apply, WithMetric.ofWithMetric_toWithMetric] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  have hcau_M : CauchySeq (fun n ↦ WithMetric.toWithMetric g_M (u n).ofWithMetric.1) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ by
        have h1 : 1 * dist (u m) (u n) < ε := by simpa only [one_mul] using hN m hm n hn
        exact (hdist_fst (u m).ofWithMetric (u n).ofWithMetric).trans_lt h1⟩
  have hcau_R : CauchySeq (fun n ↦ (u n).ofWithMetric.2) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ by
        rw [Real.dist_eq]
        exact (hdist_snd (u m).ofWithMetric (u n).ofWithMetric).trans_lt (hN m hm n hn)⟩
  obtain ⟨x_w, hx_w⟩ := cauchySeq_tendsto_of_complete hcau_M
  obtain ⟨t₀, ht₀⟩ := cauchySeq_tendsto_of_complete hcau_R
  have hx_M : Tendsto (fun n ↦ (u n).ofWithMetric.1) atTop (𝓝 x_w.ofWithMetric) := by
    simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
      (WithMetric.continuous_ofWithMetric (g := g_M)).continuousAt.tendsto.comp hx_w
  refine ⟨WithMetric.toWithMetric g_W (x_w.ofWithMetric, t₀), ?_⟩
  have hprod : Tendsto (fun n ↦ (u n).ofWithMetric) atTop (𝓝 (x_w.ofWithMetric, t₀)) := by
    simpa only [Prod.mk.eta] using hx_M.prodMk_nhds ht₀
  simpa only [Function.comp_def, WithMetric.toWithMetric_ofWithMetric] using
    (WithMetric.continuous_toWithMetric (g := g_W)).continuousAt.tendsto.comp hprod

/-- The rescaled product Riemannian metric `(1 / 2) • (g_M ⊕ dt²)` for which `τ(x, t) = t` is
`h`-steep. -/
@[expose] def lorentzProdSteepRiemannian
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ (E × ℝ)
      (fun p : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :=
  (wickMetric (isLorentzianMetric_lorentzProdMetric g_M)
    (isTemporalFunction_lorentzProd_snd g_M)).rescale
    (fun _ ↦ (1 / 2 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)

/-- **`[BuGH, Defn. 4.1]`**: on a Lorentzian product spacetime `(M × ℝ, g_M ⊕ (-dt²), ∂_t)`,
`τ(x, t) = t` is an `h`-steep temporal function with respect to `lorentzProdSteepRiemannian g_M`. -/
theorem lorentzProd_snd_isHSteepTemporalFunction
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    IsHSteepTemporalFunction (lorentzProdTimeOrientation g_M) (lorentzProdSteepRiemannian g_M)
      (Prod.snd : M × ℝ → ℝ) := by
  refine (isHSteepTemporalFunction_iff_sq (isLorentzianMetric_lorentzProdMetric g_M)
    (lorentzProdTimeOrientation g_M) (lorentzProdSteepRiemannian g_M) Prod.snd).mpr
    ⟨isTemporalFunction_lorentzProd_snd g_M, fun p v hv ↦ ?_⟩
  obtain ⟨hle, _⟩ := (isFutureCausalVector_lorentzProd_iff g_M p v).mp hv
  rw [lorentzProdSteepRiemannian, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    wickMetric_lorentzProd_snd_inner, mvfderiv_prod_snd]
  nlinarith

/-- **Positive witness on complete Lorentzian product spacetimes**: `M × ℝ` admits a complete
Riemannian metric `h` and an `h`-steep temporal function `τ(x, t) = t` whose `NullDistSpace` is
a complete metric space. -/
theorem lorentzProd_exists_complete_isHSteepTemporalFunction
    [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
      CompleteSpace (WithMetric g_M)) :
    ∃ (h : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ (E × ℝ)
        (fun p : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ, ℝ)) p)),
      (let _ := MetricSpace.ofRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (WithMetric h)
      CompleteSpace (WithMetric h)) ∧
      IsHSteepTemporalFunction (lorentzProdTimeOrientation g_M) h (Prod.snd : M × ℝ → ℝ) :=
  ⟨lorentzProdSteepRiemannian g_M,
    completeSpace_withMetric_rescale_const _
      (completeSpace_withMetric_wickMetric_lorentzProd g_M hcomp) (by norm_num),
    lorentzProd_snd_isHSteepTemporalFunction g_M⟩

/-- **Positive witness on `2`-dimensional Minkowski space**: `(ℝ × ℝ, dx² - dt², ∂_t)` admits a
complete Riemannian metric `h` and an `h`-steep temporal function `τ(x, t) = 2 * t` whose
`NullDistSpace` is a complete metric space. -/
theorem minkowski_exists_complete_isHSteepTemporalFunction :
    ∃ (h : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
      (τ : ℝ × ℝ → ℝ),
      (let _ := MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ) (WithMetric h)
      CompleteSpace (WithMetric h)) ∧
      IsHSteepTemporalFunction minkowskiTimeOrientation2 h τ := by
  obtain ⟨hτ, -, hwick⟩ := minkowski_snd_steepTemporal_and_wickMetric
  let g_W := wickMetric isLorentzianMetric_minkowskiMetric2 hτ.isTemporalFunction
  let _ := MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ) (WithMetric g_W)
  have hcomp : CompleteSpace (WithMetric g_W) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hcoord (pr : ℝ × ℝ →L[ℝ] ℝ)
        (hbd : ∀ (x : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
          |pr (NormedSpace.fromTangentSpace x v)| ≤ Real.sqrt (g_W.inner x v v)) (p q : ℝ × ℝ) :
        |pr p - pr q| ≤ dist (WithMetric.toWithMetric g_W p) (WithMetric.toWithMetric g_W q) := by
      have hbound (x : WithMetric g_W) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
          ‖mvfderiv 𝓘(ℝ, ℝ × ℝ) (pr ∘ WithMetric.ofWithMetric) x v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := by
        rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, ENNReal.coe_one, one_mul,
          Real.eNorm_eq_ofReal_abs, ← ofReal_norm, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        refine ENNReal.ofReal_le_ofReal ((hbd x.ofWithMetric _).trans_eq ?_)
        rw [norm_eq_sqrt_real_inner, WithMetric.inner_def (g := g_W) x v v]; rfl
      have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist
        ((pr.contDiff.contMDiff.of_le le_top).comp (WithMetric.contMDiff_ofWithMetric (k := 1)))
        one_ne_zero hbound (WithMetric.toWithMetric g_W p) (WithMetric.toWithMetric g_W q)
      rw [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ × ℝ)),
        edist_dist, edist_dist, Real.dist_eq] at hed
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal dist_nonneg] at hle
    have h1 (p q : ℝ × ℝ) : |p.1 - q.1| ≤
        dist (WithMetric.toWithMetric g_W p) (WithMetric.toWithMetric g_W q) :=
      hcoord (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun x v ↦ by
        change |(v : ℝ × ℝ).1| ≤ _; rw [hwick, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v : ℝ × ℝ).2])) p q
    have h2 (p q : ℝ × ℝ) : |p.2 - q.2| ≤
        dist (WithMetric.toWithMetric g_W p) (WithMetric.toWithMetric g_W q) :=
      hcoord (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun x v ↦ by
        change |(v : ℝ × ℝ).2| ≤ _; rw [hwick, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v : ℝ × ℝ).1])) p q
    obtain ⟨L₁, hL₁⟩ := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ (Real.dist_eq _ _).symm ▸
        (h1 (u m).ofWithMetric (u n).ofWithMetric).trans_lt (hN m hm n hn)⟩
    obtain ⟨L₂, hL₂⟩ := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ (Real.dist_eq _ _).symm ▸
        (h2 (u m).ofWithMetric (u n).ofWithMetric).trans_lt (hN m hm n hn)⟩
    refine ⟨WithMetric.toWithMetric g_W (L₁, L₂), ?_⟩
    simpa only [Function.comp_def, WithMetric.toWithMetric_ofWithMetric] using
      (WithMetric.continuous_toWithMetric (g := g_W)).continuousAt.tendsto.comp
        (by simpa only [Prod.mk.eta] using hL₁.prodMk_nhds hL₂)
  let τ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.2
  have hgrad (x : ℝ × ℝ) : (lorentzGrad minkowskiMetric2 τ x : ℝ × ℝ) = (0, -2) := by
    let u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := ((0 : ℝ), (-2 : ℝ))
    refine ((eq_lorentzGrad_iff minkowskiMetric2 τ x u).mpr fun w ↦ ?_).symm
    have hd : fderiv ℝ τ x = (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul 2).fderiv
    rw [minkowskiMetric2_apply, mvfderiv_eq_fderiv, hd]
    change (0 : ℝ) * (w : ℝ × ℝ).1 - (-2 : ℝ) * (w : ℝ × ℝ).2 = 2 * (w : ℝ × ℝ).2; ring
  have hτ_temp : IsTemporalFunction minkowskiTimeOrientation2 τ := by
    refine (isTemporalFunction_iff _ _).mpr
      ⟨(contDiff_const.mul contDiff_snd).contMDiff, fun x ↦ ?_⟩
    rw [isFutureTimelikeVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply]
    have h1 : (-lorentzGrad minkowskiMetric2 τ x : ℝ × ℝ).1 = 0 := by
      change -(lorentzGrad minkowskiMetric2 τ x : ℝ × ℝ).1 = 0; rw [hgrad]; norm_num
    have h2 : (-lorentzGrad minkowskiMetric2 τ x : ℝ × ℝ).2 = 2 := by
      change -(lorentzGrad minkowskiMetric2 τ x : ℝ × ℝ).2 = 2; rw [hgrad]; norm_num
    rw [h1, h2]; constructor <;> norm_num
  refine ⟨g_W, τ, hcomp,
    (isHSteepTemporalFunction_iff_sq isLorentzianMetric_minkowskiMetric2
      minkowskiTimeOrientation2 g_W τ).mpr ⟨hτ_temp, fun x v hv ↦ ?_⟩⟩
  rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
    minkowskiTimeOrientation2_apply] at hv
  have hd : mvfderiv 𝓘(ℝ, ℝ × ℝ) τ x v = 2 * (v : ℝ × ℝ).2 := by
    have hf : fderiv ℝ τ x = (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul 2).fderiv
    rw [mvfderiv_eq_fderiv, hf]; rfl
  rw [hwick, hd]; nlinarith [hv.1, hv.2]

end ProductWitnesses

end TauCeti.Manifold

end

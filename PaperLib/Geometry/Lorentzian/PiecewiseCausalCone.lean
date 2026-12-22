/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Chronology
public import PaperLib.Geometry.Lorentzian.NullDistance

import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Chartwise Lorentzian Cone Bounds and Piecewise Causal Decomposition

Chart-coordinate causal cone inequalities and wrong-way excursion decomposition for locally
Lipschitz piecewise causal curves on smooth Lorentzian manifolds, proved under standard Lean
axioms.

## Main declarations

* `Manifold.exists_nhds_chart_cone_bounds`: local chart neighborhood around `x₀` on which every
  future-pointing causal tangent vector satisfies uniform `g_R`-speed lower bounds against the
  reference timelike inner product and uniform `(1 + ε)` spatial-cone bounds in the tangent
  trivialization at `x₀`.
* `Manifold.isLocalLipschitzCurveOn_absCont_extChartAt`: absolute continuity in `extChartAt I x₀`
  of any locally Lipschitz curve contained in `(chartAt H x₀).source`.
* `Manifold.chart_cone_integral_bound`: integrated version of `exists_nhds_chart_cone_bounds` for
  unit-`g_R`-speed locally Lipschitz future-pointing causal segments inside a chart neighborhood.
* `Manifold.exists_nhds_extChartAt_lip_withMetric`: local Lipschitz control of
  `extChartAt I x₀` with respect to `WithMetric g_R`.
* `Manifold.piecewise_cone_decomposition`: decomposition of the chart displacement of a unit-speed
  locally Lipschitz piecewise causal curve into a past-cone component `Δ_R` and a wrong-way
  future component `Δ_W` controlled linearly by the null-length excess
  `nullLength τ δ s₁ s₂ + (τ (δ s₂) - τ (δ s₁))`.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

section PiecewiseConeBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

omit [FiniteDimensional ℝ E] in
private theorem inCoordinates_timeField_timelike
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g) (x₀ : X) :
    let e := trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
    let T₀ : E := e.continuousLinearMapAt ℝ x₀ (τ_or x₀)
    g.inCoordinates x₀ x₀ T₀ T₀ < 0 := by
  intro e T₀
  have hx₀_src : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hx₀_base : x₀ ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hx₀_src
  rw [g.inCoordinates_apply x₀ hx₀_base T₀ T₀, ← Trivialization.symmL_apply (R := ℝ) e hx₀_base,
    Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hx₀_base]
  exact τ_or.timelike x₀

private theorem inCoordinates_nonneg_of_ortho_timelike {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (x₀ : X) {T₀ u : E} (hT : g.inCoordinates x₀ x₀ T₀ T₀ < 0)
    (hu : g.inCoordinates x₀ x₀ T₀ u = 0) : 0 ≤ g.inCoordinates x₀ x₀ u u := by
  let e := trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
  have hx₀_base : x₀ ∈ e.baseSet :=
    TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀
  rw [g.inCoordinates_apply x₀ hx₀_base] at hT hu ⊢
  exact hg.nonneg_of_ortho_timelike hT hu

private theorem inCoordinates_pos_of_ortho_timelike {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (x₀ : X) {T₀ u : E} (hT : g.inCoordinates x₀ x₀ T₀ T₀ < 0)
    (hu : g.inCoordinates x₀ x₀ T₀ u = 0) (hu0 : u ≠ 0) : 0 < g.inCoordinates x₀ x₀ u u := by
  let e := trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
  have hx₀_base : x₀ ∈ e.baseSet :=
    TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀
  rw [g.inCoordinates_apply x₀ hx₀_base] at hT hu ⊢
  have hne : e.symm x₀ u ≠ 0 := fun h ↦ hu0 <| by
    rw [← Trivialization.symmL_apply (R := ℝ) e hx₀_base] at h
    have h1 := congrArg (e.continuousLinearMapAt ℝ x₀) h
    rwa [Trivialization.continuousLinearMapAt_symmL (R := ℝ) e hx₀_base, map_zero] at h1
  exact hg.pos_of_ortho_timelike hT hu hne

private theorem ortho_cs_sq {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) (x₀ : X) {T₀ u w : E}
    (hT : g.inCoordinates x₀ x₀ T₀ T₀ < 0) (hu : g.inCoordinates x₀ x₀ T₀ u = 0)
    (hw : g.inCoordinates x₀ x₀ T₀ w = 0) :
    g.inCoordinates x₀ x₀ u w ^ 2 ≤ g.inCoordinates x₀ x₀ u u * g.inCoordinates x₀ x₀ w w := by
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
  have hx₀_base : x₀ ∈ (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀).baseSet :=
    TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀
  by_cases hu0 : u = 0; · subst hu0; simp
  have huu : 0 < gE u u := inCoordinates_pos_of_ortho_timelike hg x₀ hT hu hu0
  set t : ℝ := -gE u w / gE u u
  have hperp : gE T₀ (t • u + w) = 0 := by
    simp only [gE, map_add, map_smul, smul_eq_mul, hu, hw, mul_zero, add_zero]
  have hnn : 0 ≤ gE (t • u + w) (t • u + w) :=
    inCoordinates_nonneg_of_ortho_timelike hg x₀ hT hperp
  have hcomm : gE w u = gE u w := (g.isSymm_inCoordinates x₀ hx₀_base).eq w u
  have hexpand : gE (t • u + w) (t • u + w) = t ^ 2 * gE u u + 2 * t * gE u w + gE w w := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hcomm]; ring
  have hcalc : (t ^ 2 * gE u u + 2 * t * gE u w + gE w w) * gE u u =
      gE u u * gE w w - gE u w ^ 2 := by dsimp only [t]; field_simp [huu.ne']; ring
  rw [hexpand] at hnn; nlinarith

private theorem ortho_seminorm_add_le {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) (x₀ : X) {T₀ u w : E}
    (hT : g.inCoordinates x₀ x₀ T₀ T₀ < 0) (hu : g.inCoordinates x₀ x₀ T₀ u = 0)
    (hw : g.inCoordinates x₀ x₀ T₀ w = 0) :
    Real.sqrt (g.inCoordinates x₀ x₀ (u + w) (u + w)) ≤
      Real.sqrt (g.inCoordinates x₀ x₀ u u) + Real.sqrt (g.inCoordinates x₀ x₀ w w) := by
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
  have hx₀_base : x₀ ∈ (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀).baseSet :=
    TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀
  have huu := inCoordinates_nonneg_of_ortho_timelike hg x₀ hT hu
  have hww := inCoordinates_nonneg_of_ortho_timelike hg x₀ hT hw
  have hcs := ortho_cs_sq hg x₀ hT hu hw
  have hsq_prod : (Real.sqrt (gE u u) * Real.sqrt (gE w w)) ^ 2 = gE u u * gE w w := by
    rw [mul_pow, Real.sq_sqrt huu, Real.sq_sqrt hww]
  have hprod : gE u w ≤ Real.sqrt (gE u u) * Real.sqrt (gE w w) :=
    (abs_le_of_sq_le_sq' (hcs.trans_eq hsq_prod.symm)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  have hexp : gE (u + w) (u + w) = gE u u + 2 * gE u w + gE w w := by
    have hcomm : gE w u = gE u w := (g.isSymm_inCoordinates x₀ hx₀_base).eq w u
    simp only [map_add, add_apply, hcomm]; ring
  have hsq : gE (u + w) (u + w) ≤ (Real.sqrt (gE u u) + Real.sqrt (gE w w)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt huu, Real.sq_sqrt hww]; linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private theorem ortho_seminorm_integral_le {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (x₀ : X) {T₀ : E} (hT : g.inCoordinates x₀ x₀ T₀ T₀ < 0) {a b : ℝ} (hab : a ≤ b)
    {z : ℝ → E} (hz_int : IntegrableOn z (Ioc a b))
    (hz_perp : ∀ r ∈ Ioc a b, g.inCoordinates x₀ x₀ T₀ (z r) = 0) :
    Real.sqrt (g.inCoordinates x₀ x₀ (∫ r in a..b, z r : E) (∫ r in a..b, z r : E)) ≤
      ∫ r in a..b, Real.sqrt (g.inCoordinates x₀ x₀ (z r) (z r)) := by
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
  set Z : E := ∫ r in a..b, z r
  have hZ_perp : gE T₀ Z = 0 := by
    let L : E →L[ℝ] ℝ := gE T₀
    change L (∫ r in a..b, z r) = 0
    rw [← L.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hz_int),
      intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_zero_of_forall_eq_zero hz_perp
  have hZ_nn : 0 ≤ gE Z Z := inCoordinates_nonneg_of_ortho_timelike hg x₀ hT hZ_perp
  rcases eq_or_lt_of_le hZ_nn with hZ0 | hZ_pos
  · change Real.sqrt (gE Z Z) ≤ _
    rw [← hZ0, Real.sqrt_zero, intervalIntegral.integral_of_le hab]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _
  · set ℓ : E →L[ℝ] ℝ := gE Z
    have hℓ_bound : ∀ r ∈ Ioc a b,
        ℓ (z r) ≤ Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r)) := fun r hr ↦ by
      have hzr_nn := inCoordinates_nonneg_of_ortho_timelike hg x₀ hT (hz_perp r hr)
      have hmul : ℓ (z r) ^ 2 ≤ (Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hZ_nn, Real.sq_sqrt hzr_nn]
        exact ortho_cs_sq hg x₀ hT hZ_perp (hz_perp r hr)
      exact (abs_le_of_sq_le_sq' hmul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
    have hint_norm : IntegrableOn (fun r ↦ Real.sqrt (gE (z r) (z r))) (Ioc a b) := by
      refine (hz_int.norm.const_mul (Real.sqrt ‖gE‖)).mono'
        ((gE.continuous₂.comp (continuous_id.prodMk continuous_id)).sqrt.comp_aestronglyMeasurable
          hz_int.aestronglyMeasurable) (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h3 : ‖(gE (z r)) (z r)‖ ≤ ‖gE‖ * ‖z r‖ ^ 2 := by
        nlinarith only [(gE (z r)).le_opNorm (z r), gE.le_opNorm (z r), norm_nonneg (z r)]
      refine (Real.sqrt_le_sqrt ((le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using h3))).trans_eq ?_
      rw [Real.sqrt_mul (ContinuousLinearMap.opNorm_nonneg gE), Real.sqrt_sq (norm_nonneg _)]
    have hmono : gE Z Z ≤ ∫ r in a..b, Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r)) := by
      have hℓ_int : ∫ r in a..b, ℓ (z r) = gE Z Z := by
        change ∫ r in a..b, ℓ (z r) = ℓ Z
        rw [← ℓ.intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hz_int)]
      nth_rw 1 [← hℓ_int]
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_on (ℓ.integrable_comp hz_int)
        (hint_norm.const_mul (Real.sqrt (gE Z Z))) measurableSet_Ioc hℓ_bound
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_of_mul_le_mul_left (hmono.trans_eq' (Real.mul_self_sqrt hZ_nn).symm)
      (Real.sqrt_pos.mpr hZ_pos)

/-- Near any point `x₀`, there exist a chart neighborhood `U ⊆ (chartAt H x₀).source` and a
constant `c₁ > 0` such that every future-pointing causal tangent vector `v` at `y ∈ U`, viewed in
the chart `extChartAt I x₀`, has `-g₀ T₀ w ≥ c₁ * ‖v‖_{g_R}` and spatial orthogonal component
bounded by `(1 + ε) * √a₀ * α` in `g₀ = g.inCoordinates x₀ x₀`. -/
theorem exists_nhds_chart_cone_bounds {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set X) (c₁ : ℝ),
      U ∈ 𝓝 x₀ ∧ U ⊆ (chartAt H x₀).source ∧ 0 < c₁ ∧
      ∀ y ∈ U, ∀ v : TangentSpace I y, IsFutureCausalVector τ_or y v →
        let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
        let T₀ : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
          ).continuousLinearMapAt ℝ x₀ (τ_or x₀)
        let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
        let a₀ : ℝ := -g₀ T₀ T₀
        let α : ℝ := (-g₀ T₀ w) / a₀
        let P : E := w - α • T₀
        c₁ * Real.sqrt (g_R.inner y v v) ≤ -g₀ T₀ w ∧
        Real.sqrt (g₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * α := by
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let e := trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
  let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
  let gR₀ : E →L[ℝ] E →L[ℝ] ℝ := g_R.toNondegenerateMetric.inCoordinates x₀ x₀
  let T₀ : E := e.continuousLinearMapAt ℝ x₀ (τ_or x₀)
  let a₀ : ℝ := -g₀ T₀ T₀
  have hT₀_tl : g₀ T₀ T₀ < 0 := inCoordinates_timeField_timelike τ_or x₀
  have ha₀ : 0 < a₀ := neg_pos.mpr hT₀_tl
  have hx₀_src : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hx₀_base : x₀ ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hx₀_src
  let G : X → (E →L[ℝ] E →L[ℝ] ℝ) := g.inCoordinates x₀
  let G_R : X → (E →L[ℝ] E →L[ℝ] ℝ) := g_R.toNondegenerateMetric.inCoordinates x₀
  have hG_cont : ContinuousAt G x₀ := (g.contMDiffAt_inCoordinates x₀ hx₀_base).continuousAt
  have hGR_cont : ContinuousAt G_R x₀ :=
    (g_R.toNondegenerateMetric.contMDiffAt_inCoordinates x₀ hx₀_base).continuousAt
  let T_e : X → E := fun y ↦ (e ⟨y, τ_or.timeField y⟩).2
  have hTe_cont : ContinuousAt T_e x₀ :=
    (continuousAt_snd.comp (e.continuousAt (by
      rw [e.mem_source]; exact hx₀_base))).comp τ_or.contMDiff.continuous.continuousAt
  have hTe0 : T_e x₀ = T₀ :=
    (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx₀_base
      (τ_or.timeField x₀)).symm
  have hGT_cont : ContinuousAt (fun y ↦ G y (T_e y)) x₀ :=
    (hG_cont.clm_apply hTe_cont).congr (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨m_perp, hm_perp_pos, hm_perp⟩ :
      ∃ m_perp > 0, ∀ z : E, g₀ T₀ z = 0 → m_perp * ‖z‖ ^ 2 ≤ g₀ z z := by
    let K : Set E := Metric.sphere (0 : E) 1 ∩ {z : E | g₀ T₀ z = 0}
    have hz_unit : ∀ {z : E}, z ≠ 0 → g₀ T₀ z = 0 → (‖z‖⁻¹ • z) ∈ K := fun {z} hz0 hz ↦ ⟨by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)], by simp [hz]⟩
    by_cases hK : K.Nonempty
    · obtain ⟨z₀, hz₀, hz₀_min⟩ := ((isCompact_sphere (0 : E) 1).inter_right
        (isClosed_eq (g₀ T₀).continuous continuous_const)).exists_isMinOn hK
        (g₀.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
      have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
        have hdist : dist z₀ 0 = 1 := Metric.mem_sphere.mp hz₀.1
        simp only [h0, dist_zero_left, norm_zero] at hdist; norm_num at hdist
      refine ⟨g₀ z₀ z₀, inCoordinates_pos_of_ortho_timelike hg x₀ hT₀_tl hz₀.2 hz₀_ne,
        fun z hz ↦ ?_⟩
      by_cases hz0 : z = 0; · subst hz0; simp
      have hlin : g₀ (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) = ‖z‖⁻¹ ^ 2 * g₀ z z := by
        simp only [map_smul, smul_apply, smul_eq_mul]; ring
      have h1 := (hz₀_min (hz_unit hz0 hz)).trans_eq hlin
      rwa [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz0))] at h1
    · refine ⟨1, one_pos, fun z hz ↦ ?_⟩
      by_cases hz0 : z = 0; · subst hz0; simp
      exact absurd ⟨‖z‖⁻¹ • z, hz_unit hz0 hz⟩ hK
  set δ₀ : ℝ := min (1 / (2 * (‖T₀‖ + 1))) (Real.sqrt (m_perp / (8 * a₀)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ₀_T : δ₀ * ‖T₀‖ ≤ 1 / 2 :=
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg T₀)).trans
      (mul_le_mul_of_nonneg_left (by linarith : ‖T₀‖ ≤ ‖T₀‖ + 1) (by positivity))).trans_eq
        (by field_simp)
  have hδ₀_sq : a₀ * δ₀ ^ 2 ≤ m_perp / 8 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀_pos.le (min_le_right _ _) 2)
      ha₀.le).trans_eq (by rw [Real.sq_sqrt (by positivity)]; field_simp)
  set η₁ : ℝ := min (m_perp / 8) (a₀ * δ₀ / 2)
  set η₂ : ℝ := a₀ * δ₀ ^ 2 * (2 * ε + ε ^ 2)
  set η : ℝ := min η₁ η₂
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hev_G : ∀ᶠ y in 𝓝 x₀, ‖G y - g₀‖ < η :=
    (Metric.tendsto_nhds.mp hG_cont.tendsto η hη_pos).mono fun y hy ↦ by
      simpa only [dist_eq_norm] using hy
  have hGT_tend : Tendsto (fun y ↦ G y (T_e y)) (𝓝 x₀) (𝓝 (g₀ T₀)) := hTe0 ▸ hGT_cont.tendsto
  have hev_GT : ∀ᶠ y in 𝓝 x₀, ‖G y (T_e y) - g₀ T₀‖ < η :=
    (Metric.tendsto_nhds.mp hGT_tend η hη_pos).mono fun y hy ↦ by
      simpa only [dist_eq_norm] using hy
  have hev_GR : ∀ᶠ y in 𝓝 x₀, ‖G_R y‖ < ‖gR₀‖ + 1 :=
    hGR_cont.norm.eventually (Iio_mem_nhds (by dsimp only [G_R, gR₀]; linarith))
  let U : Set X := (chartAt H x₀).source ∩
    ({y | ‖G y - g₀‖ < η} ∩ ({y | ‖G y (T_e y) - g₀ T₀‖ < η} ∩ {y | ‖G_R y‖ < ‖gR₀‖ + 1}))
  have hMR_pos : 0 < ‖gR₀‖ + 1 := by positivity
  refine ⟨U, (a₀ * δ₀) / Real.sqrt (‖gR₀‖ + 1),
    inter_mem (chart_source_mem_nhds H x₀) (inter_mem hev_G (inter_mem hev_GT hev_GR)),
    inter_subset_left, by positivity, ?_⟩
  rintro y ⟨hy_src, hyG, hyGT, hyGR⟩ v hv
  have hy_base : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy_src
  set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
  have hv_eq : e.symm y w = v := by
    have hw : e.continuousLinearMapAt ℝ y v = w :=
      TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy_src ▸ rfl
    rw [← hw, ← Trivialization.symmL_apply (R := ℝ) e hy_base]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base v
  have hTe_eq : e.symm y (T_e y) = τ_or.timeField y := by
    have h1 :=
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy_base (τ_or.timeField y)
    change e.symm y (e ⟨y, τ_or.timeField y⟩).2 = τ_or.timeField y
    rw [← h1, ← Trivialization.symmL_apply (R := ℝ) e hy_base]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base (τ_or.timeField y)
  have hG_err : |G y w w - g₀ w w| ≤ η * ‖w‖ ^ 2 := by
    have h3 : ‖((G y - g₀) w) w‖ ≤ ‖G y - g₀‖ * ‖w‖ ^ 2 := by
      nlinarith only [((G y - g₀) w).le_opNorm w, (G y - g₀).le_opNorm w, norm_nonneg w]
    simpa [Real.norm_eq_abs] using h3.trans (mul_le_mul_of_nonneg_right hyG.le (sq_nonneg _))
  have hGT_err : |G y (T_e y) w - g₀ T₀ w| ≤ η * ‖w‖ := by
    simpa [Real.norm_eq_abs] using
      ((G y (T_e y) - g₀ T₀).le_opNorm w).trans (mul_le_mul_of_nonneg_right hyGT.le (norm_nonneg w))
  have hgww : g₀ w w ≤ η * ‖w‖ ^ 2 := by
    have hle : G y w w ≤ 0 := by
      change g.inCoordinates x₀ y w w ≤ 0
      rw [g.inCoordinates_apply x₀ hy_base w w, hv_eq]
      exact ((isFutureCausalVector_iff τ_or y v).mp hv).1
    linarith only [hle, abs_le.mp hG_err]
  have hgTw : -η * ‖w‖ ≤ -g₀ T₀ w := by
    have hlt : G y (T_e y) w < 0 := by
      change g.inCoordinates x₀ y (T_e y) w < 0
      rw [g.inCoordinates_apply x₀ hy_base (T_e y) w, hTe_eq, hv_eq]
      exact ((isFutureCausalVector_iff τ_or y v).mp hv).2
    linarith only [hlt, abs_le.mp hGT_err]
  set α : ℝ := (-g₀ T₀ w) / a₀
  set P : E := w - α • T₀
  have hP_perp : g₀ T₀ P = 0 := by
    simp only [P, map_sub, map_smul, smul_eq_mul, α, a₀]
    field_simp [hT₀_tl.ne]; ring
  have hsplit : g₀ w w = -a₀ * α ^ 2 + g₀ P P := by
    have hcomm : g₀ T₀ P = g₀ P T₀ := (g.isSymm_inCoordinates x₀ hx₀_base).eq T₀ P
    conv_lhs => rw [show w = α • T₀ + P by simp [P]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP_perp, ← hcomm, a₀]; ring
  have hα_bound : δ₀ * ‖w‖ ≤ α := by
    by_cases hw0 : w = 0; · simp [hw0, α]
    have hnorm_P : ‖w‖ ≤ ‖P‖ + |α| * ‖T₀‖ := by
      rw [add_comm]
      simpa [P, norm_smul, Real.norm_eq_abs] using norm_le_norm_add_norm_sub' w (α • T₀)
    by_contra! hlt
    have hlow : -η * ‖w‖ ≤ a₀ * α := by simpa only [α, mul_div_cancel₀ _ ha₀.ne'] using hgTw
    have hη_a₀ : η ≤ a₀ * δ₀ / 2 := (min_le_left η₁ η₂).trans (min_le_right _ _)
    have hlow' : -(δ₀ / 2 * ‖w‖) ≤ α := le_of_mul_le_mul_left
      (by linarith only [hlow, mul_le_mul_of_nonneg_right hη_a₀ (norm_nonneg w)]) ha₀
    have h_abs_α : |α| < δ₀ * ‖w‖ :=
      abs_lt.mpr ⟨by nlinarith only [hlow', hδ₀_pos, norm_pos_iff.mpr hw0], hlt⟩
    have hnorm_P' : (1 / 2) * ‖w‖ ≤ ‖P‖ := by
      nlinarith only [hnorm_P, h_abs_α, hδ₀_T, norm_nonneg w, norm_nonneg T₀]
    have hgPP : m_perp / 4 * ‖w‖ ^ 2 ≤ g₀ P P := by
      have h2 : (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ ‖P‖ ^ 2 := by
        nlinarith only [hnorm_P', norm_nonneg w, norm_nonneg P]
      nlinarith only [hm_perp P hP_perp, h2, hm_perp_pos]
    have haα : a₀ * α ^ 2 < m_perp / 8 * ‖w‖ ^ 2 := by
      have h1 : α ^ 2 < δ₀ ^ 2 * ‖w‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_lt_pow_left₀ h_abs_α (abs_nonneg α) two_ne_zero
      nlinarith only [h1, hδ₀_sq, ha₀]
    have hη_m : η ≤ m_perp / 8 := (min_le_left η₁ η₂).trans (min_le_left _ _)
    nlinarith only [hgww, hsplit, hgPP, haα, hη_m, sq_pos_of_pos (norm_pos_iff.mpr hw0)]
  have hc₂_bound : (a₀ * δ₀) * ‖w‖ ≤ -g₀ T₀ w := by
    simpa only [α, mul_div_cancel₀ _ ha₀.ne', mul_assoc] using
      mul_le_mul_of_nonneg_left hα_bound ha₀.le
  have hc₁_bound :
      (a₀ * δ₀ / Real.sqrt (‖gR₀‖ + 1)) * Real.sqrt (g_R.inner y v v) ≤ -g₀ T₀ w := by
    have hgr_le : g_R.inner y v v ≤ (‖gR₀‖ + 1) * ‖w‖ ^ 2 := by
      have heq_gr : G_R y w w = g_R.inner y v v := by
        change g_R.toNondegenerateMetric.inCoordinates x₀ y w w = _
        rw [g_R.toNondegenerateMetric.inCoordinates_apply x₀ hy_base w w, hv_eq,
          Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
      rw [← heq_gr]
      have h3' : ‖(G_R y w) w‖ ≤ ‖G_R y‖ * ‖w‖ ^ 2 := by
        nlinarith only [(G_R y w).le_opNorm w, (G_R y).le_opNorm w, norm_nonneg w]
      exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h3')).trans
        (mul_le_mul_of_nonneg_right hyGR.le (sq_nonneg _))
    have hsqrt_gr : Real.sqrt (g_R.inner y v v) ≤ Real.sqrt (‖gR₀‖ + 1) * ‖w‖ :=
      (Real.sqrt_le_sqrt hgr_le).trans_eq
        (by rw [Real.sqrt_mul hMR_pos.le, Real.sqrt_sq (norm_nonneg w)])
    have hden : Real.sqrt (‖gR₀‖ + 1) ≠ 0 := (Real.sqrt_pos.mpr hMR_pos).ne'
    exact ((mul_le_mul_of_nonneg_left hsqrt_gr (by positivity)).trans_eq (by field_simp)).trans
      hc₂_bound
  have hP_bound : Real.sqrt (g₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * α := by
    have h4 : δ₀ ^ 2 * ‖w‖ ^ 2 ≤ α ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hδ₀_pos.le (norm_nonneg w)) hα_bound 2
    have h3 : η * ‖w‖ ^ 2 ≤ (2 * ε + ε ^ 2) * (a₀ * α ^ 2) := by
      have hη₂ : η ≤ a₀ * δ₀ ^ 2 * (2 * ε + ε ^ 2) := min_le_right η₁ η₂
      calc η * ‖w‖ ^ 2 ≤ a₀ * δ₀ ^ 2 * (2 * ε + ε ^ 2) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hη₂ (sq_nonneg _)
        _ = (2 * ε + ε ^ 2) * a₀ * (δ₀ ^ 2 * ‖w‖ ^ 2) := by ring
        _ ≤ (2 * ε + ε ^ 2) * a₀ * α ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (2 * ε + ε ^ 2) * (a₀ * α ^ 2) := by ring
    have hP_sq : g₀ P P ≤ ((1 + ε) * Real.sqrt a₀ * α) ^ 2 :=
      (by nlinarith only [hsplit, hgww, h3] : g₀ P P ≤ (1 + ε) ^ 2 * (a₀ * α ^ 2)).trans_eq
        (by rw [mul_pow, mul_pow, Real.sq_sqrt ha₀.le]; ring)
    exact (Real.sqrt_le_sqrt hP_sq).trans_eq (Real.sqrt_sq (mul_nonneg
      (mul_nonneg (by linarith only [hε]) (Real.sqrt_nonneg _))
      (le_trans (mul_nonneg hδ₀_pos.le (norm_nonneg w)) hα_bound)))
  exact ⟨hc₁_bound, hP_bound⟩

omit [FiniteDimensional ℝ E] in
/-- Any locally Lipschitz curve on `[s₁, s₂]` mapping into `(chartAt H x₀).source` is absolutely
continuous in the extended chart `extChartAt I x₀`. -/
theorem isLocalLipschitzCurveOn_absCont_extChartAt [I.Boundaryless]
    {γ : ℝ → X} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hγ : IsLocalLipschitzCurveOn I γ (Icc s₁ s₂)) {x₀ : X}
    (hsrc : MapsTo γ (Icc s₁ s₂) (chartAt H x₀).source) :
    AbsolutelyContinuousOnInterval (extChartAt I x₀ ∘ γ) s₁ s₂ := by
  have hγ' := (isLocalLipschitzCurveOn_iff _ _ _).mp hγ
  have hloc : ∀ t₀ ∈ Icc s₁ s₂, ∃ K : ℝ≥0, ∃ u ∈ 𝓝[Icc s₁ s₂] t₀,
      LipschitzOnWith K (extChartAt I x₀ ∘ γ) u := fun t₀ ht₀ ↦ by
    obtain ⟨u, C₀, hu, hmaps, hlip₀⟩ := hγ'.2 t₀ ht₀
    have hcomp_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
        (extChartAt I x₀ ∘ (extChartAt I (γ t₀)).symm) (extChartAt I (γ t₀) (γ t₀)) :=
      (contMDiffAt_extChartAt' (I := I) (by simpa using hsrc ht₀)).comp _
        ((contMDiffWithinAt_extChartAt_symm_target_self (γ t₀)).contMDiffAt
          (extChartAt_target_mem_nhds (γ t₀)))
    obtain ⟨K₁, V, hV, hlip₁⟩ := hcomp_cd.contDiffAt.exists_lipschitzOnWith
    refine ⟨K₁ * C₀, _, nhdsWithin_le_of_mem hu (inter_mem self_mem_nhdsWithin
      ((hlip₀.continuousOn t₀ (mem_of_mem_nhdsWithin ht₀ hu)).preimage_mem_nhdsWithin hV)),
      fun s hsm t htm ↦ ?_⟩
    have hinv {q} (hq : q ∈ u) :
        (extChartAt I x₀ ∘ (extChartAt I (γ t₀)).symm) (extChartAt I (γ t₀) (γ q)) =
          (extChartAt I x₀ ∘ γ) q := by
      simp only [Function.comp_apply, (extChartAt I (γ t₀)).left_inv (hmaps hq)]
    rw [← hinv hsm.1, ← hinv htm.1]
    exact (hlip₁ hsm.2 htm.2).trans <|
      (mul_le_mul_of_nonneg_left (hlip₀ hsm.1 htm.1) zero_le).trans_eq
        (by rw [ENNReal.coe_mul, mul_assoc])
  obtain ⟨K, hlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hloc
  rw [← uIcc_of_le hs] at hlip
  exact hlip.absolutelyContinuousOnInterval

/-- Integrated chart-coordinate causal cone bound: if a locally Lipschitz future-pointing causal
curve `γ` maps `[s₁, s₂]` into `U` with `‖(WithMetric.toWithMetric g_R ∘ γ)'‖ ≥ 1` a.e. and
`U` satisfies the pointwise cone bounds `hcone`, then the chord `Δ = φ s₂ - φ s₁` satisfies
`-g₀ T₀ Δ ≥ c₁ * (s₂ - s₁)` and the same `(1 + ε)` spatial-cone inequality. -/
theorem chart_cone_integral_bound [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {x₀ : X} {U : Set X} {c₁ ε s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hc₁ : 0 < c₁)
    (hU_src : U ⊆ (chartAt H x₀).source)
    (hcone : ∀ y ∈ U, ∀ v : TangentSpace I y, IsFutureCausalVector τ_or y v →
      let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
      let T₀ : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
        ).continuousLinearMapAt ℝ x₀ (τ_or x₀)
      let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
      let a₀ : ℝ := -g₀ T₀ T₀
      let α : ℝ := (-g₀ T₀ w) / a₀
      let P : E := w - α • T₀
      c₁ * Real.sqrt (g_R.inner y v v) ≤ -g₀ T₀ w ∧
      Real.sqrt (g₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * α)
    {γ : ℝ → X} (hγ : IsLipFutureCausalCurveOn τ_or γ s₁ s₂) (hmaps : MapsTo γ (Icc s₁ s₂) U)
    (hspeed : ∀ᵐ t ∂(volume.restrict (Icc s₁ s₂)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) :
    let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
    let T₀ : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
      ).continuousLinearMapAt ℝ x₀ (τ_or x₀)
    let φ : ℝ → E := extChartAt I x₀ ∘ γ
    let a₀ : ℝ := -g₀ T₀ T₀
    let Δ : E := φ s₂ - φ s₁
    let αΔ : ℝ := (-g₀ T₀ Δ) / a₀
    let PΔ : E := Δ - αΔ • T₀
    c₁ * (s₂ - s₁) ≤ -g₀ T₀ Δ ∧ Real.sqrt (g₀ PΔ PΔ) ≤ (1 + ε) * Real.sqrt a₀ * αΔ := by
  intro g₀ T₀ φ a₀ Δ αΔ PΔ
  have hT₀_tl : g₀ T₀ T₀ < 0 := inCoordinates_timeField_timelike τ_or x₀
  have ha₀ : 0 < a₀ := neg_pos.mpr hT₀_tl
  have hAC := isLocalLipschitzCurveOn_absCont_extChartAt hs hγ.isLocalLipschitzCurveOn
    (hmaps.mono_right hU_src)
  have hint_deriv := hAC.intervalIntegrable_deriv_of_finiteDimensional
  have hftc : ∫ r in s₁..s₂, deriv φ r = Δ := hAC.integral_deriv_eq_sub_of_finiteDimensional
  have hae_diff : ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)),
      HasDerivAt φ (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r) (curveVelocity I γ r)) r ∧
      IsFutureCausalVector τ_or (γ r) (curveVelocity I γ r) ∧
      1 ≤ Real.sqrt (g_R.inner (γ r) (curveVelocity I γ r) (curveVelocity I γ r)) := by
    have hsub : Ioc s₁ s₂ ⊆ Icc s₁ s₂ := Ioc_subset_Icc_self
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
        ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2,
      ae_mono (Measure.restrict_mono hsub le_rfl) hspeed,
      ae_restrict_mem measurableSet_Ioc] with r ⟨hmd, hfc⟩ hsp hr
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_extChartAt (hU_src (hmaps (hsub hr)))) (hasMFDerivAt_curveVelocity hmd)
    have hvel_w : curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r = curveVelocity I γ r := by
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (((WithMetric.hasMFDerivAt_toWithMetric (g := g_R) (γ r)).comp r
          (hasMFDerivAt_curveVelocity hmd)).hasMFDerivWithinAt.congr_mfderiv <|
            ContinuousLinearMap.ext fun _ ↦ rfl) uniqueDiffWithinAt_univ
    have hsq : ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r‖ ^ 2 =
        g_R.inner (γ r) (curveVelocity I γ r) (curveVelocity I γ r) := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
      change g_R.inner (γ r) (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r)
        (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r) = _; rw [hvel_w]
    exact ⟨hd, hfc, by rwa [← hsq, Real.sqrt_sq (norm_nonneg _)]⟩
  let L_T : E →L[ℝ] ℝ := -(g₀ T₀)
  let α_op : E →L[ℝ] ℝ := a₀⁻¹ • L_T
  let P_op : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - α_op.smulRight T₀
  have hα_Δ : α_op Δ = αΔ := by change a₀⁻¹ * -(g₀ T₀ Δ) = -g₀ T₀ Δ / a₀; ring
  have hP_Δ : P_op Δ = PΔ := by simp [P_op, hα_Δ, PΔ]
  have hae_cone : ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)),
      c₁ ≤ L_T (deriv φ r) ∧
      Real.sqrt (g₀ (P_op (deriv φ r)) (P_op (deriv φ r))) ≤
        (1 + ε) * Real.sqrt a₀ * α_op (deriv φ r) := by
    filter_upwards [hae_diff, ae_restrict_mem measurableSet_Ioc] with r ⟨hd, hfc, hsp⟩ hr
    rw [hd.deriv]
    set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r) (curveVelocity I γ r)
    have hcr := hcone (γ r) (hmaps (Ioc_subset_Icc_self hr)) (curveVelocity I γ r) hfc
    have hαw : α_op w = -g₀ T₀ w / a₀ := by change a₀⁻¹ * -(g₀ T₀ w) = -g₀ T₀ w / a₀; ring
    have hPw : P_op w = w - (-g₀ T₀ w / a₀) • T₀ := by
      simp only [P_op, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        hαw]
    exact ⟨by change c₁ ≤ -g₀ T₀ w; exact (le_mul_of_one_le_right hc₁.le hsp).trans hcr.1,
      by rw [hPw, hαw]; exact hcr.2⟩
  have hint_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hint_deriv
  have hint_P : IntegrableOn (fun r ↦ P_op (deriv φ r)) (Ioc s₁ s₂) := P_op.integrable_comp hint_Ioc
  have h_time : c₁ * (s₂ - s₁) ≤ -g₀ T₀ Δ := by
    have hconst : ∫ _ in Ioc s₁ s₂, c₁ = c₁ * (s₂ - s₁) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hs, smul_eq_mul]; ring
    have hmono := setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (L_T.integrable_comp hint_Ioc) (hae_cone.mono fun _ h ↦ h.1)
    have hL_int : ∫ r in Ioc s₁ s₂, L_T (deriv φ r) = L_T Δ := by
      rw [← intervalIntegral.integral_of_le hs, L_T.intervalIntegral_comp_comm hint_deriv, hftc]
    rwa [hconst, hL_int] at hmono
  have h_perp : ∀ r ∈ Ioc s₁ s₂, g₀ T₀ (P_op (deriv φ r)) = 0 := fun r _ ↦ by
    change g₀ T₀ (deriv φ r - (a₀⁻¹ * -(g₀ T₀ (deriv φ r))) • T₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, show g₀ T₀ T₀ = -a₀ from (neg_neg _).symm]
    field_simp [ha₀.ne']; ring
  have h_ortho := ortho_seminorm_integral_le hg x₀ hT₀_tl hs hint_P h_perp
  rw [P_op.intervalIntegral_comp_comm hint_deriv, hftc, hP_Δ] at h_ortho
  have h_rhs_int := (α_op.integrable_comp hint_Ioc).const_mul ((1 + ε) * Real.sqrt a₀)
  have h_q_int : IntegrableOn
      (fun r ↦ Real.sqrt (g₀ (P_op (deriv φ r)) (P_op (deriv φ r)))) (Ioc s₁ s₂) := by
    refine h_rhs_int.mono' ((g₀.continuous₂.comp (continuous_id.prodMk
      continuous_id)).sqrt.comp_aestronglyMeasurable hint_P.aestronglyMeasurable) ?_
    filter_upwards [hae_cone] with r ⟨_, hq⟩; rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h_cone_int : ∫ r in s₁..s₂, Real.sqrt (g₀ (P_op (deriv φ r)) (P_op (deriv φ r))) ≤
      (1 + ε) * Real.sqrt a₀ * αΔ := by
    rw [intervalIntegral.integral_of_le hs]
    refine (setIntegral_mono_ae_restrict h_q_int h_rhs_int (hae_cone.mono fun _ h ↦ h.2)).trans_eq
      ?_
    rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_const_mul,
      α_op.intervalIntegral_comp_comm hint_deriv, hftc, hα_Δ]
  exact ⟨h_time, h_ortho.trans h_cone_int⟩

/-- Near any point `x₀`, there exist a chart neighborhood `V ∈ 𝓝 x₀` and a constant `C_lip > 0`
such that `extChartAt I x₀` is `C_lip`-Lipschitz on `V` with respect to `WithMetric g_R`. -/
theorem exists_nhds_extChartAt_lip_withMetric [T2Space X] [PreconnectedSpace X]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x₀ : X) :
    ∃ (V : Set X) (C_lip : ℝ),
      V ∈ 𝓝 x₀ ∧ V ⊆ (chartAt H x₀).source ∧ 0 < C_lip ∧
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ∀ y₁ ∈ V, ∀ y₂ ∈ V,
        ‖extChartAt I x₀ y₂ - extChartAt I x₀ y₁‖ ≤
          C_lip * dist (WithMetric.toWithMetric g_R y₁) (WithMetric.toWithMetric g_R y₂) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let x_w : WithMetric g_R := WithMetric.toWithMetric g_R x₀
  have hu : {y : WithMetric g_R | y ∈ (chartAt H x_w).source ∧
      ‖(trivializationAt E (fun z : WithMetric g_R ↦ TangentSpace I z) x_w).symmL ℝ x_w ∘L
        (trivializationAt E (fun z : WithMetric g_R ↦ TangentSpace I z) x_w).continuousLinearMapAt
          ℝ y‖ < 2} ∈ 𝓝 x_w :=
    inter_mem (chart_source_mem_nhds H x_w)
      (eventually_norm_symmL_trivializationAt_self_comp_lt E
        (fun z : WithMetric g_R ↦ TangentSpace I z) x_w one_lt_two)
  obtain ⟨r, hr, hr_u⟩ := Metric.mem_nhds_iff.mp hu
  have hr3 : 0 < r / 3 := by positivity
  let L_id : TangentSpace I x_w →L[ℝ] E :=
    (trivializationAt E (fun z : WithMetric g_R ↦ TangentSpace I z) x_w
      ).continuousLinearMapAt ℝ x_w
  let C_lip : ℝ := 2 * (‖L_id‖ + 1)
  have hC_lip_pos : 0 < C_lip := by positivity
  let V : Set X := WithMetric.toWithMetric g_R ⁻¹' Metric.ball x_w (r / 3)
  refine ⟨V, C_lip, WithMetric.continuous_toWithMetric.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds x_w hr3), fun y hy ↦ ?_, hC_lip_pos, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  · have h1 := (hr_u (Metric.ball_subset_ball (by linarith) hy)).1
    rwa [WithMetric.mem_chartAt_source_iff] at h1
  · let z₁ : WithMetric g_R := WithMetric.toWithMetric g_R y₁
    let z₂ : WithMetric g_R := WithMetric.toWithMetric g_R y₂
    have hz₁ : dist z₁ x_w < r / 3 := Metric.mem_ball.mp hy₁
    have hz₂ : dist z₂ x_w < r / 3 := Metric.mem_ball.mp hy₂
    have hd12 : dist z₁ z₂ < 2 * r / 3 :=
      (dist_triangle_right z₁ z₂ x_w).trans_lt (by linarith)
    refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
    have hδ2 : dist z₁ z₂ < δ / C_lip := (lt_div_iff₀ hC_lip_pos).mpr ((mul_comm _ _).trans_lt hδ)
    let δ' : ℝ := min (δ / C_lip) (2 * r / 3)
    have hδ'_gt : dist z₁ z₂ < δ' := lt_min hδ2 hd12
    obtain ⟨σ, hσ0, hσ1, hσ_cd, hσ_len⟩ :=
      IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := I) hδ'_gt
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ (chartAt H x_w).source ∧
        ‖(trivializationAt E (fun z : WithMetric g_R ↦ TangentSpace I z) x_w).symmL ℝ x_w ∘L
          (trivializationAt E (fun z : WithMetric g_R ↦ TangentSpace I z)
            x_w).continuousLinearMapAt ℝ (σ s)‖ ≤ 2 := fun s hs ↦ by
      have hlen_s : pathELength I σ 0 s < ENNReal.ofReal (2 * r / 3) :=
        (pathELength_mono le_rfl hs.2).trans_lt
          (hσ_len.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      have hd_s : dist z₁ (σ s) ≤ 2 * r / 3 :=
        (IsRiemannianManifold.dist_le_toReal_pathELength (I := I)
          (hσ_cd.mono (Icc_subset_Icc_right hs.2)) hσ0 rfl hs.1 hlen_s.ne_top).trans
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen_s.le).trans_eq
            (ENNReal.toReal_ofReal (by positivity)))
      have hball_s : σ s ∈ Metric.ball x_w r := Metric.mem_ball.mpr <| by
        have := dist_triangle (σ s) z₁ x_w; rw [dist_comm (σ s) z₁] at this; linarith
      exact ⟨(hr_u hball_s).1, (hr_u hball_s).2.le⟩
    have hkey := L_id.enorm_apply_extChartAt_sub_le_mul_pathELength zero_le_one hσ_cd hmem
    rw [hσ0, hσ1] at hkey
    have hL_id_le : ‖L_id‖ₑ ≤ ENNReal.ofReal (‖L_id‖ + 1) := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hLid_apply : ∀ w : E, L_id (w : TangentSpace I x_w) = w := fun w ↦
      continuousLinearMapAt_trivializationAt_self x_w w
    have hle_e : ‖extChartAt I x_w z₂ - extChartAt I x_w z₁‖ₑ ≤ ENNReal.ofReal (C_lip * δ') := by
      calc ‖extChartAt I x_w z₂ - extChartAt I x_w z₁‖ₑ
          = ‖L_id (extChartAt I x_w z₂ - extChartAt I x_w z₁)‖ₑ := by rw [hLid_apply]
        _ ≤ ENNReal.ofReal 2 * ‖L_id‖ₑ * pathELength I σ 0 1 := hkey
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (‖L_id‖ + 1) * ENNReal.ofReal δ' :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_id_le zero_le)
              hσ_len.le zero_le zero_le
        _ = ENNReal.ofReal (C_lip * δ') := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hpos_δ' : 0 ≤ C_lip * δ' := mul_nonneg hC_lip_pos.le (dist_nonneg.trans hδ'_gt.le)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hpos_δ'] at hle_e
    have hchart_eq : extChartAt I x_w z₂ - extChartAt I x_w z₁ =
        extChartAt I x₀ y₂ - extChartAt I x₀ y₁ := by
      rw [WithMetric.extChartAt_apply, WithMetric.extChartAt_apply]
    rw [hchart_eq] at hle_e
    exact (hle_e.trans (mul_le_mul_of_nonneg_left (min_le_left (δ / C_lip) _)
      hC_lip_pos.le)).trans_eq (mul_div_cancel₀ δ hC_lip_pos.ne')

/-- Piecewise causal cone decomposition: on any chart neighborhood `U` enjoying forward and
backward cone bounds, `C_lip`-Lipschitzness of `extChartAt I x₀`, and `C`-anti-Lipschitzness of
`τ`, the chart displacement of a unit-`g_R`-speed locally Lipschitz piecewise causal curve `δ`
splits into a past-cone component `Δ_R` (satisfying the `(1 + ε)` past cone bound and a `c₁`
duration lower bound) and a wrong-way future component `Δ_W` whose norm and total future duration
`L_W` are controlled linearly by the null-length excess
`nullLength τ δ s₁ s₂ + (τ (δ s₂) - τ (δ s₁))`. -/
theorem piecewise_cone_decomposition [T2Space X] [PreconnectedSpace X] [I.Boundaryless]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {x₀ : X} {U : Set X} {c₁ ε C C_lip : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C) (hC_lip : 0 < C_lip)
    (hU_src : U ⊆ (chartAt H x₀).source)
    (hcone_f : ∀ y ∈ U, ∀ v : TangentSpace I y, IsFutureCausalVector τ_or y v →
      let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
      let T₀ : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
        ).continuousLinearMapAt ℝ x₀ (τ_or x₀)
      c₁ * Real.sqrt (g_R.inner y v v) ≤ -g₀ T₀ (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v))
    (hcone_p : ∀ y ∈ U, ∀ v : TangentSpace I y,
      IsFutureCausalVector (Lorentzian.reverseTimeOrientation τ_or) y v →
        let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
        let T₀ : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
          ).continuousLinearMapAt ℝ x₀ (Lorentzian.reverseTimeOrientation τ_or x₀)
        let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
        let a₀ : ℝ := -g₀ T₀ T₀
        let α : ℝ := (-g₀ T₀ w) / a₀
        let P : E := w - α • T₀
        c₁ * Real.sqrt (g_R.inner y v v) ≤ -g₀ T₀ w ∧
        Real.sqrt (g₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * α)
    (hlip_chart : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ∀ y₁ ∈ U, ∀ y₂ ∈ U, ‖extChartAt I x₀ y₂ - extChartAt I x₀ y₁‖ ≤
        C_lip * dist (WithMetric.toWithMetric g_R y₁) (WithMetric.toWithMetric g_R y₂))
    (hanti : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ∀ y₁ ∈ U, ∀ y₂ ∈ U, LipCausalLe τ_or y₁ y₂ →
        (1 / C) * dist (WithMetric.toWithMetric g_R y₁) (WithMetric.toWithMetric g_R y₂) ≤
          τ y₂ - τ y₁)
    {δ : ℝ → X} {s₁ s₂ : ℝ} (hδ : IsLipPiecewiseCausalCurveOn τ_or δ s₁ s₂)
    (hmaps : MapsTo δ (Icc s₁ s₂) U)
    (hspeed : ∀ᵐ t ∂(volume.restrict (Icc s₁ s₂)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ δ) t‖) :
    let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
    let T_pos : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
      ).continuousLinearMapAt ℝ x₀ (τ_or x₀)
    let T_neg : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
      ).continuousLinearMapAt ℝ x₀ (Lorentzian.reverseTimeOrientation τ_or x₀)
    let a₀ : ℝ := -g₀ T_neg T_neg
    let M_W : ℝ := C_lip * C / 2
    let M_time : ℝ := (‖g₀ T_pos‖ + 1) * M_W / c₁
    let exc : ℝ := nullLength τ δ s₁ s₂ + (τ (δ s₂) - τ (δ s₁))
    ∃ (Δ_R Δ_W : E) (L_W : ℝ),
      extChartAt I x₀ (δ s₂) - extChartAt I x₀ (δ s₁) = Δ_R + Δ_W ∧
      0 ≤ L_W ∧ L_W ≤ M_time * exc ∧ ‖Δ_W‖ ≤ M_W * exc ∧
      c₁ * ((s₂ - s₁) - L_W) ≤ -g₀ T_neg Δ_R ∧
      g₀ T_neg (Δ_R - ((-g₀ T_neg Δ_R) / a₀) • T_neg) = 0 ∧
      Real.sqrt (g₀ (Δ_R - ((-g₀ T_neg Δ_R) / a₀) • T_neg)
        (Δ_R - ((-g₀ T_neg Δ_R) / a₀) • T_neg)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-g₀ T_neg Δ_R) / a₀) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  set g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
  set τ_neg := Lorentzian.reverseTimeOrientation τ_or
  set T_pos : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
    ).continuousLinearMapAt ℝ x₀ (τ_or x₀)
  set T_neg : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
    ).continuousLinearMapAt ℝ x₀ (τ_neg x₀)
  set a₀ : ℝ := -g₀ T_neg T_neg
  have hT_neg_tl : g₀ T_neg T_neg < 0 := inCoordinates_timeField_timelike τ_neg x₀
  have ha₀ : 0 < a₀ := neg_pos.mpr hT_neg_tl
  set M_W : ℝ := C_lip * C / 2
  set M_time : ℝ := (‖g₀ T_pos‖ + 1) * M_W / c₁
  refine hδ.induction_on (P := fun u v ↦
      IsLipPiecewiseCausalCurveOn τ_or δ u v → MapsTo δ (Icc u v) U →
      (∀ᵐ t ∂(volume.restrict (Icc u v)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ δ) t‖) →
      ∃ (Δ_R Δ_W : E) (L_W : ℝ),
        extChartAt I x₀ (δ v) - extChartAt I x₀ (δ u) = Δ_R + Δ_W ∧
        0 ≤ L_W ∧ L_W ≤ M_time * (nullLength τ δ u v + (τ (δ v) - τ (δ u))) ∧
        ‖Δ_W‖ ≤ M_W * (nullLength τ δ u v + (τ (δ v) - τ (δ u))) ∧
        c₁ * ((v - u) - L_W) ≤ -g₀ T_neg Δ_R ∧
        g₀ T_neg (Δ_R - ((-g₀ T_neg Δ_R) / a₀) • T_neg) = 0 ∧
        Real.sqrt (g₀ (Δ_R - ((-g₀ T_neg Δ_R) / a₀) • T_neg)
          (Δ_R - ((-g₀ T_neg Δ_R) / a₀) • T_neg)) ≤
          (1 + ε) * Real.sqrt a₀ * ((-g₀ T_neg Δ_R) / a₀)) ?_ ?_ hδ hmaps hspeed
  · rintro u v (hf | hp) _ huv_maps huv_sp
    · set Δ_W : E := extChartAt I x₀ (δ v) - extChartAt I x₀ (δ u)
      have hexc : nullLength τ δ u v + (τ (δ v) - τ (δ u)) = 2 * (τ (δ v) - τ (δ u)) := by
        rw [nullLength_eq_sub_of_isLipFutureCausalCurveOn hτ hf]; ring
      have hdist_anti : dist (WithMetric.toWithMetric g_R (δ u))
          (WithMetric.toWithMetric g_R (δ v)) ≤ C * (τ (δ v) - τ (δ u)) := by
        have h1 := hanti (δ u) (huv_maps (left_mem_Icc.mpr hf.lt.le))
          (δ v) (huv_maps (right_mem_Icc.mpr hf.lt.le))
          ((lipCausalLe_iff τ_or _ _).mpr (Or.inr ⟨δ, u, v, hf, rfl, rfl⟩))
        rwa [one_div, inv_mul_le_iff₀ hC] at h1
      have hnorm_W : ‖Δ_W‖ ≤ M_W * (nullLength τ δ u v + (τ (δ v) - τ (δ u))) := by
        have h1 := hlip_chart (δ u) (huv_maps (left_mem_Icc.mpr hf.lt.le))
          (δ v) (huv_maps (right_mem_Icc.mpr hf.lt.le))
        refine (h1.trans (mul_le_mul_of_nonneg_left hdist_anti hC_lip.le)).trans_eq ?_
        rw [hexc]; dsimp only [M_W]; ring
      have h_time_f : c₁ * (v - u) ≤ -g₀ T_pos Δ_W := by
        let φ_f : ℝ → E := extChartAt I x₀ ∘ δ
        have hAC := isLocalLipschitzCurveOn_absCont_extChartAt hf.lt.le hf.isLocalLipschitzCurveOn
          (huv_maps.mono_right hU_src)
        have hint_d := hAC.intervalIntegrable_deriv_of_finiteDimensional
        let L_f : E →L[ℝ] ℝ := -(g₀ T_pos)
        have hae_f : ∀ᵐ r ∂(volume.restrict (Ioc u v)), c₁ ≤ L_f (deriv φ_f r) := by
          filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
              ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hf).2.2,
            ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) huv_sp,
            ae_restrict_mem measurableSet_Ioc] with r ⟨hmd, hfc⟩ hsp hr
          have hd := TauCeti.Manifold.hasDerivAt_comp_curve
            (mdifferentiableAt_extChartAt (hU_src (huv_maps (Ioc_subset_Icc_self hr))))
            (hasMFDerivAt_curveVelocity hmd)
          have hvel_w : curveVelocity I (WithMetric.toWithMetric g_R ∘ δ) r =
              curveVelocity I δ r := by
            rw [← curveVelocityWithin_univ]
            exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
              (((WithMetric.hasMFDerivAt_toWithMetric (g := g_R) (δ r)).comp r
                (hasMFDerivAt_curveVelocity hmd)).hasMFDerivWithinAt.congr_mfderiv <|
                  ContinuousLinearMap.ext fun _ ↦ rfl) uniqueDiffWithinAt_univ
          have hsq :
              1 ≤ Real.sqrt (g_R.inner (δ r) (curveVelocity I δ r) (curveVelocity I δ r)) := by
            have h2 : ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ δ) r‖ ^ 2 =
                g_R.inner (δ r) (curveVelocity I δ r) (curveVelocity I δ r) := by
              rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
                WithMetric.mfderiv_ofWithMetric_apply]
              change g_R.inner (δ r) (curveVelocity I (WithMetric.toWithMetric g_R ∘ δ) r)
                (curveVelocity I (WithMetric.toWithMetric g_R ∘ δ) r) = _; rw [hvel_w]
            rwa [← h2, Real.sqrt_sq (norm_nonneg _)]
          rw [hd.deriv]
          exact (le_mul_of_one_le_right hc₁.le hsq).trans
            (hcone_f (δ r) (huv_maps (Ioc_subset_Icc_self hr)) (curveVelocity I δ r) hfc)
        have hconst : ∫ _ in Ioc u v, c₁ = c₁ * (v - u) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hf.lt.le, smul_eq_mul]; ring
        have hint_ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hf.lt.le).mp hint_d
        have hmono := setIntegral_mono_ae_restrict
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (L_f.integrable_comp hint_ioc) hae_f
        have hL_int : ∫ r in Ioc u v, L_f (deriv φ_f r) = L_f Δ_W := by
          rw [← intervalIntegral.integral_of_le hf.lt.le, L_f.intervalIntegral_comp_comm hint_d,
            hAC.integral_deriv_eq_sub_of_finiteDimensional]
          rfl
        rwa [hconst, hL_int] at hmono
      have hLW_le : v - u ≤ M_time * (nullLength τ δ u v + (τ (δ v) - τ (δ u))) := by
        have hop : -g₀ T_pos Δ_W ≤ (‖g₀ T_pos‖ + 1) * ‖Δ_W‖ := by
          have h1 := (g₀ T_pos).le_opNorm Δ_W
          have h2 : -g₀ T_pos Δ_W ≤ ‖g₀ T_pos Δ_W‖ :=
            (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
          linarith [norm_nonneg Δ_W]
        have hc₁_vu : c₁ * (v - u) ≤ (‖g₀ T_pos‖ + 1) *
            (M_W * (nullLength τ δ u v + (τ (δ v) - τ (δ u)))) :=
          h_time_f.trans (hop.trans (mul_le_mul_of_nonneg_left hnorm_W (by positivity)))
        calc v - u ≤ (‖g₀ T_pos‖ + 1) *
              (M_W * (nullLength τ δ u v + (τ (δ v) - τ (δ u)))) / c₁ :=
            (le_div_iff₀ hc₁).mpr (by linarith)
          _ = M_time * (nullLength τ δ u v + (τ (δ v) - τ (δ u))) := by
            dsimp only [M_time]; ring
      exact ⟨0, Δ_W, v - u, (zero_add Δ_W).symm, sub_nonneg.mpr hf.lt.le, hLW_le, hnorm_W,
        by simp, by simp, by simp⟩
    · set Δ_R : E := extChartAt I x₀ (δ v) - extChartAt I x₀ (δ u)
      have hp_rev : IsLipFutureCausalCurveOn τ_neg δ u v :=
        (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or δ u v).mp hp
      have hτ_lt : τ (δ v) < τ (δ u) := by
        simpa only [Function.comp_apply, add_sub_cancel_right, add_sub_cancel_left] using
          hτ.strictMono_of_isLipFutureCausalCurveOn hp.reverse
            (left_mem_Icc.mpr hp.lt.le) (right_mem_Icc.mpr hp.lt.le) hp.lt
      have hexc : nullLength τ δ u v + (τ (δ v) - τ (δ u)) = 0 := by
        have hle : 0 ≤ τ (δ u) - τ (δ v) := sub_nonneg.mpr hτ_lt.le
        rw [nullLength_def, nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn hτ hp,
          abs_sub_comm, abs_of_nonneg hle, ENNReal.toReal_ofReal hle]
        ring
      have hcone_bound := chart_cone_integral_bound hg τ_neg g_R hp.lt.le hc₁ hU_src hcone_p
        hp_rev huv_maps huv_sp
      dsimp only [Function.comp_apply] at hcone_bound
      have h_perp : g₀ T_neg (Δ_R - ((-g₀ T_neg Δ_R) / a₀) • T_neg) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, show g₀ T_neg T_neg = -a₀ from (neg_neg _).symm]
        field_simp [ha₀.ne']; ring
      refine ⟨Δ_R, 0, 0, (add_zero Δ_R).symm, le_rfl, by simp [hexc], by simp [hexc], ?_,
        h_perp, hcone_bound.2⟩
      simpa only [sub_zero] using hcone_bound.1
  · intro u m v hum hmv ih₁ ih₂ hpc huv_maps huv_sp
    have hpc₁ := hpc.mono le_rfl hum hmv.le
    have hpc₂ := hpc.mono hum.le hmv le_rfl
    obtain ⟨Δ_R₁, Δ_W₁, L_W₁, heq₁, hL1_nn, hL1_le, hW1_le, ht1, hp1, hc1⟩ := ih₁ hpc₁
      (huv_maps.mono_left (Icc_subset_Icc_right hmv.le))
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hmv.le) le_rfl) huv_sp)
    obtain ⟨Δ_R₂, Δ_W₂, L_W₂, heq₂, hL2_nn, hL2_le, hW2_le, ht2, hp2, hc2⟩ := ih₂ hpc₂
      (huv_maps.mono_left (Icc_subset_Icc_left hum.le))
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hum.le) le_rfl) huv_sp)
    have hnull_add : nullLength τ δ u m + nullLength τ δ m v = nullLength τ δ u v :=
      nullLength_add_of_mem_Icc τ δ hum.le hmv.le
        (nullELength_ne_top_of_isLipPiecewiseCausalCurveOn hτ hpc)
    have hexc_add : (nullLength τ δ u m + (τ (δ m) - τ (δ u))) +
        (nullLength τ δ m v + (τ (δ v) - τ (δ m))) =
        nullLength τ δ u v + (τ (δ v) - τ (δ u)) := by linarith
    set P₁ : E := Δ_R₁ - ((-g₀ T_neg Δ_R₁) / a₀) • T_neg
    set P₂ : E := Δ_R₂ - ((-g₀ T_neg Δ_R₂) / a₀) • T_neg
    have hP_eq : (Δ_R₁ + Δ_R₂) - ((-g₀ T_neg (Δ_R₁ + Δ_R₂)) / a₀) • T_neg = P₁ + P₂ := by
      simp only [P₁, P₂, map_add, neg_add, add_div, add_smul]
      abel
    refine ⟨Δ_R₁ + Δ_R₂, Δ_W₁ + Δ_W₂, L_W₁ + L_W₂, ?_, add_nonneg hL1_nn hL2_nn, ?_, ?_, ?_,
      ?_, ?_⟩
    · calc extChartAt I x₀ (δ v) - extChartAt I x₀ (δ u)
          = (extChartAt I x₀ (δ m) - extChartAt I x₀ (δ u)) +
              (extChartAt I x₀ (δ v) - extChartAt I x₀ (δ m)) := by abel
        _ = (Δ_R₁ + Δ_W₁) + (Δ_R₂ + Δ_W₂) := by rw [heq₁, heq₂]
        _ = (Δ_R₁ + Δ_R₂) + (Δ_W₁ + Δ_W₂) := by abel
    · rw [← hexc_add, mul_add]; exact add_le_add hL1_le hL2_le
    · rw [← hexc_add, mul_add]; exact (norm_add_le Δ_W₁ Δ_W₂).trans (add_le_add hW1_le hW2_le)
    · calc c₁ * ((v - u) - (L_W₁ + L_W₂))
          = c₁ * ((m - u) - L_W₁) + c₁ * ((v - m) - L_W₂) := by ring
        _ ≤ -g₀ T_neg Δ_R₁ + -g₀ T_neg Δ_R₂ := add_le_add ht1 ht2
        _ = -g₀ T_neg (Δ_R₁ + Δ_R₂) := by rw [map_add, neg_add]
    · rw [hP_eq, map_add, hp1, hp2, add_zero]
    · rw [hP_eq]
      refine (ortho_seminorm_add_le hg x₀ hT_neg_tl hp1 hp2).trans ?_
      calc Real.sqrt (g₀ P₁ P₁) + Real.sqrt (g₀ P₂ P₂)
          ≤ (1 + ε) * Real.sqrt a₀ * ((-g₀ T_neg Δ_R₁) / a₀) +
              (1 + ε) * Real.sqrt a₀ * ((-g₀ T_neg Δ_R₂) / a₀) := add_le_add hc1 hc2
        _ = (1 + ε) * Real.sqrt a₀ * ((-g₀ T_neg (Δ_R₁ + Δ_R₂)) / a₀) := by
            rw [map_add, neg_add, add_div, mul_add]

end PiecewiseConeBounds

end Manifold

end

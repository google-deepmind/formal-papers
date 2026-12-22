/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.VariationalAnalysis.VectorFieldProj

import PaperLib.Dynamics.Flow.PoincareSection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Carathéodory Projected Dynamical Systems, EVI, and Projected LaSalle Invariance

Unconditional Carathéodory projected dynamical systems theory on closed convex subsets `P` of real
Hilbert spaces, built on `PaperLib.Optimization.vectorFieldProj`, `ODE.IsAbsolutelyContinuousOn`,
`ODE.isConservativeField_of_hasGradientAt`, `ODE.inner_eq_zero_of_mem_normalCone_of_hasDerivAt`,
and `Dynamics.exists_shiftedLimitCurve_of_isCompact_of_lipschitz`.

## Main declarations

* **Carathéodory solutions**: `PaperLib.Optimization.IsProjectedFlowSol`,
  `PaperLib.Optimization.isProjectedFlowSol_def`, `PaperLib.Optimization.isProjectedFlowSol_iff`,
  `PaperLib.Optimization.IsProjectedFlowSol.continuousOn`,
  `PaperLib.Optimization.IsProjectedFlowSol.intervalIntegrable_vectorFieldProj`,
  `PaperLib.Optimization.IsProjectedFlowSol.eq_add_integral`,
  `PaperLib.Optimization.isProjectedFlowSol_of_hasDerivAt`,
  `PaperLib.Optimization.IsProjectedFlowSol.shift`,
  `PaperLib.Optimization.vectorFieldProj_eq_zero_of_isProjectedFlowSol_eq_const`,
  `PaperLib.Optimization.isProjectedFlowSol_const_iff`,
  `PaperLib.Optimization.IsProjectedFlowSol.lipschitzOnWith_Icc`,
  `PaperLib.Optimization.IsProjectedFlowSol.lipschitzOnWith_Ici_of_bound`.
* **Quadratic EVI & decay**:
  `PaperLib.Optimization.half_norm_sub_sq_eq_integral_inner_vectorFieldProj`,
  `PaperLib.Optimization.half_norm_sub_sq_le_integral_inner`,
  `PaperLib.Optimization.half_norm_sub_sq_add_integral_le`,
  `PaperLib.Optimization.antitoneOn_half_norm_sub_sq_of_isProjectedFlowSol`,
  `PaperLib.Optimization.mem_closedBall_of_isProjectedFlowSol`,
  `PaperLib.Optimization.norm_sub_sq_le_exp_of_isProjectedFlowSol`,
  `PaperLib.Optimization.norm_sub_le_exp_of_isProjectedFlowSol`.
* **Projected & unconstrained LaSalle**:
  `PaperLib.Optimization.exists_omegaLimit_isProjectedFlowSol_of_lasalle`,
  `PaperLib.Optimization.tendsto_of_projectedLaSalle`,
  `PaperLib.Optimization.tendsto_of_unconstrainedLaSalle`.

## References

* Paul Dupuis and Anna Nagurney, *Dynamical systems and variational inequalities*,
  Annals of Operations Research (1993), https://doi.org/10.1007/bf02073589.
* Anna Nagurney and Ding Zhang, *Projected Dynamical Systems and Variational Inequalities with
  Applications*, Springer, 1996, https://doi.org/10.1007/978-1-4615-2301-7.
* M. Vidyasagar, *Nonlinear Systems Analysis*, Society for Industrial and Applied Mathematics,
  2002, https://doi.org/10.1137/1.9780898719185.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.Optimization

section PrivateNormedHelpers

private lemma exists_norm_F_le_on_Icc {E : Type*} [NormedAddCommGroup E] {P : Set E} {F : E → E}
    (hF : ContinuousOn F P) {z : ℝ → E} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hzP : ∀ t ≥ 0, z t ∈ P) {a b : ℝ} (ha : 0 ≤ a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc a b, ‖F (z s)‖ ≤ M := by
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun s hs ↦ ha.trans hs.1
  have hK : IsCompact (z '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn (hz_cont.mono hsub)
  have hKP : z '' Set.Icc a b ⊆ P := by rintro _ ⟨s, hs, rfl⟩; exact hzP s (hsub hs)
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hF.mono hKP)).isBounded.exists_norm_le
  exact ⟨max 0 M, le_max_left 0 M, fun s hs ↦
    (hM (F (z s)) ⟨z s, ⟨s, hs, rfl⟩, rfl⟩).trans (le_max_right 0 M)⟩

private lemma tendsto_integral_comp_shift {E : Type*} [NormedAddCommGroup E] {K : Set E}
    (hK : IsCompact K) {z z_tilde : ℝ → E} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hzK : ∀ t ≥ 0, z t ∈ K) (hztK : ∀ t ≥ 0, z_tilde t ∈ K) {τ : ℕ → ℝ} (hτ0 : ∀ k, 0 ≤ τ k)
    (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (z_tilde t)))
    {Ψ : E → ℝ} (hΨ : ContinuousOn Ψ K) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun k ↦ ∫ r in a..b, Ψ (z (τ k + r))) atTop (𝓝 (∫ r in a..b, Ψ (z_tilde r))) := by
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hΨ).isBounded.exists_norm_le
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ max 0 M) (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
    intervalIntegrable_const ?_
  · have hz_c : ContinuousOn (fun r ↦ z (τ k + r)) (Set.Icc a b) :=
      hz_cont.comp (continuous_const.add continuous_id).continuousOn
        fun r hr ↦ add_nonneg (hτ0 k) (ha.trans hr.1)
    exact ((hΨ.comp hz_c fun r hr ↦ hzK _ (add_nonneg (hτ0 k) (ha.trans hr.1))).aestronglyMeasurable
      measurableSet_Icc).mono_set (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self)
  · filter_upwards with r hr
    rw [Set.uIoc_of_le hab] at hr
    exact (hM _ ⟨z (τ k + r), hzK _ (add_nonneg (hτ0 k) (ha.trans hr.1.le)), rfl⟩).trans
      (le_max_right 0 M)
  · filter_upwards with r hr
    rw [Set.uIoc_of_le hab] at hr
    have hr0 : 0 ≤ r := ha.trans hr.1.le
    exact (hΨ.continuousWithinAt (hztK r hr0)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlim r hr0)
        (Eventually.of_forall fun k ↦ hzK _ (add_nonneg (hτ0 k) hr0)))

private lemma tendsto_inv_mul_integral_nhdsGT_zero {g : ℝ → ℝ} {t : ℝ} (ht_pos : 0 < t)
    (hg_cont : ContinuousOn g (Set.Ici 0)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ r in t..(t + h), g r) (𝓝[>] 0) (𝓝 (g t)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp
    (hg_cont.continuousAt (Ici_mem_nhds ht_pos)) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh_pos, hh_lt⟩
  have hg_int : IntervalIntegrable g volume t (t + h) :=
    (hg_cont.mono fun r (hr : r ∈ Set.Icc t (t + h)) ↦
      ht_pos.le.trans hr.1).intervalIntegrable_of_Icc (by linarith)
  have hsub_eq : h⁻¹ * (∫ r in t..(t + h), g r) - g t = h⁻¹ * ∫ r in t..(t + h), (g r - g t) := by
    rw [intervalIntegral.integral_sub hg_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      mul_sub, inv_mul_cancel_left₀ hh_pos.ne']
  rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  have hbd : |∫ r in t..(t + h), (g r - g t)| ≤ (ε / 2) * h := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
        (f := fun r ↦ g r - g t) (C := ε / 2) fun r hr ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hr
          exact (Real.dist_eq _ _ ▸ hδg (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]; linarith [hr.2])).le
  calc h⁻¹ * |∫ r in t..(t + h), (g r - g t)| ≤ h⁻¹ * ((ε / 2) * h) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh_pos.le)
    _ = ε / 2 := by field_simp [hh_pos.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_norm_zero_of_antitoneOn {E' : Type*} [NormedAddCommGroup E']
    {z : ℝ → E'} {z_bar : E'} {τ : ℕ → ℝ}
    (hanti : AntitoneOn (fun t ↦ (1 / 2 : ℝ) * ‖z t - z_bar‖ ^ 2) (Set.Ici 0))
    (hτ0 : ∀ k, 0 ≤ τ k) (hlim : Tendsto (fun k ↦ z (τ k)) atTop (𝓝 z_bar)) :
    Tendsto z atTop (𝓝 z_bar) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨τ N, fun t ht ↦ ?_⟩
  have hle := hanti (hτ0 N) ((hτ0 N).trans ht) ht
  have hN_lt := hN N le_rfl
  rw [dist_eq_norm] at hN_lt ⊢
  nlinarith [norm_nonneg (z t - z_bar), norm_nonneg (z (τ N) - z_bar)]

end PrivateNormedHelpers

/-! ### 1. Carathéodory Projected Flow Solutions -/

section CaratheodorySolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A curve `z : ℝ → E` is a **Carathéodory projected flow solution** on `P` for vector field `F`
if it is Bochner-absolutely continuous on every `[0, T]` (`T ≥ 0`), remains in `P` on `[0, ∞)`,
and satisfies $\dot{z}(t) = \Pi_P(z(t), F(z(t)))$ almost everywhere on `[0, ∞)`. -/
@[expose] def IsProjectedFlowSol (P : Set E) (F : E → E) (z : ℝ → E) : Prop :=
  (∀ T : ℝ, 0 ≤ T → ODE.IsAbsolutelyContinuousOn z 0 T) ∧
  (∀ t : ℝ, 0 ≤ t → z t ∈ P) ∧
  (∀ᵐ t ∂(volume.restrict (Set.Ici 0)),
    HasDerivAt z (vectorFieldProj P (z t) (F (z t))) t)

/-- Definitional equality for `PaperLib.Optimization.IsProjectedFlowSol`. -/
theorem isProjectedFlowSol_def (P : Set E) (F : E → E) (z : ℝ → E) :
    IsProjectedFlowSol P F z =
      ((∀ T : ℝ, 0 ≤ T → ODE.IsAbsolutelyContinuousOn z 0 T) ∧
        (∀ t : ℝ, 0 ≤ t → z t ∈ P) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ici 0)),
          HasDerivAt z (vectorFieldProj P (z t) (F (z t))) t)) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsProjectedFlowSol`. -/
@[grind =]
theorem isProjectedFlowSol_iff {P : Set E} {F : E → E} {z : ℝ → E} :
    IsProjectedFlowSol P F z ↔
      (∀ T : ℝ, 0 ≤ T → ODE.IsAbsolutelyContinuousOn z 0 T) ∧
      (∀ t : ℝ, 0 ≤ t → z t ∈ P) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ici 0)),
        HasDerivAt z (vectorFieldProj P (z t) (F (z t))) t) :=
  Iff.rfl

/-- Every Carathéodory projected flow solution is continuous on `[0, ∞)`. -/
theorem IsProjectedFlowSol.continuousOn {P : Set E} {F : E → E} {z : ℝ → E}
    (hz : IsProjectedFlowSol P F z) : ContinuousOn z (Set.Ici 0) := by
  intro t ht
  have ht1 : 0 ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
  have hmem : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t, fun s ⟨hs1, hs0⟩ ↦ ⟨hs0, le_of_lt hs1⟩⟩
  exact ((hz.1 (t + 1) ht1).continuousOn ht1 t ⟨ht, le_of_lt (lt_add_one t)⟩).mono_of_mem_nhdsWithin
    hmem

private lemma ae_eq_vectorFieldProj_uIoc [CompleteSpace E] {P : Set E} {F : E → E}
    {z v : ℝ → E} (hz : IsProjectedFlowSol P F z) {T : ℝ} (hT : 0 ≤ T)
    (hv : IntervalIntegrable v volume 0 T)
    (hrep : ∀ t ∈ Set.Icc 0 T, z t = z 0 + ∫ s in (0 : ℝ)..t, v s) :
    ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 T)), v s = vectorFieldProj P (z s) (F (z s)) := by
  have hae_v := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv hrep
  have hae_proj := ae_restrict_of_ae_restrict_of_subset
    (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0) hz.2.2
  have hsub2 : Set.uIoc 0 T ⊆ Set.Icc 0 T := by
    rw [Set.uIoc_of_le hT]; exact Set.Ioc_subset_Icc_self
  refine ae_restrict_of_ae_restrict_of_subset hsub2 ?_
  filter_upwards [hae_v, hae_proj] with s hs_v hs_p
  exact hs_v.unique hs_p

/-- In a complete Hilbert space, the projected velocity `s ↦ vectorFieldProj P (z s) (F (z s))` of
a Carathéodory projected flow solution is interval-integrable on `[0, T]` (`T ≥ 0`). -/
theorem IsProjectedFlowSol.intervalIntegrable_vectorFieldProj [CompleteSpace E]
    {P : Set E} {F : E → E} {z : ℝ → E} (hz : IsProjectedFlowSol P F z) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ vectorFieldProj P (z s) (F (z s))) volume 0 T := by
  obtain ⟨v, hv, hrep⟩ := hz.1 T hT
  exact hv.congr_ae (ae_eq_vectorFieldProj_uIoc hz hT hv hrep)

/-- In a complete Hilbert space, every Carathéodory projected flow solution satisfies
`z t = z 0 + ∫ s in 0..t, vectorFieldProj P (z s) (F (z s))` for all `t ≥ 0`. -/
theorem IsProjectedFlowSol.eq_add_integral [CompleteSpace E]
    {P : Set E} {F : E → E} {z : ℝ → E} (hz : IsProjectedFlowSol P F z) {t : ℝ} (ht : 0 ≤ t) :
    z t = z 0 + ∫ s in (0 : ℝ)..t, vectorFieldProj P (z s) (F (z s)) := by
  obtain ⟨v, hv, hrep⟩ := hz.1 t ht
  have hae := (ae_restrict_iff' measurableSet_uIoc).mp (ae_eq_vectorFieldProj_uIoc hz ht hv hrep)
  rw [hrep t ⟨ht, le_rfl⟩, intervalIntegral.integral_congr_ae hae]

private lemma ae_pos_Ici : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), 0 < t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton]] with t ht0 ht
  exact lt_of_le_of_ne ht ht0.symm

/-- **Classical-to-Carathéodory bridge**: an everywhere-differentiable forward solution
`HasDerivAt z (vectorFieldProj P (z t) (F (z t))) t` staying in convex `P` for `F` continuous on
`P` is a Carathéodory projected flow solution. -/
theorem isProjectedFlowSol_of_hasDerivAt [CompleteSpace E] {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {z : ℝ → E} (hzP : ∀ t ≥ 0, z t ∈ P)
    (hzDeriv : ∀ t ≥ 0, HasDerivAt z (vectorFieldProj P (z t) (F (z t))) t) :
    IsProjectedFlowSol P F z := by
  refine ⟨fun T hT ↦ ?_, hzP,
    (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ hzDeriv t ht)⟩
  let v : ℝ → E := fun s ↦ vectorFieldProj P (z s) (F (z s))
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    fun t ht ↦ (hzDeriv t ht).continuousAt.continuousWithinAt
  obtain ⟨M, -, hM⟩ := exists_norm_F_le_on_Icc hF hz_cont hzP (a := 0) (b := T) le_rfl
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Ioc 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) s ↦ ((n : ℝ) + 1) • (z (s + ((n : ℝ) + 1)⁻¹) - z s)) (fun n ↦ ?_) ?_
    · exact (continuousOn_const.smul
        ((hz_cont.comp (continuous_id.add continuous_const).continuousOn
          fun s (hs : s ∈ Set.Ioc 0 T) ↦ add_nonneg hs.1.le (by positivity)).sub
          (hz_cont.mono fun _ (hs : _ ∈ Set.Ioc 0 T) ↦ hs.1.le))).aestronglyMeasurable
        measurableSet_Ioc
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs ↦ ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have htend : Tendsto (fun n : ℕ ↦ s + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] s) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa only [add_zero] using tendsto_const_nhds.add hinv,
          Eventually.of_forall fun n ↦ ne_of_gt (lt_add_of_pos_right s (by positivity))⟩
      refine ((hasDerivAt_iff_tendsto_slope.mp (hzDeriv s hs.1.le)).comp htend).congr fun n ↦ ?_
      simp only [Function.comp_apply, slope, vsub_eq_sub, add_sub_cancel_left, inv_inv]
  have hv_int : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hv_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs ↦
      (norm_vectorFieldProj_le hconv (hzP s hs.1.le) (F (z s))).trans (hM s ⟨hs.1.le, hs.2⟩)
  refine ⟨v, hv_int, fun t ht ↦ ?_⟩
  have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hzDeriv s (by rw [Set.uIcc_of_le ht.1] at hs; exact hs.1)) (hv_int.mono_set hsub),
    add_sub_cancel]

/-- Time-shift invariance of Carathéodory projected flow solutions for `τ ≥ 0`. -/
theorem IsProjectedFlowSol.shift {P : Set E} {F : E → E} {z : ℝ → E}
    (hz : IsProjectedFlowSol P F z) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsProjectedFlowSol P F (fun t ↦ z (τ + t)) := by
  refine ⟨fun T hT ↦ ?_, fun t ht ↦ hz.2.1 (τ + t) (add_nonneg hτ ht), ?_⟩
  · obtain ⟨v, hv, hrep⟩ := hz.1 (τ + T) (add_nonneg hτ hT)
    have hv_r : IntervalIntegrable (fun s ↦ v (s + τ)) volume 0 T := by
      have hsub : Set.uIcc (0 + τ) (T + τ) ⊆ Set.uIcc 0 (τ + T) := by
        rw [zero_add, add_comm T τ, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc_left hτ
      simpa only [add_sub_cancel_right] using (hv.mono_set hsub).comp_add_right τ
    refine ⟨fun s ↦ v (τ + s), hv_r.congr (fun s _ ↦ by rw [add_comm]), fun t ht ↦ ?_⟩
    dsimp only
    have hint_eq : ∫ s in (0 : ℝ)..t, v (τ + s) = ∫ s in τ..(τ + t), v s := by
      rw [intervalIntegral.integral_congr (fun s _ ↦ by rw [add_comm] : _),
        intervalIntegral.integral_comp_add_right v τ, zero_add, add_comm t τ]
    rw [add_zero, hint_eq, hrep (τ + t) ⟨add_nonneg hτ ht.1, by linarith [ht.2]⟩,
      hrep τ ⟨hτ, by linarith⟩, add_assoc]
    congr 1
    refine (intervalIntegral.integral_add_adjacent_intervals
      (hv.mono_set (by
        rw [Set.uIcc_of_le hτ, Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc_right (by linarith)))
      (hv.mono_set (by
        rw [Set.uIcc_of_le (by linarith [ht.1]), Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc hτ (by linarith [ht.2])))).symm
  · rw [ae_restrict_iff' measurableSet_Ici]
    have hcomp := (measurePreserving_add_left (volume : Measure ℝ) τ).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ici).mp hz.2.2)
    filter_upwards [hcomp] with t ht ht0
    simpa only [Function.comp_def, one_smul] using (ht (add_nonneg hτ ht0)).scomp t
      (by simpa using (hasDerivAt_id t).const_add τ : HasDerivAt (fun s : ℝ ↦ τ + s) 1 t)

/-- If a Carathéodory projected flow solution is constant on `[0, ∞)`, then its initial state is
a projected equilibrium (`vectorFieldProj P (z 0) (F (z 0)) = 0`). -/
theorem vectorFieldProj_eq_zero_of_isProjectedFlowSol_eq_const {P : Set E} {F : E → E}
    {z : ℝ → E} (hz : IsProjectedFlowSol P F z) (hconst : ∀ t ≥ 0, z t = z 0) :
    vectorFieldProj P (z 0) (F (z 0)) = 0 := by
  have hne : (volume.restrict (Set.Ici (0 : ℝ))) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioc (0 : ℝ) 1)) h0
    rw [Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (fun _ (hs : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ hs.1.le)] at h1
    simp [Real.volume_Ioc] at h1
  have : (ae (volume.restrict (Set.Ici (0 : ℝ)))).NeBot := by rwa [neBot_iff, ne_eq, ae_eq_bot]
  obtain ⟨t, hdt, ht_pos⟩ := (hz.2.2.and ae_pos_Ici).exists
  have hzero : HasDerivAt z 0 t :=
    (hasDerivAt_const t (z 0)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ici_mem_nhds ht_pos) fun s hs ↦ hconst s hs)
  rw [hconst t ht_pos.le] at hdt
  exact hdt.unique hzero

/-- Constant-solution characterization: `fun _ ↦ z₀` is a Carathéodory projected flow solution
if and only if `z₀ ∈ P` and `vectorFieldProj P z₀ (F z₀) = 0`. -/
theorem isProjectedFlowSol_const_iff {P : Set E} {F : E → E} {z₀ : E} :
    IsProjectedFlowSol P F (fun _ ↦ z₀) ↔ z₀ ∈ P ∧ vectorFieldProj P z₀ (F z₀) = 0 :=
  ⟨fun hz ↦ ⟨hz.2.1 0 le_rfl,
      vectorFieldProj_eq_zero_of_isProjectedFlowSol_eq_const hz (fun _ _ ↦ rfl)⟩,
    fun ⟨hz₀, h0⟩ ↦ ⟨fun _ _ ↦ ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp⟩,
      fun _ _ ↦ hz₀, (ae_restrict_iff' measurableSet_Ici).mpr
        (Eventually.of_forall fun t _ ↦ by rw [h0]; exact hasDerivAt_const t z₀)⟩⟩

/-- On a real Hilbert space, any Carathéodory projected flow solution for convex `P` and `F`
continuous on `P` is Lipschitz on every compact interval `[0, T]` (`T ≥ 0`). -/
theorem IsProjectedFlowSol.lipschitzOnWith_Icc [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {F : E → E} (hF : ContinuousOn F P) {z : ℝ → E}
    (hz : IsProjectedFlowSol P F z) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M : ℝ≥0, LipschitzOnWith M z (Set.Icc 0 T) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_F_le_on_Icc hF hz.continuousOn hz.2.1 (a := 0) (b := T) le_rfl
  refine ⟨⟨M, hM0⟩, ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le
    (hz.intervalIntegrable_vectorFieldProj hT) (fun t ht ↦ hz.eq_add_integral ht.1) ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun t ht ↦
    (norm_vectorFieldProj_le hconv (hz.2.1 t ht.1) (F (z t))).trans (hM t ht)

/-- If `‖F (z t)‖ ≤ M` for all `t ≥ 0` along a Carathéodory projected flow solution in convex `P`,
then `z` is globally `M`-Lipschitz on `[0, ∞)`. -/
theorem IsProjectedFlowSol.lipschitzOnWith_Ici_of_bound [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {F : E → E} {z : ℝ → E} (hz : IsProjectedFlowSol P F z)
    {M : ℝ≥0} (hM : ∀ t ≥ 0, ‖F (z t)‖ ≤ M) :
    ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s| := by
  intro s hs t ht
  have hlip : LipschitzOnWith M z (Set.Icc 0 (max s t)) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le
      (hz.intervalIntegrable_vectorFieldProj (le_trans hs (le_max_left s t)))
      (fun r hr ↦ hz.eq_add_integral hr.1)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun r hr ↦
        (norm_vectorFieldProj_le hconv (hz.2.1 r hr.1) (F (z r))).trans (hM r hr.1)))
  simpa only [dist_eq_norm, Real.norm_eq_abs] using
    lipschitzOnWith_iff_dist_le_mul.mp hlip t ⟨ht, le_max_right s t⟩ s ⟨hs, le_max_left s t⟩

private lemma mem_tangentConeAt_of_hasDerivAt_mem_Ici {P : Set E} {z : ℝ → E} {v : E} {t : ℝ}
    (ht : 0 ≤ t) (hzP : ∀ s ≥ 0, z s ∈ P) (hdt : HasDerivAt z v t) :
    v ∈ tangentConeAt ℝ≥0 P (z t) := by
  rw [ODE.mem_tangentConeAt_nnreal_iff_seq]
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, fun k : ℕ ↦ z (t + ((k : ℝ) + 1)⁻¹),
    fun k ↦ by positivity, hinv, fun k ↦ hzP _ (add_nonneg ht (by positivity)), ?_⟩
  have htend : Tendsto (fun k : ℕ ↦ t + ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [add_zero] using tendsto_const_nhds.add hinv,
      Eventually.of_forall fun k ↦ ne_of_gt (lt_add_of_pos_right t (by positivity))⟩
  refine ((hasDerivAt_iff_tendsto_slope.mp hdt).comp htend).congr fun k ↦ ?_
  simp only [Function.comp_apply, slope, vsub_eq_sub, add_sub_cancel_left]

end CaratheodorySolutions

/-! ### 2. Integral Quadratic Lyapunov, Evolution Variational Inequality, and Exponential Decay -/

section EvolutionVariationalInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasDerivAt_half_norm_sub_sq {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {z : ℝ → E'} {z' : E'} {t : ℝ} (v : E') (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖z s - v‖ ^ 2) ⟪z t - v, z'⟫_ℝ t := by
  have h1 : HasDerivAt (fun s ↦ ‖z s - v‖ ^ 2) (2 * ⟪z t - v, z'⟫_ℝ) t := by
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm z' (z t - v), two_mul] using
      (hz.sub_const v).inner ℝ (hz.sub_const v)
  simpa [mul_assoc] using h1.const_mul (1 / 2 : ℝ)

private lemma hasGradientAt_half_norm_sub_sq (v x : E) :
    HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y - v‖ ^ 2) (x - v) x := by
  have hsub : HasFDerivAt (fun y : E ↦ y - v) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const v
  change HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y - v‖ ^ 2)
    ((InnerProductSpace.toDual ℝ E) (x - v)) x
  convert hsub.norm_sq.const_mul (1 / 2 : ℝ) using 1
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- **Exact quadratic energy identity** along a Carathéodory projected flow solution: for convex
`P`, `F` continuous on `P`, any `v : E`, and `0 ≤ a ≤ b`,
`(1 / 2) * ‖z b - v‖ ^ 2 - (1 / 2) * ‖z a - v‖ ^ 2 = ∫ r in a..b, ⟪z r - v, Π_P(z r, F(z r))⟫`.
-/
theorem half_norm_sub_sq_eq_integral_inner_vectorFieldProj {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {z : ℝ → E} (hz : IsProjectedFlowSol P F z)
    (v : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 / 2 : ℝ) * ‖z b - v‖ ^ 2 - (1 / 2 : ℝ) * ‖z a - v‖ ^ 2 =
      ∫ r in a..b, ⟪z r - v, vectorFieldProj P (z r) (F (z r))⟫_ℝ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hb_pos : 0 < b := lt_of_le_of_lt ha hlt
  obtain ⟨M, -, hM⟩ := exists_norm_F_le_on_Icc hF hz.continuousOn hz.2.1 (a := 0) (b := b) le_rfl
  obtain ⟨g, hg_int, hg_rep, hg_ae⟩ :=
    ODE.isConservativeField_of_hasGradientAt (hasGradientAt_half_norm_sub_sq v)
      (continuous_id.sub continuous_const) b hb_pos z
      (fun r ↦ vectorFieldProj P (z r) (F (z r)))
      ⟨M, (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun r hr ↦
        (norm_vectorFieldProj_le hconv (hz.2.1 r hr.1) (F (z r))).trans (hM r hr))⟩
      (hz.intervalIntegrable_vectorFieldProj hb_pos.le) (fun t ht ↦ hz.eq_add_integral ht.1)
  have hgb := hg_rep b ⟨hb_pos.le, le_rfl⟩
  have hga := hg_rep a ⟨ha, hab⟩
  dsimp only at hgb hga
  rw [hgb, hga, add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals
    (hg_int.mono_set (by
      rw [Set.uIcc_of_le ha, Set.uIcc_of_le hb_pos.le]; exact Set.Icc_subset_Icc_right hab))
    (hg_int.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb_pos.le]; exact Set.Icc_subset_Icc_left ha)),
    add_sub_cancel_left]
  refine intervalIntegral.integral_congr_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc]
  exact ae_restrict_of_ae_restrict_of_subset
    (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha))
    (hg_ae.mono fun r hr ↦ hr (z r - v) (Set.mem_singleton _))

/-- **Integral Evolution Variational Inequality (EVI)**: for convex `P`, `F` continuous on `P`,
any Carathéodory projected flow solution `z`, any test point `v ∈ P`, and `0 ≤ a ≤ b`,
`(1 / 2) * ‖z b - v‖ ^ 2 - (1 / 2) * ‖z a - v‖ ^ 2 ≤ ∫ r in a..b, ⟪z r - v, F (z r)⟫_ℝ`. -/
theorem half_norm_sub_sq_le_integral_inner {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {z : ℝ → E} (hz : IsProjectedFlowSol P F z)
    {v : E} (hv : v ∈ P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 / 2 : ℝ) * ‖z b - v‖ ^ 2 - (1 / 2 : ℝ) * ‖z a - v‖ ^ 2 ≤
      ∫ r in a..b, ⟪z r - v, F (z r)⟫_ℝ := by
  rw [half_norm_sub_sq_eq_integral_inner_vectorFieldProj hconv hF hz v ha hab]
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun r hr ↦ ha.trans hr.1
  have hz_cont : ContinuousOn z (Set.Icc a b) := hz.continuousOn.mono hsub
  have hrhs_int : IntervalIntegrable (fun r ↦ ⟪z r - v, F (z r)⟫_ℝ) volume a b :=
    ((hz_cont.sub continuousOn_const).inner
      (hF.comp hz_cont fun r hr ↦ hz.2.1 r (hsub hr))).intervalIntegrable_of_Icc hab
  have hlhs_int : IntervalIntegrable
      (fun r ↦ ⟪z r - v, vectorFieldProj P (z r) (F (z r))⟫_ℝ) volume a b := by
    obtain ⟨M₁, -, hM₁⟩ := exists_norm_F_le_on_Icc hF hz.continuousOn hz.2.1 (a := a) (b := b) ha
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn
      (hz_cont.sub continuousOn_const)).isBounded.exists_norm_le
    have hv_int := (hz.intervalIntegrable_vectorFieldProj (ha.trans hab)).mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]; exact Set.Icc_subset_Icc_left ha)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hv_int ⊢
    refine (integrableOn_const (C := max 0 M₂ * M₁) (hs := measure_Ioc_lt_top.ne)).mono'
      (continuous_inner.comp_aestronglyMeasurable
        ((((hz_cont.sub continuousOn_const).aestronglyMeasurable measurableSet_Icc).mono_set
          Set.Ioc_subset_Icc_self).prodMk hv_int.aestronglyMeasurable)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun r hr ↦ ?_
    have hr' : r ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hr
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((hM₂ (z r - v) ⟨r, hr', rfl⟩).trans (le_max_right 0 M₂))
      ((norm_vectorFieldProj_le hconv (hz.2.1 r (hsub hr')) (F (z r))).trans (hM₁ r hr'))
      (norm_nonneg _) (le_max_left 0 M₂))
  refine intervalIntegral.integral_mono_on hab hlhs_int hrhs_int fun r hr ↦ ?_
  have hvi := inner_sub_vectorFieldProj_le_zero' hconv (hz.2.1 r (hsub hr)) hv (F (z r))
  rw [inner_sub_right] at hvi; linarith

/-- **Integral dissipation bound**: if `W` is continuous on `P` and `⟪x - v, F x⟫_ℝ ≤ -W x` on
`P` (`v ∈ P`), then `(1 / 2) * ‖z b - v‖ ^ 2 - (1 / 2) * ‖z a - v‖ ^ 2 ≤ -(∫ r in a..b, W (z r))`
for all `0 ≤ a ≤ b`. -/
theorem half_norm_sub_sq_add_integral_le {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {z : ℝ → E} (hz : IsProjectedFlowSol P F z)
    {v : E} (hv : v ∈ P) {W : E → ℝ} (hW : ContinuousOn W P)
    (hdiss : ∀ x ∈ P, ⟪x - v, F x⟫_ℝ ≤ -W x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 / 2 : ℝ) * ‖z b - v‖ ^ 2 - (1 / 2 : ℝ) * ‖z a - v‖ ^ 2 ≤
      -(∫ r in a..b, W (z r)) := by
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun r hr ↦ ha.trans hr.1
  have hz_cont : ContinuousOn z (Set.Icc a b) := hz.continuousOn.mono hsub
  calc (1 / 2 : ℝ) * ‖z b - v‖ ^ 2 - (1 / 2 : ℝ) * ‖z a - v‖ ^ 2
      ≤ ∫ r in a..b, ⟪z r - v, F (z r)⟫_ℝ :=
        half_norm_sub_sq_le_integral_inner hconv hF hz hv ha hab
    _ ≤ ∫ r in a..b, -W (z r) := intervalIntegral.integral_mono_on hab
        (((hz_cont.sub continuousOn_const).inner
          (hF.comp hz_cont fun r hr ↦ hz.2.1 r (hsub hr))).intervalIntegrable_of_Icc hab)
        ((hW.comp hz_cont fun r hr ↦ hz.2.1 r (hsub hr)).neg.intervalIntegrable_of_Icc hab)
        fun r hr ↦ hdiss (z r) (hz.2.1 r (hsub hr))
    _ = -(∫ r in a..b, W (z r)) := intervalIntegral.integral_neg

/-- **Quadratic Lyapunov monotonicity**: if `⟪x - v, F x⟫_ℝ ≤ 0` on convex `P` (`v ∈ P`), then
`t ↦ (1 / 2) * ‖z t - v‖ ^ 2` is antitone on `[0, ∞)` along any Carathéodory projected flow
solution. -/
theorem antitoneOn_half_norm_sub_sq_of_isProjectedFlowSol {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {z : ℝ → E} (hz : IsProjectedFlowSol P F z)
    {v : E} (hv : v ∈ P) (hmono : ∀ x ∈ P, ⟪x - v, F x⟫_ℝ ≤ 0) :
    AntitoneOn (fun t ↦ (1 / 2 : ℝ) * ‖z t - v‖ ^ 2) (Set.Ici 0) := fun a ha _ _ hab ↦ by
  have h := half_norm_sub_sq_add_integral_le hconv hF hz hv (W := fun _ ↦ 0)
    continuousOn_const (fun x hx ↦ by simpa using hmono x hx) ha hab
  simp only [intervalIntegral.integral_zero, neg_zero] at h; linarith

/-- **Closed-ball forward invariance**: if `⟪x - v, F x⟫_ℝ ≤ 0` on convex `P` (`v ∈ P`), then
every Carathéodory projected flow solution stays in `Metric.closedBall v ‖z 0 - v‖` on `[0, ∞)`.
-/
theorem mem_closedBall_of_isProjectedFlowSol {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {z : ℝ → E} (hz : IsProjectedFlowSol P F z)
    {v : E} (hv : v ∈ P) (hmono : ∀ x ∈ P, ⟪x - v, F x⟫_ℝ ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    z t ∈ Metric.closedBall v ‖z 0 - v‖ := by
  have hanti := antitoneOn_half_norm_sub_sq_of_isProjectedFlowSol hconv hF hz hv hmono
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith [norm_nonneg (z t - v), norm_nonneg (z 0 - v)]

/-- **Carathéodory squared-norm exponential decay**: if `⟪x - v, F x⟫_ℝ ≤ -c * ‖x - v‖ ^ 2` on
convex `P` (`v ∈ P`), then `‖z t - v‖ ^ 2 ≤ ‖z 0 - v‖ ^ 2 * Real.exp (-(2 * c) * t)` for all
`t ≥ 0`. -/
theorem norm_sub_sq_le_exp_of_isProjectedFlowSol {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {z : ℝ → E} (hz : IsProjectedFlowSol P F z)
    {v : E} (hv : v ∈ P) {c : ℝ} (hdec : ∀ x ∈ P, ⟪x - v, F x⟫_ℝ ≤ -c * ‖x - v‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t - v‖ ^ 2 ≤ ‖z 0 - v‖ ^ 2 * Real.exp (-(2 * c) * t) := by
  let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖z s - v‖ ^ 2
  let e : ℝ → ℝ := fun s ↦ Real.exp (2 * c * s)
  let g : ℝ → ℝ := fun s ↦ e s * φ s
  obtain ⟨Mz, hMz⟩ := hz.lipschitzOnWith_Icc hconv hF ht
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn
    ((hz.continuousOn.mono Set.Icc_subset_Ici_self).sub continuousOn_const)
    ).isBounded.exists_norm_le
  let Rnn : ℝ≥0 := ⟨max 0 R, le_max_left 0 R⟩
  have hR_le : ∀ s ∈ Set.Icc 0 t, ‖z s - v‖ ≤ Rnn := fun s hs ↦
    (hR _ ⟨s, hs, rfl⟩).trans (le_max_right 0 R)
  have hφ_lip : LipschitzOnWith (Rnn * Mz) φ (Set.Icc 0 t) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs r hr
    have htri : |‖z s - v‖ - ‖z r - v‖| ≤ Mz * dist s r :=
      (by simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z s - v) (z r - v)
        : |‖z s - v‖ - ‖z r - v‖| ≤ ‖z s - z r‖).trans
        (by simpa only [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hMz s hs r hr)
    rw [Real.dist_eq, show φ s - φ r = (1 / 2 : ℝ) * ((‖z s - v‖ + ‖z r - v‖) *
        (‖z s - v‖ - ‖z r - v‖)) by dsimp [φ]; ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (1 / 2 : ℝ) * ((‖z s - v‖ + ‖z r - v‖) * |‖z s - v‖ - ‖z r - v‖|)
        ≤ (1 / 2 : ℝ) * ((2 * (Rnn : ℝ)) * (Mz * dist s r)) := by
          gcongr; linarith [hR_le s hs, hR_le r hr]
      _ = (Rnn * Mz : ℝ≥0) * dist s r := by simp only [NNReal.coe_mul]; ring
  have he_deriv : ∀ s : ℝ, HasDerivAt e (2 * c * e s) s := fun s ↦
    ((by simpa using (hasDerivAt_id s).const_mul (2 * c) :
      HasDerivAt (fun r : ℝ ↦ 2 * c * r) (2 * c) s)).exp.congr_deriv (by dsimp [e]; ring)
  let Benn : ℝ≥0 := ⟨Real.exp (2 * |c| * t), (Real.exp_pos _).le⟩
  have he_le : ∀ s ∈ Set.Icc 0 t, |e s| ≤ Benn := fun s hs ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self c, abs_nonneg c, hs.1, hs.2])
  let Cenn : ℝ≥0 := ⟨2 * |c| * Benn, by positivity⟩
  have he_lip : LipschitzOnWith Cenn e (Set.Icc 0 t) :=
    (convex_Icc 0 t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun s _ ↦ (he_deriv s).hasDerivWithinAt) fun s hs ↦ by
        change ‖2 * c * e s‖ ≤ 2 * |c| * Benn
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
        exact mul_le_mul_of_nonneg_left (he_le s hs) (by positivity)
  let Bφnn : ℝ≥0 := ⟨(1 / 2 : ℝ) * (Rnn : ℝ) ^ 2, by positivity⟩
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Cenn * Bφnn + Benn * (Rnn * Mz)) ?_
    rw [Set.uIcc_of_le ht, lipschitzOnWith_iff_dist_le_mul]; intro s hs r hr
    have h1 := lipschitzOnWith_iff_dist_le_mul.mp he_lip s hs r hr
    have h2 := lipschitzOnWith_iff_dist_le_mul.mp hφ_lip s hs r hr
    have hbφ : |φ r| ≤ Bφnn := by
      rw [abs_of_nonneg (by dsimp [φ]; positivity)]
      change (1 / 2 : ℝ) * ‖z r - v‖ ^ 2 ≤ (1 / 2 : ℝ) * (Rnn : ℝ) ^ 2
      nlinarith [hR_le r hr, norm_nonneg (z r - v)]
    have hbe := he_le s hs
    rw [Real.dist_eq] at h1 h2 ⊢
    calc |g s - g r| = |(e s - e r) * φ r + e s * (φ s - φ r)| := by dsimp [g]; ring_nf
      _ ≤ |e s - e r| * |φ r| + |e s| * |φ s - φ r| := by
          simpa only [abs_mul] using abs_add_le ((e s - e r) * φ r) (e s * (φ s - φ r))
      _ ≤ (Cenn * dist s r) * Bφnn + Benn * ((Rnn * Mz : ℝ≥0) * dist s r) := by gcongr
      _ = ↑(Cenn * Bφnn + Benn * (Rnn * Mz)) * dist s r := by
          simp only [NNReal.coe_add, NNReal.coe_mul]; ring
  have hae_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), deriv g s ≤ 0 := by
    refine ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0) ?_
    filter_upwards [hz.2.2, ae_restrict_mem measurableSet_Ici] with s hds hs0
    have hgd : HasDerivAt g
        (2 * c * e s * φ s + e s * ⟪z s - v, vectorFieldProj P (z s) (F (z s))⟫_ℝ) s :=
      (he_deriv s).mul (hasDerivAt_half_norm_sub_sq v hds)
    rw [hgd.deriv]
    have hvi := inner_sub_vectorFieldProj_le_zero' hconv (hz.2.1 s hs0) hv (F (z s))
    rw [inner_sub_right] at hvi
    have hds_le := le_trans (by linarith :
      ⟪z s - v, vectorFieldProj P (z s) (F (z s))⟫_ℝ ≤ ⟪z s - v, F (z s)⟫_ℝ)
      (hdec (z s) (hz.2.1 s hs0))
    rw [show 2 * c * e s * φ s + e s * ⟪z s - v, vectorFieldProj P (z s) (F (z s))⟫_ℝ =
        e s * (c * ‖z s - v‖ ^ 2 + ⟪z s - v, vectorFieldProj P (z s) (F (z s))⟫_ℝ) by
      dsimp [φ]; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hint_nonpos : ∫ s in (0 : ℝ)..t, deriv g s ≤ 0 := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_ae_restrict ht hg_ac.intervalIntegrable_deriv
        intervalIntegrable_const hae_nonpos
  have hmul := mul_le_mul_of_nonneg_right (by linarith [hg_ac.integral_deriv_eq_sub] : g t ≤ g 0)
    (mul_nonneg zero_le_two (Real.exp_pos (-(2 * c) * t)).le)
  have hlhs : g t * (2 * Real.exp (-(2 * c) * t)) = ‖z t - v‖ ^ 2 := by
    dsimp only [g, e, φ]
    rw [show Real.exp (2 * c * t) * ((1 / 2 : ℝ) * ‖z t - v‖ ^ 2) * (2 * Real.exp (-(2 * c) * t)) =
      (Real.exp (2 * c * t) * Real.exp (-(2 * c) * t)) * ‖z t - v‖ ^ 2 by ring, ← Real.exp_add]
    simp
  have hrhs : g 0 * (2 * Real.exp (-(2 * c) * t)) = ‖z 0 - v‖ ^ 2 * Real.exp (-(2 * c) * t) := by
    dsimp only [g, e, φ]; simp; ring
  rwa [hlhs, hrhs] at hmul

/-- **Carathéodory norm exponential decay**: if `⟪x - v, F x⟫_ℝ ≤ -c * ‖x - v‖ ^ 2` on convex `P`
(`v ∈ P`), then `‖z t - v‖ ≤ ‖z 0 - v‖ * Real.exp (-c * t)` for all `t ≥ 0`. -/
theorem norm_sub_le_exp_of_isProjectedFlowSol {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {z : ℝ → E} (hz : IsProjectedFlowSol P F z)
    {v : E} (hv : v ∈ P) {c : ℝ} (hdec : ∀ x ∈ P, ⟪x - v, F x⟫_ℝ ≤ -c * ‖x - v‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t - v‖ ≤ ‖z 0 - v‖ * Real.exp (-c * t) := by
  have hsq := norm_sub_sq_le_exp_of_isProjectedFlowSol hconv hF hz hv hdec ht
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Real.exp_natCast_mul]
  convert hsq using 2
  congr 1; ring

private lemma limit_evi_of_tendsto {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {K : Set E} (hK : IsCompact K) (hKP : K ⊆ P)
    {z z_tilde : ℝ → E} (hz : IsProjectedFlowSol P F z) (hzK : ∀ t ≥ 0, z t ∈ K)
    (hztK : ∀ t ≥ 0, z_tilde t ∈ K) {τ : ℕ → ℝ} (hτ0 : ∀ k, 0 ≤ τ k)
    (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (z_tilde t)))
    {w : E} (hw : w ∈ P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 / 2 : ℝ) * ‖z_tilde b - w‖ ^ 2 - (1 / 2 : ℝ) * ‖z_tilde a - w‖ ^ 2 ≤
      ∫ r in a..b, ⟪z_tilde r - w, F (z_tilde r)⟫_ℝ := by
  have hlhs : Tendsto
      (fun k ↦ (1 / 2 : ℝ) * ‖z (τ k + b) - w‖ ^ 2 - (1 / 2 : ℝ) * ‖z (τ k + a) - w‖ ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ‖z_tilde b - w‖ ^ 2 - (1 / 2 : ℝ) * ‖z_tilde a - w‖ ^ 2)) :=
    (tendsto_const_nhds.mul (((hlim b (ha.trans hab)).sub tendsto_const_nhds).norm.pow 2)).sub
      (tendsto_const_nhds.mul (((hlim a ha).sub tendsto_const_nhds).norm.pow 2))
  have hrhs := tendsto_integral_comp_shift (Ψ := fun x ↦ ⟪x - w, F x⟫_ℝ) hK hz.continuousOn hzK
    hztK hτ0 hlim ((continuousOn_id.sub continuousOn_const).inner (hF.mono hKP)) ha hab
  exact le_of_tendsto_of_tendsto' hlhs hrhs fun k ↦
    half_norm_sub_sq_le_integral_inner hconv hF (hz.shift (hτ0 k)) hw ha hab

private lemma integral_dissipation_eq_zero_of_limit {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} (hF : ContinuousOn F P) {K : Set E} (hK : IsCompact K) (hKP : K ⊆ P)
    {z z_tilde : ℝ → E} (hz : IsProjectedFlowSol P F z) (hzK : ∀ t ≥ 0, z t ∈ K)
    (hztK : ∀ t ≥ 0, z_tilde t ∈ K) {τ : ℕ → ℝ} (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ_top : Tendsto τ atTop atTop)
    (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (z_tilde t)))
    {v : E} (hv : v ∈ P) {W : E → ℝ} (hW : ContinuousOn W P)
    (hW_nonneg : ∀ x ∈ P, 0 ≤ W x) (hdiss : ∀ x ∈ P, ⟪x - v, F x⟫_ℝ ≤ -W x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ r in a..b, W (z_tilde r) ≤ 0 := by
  have hanti := antitoneOn_half_norm_sub_sq_of_isProjectedFlowSol hconv hF hz hv
    (fun x hx ↦ (hdiss x hx).trans (neg_nonpos.mpr (hW_nonneg x hx)))
  have hV_const : ∀ t ≥ 0,
      (1 / 2 : ℝ) * ‖z_tilde t - v‖ ^ 2 = (1 / 2 : ℝ) * ‖z_tilde 0 - v‖ ^ 2 := fun t ht ↦
    Dynamics.lasalle_constancy_of_antitoneOn hzK hztK hτ0 hτ_top hlim
      (by fun_prop : Continuous fun x : E ↦ (1 / 2 : ℝ) * ‖x - v‖ ^ 2).continuousOn hanti ht
  have hlhs := tendsto_integral_comp_shift hK hz.continuousOn hzK hztK hτ0 hlim (hW.mono hKP) ha hab
  have hrhs : Tendsto
      (fun k ↦ (1 / 2 : ℝ) * ‖z (τ k + a) - v‖ ^ 2 - (1 / 2 : ℝ) * ‖z (τ k + b) - v‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : (1 / 2 : ℝ) * ‖z_tilde a - v‖ ^ 2 - (1 / 2 : ℝ) * ‖z_tilde b - v‖ ^ 2 = 0 := by
      rw [hV_const a ha, hV_const b (ha.trans hab), sub_self]
    rw [← h0]
    exact (tendsto_const_nhds.mul (((hlim a ha).sub tendsto_const_nhds).norm.pow 2)).sub
      (tendsto_const_nhds.mul (((hlim b (ha.trans hab)).sub tendsto_const_nhds).norm.pow 2))
  exact le_of_tendsto_of_tendsto' hlhs hrhs fun k ↦ by
    linarith [half_norm_sub_sq_add_integral_le hconv hF (hz.shift (hτ0 k)) hv hW hdiss ha hab]

end EvolutionVariationalInequality

/-! ### 3. Unconditional Projected LaSalle's Invariance Principle -/

section ProjectedLaSalle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma ae_hasDerivAt_pos_of_lipschitzOn {z_tilde : ℝ → E} {M : ℝ≥0}
    (hlip : ∀ S ⊆ Set.Ici (0 : ℝ), LipschitzOnWith M z_tilde S) :
    ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      HasDerivAt z_tilde (deriv z_tilde t) t ∧ 0 < t := by
  have hae_n : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) (n : ℝ))),
      HasDerivAt z_tilde (deriv z_tilde t) t := fun n ↦ by
    obtain ⟨_, -, -, hu_ae⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn
      (Nat.cast_nonneg n) (hlip _ Set.Icc_subset_Ici_self)
    exact hu_ae.mono fun t ht ↦ by rw [ht.1.deriv]; exact ht.1
  have hcover : Set.Ici (0 : ℝ) = ⋃ n : ℕ, Set.Icc (0 : ℝ) (n : ℝ) := by
    ext t; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge t; ⟨n, ht, hn⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  refine (?_ : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      HasDerivAt z_tilde (deriv z_tilde t) t).and ae_pos_Ici
  rw [hcover, ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)]
  filter_upwards [ae_all_iff.mpr fun n ↦
    (ae_restrict_iff' measurableSet_Icc).mp (hae_n n)] with t ht hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  exact ht n hn

/-- **Unconditional Projected LaSalle Invariance Principle**: for a Carathéodory projected flow
solution `z` on a closed convex set `P` in a finite-dimensional real Hilbert space, with `F` and
`W ≥ 0` continuous on `P` and `⟪x - v, F x⟫_ℝ ≤ -W x` on `P` (`v ∈ P`), there exist an
$\omega$-limit point `z_bar ∈ P` and a Carathéodory projected flow solution `z_tilde` starting at
`z_bar` such that `W (z_tilde t) = 0` for all `t ≥ 0` and `z (τ n + t) → z_tilde t` along a
divergent nonnegative sequence `τ n → +∞`. -/
theorem exists_omegaLimit_isProjectedFlowSol_of_lasalle {P : Set E}
    (hcl : IsClosed P) (hconv : Convex ℝ P) {F : E → E} (hF : ContinuousOn F P)
    {z : ℝ → E} (hz : IsProjectedFlowSol P F z) {v : E} (hv : v ∈ P)
    {W : E → ℝ} (hW : ContinuousOn W P) (hW_nonneg : ∀ x ∈ P, 0 ≤ W x)
    (hdiss : ∀ x ∈ P, ⟪x - v, F x⟫_ℝ ≤ -W x) :
    ∃ z_bar ∈ P, ∃ z_tilde : ℝ → E,
      z_tilde 0 = z_bar ∧
      IsProjectedFlowSol P F z_tilde ∧
      (∀ t ≥ 0, W (z_tilde t) = 0) ∧
      (∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ (∀ n, 0 ≤ τ n) ∧
        ∀ t ≥ 0, Tendsto (fun n ↦ z (τ n + t)) atTop (𝓝 (z_tilde t))) := by
  let K : Set E := P ∩ Metric.closedBall v ‖z 0 - v‖
  have hK : IsCompact K := (isCompact_closedBall v ‖z 0 - v‖).inter_left hcl
  have hKP : K ⊆ P := Set.inter_subset_left
  have hzK : ∀ t ≥ 0, z t ∈ K := fun t ht ↦ ⟨hz.2.1 t ht,
    mem_closedBall_of_isProjectedFlowSol hconv hF hz hv
      (fun x hx ↦ (hdiss x hx).trans (neg_nonpos.mpr (hW_nonneg x hx))) ht⟩
  obtain ⟨M₀, hM₀⟩ := (hK.image_of_continuousOn (hF.mono hKP)).isBounded.exists_norm_le
  let M : ℝ≥0 := ⟨max 0 M₀, le_max_left 0 M₀⟩
  have hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s| :=
    hz.lipschitzOnWith_Ici_of_bound hconv fun t ht ↦
      (hM₀ (F (z t)) ⟨z t, hzK t ht, rfl⟩).trans (le_max_right 0 M₀)
  obtain ⟨z_bar, hz_bar_K, τ, hτ0, -, hτ_top, hv₀⟩ :=
    Dynamics.exists_shiftedLimitCurve_of_isCompact_of_lipschitz hK hzK hzLip
  obtain ⟨hz0, hcl_lim, hztLip, hlim, -⟩ := hv₀ 0
  let z_tilde : ℝ → E := Dynamics.shiftedLimitCurve z τ 0
  have hztK : ∀ t ≥ 0, z_tilde t ∈ K := fun t ht ↦ (hcl_lim t ht).2
  have hztP : ∀ t ≥ 0, z_tilde t ∈ P := fun t ht ↦ hKP (hztK t ht)
  have hztLip_on : ∀ S ⊆ Set.Ici (0 : ℝ), LipschitzOnWith M z_tilde S := fun S hS ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hztLip t (hS ht) s (hS hs)
  have hzt_cont : ContinuousOn z_tilde (Set.Ici 0) := (hztLip_on _ Subset.rfl).continuousOn
  have hW_zero : ∀ t ≥ 0, W (z_tilde t) = 0 := fun t ht ↦ by
    by_contra hne
    have hpos : 0 < W (z_tilde t) := lt_of_le_of_ne (hW_nonneg _ (hztP t ht)) (Ne.symm hne)
    set c : ℝ := W (z_tilde t) / 2
    have hWzt_cont : ContinuousOn (fun r ↦ W (z_tilde r)) (Set.Ici 0) :=
      hW.comp hzt_cont fun r hr ↦ hztP r hr
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hWzt_cont t ht) c (half_pos hpos)
    have hge_c : ∀ r ∈ Set.Icc t (t + δ / 2), c ≤ W (z_tilde r) := fun r hr ↦ by
      have hcl_W := hδ_ball (ht.trans hr.1) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2])
      rw [Real.dist_eq] at hcl_W
      linarith [(abs_lt.mp hcl_W).1, show W (z_tilde t) - c = c by dsimp [c]; ring]
    have hint_ge : c * (δ / 2) ≤ ∫ r in t..(t + δ / 2), W (z_tilde r) := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
        mul_comm] using intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hWzt_cont.mono fun r (hr : r ∈ Set.Icc t (t + δ / 2)) ↦
          ht.trans hr.1).intervalIntegrable_of_Icc (μ := volume) (by linarith)) hge_c
    have hint_le := integral_dissipation_eq_zero_of_limit hconv hF hK hKP hz hzK hztK hτ0 hτ_top
      hlim hv hW hW_nonneg hdiss ht (by linarith : t ≤ t + δ / 2)
    have hc : 0 < c := half_pos hpos
    nlinarith
  have hzt_ac : ∀ T : ℝ, 0 ≤ T → ODE.IsAbsolutelyContinuousOn z_tilde 0 T := fun T hT ↦ by
    obtain ⟨u, hu_int, hu_rep, -⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT (hztLip_on _ Set.Icc_subset_Ici_self)
    exact ⟨u, hu_int, hu_rep⟩
  have hae_sol : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      HasDerivAt z_tilde (vectorFieldProj P (z_tilde t) (F (z_tilde t))) t := by
    filter_upwards [ae_hasDerivAt_pos_of_lipschitzOn hztLip_on] with t ⟨hdt, ht_pos⟩
    have hnorm : ∀ w ∈ P, ⟪F (z_tilde t) - deriv z_tilde t, w - z_tilde t⟫_ℝ ≤ 0 := fun w hw ↦ by
      let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖z_tilde s - w‖ ^ 2
      let g : ℝ → ℝ := fun r ↦ ⟪z_tilde r - w, F (z_tilde r)⟫_ℝ
      have h2 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[≠] t) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin
          fun h (hh : 0 < h) ↦ ne_of_gt (lt_add_of_pos_right t hh)⟩
        simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := t)).add
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      have hφ_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (t + h) - φ t)) (𝓝[>] 0)
          (𝓝 ⟪z_tilde t - w, deriv z_tilde t⟫_ℝ) :=
        ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_half_norm_sub_sq w hdt)).comp h2).congr
          fun h ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left, φ]
      have hg_slope := tendsto_inv_mul_integral_nhdsGT_zero (g := g) ht_pos
        ((hzt_cont.sub continuousOn_const).inner (hF.comp hzt_cont fun r hr ↦ hztP r hr))
      have hineq := le_of_tendsto_of_tendsto hφ_slope hg_slope
        (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦
          mul_le_mul_of_nonneg_left
            (limit_evi_of_tendsto hconv hF hK hKP hz hzK hztK hτ0 hlim hw ht_pos.le (by linarith))
            (inv_nonneg.mpr hh.le))
      have hrew : ⟪F (z_tilde t) - deriv z_tilde t, w - z_tilde t⟫_ℝ =
          ⟪z_tilde t - w, deriv z_tilde t⟫_ℝ - ⟪z_tilde t - w, F (z_tilde t)⟫_ℝ := by
        rw [real_inner_comm (w - z_tilde t), show w - z_tilde t = -(z_tilde t - w) by abel,
          inner_neg_left, inner_sub_right]; ring
      linarith
    rwa [← vectorFieldProj_eq_of_mem_tangentConeAt_of_normal hconv (hztP t ht_pos.le)
      (mem_tangentConeAt_of_hasDerivAt_mem_Ici ht_pos.le hztP hdt) hnorm
      (ODE.inner_eq_zero_of_mem_normalCone_of_hasDerivAt ht_pos (fun s hs ↦ hztP s hs) hdt hnorm)]
  exact ⟨z_bar, hKP hz_bar_K, z_tilde, hz0, ⟨hzt_ac, hztP, hae_sol⟩, hW_zero,
    ⟨τ, hτ_top, hτ0, hlim⟩⟩

/-- **Unconditional Projected LaSalle Convergence Theorem**: under the hypotheses of
`exists_omegaLimit_isProjectedFlowSol_of_lasalle`, if every Carathéodory projected trajectory in
`{x ∈ P | W x = 0}` starts at a projected equilibrium
(`vectorFieldProj P (z_tilde 0) (F (z_tilde 0)) = 0`) and every projected equilibrium `z_bar ∈ P`
satisfies `∀ x ∈ P, ⟪x - z_bar, F x⟫_ℝ ≤ 0`, then `z t` converges as `t → +∞` to some projected
equilibrium `z_bar ∈ P`. -/
theorem tendsto_of_projectedLaSalle {P : Set E}
    (hcl : IsClosed P) (hconv : Convex ℝ P) {F : E → E} (hF : ContinuousOn F P)
    {z : ℝ → E} (hz : IsProjectedFlowSol P F z) {v : E} (hv : v ∈ P)
    {W : E → ℝ} (hW : ContinuousOn W P) (hW_nonneg : ∀ x ∈ P, 0 ≤ W x)
    (hdiss : ∀ x ∈ P, ⟪x - v, F x⟫_ℝ ≤ -W x)
    (heq_zero : ∀ z_tilde : ℝ → E, IsProjectedFlowSol P F z_tilde →
      (∀ t ≥ 0, W (z_tilde t) = 0) → vectorFieldProj P (z_tilde 0) (F (z_tilde 0)) = 0)
    (hlyap : ∀ z_bar ∈ P, vectorFieldProj P z_bar (F z_bar) = 0 →
      ∀ x ∈ P, ⟪x - z_bar, F x⟫_ℝ ≤ 0) :
    ∃ z_bar ∈ P, vectorFieldProj P z_bar (F z_bar) = 0 ∧ Tendsto z atTop (𝓝 z_bar) := by
  obtain ⟨z_bar, hz_bar_P, z_tilde, hz0, hzt_sol, hzt_W, τ, _, hτ0, hlim⟩ :=
    exists_omegaLimit_isProjectedFlowSol_of_lasalle hcl hconv hF hz hv hW hW_nonneg hdiss
  have hproj0 : vectorFieldProj P z_bar (F z_bar) = 0 := by
    rw [← hz0]; exact heq_zero z_tilde hzt_sol hzt_W
  exact ⟨z_bar, hz_bar_P, hproj0, tendsto_norm_zero_of_antitoneOn
    (antitoneOn_half_norm_sub_sq_of_isProjectedFlowSol hconv hF hz hz_bar_P
      (hlyap z_bar hz_bar_P hproj0)) hτ0 (by simpa only [add_zero, hz0] using hlim 0 le_rfl)⟩

end ProjectedLaSalle

/-! ### 4. Unconstrained LaSalle Convergence Helper -/

section UnconstrainedLaSalle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- **Unconstrained autonomous LaSalle convergence theorem**: on a proper real inner product space,
if `F` is continuous, `z` solves $\dot{z}(t) = F(z(t))$ on `[0, ∞)`, `W ≥ 0` is continuous with
`⟪x - v, F x⟫_ℝ ≤ -W x`, every forward solution in `{W = 0}` has `F (z_tilde 0) = 0`, and every
equilibrium `z_bar` of `F` satisfies `∀ x, ⟪x - z_bar, F x⟫_ℝ ≤ 0`, then `z t` converges as
`t → +∞` to an equilibrium `z_bar` (`F z_bar = 0`). -/
theorem tendsto_of_unconstrainedLaSalle {F : E → E} (hF : Continuous F)
    {z : ℝ → E} (hz : ∀ t ≥ 0, HasDerivAt z (F (z t)) t) {v : E}
    {W : E → ℝ} (hW : Continuous W) (hW_nonneg : ∀ x, 0 ≤ W x)
    (hdiss : ∀ x, ⟪x - v, F x⟫_ℝ ≤ -W x)
    (heq_zero : ∀ z_tilde : ℝ → E, (∀ t ≥ 0, HasDerivAt z_tilde (F (z_tilde t)) t) →
      (∀ t ≥ 0, W (z_tilde t) = 0) → F (z_tilde 0) = 0)
    (hlyap : ∀ z_bar : E, F z_bar = 0 → ∀ x, ⟪x - z_bar, F x⟫_ℝ ≤ 0) :
    ∃ z_bar : E, F z_bar = 0 ∧ Tendsto z atTop (𝓝 z_bar) := by
  have hV_deriv := fun (u : E) (t : ℝ) (ht : 0 ≤ t) ↦ hasDerivAt_half_norm_sub_sq u (hz t ht)
  have hV_anti : ∀ u : E, (∀ x, ⟪x - u, F x⟫_ℝ ≤ 0) →
      AntitoneOn (fun s ↦ (1 / 2 : ℝ) * ‖z s - u‖ ^ 2) (Set.Ici 0) := fun u hu a ha _ _ hab ↦ by
    simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using
      TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
        (fun s hs ↦ (hV_deriv u s (ha.trans hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hV_deriv u s (ha.trans hs)).hasDerivWithinAt)
        (fun s _ ↦ by simpa using hu (z s)) hab
  let K : Set E := Metric.closedBall v ‖z 0 - v‖
  have hK : IsCompact K := isCompact_closedBall v ‖z 0 - v‖
  have hzK : ∀ t ≥ 0, z t ∈ K := fun t ht ↦ by
    have h := hV_anti v (fun x ↦ (hdiss x).trans (neg_nonpos.mpr (hW_nonneg x))) le_rfl ht ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [norm_nonneg (z t - v), norm_nonneg (z 0 - v)]
  obtain ⟨M, hMK⟩ := (hK.image hF).isBounded.exists_norm_le
  have hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ (hz r hr).hasDerivWithinAt)
        (fun r hr ↦ hMK (F (z r)) ⟨z r, hzK r hr, rfl⟩) hs ht
  obtain ⟨z_bar, -, τ, hτ0, -, hτ_top, hz0, hcl, hlim, -, hzt_deriv⟩ :=
    Dynamics.exists_shiftedLimitCurve_hasDerivAt_of_autonomous hK hzK hF.continuousOn
      (fun t ht ↦ (hz t ht).hasDerivWithinAt)
  have hFz_bar : F z_bar = 0 := by
    rw [← hz0]
    exact heq_zero _ hzt_deriv fun t ht ↦
      Dynamics.eq_zero_of_hasDerivWithinAt_le_neg hzK (fun u hu ↦ (hcl u hu).2) hτ0 hτ_top hlim
        hzLip ⟨0, by rintro _ ⟨s, -, rfl⟩; positivity⟩
        (fun u hu ↦ (hV_deriv v u hu).hasDerivWithinAt) (fun u _ ↦ hdiss (z u))
        hW.continuousOn (fun x _ ↦ hW_nonneg x) ht
  exact ⟨z_bar, hFz_bar, tendsto_norm_zero_of_antitoneOn
    (hV_anti z_bar (hlyap z_bar hFz_bar)) hτ0 (by simpa only [add_zero, hz0] using hlim 0 le_rfl)⟩

end UnconstrainedLaSalle

/-! ### 5. Nontrivial Concrete Witnesses -/

section ConcreteWitnesses

private lemma tangentConeAt_Ici_of_pos {x : ℝ} (hx : 0 < x) :
    tangentConeAt ℝ≥0 (Set.Ici (0 : ℝ)) x = Set.univ := by
  have heq : 𝓝[Set.Ici (0 : ℝ)] x = 𝓝[Set.univ] x := by
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hx), nhdsWithin_univ]
  rw [tangentConeAt_congr heq, tangentConeAt_univ]

/-- **Active projected LaSalle witness on `[0, ∞)`**: for `P = Set.Ici (0 : ℝ)`, `F x = -x`,
`W x = x ^ 2`, and `z t = Real.exp (-t)`, verifies `IsProjectedFlowSol P F z`, exponential decay,
and convergence via `tendsto_of_projectedLaSalle` to `0 ∈ P`. -/
private theorem projectedFlowSol_expDecay_witness :
    let P : Set ℝ := Set.Ici 0
    let F : ℝ → ℝ := fun x ↦ -x
    let z : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsProjectedFlowSol P F z ∧
      (∀ t ≥ 0, ‖z t - 0‖ ≤ ‖z 0 - 0‖ * Real.exp (-1 * t)) ∧
      (∃ z_bar ∈ P, vectorFieldProj P z_bar (F z_bar) = 0 ∧ Tendsto z atTop (𝓝 z_bar)) := by
  intro P F z
  have hP_conv : Convex ℝ P := convex_Ici 0
  have hzP : ∀ t ≥ 0, z t ∈ P := fun t _ ↦ (Real.exp_pos (-t)).le
  have hproj_pos : ∀ {x : ℝ}, 0 < x → ∀ w : ℝ, vectorFieldProj P x w = w := fun {x} hx w ↦ by
    rw [vectorFieldProj_eq_hilbertProjection hP_conv hx.le]
    exact GameTheory.hilbertProjection_eq_self _ _ _
      (by rw [tangentConeAt_Ici_of_pos hx]; trivial)
  have hzSol : IsProjectedFlowSol P F z :=
    isProjectedFlowSol_of_hasDerivAt hP_conv continuous_neg.continuousOn hzP fun t _ ↦ by
      rw [hproj_pos (Real.exp_pos (-t))]
      simpa [z, F] using (hasDerivAt_id t).neg.exp
  have hdec : ∀ x ∈ P, ⟪x - 0, F x⟫_ℝ ≤ -(1 : ℝ) * ‖x - 0‖ ^ 2 := fun x _ ↦ by
    change (-x) * (x - 0) ≤ -(1 : ℝ) * ‖x - 0‖ ^ 2
    rw [sub_zero, Real.norm_eq_abs, sq_abs]; linarith
  refine ⟨hzSol, fun t ht ↦ norm_sub_le_exp_of_isProjectedFlowSol hP_conv
      continuous_neg.continuousOn hzSol (Set.mem_Ici.mpr le_rfl) hdec ht,
    tendsto_of_projectedLaSalle isClosed_Ici hP_conv continuous_neg.continuousOn hzSol
      (Set.mem_Ici.mpr le_rfl) (W := fun x ↦ x ^ 2) (continuous_pow 2).continuousOn
      (fun x _ ↦ sq_nonneg x) (fun x _ ↦ by change (-x) * (x - 0) ≤ -x ^ 2; linarith)
      (fun z_tilde _ hW0 ↦ by
        rw [sq_eq_zero_iff.mp (hW0 0 le_rfl)]
        simpa [F] using vectorFieldProj_zero hP_conv (Set.mem_Ici.mpr le_rfl))
      (fun z_bar hz_bar hproj0 x _ ↦ by
        have hvi : (0 - z_bar) * (-z_bar) ≤ 0 :=
          (vectorFieldProj_eq_zero_iff_inner_le_zero hP_conv hz_bar (F z_bar)).mp
            hproj0 0 (Set.mem_Ici.mpr le_rfl)
        rw [show z_bar = 0 by nlinarith [Set.mem_Ici.mp hz_bar]]
        change (-x) * (x - 0) ≤ 0; nlinarith [sq_nonneg x])⟩

/-- **Negative boundary witness**: on `P = Set.Ici (0 : ℝ)` with inward vector field `F x = 1`,
the constant boundary curve `z t = 0` remains in `P` and is smooth, yet fails to be a
Carathéodory projected flow solution because `vectorFieldProj (Set.Ici 0) 0 1 = 1 ≠ 0`. -/
private theorem not_isProjectedFlowSol_boundary_witness :
    ¬ IsProjectedFlowSol (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) := by
  intro hz
  have hvi : ((1 : ℝ) - 0) * 1 ≤ 0 :=
    (vectorFieldProj_eq_zero_iff_inner_le_zero (convex_Ici (0 : ℝ))
      (Set.mem_Ici.mpr le_rfl) (1 : ℝ)).mp (isProjectedFlowSol_const_iff.mp hz).2 1
      (Set.mem_Ici.mpr zero_le_one)
  linarith

end ConcreteWitnesses

end PaperLib.Optimization

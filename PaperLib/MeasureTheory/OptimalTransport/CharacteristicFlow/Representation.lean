/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.MeasureTheory.OptimalTransport.CharacteristicFlow.LocalODE
public import PaperLib.MeasureTheory.OptimalTransport.CharacteristicFlow.SmoothDuhamel
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint

/-!
# Characteristic Flow Representation for the Continuity Equation

This module proves the characteristic-flow representation theorem for distributional solutions of
the continuity equation driven by a locally Lipschitz Carathéodory vector field on a
finite-dimensional real normed space `E` (Ambrosio–Gigli–Savaré, Proposition 8.1.8), building on
the space-time mollification and smooth Duhamel infrastructure in
`PaperLib.MeasureTheory.OptimalTransport.CharacteristicFlow.SmoothDuhamel`:

1. **Localized cutoff Duhamel estimate**
   (`MeasureTheory.abs_integral_cutoff_sub_nonautFlow_le`): for a narrowly continuous curve of
   finite measures `ν : ℝ → FiniteMeasure E` solving `∂ₜ νₜ + div (vₜ νₜ) = 0` on `(a, b)` with a
   local Carathéodory field `v`, every smooth spatial cutoff `χ` vanishing outside
   `closedBall 0 (2 * R)` with `‖Dχ‖ ≤ A`, every bounded continuous test function `ψ`, and every
   `t₁ ∈ [a, b]`, the difference between `∫ χ ψ dν_{t₁}` and the pullback along the retracted
   global flow `ODE.nonautFlow` of `s y ↦ v s (TauCeti.radialRetraction (2 * R) y)` is bounded by
   `B * A * ∫_a^b ∫ ‖v t y‖ dν_t(y) dt`.
2. **Fatou non-escape bound and global existence**
   (`MeasureTheory.lintegral_caraMaxSol_speed_le_of_isContinuityEquation`,
   `MeasureTheory.ae_caraRightTime_eq_right_of_isContinuityEquation`): sending `R → ∞` and a
   velocity truncation `M → ∞` diagonally via Fatou's lemma bounds the expected speed integral
   along maximal trajectories by `∫_a^b ∫ ‖v t y‖ dν_t(y) dt < ∞`, showing that `(ν a)`-almost
   every initial point has `ODE.caraRightTime v a b a x = b` and a unique continuous integral
   solution on `[a, b]`.
3. **Characteristic flow API and pushforward representation** (`ODE.nonautFlow`,
   `MeasureTheory.eq_map_nonautFlow_of_isContinuityEquation`,
   `MeasureTheory.eq_map_nonautFlow_of_isContinuityEquation_Ico`,
   `MeasureTheory.ae_nonautFlow_trans_of_isContinuityEquation`): proves regularity, uniqueness, and
   semigroup properties of `ODE.nonautFlow` for local Carathéodory fields, proves
   `(ν t : Measure E) = (ν a : Measure E).map (fun x ↦ ODE.nonautFlow v a b a x t)` for every
   `t ∈ [a, b]` (as well as the subinterval version starting from any `t₀ ∈ [a, b)` and the a.e.
   flow semigroup identity), and provides a concrete translation witness.

## Main declarations

* `MeasureTheory.abs_integral_cutoff_sub_nonautFlow_le`
* `MeasureTheory.lintegral_caraMaxSol_speed_le_of_isContinuityEquation`
* `MeasureTheory.ae_caraRightTime_eq_right_of_isContinuityEquation`
* `MeasureTheory.continuousOn_nonautFlow_of_exists`,
  `MeasureTheory.nonautFlow_eq_integral_of_exists`,
  `MeasureTheory.absolutelyContinuousOnInterval_nonautFlow_of_isLocalCaratheodoryField`,
  `MeasureTheory.ae_hasDerivAt_nonautFlow_of_isLocalCaratheodoryField`,
  `MeasureTheory.eqOn_nonautFlow_of_integral_of_isLocalCaratheodoryField`,
  `MeasureTheory.nonautFlow_eq_caraMaxSol`, `MeasureTheory.nonautFlow_comp_of_exists`,
  `MeasureTheory.aemeasurable_nonautFlow`
* `MeasureTheory.eq_map_nonautFlow_of_isContinuityEquation`
* `MeasureTheory.eq_map_nonautFlow_of_isContinuityEquation_Ico`
* `MeasureTheory.ae_nonautFlow_trans_of_isContinuityEquation`
* `MeasureTheory.nonautFlow_const_translation_eq`,
  `MeasureTheory.isContinuityEquation_const_translation_witness`

## References

* Nicholas Karris, Evangelos A. Nikitopoulos, Ioannis G. Kevrekidis, Seungjoon Lee, Alexander
  Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
  Systems*, arXiv:2408.01857 (2025) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators BoundedContinuousFunction ContDiff Convolution ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Localized Cutoff Duhamel Estimate for Local Carathéodory Fields -/

section CutoffDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma stMollify_isGlobalCaratheodoryField
    {vR : ℝ → E → E} {M L : ℝ → ℝ} {a b : ℝ} (m : Measure E) [m.IsAddHaarMeasure]
    (η : ContDiffBump (0 : ℝ)) (ρ : ContDiffBump (0 : E))
    (hvR_meas : Measurable (uncurry vR))
    (hloc : LocallyIntegrable (uncurry ((Icc a b).indicator vR)) (volume.prod m))
    (hM : IntegrableOn M (Icc a b)) (hL : IntegrableOn L (Icc a b))
    (hM0 : ∀ t, 0 ≤ M t) (hL0 : ∀ t, 0 ≤ L t)
    (hM_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖vR t x‖ ≤ M t)
    (hL_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y : E, ‖vR t x - vR t y‖ ≤ L t * ‖x - y‖) :
    ODE.IsGlobalCaratheodoryField (stMollify m η ρ a b vR) a b := by
  let Mk : ℝ → ℝ := η.normed volume ⋆[lsmul ℝ ℝ, volume] (Icc a b).indicator M
  let Lk : ℝ → ℝ := η.normed volume ⋆[lsmul ℝ ℝ, volume] (Icc a b).indicator L
  have hMk_int : Integrable Mk volume :=
    η.integrable_normed.integrable_convolution (lsmul ℝ ℝ)
      ((integrable_indicator_iff measurableSet_Icc).mpr hM)
  have hLk_int : Integrable Lk volume :=
    η.integrable_normed.integrable_convolution (lsmul ℝ ℝ)
      ((integrable_indicator_iff measurableSet_Icc).mpr hL)
  exact (ODE.isGlobalCaratheodoryField_iff _ a b).mpr
    ⟨fun _ ↦ ((contDiff_stMollify m η ρ hloc).continuous.comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable,
      Mk, Lk, hMk_int.integrableOn, hLk_int.integrableOn,
      fun t ↦ by
        dsimp only [Mk]
        rw [convolution_def]
        exact integral_nonneg fun s ↦ by
          simp only [lsmul_apply, smul_eq_mul]
          exact mul_nonneg (η.nonneg_normed s) (indicator_nonneg (fun r _ ↦ hM0 r) _),
      fun t ↦ by
        dsimp only [Lk]
        rw [convolution_def]
        exact integral_nonneg fun s ↦ by
          simp only [lsmul_apply, smul_eq_mul]
          exact mul_nonneg (η.nonneg_normed s) (indicator_nonneg (fun r _ ↦ hL0 r) _),
      .of_forall fun t y ↦ norm_stMollify_le m η ρ hvR_meas hM hM_bd t y,
      .of_forall fun t y z ↦
        norm_stMollify_sub_le m η ρ hvR_meas hM hM_bd hL hL0 hL_bd t y z⟩

private lemma abs_integral_cutoff_sub_nonautFlow_le_of_contDiff {ν : ℝ → FiniteMeasure E}
    {v : ℝ → E → E} {a b t₁ R B B₁ Aχ : ℝ}
    (ht₁ : t₁ ∈ Icc a b) (hR : 0 < R) (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b)
    {χ ψ : E → ℝ} (hχ_cd : ContDiff ℝ 1 χ) (hχ_bd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ_zero : ∀ x, 2 * R < dist x 0 → χ x = 0)
    (hAχ : 0 ≤ Aχ) (hχ_df : ∀ x, ‖fderiv ℝ χ x‖ ≤ Aχ)
    (hψ_cd : ContDiff ℝ 1 ψ) (hB0 : 0 ≤ B) (hψ_bd : ∀ y, |ψ y| ≤ B)
    (hB₁0 : 0 ≤ B₁) (hψ_df : ∀ y, ‖fderiv ℝ ψ y‖ ≤ B₁) :
    |∫ y, χ y * ψ y ∂(ν t₁ : Measure E) -
      ∫ x, χ x *
        ψ (ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R) y)) a b a x t₁)
        ∂(ν a : Measure E)| ≤
      B * Aχ * ∫ t in Ioo a b, ∫ y, ‖v t y‖ ∂(ν t : Measure E) := by
  have hab : a ≤ b := ht₁.1.trans ht₁.2
  let m : Measure E := Measure.addHaar
  let vR : ℝ → E → E := fun s y ↦ v s (TauCeti.radialRetraction (2 * R) y)
  have hvR_meas : Measurable (uncurry vR) :=
    hv.measurable.comp (measurable_fst.prodMk
      ((TauCeti.lipschitzWith_radialRetraction (by positivity)).continuous.measurable.comp
        measurable_snd))
  have hvR_glob : ODE.IsGlobalCaratheodoryField vR a b :=
    hv.isGlobalCaratheodoryField_clamp (by positivity)
  obtain ⟨M, L, hM, hL, hM0, hL0, hM_bd, hL_bd⟩ := hvR_glob.exists_bounds
  let η (k : ℕ) : ContDiffBump (0 : ℝ) :=
    ContDiffBump.shrinking (by norm_num : (0 : ℝ) < 1 / 2) k
  let ρ (k : ℕ) : ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos k
  let w (k : ℕ) : ℝ → E → E := stMollify m (η k) (ρ k) a b vR
  let Lk (k : ℕ) : ℝ → ℝ := (η k).normed volume ⋆[lsmul ℝ ℝ, volume] (Icc a b).indicator L
  let Mk (k : ℕ) : ℝ → ℝ := (η k).normed volume ⋆[lsmul ℝ ℝ, volume] (Icc a b).indicator M
  have hloc := locallyIntegrable_indicator_Icc m hvR_meas hM hM_bd
  have hLk_int_eq (k : ℕ) : ∫ s, Lk k s = ∫ s in Icc a b, L s :=
    integral_normed_convolution_indicator_eq (η k) hL
  have hLk_nn (k : ℕ) (s : ℝ) : 0 ≤ Lk k s := by
    dsimp only [Lk]
    rw [convolution_def]
    exact integral_nonneg fun τ ↦ by
      simp only [lsmul_apply, smul_eq_mul]
      exact mul_nonneg ((η k).nonneg_normed τ) (indicator_nonneg (fun r _ ↦ hL0 r) _)
  have hLk_int (k : ℕ) : Integrable (Lk k) volume :=
    (η k).integrable_normed.integrable_convolution (lsmul ℝ ℝ)
      ((integrable_indicator_iff measurableSet_Icc).mpr hL)
  have hLk_Icc_le (k : ℕ) {c d : ℝ} (hcd : c ≤ d) :
      ∫ s in c..d, Lk k s ≤ ∫ s in Icc a b, L s := by
    rw [intervalIntegral.integral_of_le hcd, ← hLk_int_eq k]
    exact setIntegral_le_integral (hLk_int k) (.of_forall (hLk_nn k))
  have hstep (k : ℕ) :
      |∫ y, χ y * ψ y ∂(ν t₁ : Measure E) -
        ∫ x, χ x * ψ (ODE.nonautFlow (w k) a b a x t₁) ∂(ν a : Measure E)| ≤
        B * Aχ * (∫ t in Ioo a b, ∫ y, ‖v t y‖ ∂(ν t : Measure E)) +
        B₁ * Real.exp (∫ s in Icc a b, L s) *
          ∫ t in Ioo a b, ∫ y, χ y * ‖v t y - w k t y‖ ∂(ν t : Measure E) := by
    have hMk_cont : Continuous (Mk k) :=
      ((η k).hasCompactSupport_normed (μ := volume)).continuous_convolution_left (lsmul ℝ ℝ)
        (η k).continuous_normed
        ((integrable_indicator_iff measurableSet_Icc).mpr hM).locallyIntegrable
    have hMk_cpt : HasCompactSupport (Mk k) :=
      ((η k).hasCompactSupport_normed (μ := volume)).convolution (lsmul ℝ ℝ)
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_indicator_subset)
    obtain ⟨M_w, hM_w⟩ := hMk_cont.bounded_above_of_compact_support hMk_cpt
    have hLk_cont : Continuous (Lk k) :=
      ((η k).hasCompactSupport_normed (μ := volume)).continuous_convolution_left (lsmul ℝ ℝ)
        (η k).continuous_normed
        ((integrable_indicator_iff measurableSet_Icc).mpr hL).locallyIntegrable
    have hLk_cpt : HasCompactSupport (Lk k) :=
      ((η k).hasCompactSupport_normed (μ := volume)).convolution (lsmul ℝ ℝ)
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_indicator_subset)
    obtain ⟨K_L, hK_L⟩ := hLk_cont.bounded_above_of_compact_support hLk_cpt
    have hη_le : (η k).rOut ≤ 1 / 2 := by
      simp only [η, ContDiffBump.rOut_shrinking]
      exact div_le_self (by norm_num) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    have hdu := smooth_flow_duhamel (w := w k) (L := Lk k) (M_w := max M_w 0) (K_L := max K_L 0)
      ht₁ hν hc ((contDiff_stMollify m (η k) (ρ k) hloc).of_le (by simp))
      (fun t x ht ↦ stMollify_eq_zero_of_notMem m (η k) (ρ k) hη_le ht x)
      (le_max_right _ _)
      (fun t x ↦ (norm_stMollify_le m (η k) (ρ k) hvR_meas hM hM_bd t x).trans
        ((le_abs_self _).trans ((hM_w t).trans (le_max_left _ _))))
      (hLk_int k).integrableOn (hLk_nn k) (le_max_right _ _)
      (fun t ↦ (le_abs_self _).trans ((hK_L t).trans (le_max_left _ _)))
      (fun t x y ↦ norm_stMollify_sub_le m (η k) (ρ k) hvR_meas hM hM_bd hL hL0 hL_bd t x y)
      hχ_cd hχ_bd hAχ hχ_df hψ_cd hB0 hψ_bd hB₁0 hψ_df
    refine hdu.trans (add_le_add le_rfl ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hLk_Icc_le k (by linarith))) hB₁0) ?_
    exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      integral_nonneg fun y ↦ mul_nonneg (hχ_bd y).1 (norm_nonneg _)
  have htend_err : Tendsto (fun k ↦
      ∫ t in Ioo a b, ∫ y, χ y * ‖v t y - w k t y‖ ∂(ν t : Measure E)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set mass : ℝ := (ν a : Measure E).real univ
    have hmass_nn : 0 ≤ mass := measureReal_nonneg
    obtain ⟨N, hN⟩ := exists_dom_stMollify_sub_lt m hvR_meas hM hM_bd hL hL0 hL_bd
      (isCompact_closedBall (0 : E) (2 * R)) (div_pos hε (by linarith : 0 < mass + 1))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨g, hg_int, hg_nn, hg_lt, hg_ae⟩ := hN k hk
    have hnonneg : 0 ≤ ∫ t in Ioo a b, ∫ y, χ y * ‖v t y - w k t y‖ ∂(ν t : Measure E) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        integral_nonneg fun y ↦ mul_nonneg (hχ_bd y).1 (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have hpt_t : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (∫ y, χ y * ‖v t y - w k t y‖ ∂(ν t : Measure E)) ≤ mass * g t := by
      filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioo,
        hc.ae_isFiniteMeasure_and_integrable] with t ht_g ht_ioo ⟨_, hvi⟩
      have hmass_t : (ν t : Measure E).real univ = mass := by
        simp only [mass, measureReal_def,
          hc.measure_univ_eq hν (Ioo_subset_Icc_self ht_ioo) (left_mem_Icc.mpr hab)]
      have hle_y : ∀ y, χ y * ‖v t y - w k t y‖ ≤ g t := fun y ↦ by
        by_cases hy : 2 * R < dist y 0
        · rw [hχ_zero y hy, zero_mul]; exact hg_nn t
        · have hy_mem : y ∈ closedBall (0 : E) (2 * R) := mem_closedBall.mpr (not_lt.mp hy)
          have hv_eq : v t y = vR t y := by
            dsimp only [vR]
            rw [TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.mp hy_mem)]
          rw [hv_eq, norm_sub_rev]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_bd y).2).trans (ht_g y hy_mem)
      have hχ_int : Integrable (fun y ↦ χ y * ‖v t y - w k t y‖) (ν t : Measure E) := by
        have hm : Measurable fun y ↦ χ y * ‖v t y - w k t y‖ :=
          hχ_cd.continuous.measurable.mul
            ((hc.measurable_velocity.comp measurable_prodMk_left).sub
              ((contDiff_stMollify m (η k) (ρ k) hloc).continuous.comp
                (Continuous.prodMk_right t)).measurable).norm
        exact (integrable_const (g t)).mono' hm.aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hχ_bd y).1 (norm_nonneg _))]
            exact hle_y y)
      calc ∫ y, χ y * ‖v t y - w k t y‖ ∂(ν t : Measure E)
        _ ≤ ∫ _, g t ∂(ν t : Measure E) := integral_mono hχ_int (integrable_const _) hle_y
        _ = mass * g t := by rw [integral_const, smul_eq_mul, hmass_t]
    have hint_lhs : IntegrableOn (fun t ↦ ∫ y, χ y * ‖v t y - w k t y‖ ∂(ν t : Measure E))
        (Ioo a b) := by
      have hF : Measurable (uncurry fun t y ↦ χ y * ‖v t y - w k t y‖) :=
        (hχ_cd.continuous.measurable.comp measurable_snd).mul
          (hc.measurable_velocity.sub
            (contDiff_stMollify m (η k) (ρ k) hloc).continuous.measurable).norm
      have hae_fin : ∀ᵐ t ∂volume.restrict (Ioo a b), (ν t : Measure E) univ ≠ (∞ : ℝ≥0∞) :=
        .of_forall fun _ ↦ measure_ne_top _ _
      refine (hg_int.const_mul mass).mono'
        (hF.stronglyMeasurable.aestronglyMeasurable_integral_measure hc.measurable hae_fin) ?_
      filter_upwards [hpt_t] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ mul_nonneg (hχ_bd y).1 (norm_nonneg _))]
      exact ht
    calc ∫ t in Ioo a b, ∫ y, χ y * ‖v t y - w k t y‖ ∂(ν t : Measure E)
      _ ≤ ∫ t in Ioo a b, mass * g t :=
          setIntegral_mono_ae_restrict hint_lhs (hg_int.const_mul mass) hpt_t
      _ = mass * ∫ t in Ioo a b, g t := integral_const_mul mass _
      _ ≤ mass * (ε / (mass + 1)) := mul_le_mul_of_nonneg_left hg_lt.le hmass_nn
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have hwk_glob (k : ℕ) : ODE.IsGlobalCaratheodoryField (w k) a b :=
    stMollify_isGlobalCaratheodoryField m (η k) (ρ k) hvR_meas hloc hM hL hM0 hL0 hM_bd hL_bd
  have htend_flow (x : E) : Tendsto (fun k ↦ ODE.nonautFlow (w k) a b a x t₁) atTop
      (𝓝 (ODE.nonautFlow vR a b a x t₁)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set γ := ODE.nonautFlow vR a b a x
    have hγ_cont := hvR_glob.continuousOn_nonautFlow (left_mem_Icc.mpr hab) x
    set C_L : ℝ := Real.exp (∫ s in Icc a b, L s)
    obtain ⟨N, hN⟩ := exists_dom_stMollify_sub_lt m hvR_meas hM hM_bd hL hL0 hL_bd
      (isCompact_Icc.image_of_continuousOn hγ_cont) (div_pos hε (Real.exp_pos _))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨g, hg_int, hg_nn, hg_lt, hg_ae⟩ := hN k hk
    set γk := ODE.nonautFlow (w k) a b a x
    have hγk_cont := (hwk_glob k).continuousOn_nonautFlow (left_mem_Icc.mpr hab) x
    have hgr := ODE.norm_sub_le_exp_integral_of_integral_add (left_mem_Icc.mpr hab)
      hγk_cont hγ_cont
      ((hwk_glob k).integrableOn_comp hab hγk_cont) (hvR_glob.integrableOn_comp hab hγ_cont)
      (hLk_int k).integrableOn (.of_forall (hLk_nn k))
      (integrableOn_congr_set_ae Ioo_ae_eq_Icc |>.mp hg_int) (.of_forall hg_nn) ?_
      (fun r hr ↦ by
        rw [ODE.nonautFlow_init (w k) (left_mem_Icc.mpr hab) x]
        exact (hwk_glob k).nonautFlow_eq_integral (left_mem_Icc.mpr hab) x r hr)
      (fun r hr ↦ by
        rw [ODE.nonautFlow_init vR (left_mem_Icc.mpr hab) x]
        exact hvR_glob.nonautFlow_eq_integral (left_mem_Icc.mpr hab) x r hr) t₁ ht₁
    · rw [dist_eq_norm]
      have hinit0 : γk a - γ a = 0 := by
        simp only [γk, γ, ODE.nonautFlow_init _ (left_mem_Icc.mpr hab) x, sub_self]
      have hg_int_le : |∫ s in a..t₁, g s| < ε / C_L := by
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht₁.1 fun _ _ ↦ hg_nn _),
          intervalIntegral.integral_of_le ht₁.1, integral_Ioc_eq_integral_Ioo]
        exact (setIntegral_mono_set hg_int (.of_forall hg_nn)
          (EventuallySubset.of_subset (Ioo_subset_Ioo_right ht₁.2))).trans_lt hg_lt
      have hexp_le : Real.exp |∫ s in a..t₁, Lk k s| ≤ C_L := by
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht₁.1 fun _ _ ↦ hLk_nn k _)]
        exact Real.exp_le_exp.mpr (hLk_Icc_le k ht₁.1)
      calc ‖γk t₁ - γ t₁‖
        _ ≤ (‖γk a - γ a‖ + |∫ s in a..t₁, g s|) * Real.exp |∫ s in a..t₁, Lk k s| := hgr
        _ = |∫ s in a..t₁, g s| * Real.exp |∫ s in a..t₁, Lk k s| := by
            rw [hinit0, norm_zero, zero_add]
        _ ≤ |∫ s in a..t₁, g s| * C_L := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
        _ < (ε / C_L) * C_L := mul_lt_mul_of_pos_right hg_int_le (Real.exp_pos _)
        _ = ε := div_mul_cancel₀ ε (Real.exp_pos _).ne'
    · have hg_icc :
          ∀ᵐ s ∂volume.restrict (Icc a b), ∀ y ∈ γ '' Icc a b, ‖w k s y - vR s y‖ ≤ g s := by
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [hg_icc, ae_restrict_mem measurableSet_Icc] with s hs hs_icc
      calc ‖w k s (γk s) - vR s (γ s)‖
        _ ≤ ‖w k s (γk s) - w k s (γ s)‖ + ‖w k s (γ s) - vR s (γ s)‖ := by
            simpa only [sub_add_sub_cancel] using
              norm_add_le (w k s (γk s) - w k s (γ s)) (w k s (γ s) - vR s (γ s))
        _ ≤ Lk k s * ‖γk s - γ s‖ + g s :=
            add_le_add (norm_stMollify_sub_le m (η k) (ρ k) hvR_meas hM hM_bd hL hL0 hL_bd s _ _)
              (hs (γ s) (mem_image_of_mem γ hs_icc))
  have htend_lhs : Tendsto (fun k ↦
      ∫ x, χ x * ψ (ODE.nonautFlow (w k) a b a x t₁) ∂(ν a : Measure E)) atTop
      (𝓝 (∫ x, χ x * ψ (ODE.nonautFlow vR a b a x t₁) ∂(ν a : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun k ↦ ?_) (integrable_const B)
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · exact (hχ_cd.continuous.mul (hψ_cd.continuous.comp
        ((hwk_glob k).continuous_nonautFlow_state
          (left_mem_Icc.mpr hab) ht₁))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd x).1]
      exact (mul_le_mul (hχ_bd x).2 (hψ_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    · exact ((hψ_cd.continuous.tendsto _).comp (htend_flow x)).const_mul (χ x)
  have htend_abs : Tendsto (fun k ↦
      |∫ y, χ y * ψ y ∂(ν t₁ : Measure E) -
        ∫ x, χ x * ψ (ODE.nonautFlow (w k) a b a x t₁) ∂(ν a : Measure E)|) atTop
      (𝓝 |∫ y, χ y * ψ y ∂(ν t₁ : Measure E) -
        ∫ x, χ x * ψ (ODE.nonautFlow vR a b a x t₁) ∂(ν a : Measure E)|) :=
    (tendsto_const_nhds.sub htend_lhs).abs
  have htend_rhs : Tendsto (fun k ↦
      B * Aχ * (∫ t in Ioo a b, ∫ y, ‖v t y‖ ∂(ν t : Measure E)) +
        B₁ * Real.exp (∫ s in Icc a b, L s) *
          ∫ t in Ioo a b, ∫ y, χ y * ‖v t y - w k t y‖ ∂(ν t : Measure E)) atTop
      (𝓝 (B * Aχ * ∫ t in Ioo a b, ∫ y, ‖v t y‖ ∂(ν t : Measure E))) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (htend_err.const_mul (B₁ * Real.exp (∫ s in Icc a b, L s)))
  exact le_of_tendsto_of_tendsto htend_abs htend_rhs (.of_forall hstep)

/-- **Localized cutoff Duhamel estimate** for distributional solutions of the continuity equation
driven by a local Carathéodory vector field `v` on `[a, b]`: for any `R > 0`, any smooth spatial
cutoff `χ : E → ℝ` with values in `[0, 1]`, vanishing outside `closedBall 0 (2 * R)`, and
`‖fderiv ℝ χ x‖ ≤ Aχ`, any bounded continuous `ψ : E → ℝ` with `|ψ y| ≤ B`, and any `t₁ ∈ [a, b]`,
the difference between `∫ χ ψ dν_{t₁}` and the pullback along the retracted global flow
`ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R) y)) a b a · t₁` is bounded by
`B * Aχ * ∫_a^b ∫ ‖v t y‖ dν_t(y) dt`. -/
theorem abs_integral_cutoff_sub_nonautFlow_le {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    {a b t₁ R B Aχ : ℝ} (ht₁ : t₁ ∈ Icc a b) (hR : 0 < R) (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b)
    {χ ψ : E → ℝ} (hχ_cd : ContDiff ℝ 1 χ) (hχ_bd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ_zero : ∀ x, 2 * R < dist x 0 → χ x = 0)
    (hAχ : 0 ≤ Aχ) (hχ_df : ∀ x, ‖fderiv ℝ χ x‖ ≤ Aχ)
    (hψ_cont : Continuous ψ) (hB0 : 0 ≤ B) (hψ_bd : ∀ y, |ψ y| ≤ B) :
    |∫ y, χ y * ψ y ∂(ν t₁ : Measure E) -
      ∫ x, χ x *
        ψ (ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R) y)) a b a x t₁)
        ∂(ν a : Measure E)| ≤
      B * Aχ * ∫ t in Ioo a b, ∫ y, ‖v t y‖ ∂(ν t : Measure E) := by
  let m : Measure E := Measure.addHaar
  let β (n : ℕ) : ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos n
  let ψn (n : ℕ) : E → ℝ := (β n).normed m ⋆[lsmul ℝ ℝ, m] ψ
  have hψn_cd (n : ℕ) : ContDiff ℝ 1 (ψn n) :=
    ((β n).hasCompactSupport_normed (μ := m)).contDiff_convolution_left (lsmul ℝ ℝ)
      ((β n).contDiff_normed (n := 1) (μ := m)) hψ_cont.locallyIntegrable
  have hψn_bd (n : ℕ) (y : E) : |ψn n y| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (β n).norm_normed_convolution_le (μ := m) (g := ψ) (M := B)
      (.of_forall fun z ↦ (Real.norm_eq_abs (ψ z)).trans_le (hψ_bd z)) y
  have hψn_df (n : ℕ) (y : E) :
      ‖fderiv ℝ (ψn n) y‖ ≤ B * ∫ z, ‖fderiv ℝ ((β n).normed m) z‖ ∂m :=
    ((β n).hasCompactSupport_normed (μ := m)).norm_fderiv_convolution_left_le
      ((β n).contDiff_normed (n := 1) (μ := m)) hψ_cont.locallyIntegrable
      (fun z ↦ by simpa using hψ_bd z) y
  have hψn_tend (y : E) : Tendsto (fun n ↦ ψn n y) atTop (𝓝 (ψ y)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hψ_cont y
  have hstep (n : ℕ) :
      |∫ y, χ y * ψn n y ∂(ν t₁ : Measure E) -
        ∫ x, χ x * ψn n
          (ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R) y)) a b a x t₁)
          ∂(ν a : Measure E)| ≤
        B * Aχ * ∫ t in Ioo a b, ∫ y, ‖v t y‖ ∂(ν t : Measure E) :=
    abs_integral_cutoff_sub_nonautFlow_le_of_contDiff ht₁ hR hν hc hv hχ_cd hχ_bd hχ_zero
      hAχ hχ_df (hψn_cd n) hB0 (hψn_bd n)
      (mul_nonneg hB0 (integral_nonneg fun _ ↦ norm_nonneg _)) (hψn_df n)
  have htend1 : Tendsto (fun n ↦ ∫ y, χ y * ψn n y ∂(ν t₁ : Measure E)) atTop
      (𝓝 (∫ y, χ y * ψ y ∂(ν t₁ : Measure E))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (hχ_cd.continuous.mul (hψn_cd n).continuous).aestronglyMeasurable)
      (integrable_const B)
      (fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd y).1]
        exact (mul_le_mul (hχ_bd y).2 (hψn_bd n y) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul B))
      (.of_forall fun y ↦ (hψn_tend y).const_mul (χ y))
  have hvR_glob := hv.isGlobalCaratheodoryField_clamp (by positivity : 0 ≤ 2 * R)
  have hflow_cont : Continuous fun x : E ↦
      ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R) y)) a b a x t₁ :=
    hvR_glob.continuous_nonautFlow_state (left_mem_Icc.mpr (ht₁.1.trans ht₁.2)) ht₁
  have htend2 : Tendsto (fun n ↦ ∫ x, χ x * ψn n
      (ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R) y)) a b a x t₁)
        ∂(ν a : Measure E)) atTop
      (𝓝 (∫ x, χ x * ψ
        (ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R) y)) a b a x t₁)
        ∂(ν a : Measure E))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦
        (hχ_cd.continuous.mul ((hψn_cd n).continuous.comp hflow_cont)).aestronglyMeasurable)
      (integrable_const B)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd x).1]
        exact (mul_le_mul (hχ_bd x).2 (hψn_bd n _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul B))
      (.of_forall fun x ↦ (hψn_tend _).const_mul (χ x))
  exact le_of_tendsto (htend1.sub htend2).abs (.of_forall hstep)

end CutoffDuhamel

/-! ### 2. Fatou Non-Escape Bound and Global Existence -/

section NonEscape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Expected speed-integral bound along maximal trajectories**: under the continuity equation
for a local Carathéodory vector field `v`, the `(ν a)`-expected `L¹` speed along maximal forward
trajectories on `(a, caraRightTime v a b a x)` is bounded by
`∫_a^b ∫ ‖v t y‖ dν_t(y) dt`. -/
theorem lintegral_caraMaxSol_speed_le_of_isContinuityEquation {ν : ℝ → FiniteMeasure E}
    {v : ℝ → E → E} {a b : ℝ} (hab : a < b) (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    ∫⁻ x, (∫⁻ t in Ioo a (ODE.caraRightTime v a b a x),
        ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ) ∂(ν a : Measure E) ≤
      ∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E) := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  let R (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2
  let M (n : ℕ) : ℝ := (n : ℝ) + 1
  have hR_pos (n : ℕ) : 0 < R n := by positivity
  have hM_nn (n : ℕ) : 0 ≤ M n := by positivity
  choose χ χ' hχ_cd hχ_bd hχ_one hχ_zero hχ_fd hχ_df using fun n ↦ hCχ 0 (R n) (hR_pos n)
  let vn (n : ℕ) (s : ℝ) (y : E) : E := v s (TauCeti.radialRetraction (2 * R n) y)
  have hvn_glob (n : ℕ) : ODE.IsGlobalCaratheodoryField (vn n) a b :=
    hv.isGlobalCaratheodoryField_clamp (by positivity)
  let clamp_ab (t : ℝ) : ℝ := max a (min b t)
  have hclamp_mem (t : ℝ) : clamp_ab t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc a b) : clamp_ab t = t := by
    dsimp [clamp_ab]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let Φn (n : ℕ) (t : ℝ) (x : E) : E := ODE.nonautFlow (vn n) a b a x (clamp_ab t)
  have hΦn_cont (n : ℕ) : Continuous (uncurry (Φn n)) :=
    ((hvn_glob n).continuousOn_nonautFlow_prod (left_mem_Icc.mpr hab.le)).comp_continuous
      ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_fst
        |>.prodMk continuous_snd) fun p ↦ ⟨hclamp_mem p.1, mem_univ p.2⟩
  let fn (n : ℕ) (t : ℝ) (x : E) : ℝ≥0∞ :=
    ENNReal.ofReal (χ n x * min ‖v t (Φn n t x)‖ (M n))
  have hfn_meas (n : ℕ) : Measurable (uncurry (fn n)) := by
    have h1 : Measurable fun p : ℝ × E ↦ v p.1 (Φn n p.1 p.2) :=
      hv.measurable.comp (measurable_fst.prodMk (hΦn_cont n).measurable)
    exact ENNReal.measurable_ofReal.comp
      (((hχ_cd n 1).continuous.measurable.comp measurable_snd).mul
        (h1.norm.min measurable_const))
  let Fn (n : ℕ) (x : E) : ℝ≥0∞ := ∫⁻ t in Ioo a b, fn n t x
  have hFn_meas (n : ℕ) : Measurable (Fn n) :=
    (hfn_meas n).lintegral_prod_left'
  set Iv : ℝ := ∫ s in Ioo a b, ∫ y, ‖v s y‖ ∂(ν s : Measure E)
  have hIv_nn : 0 ≤ Iv :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hstep (n : ℕ) : ∫⁻ x, Fn n x ∂(ν a : Measure E) ≤
      (∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) +
        volume (Ioo a b) * ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv) := by
    have hswap : ∫⁻ x, Fn n x ∂(ν a : Measure E) =
        ∫⁻ t in Ioo a b, ∫⁻ x, fn n t x ∂(ν a : Measure E) :=
      (lintegral_lintegral_swap (f := fun t x ↦ fn n t x) (hfn_meas n).aemeasurable).symm
    rw [hswap]
    have hpt : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (∫⁻ x, fn n t x ∂(ν a : Measure E)) ≤
          (∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) + ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv) := by
      filter_upwards [ae_continuous_of_isLocalCaratheodoryField hv,
        ae_restrict_mem measurableSet_Ioo, hc.ae_isFiniteMeasure_and_integrable]
        with t ht_cont ht_ioo ⟨_, hvi⟩
      let ψt (y : E) : ℝ := min ‖v t y‖ (M n)
      have hψt_cont : Continuous ψt := ht_cont.norm.min continuous_const
      have hψt_nn (y : E) : 0 ≤ ψt y := le_min (norm_nonneg _) (hM_nn n)
      have hψt_bd (y : E) : |ψt y| ≤ M n := by
        rw [abs_of_nonneg (hψt_nn y)]; exact min_le_right _ _
      have hdu := abs_integral_cutoff_sub_nonautFlow_le (Ioo_subset_Icc_self ht_ioo)
        (hR_pos n) hν hc hv (hχ_cd n 1) (hχ_bd n) (hχ_zero n)
        (mul_nonneg hCχ0 (inv_nonneg.mpr (hR_pos n).le))
        (fun y ↦ by rw [(hχ_fd n y).fderiv]; exact (hχ_df n).1 y) hψt_cont (hM_nn n) hψt_bd
      have hint_x : Integrable (fun x ↦ χ n x * ψt (Φn n t x)) (ν a : Measure E) := by
        have hcont : Continuous fun x ↦ χ n x * ψt (Φn n t x) :=
          (hχ_cd n 1).continuous.mul
            (hψt_cont.comp ((hΦn_cont n).comp (Continuous.prodMk_right t)))
        refine (integrable_const (M n)).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hχ_bd n x).1 (hψt_nn _))]
        exact (mul_le_mul (hχ_bd n x).2 (min_le_right _ _) (hψt_nn _) zero_le_one).trans_eq
          (one_mul _)
      have hint_y : Integrable (fun y ↦ χ n y * ψt y) (ν t : Measure E) :=
        (integrable_const (M n)).mono' ((hχ_cd n 1).continuous.mul hψt_cont).aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hχ_bd n y).1 (hψt_nn _))]
            exact (mul_le_mul (hχ_bd n y).2 (min_le_right _ _) (hψt_nn _) zero_le_one).trans_eq
              (one_mul _))
      have hle_real : ∫ x, χ n x * ψt (Φn n t x) ∂(ν a : Measure E) ≤
          (∫ y, ‖v t y‖ ∂(ν t : Measure E)) + M n * (Cχ * (R n)⁻¹) * Iv := by
        have h1 : ∫ x, χ n x * ψt (Φn n t x) ∂(ν a : Measure E) ≤
            (∫ y, χ n y * ψt y ∂(ν t : Measure E)) + M n * (Cχ * (R n)⁻¹) * Iv := by
          have hsub := (abs_le.mp hdu).1
          have heq_f : ∀ x, Φn n t x = ODE.nonautFlow (vn n) a b a x t := fun x ↦ by
            dsimp [Φn]; rw [hclamp_eq (Ioo_subset_Icc_self ht_ioo)]
          simp_rw [heq_f]
          linarith
        have h2 : ∫ y, χ n y * ψt y ∂(ν t : Measure E) ≤ ∫ y, ‖v t y‖ ∂(ν t : Measure E) :=
          integral_mono hint_y hvi.norm fun y ↦
            (mul_le_of_le_one_left (hψt_nn y) (hχ_bd n y).2).trans (min_le_left _ _)
        linarith
      have hlint_lhs : ∫⁻ x, fn n t x ∂(ν a : Measure E) =
          ENNReal.ofReal (∫ x, χ n x * ψt (Φn n t x) ∂(ν a : Measure E)) :=
        (ofReal_integral_eq_lintegral_ofReal hint_x
          (.of_forall fun x ↦ mul_nonneg (hχ_bd n x).1 (hψt_nn _))).symm
      have hlint_v : ENNReal.ofReal (∫ y, ‖v t y‖ ∂(ν t : Measure E)) =
          ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E) := by
        rw [ofReal_integral_eq_lintegral_ofReal hvi.norm (.of_forall fun _ ↦ norm_nonneg _)]
        exact lintegral_congr fun y ↦ ofReal_norm _
      rw [hlint_lhs, ← hlint_v, ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ norm_nonneg _)
        (by positivity)]
      exact ENNReal.ofReal_le_ofReal hle_real
    calc ∫⁻ t in Ioo a b, ∫⁻ x, fn n t x ∂(ν a : Measure E)
      _ ≤ ∫⁻ t in Ioo a b,
            ((∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) +
              ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv)) := lintegral_mono_ae hpt
      _ = (∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) +
            volume (Ioo a b) * ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
  have hpt_lim : ∀ x : E,
      ∫⁻ t in Ioo a (ODE.caraRightTime v a b a x), ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ ≤
        liminf (fun n ↦ Fn n x) atTop := fun x ↦ by
    have hT_mem := ODE.caraRightTime_mem_Ioc hv ⟨le_rfl, hab⟩ x
    have hlim_t : ∀ t ∈ Ioo a (ODE.caraRightTime v a b a x),
        ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ = liminf (fun n ↦ fn n t x) atTop := fun t ht ↦ by
      have hsub_t : Icc a t ⊆ Ico a (ODE.caraRightTime v a b a x) :=
        fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hmax_c : ContinuousOn (ODE.caraMaxSol v a b a x) (Icc a t) :=
        (ODE.continuousOn_caraMaxSol hv ⟨le_rfl, hab⟩ x).mono hsub_t
      obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hmax_c
      obtain ⟨N, hN⟩ := exists_nat_gt (max (max R₀ 0) ‖v t (ODE.caraMaxSol v a b a x t)‖)
      have hev : ∀ᶠ n in atTop, fn n t x = ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have hMn_gt : max (max R₀ 0) ‖v t (ODE.caraMaxSol v a b a x t)‖ < M n := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          dsimp [M]; linarith
        have hRn_ge : max R₀ 0 ≤ R n := by
          have h1 : (1 : ℝ) ≤ M n := by dsimp [M]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
          have h2 : M n ≤ R n := by dsimp [R, M]; nlinarith
          exact (le_max_left _ _).trans (hMn_gt.le.trans h2)
        have hx_bd : ‖x‖ ≤ R n := by
          have h0 := hR₀ a ⟨le_rfl, ht.1.le⟩
          rw [ODE.caraMaxSol_init] at h0
          exact h0.trans ((le_max_left _ _).trans hRn_ge)
        have hχ1 : χ n x = 1 := hχ_one n x (mem_closedBall_zero_iff.mpr hx_bd)
        have hsub_ab : Icc a t ⊆ Icc a b := Icc_subset_Icc_right (ht.2.le.trans hT_mem.2)
        have hvn_t : ODE.IsGlobalCaratheodoryField (vn n) a t := (hvn_glob n).mono hsub_ab
        have hmax_eq : EqOn (ODE.caraMaxSol v a b a x) (ODE.nonautFlow (vn n) a t a x)
            (Icc a t) := by
          refine hvn_t.eqOn_nonautFlow_of_integral ⟨le_rfl, ht.1.le⟩ hmax_c fun r hr ↦ ?_
          rw [ODE.caraMaxSol_eq_integral hv ⟨le_rfl, hab⟩ x r (hsub_t hr)]
          congr 1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hr.1] at hs
          change v s (ODE.caraMaxSol v a b a x s) =
            v s (TauCeti.radialRetraction (2 * R n) (ODE.caraMaxSol v a b a x s))
          rw [TauCeti.radialRetraction_of_norm_le]
          have hR₀_le := hR₀ s ⟨hs.1, hs.2.trans hr.2⟩
          linarith [le_max_left R₀ 0, le_max_right R₀ 0]
        have hΦ_eq : EqOn (ODE.nonautFlow (vn n) a b a x) (ODE.nonautFlow (vn n) a t a x)
            (Icc a t) :=
          hvn_t.eqOn_nonautFlow_of_integral ⟨le_rfl, ht.1.le⟩
            (((hvn_glob n).continuousOn_nonautFlow (left_mem_Icc.mpr hab.le) x).mono hsub_ab)
            fun r hr ↦ (hvn_glob n).nonautFlow_eq_integral (left_mem_Icc.mpr hab.le) x r
              (hsub_ab hr)
        have hΦt : Φn n t x = ODE.caraMaxSol v a b a x t := by
          dsimp only [Φn]
          rw [hclamp_eq (hsub_ab ⟨ht.1.le, le_rfl⟩)]
          exact (hΦ_eq ⟨ht.1.le, le_rfl⟩).trans (hmax_eq ⟨ht.1.le, le_rfl⟩).symm
        have hmin_eq : min ‖v t (Φn n t x)‖ (M n) = ‖v t (ODE.caraMaxSol v a b a x t)‖ := by
          rw [hΦt]
          exact min_eq_left ((le_max_right _ _).trans hMn_gt.le)
        simp only [fn, hχ1, one_mul, hmin_eq, ofReal_norm]
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq.symm
    calc ∫⁻ t in Ioo a (ODE.caraRightTime v a b a x), ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ
      _ = ∫⁻ t in Ioo a (ODE.caraRightTime v a b a x), liminf (fun n ↦ fn n t x) atTop :=
          setLIntegral_congr_fun measurableSet_Ioo hlim_t
      _ ≤ liminf (fun n ↦ ∫⁻ t in Ioo a (ODE.caraRightTime v a b a x), fn n t x) atTop :=
          lintegral_liminf_le fun n ↦ (hfn_meas n).comp (measurable_id.prodMk measurable_const)
      _ ≤ liminf (fun n ↦ Fn n x) atTop :=
          liminf_le_liminf (.of_forall fun n ↦ lintegral_mono_set (Ioo_subset_Ioo_right hT_mem.2))
  have htend_err : Tendsto (fun n ↦
      (∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) +
        volume (Ioo a b) * ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv)) atTop
      (𝓝 (∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E))) := by
    have h0 : Tendsto (fun n ↦ M n * (Cχ * (R n)⁻¹) * Iv) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (Cχ * Iv)) atTop (𝓝 0) := by
        simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Cχ * Iv)
      refine h1.congr fun n ↦ ?_
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [M, R]; field_simp [hpos]
    have h2 : Tendsto (fun n ↦ volume (Ioo a b) * ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv))
        atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, mul_zero] using
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h0) (Or.inr measure_Ioo_lt_top.ne)
    simpa only [add_zero] using tendsto_const_nhds.add h2
  calc ∫⁻ x, (∫⁻ t in Ioo a (ODE.caraRightTime v a b a x),
          ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ) ∂(ν a : Measure E)
    _ ≤ ∫⁻ x, liminf (fun n ↦ Fn n x) atTop ∂(ν a : Measure E) := lintegral_mono hpt_lim
    _ ≤ liminf (fun n ↦ ∫⁻ x, Fn n x ∂(ν a : Measure E)) atTop := lintegral_liminf_le hFn_meas
    _ ≤ liminf (fun n ↦ (∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) +
          volume (Ioo a b) * ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv)) atTop :=
        liminf_le_liminf (.of_forall hstep)
    _ = ∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E) := htend_err.liminf_eq

/-- **Almost-everywhere global existence of characteristic trajectories**: under the continuity
equation for a local Carathéodory vector field `v` on `[a, b]` (`a < b`), for `(ν a)`-almost every
initial point `x`, `ODE.caraRightTime v a b a x = b` and `ODE.caraMaxSol v a b a x` extends
uniquely to a continuous integral solution on `[a, b]`. -/
theorem ae_caraRightTime_eq_right_of_isContinuityEquation {ν : ℝ → FiniteMeasure E}
    {v : ℝ → E → E} {a b : ℝ} (hab : a < b) (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    ∀ᵐ x ∂(ν a : Measure E), ODE.caraRightTime v a b a x = b ∧
      ∃ γ : ℝ → E, ContinuousOn γ (Icc a b) ∧ EqOn γ (ODE.caraMaxSol v a b a x) (Ico a b) ∧
        ∀ s ∈ Icc a b, γ s = x + ∫ r in a..s, v r (γ r) := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  let R (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2
  let M (n : ℕ) : ℝ := (n : ℝ) + 1
  have hR_pos (n : ℕ) : 0 < R n := by positivity
  have hM_nn (n : ℕ) : 0 ≤ M n := by positivity
  choose χ χ' hχ_cd hχ_bd hχ_one hχ_zero hχ_fd hχ_df using fun n ↦ hCχ 0 (R n) (hR_pos n)
  let vn (n : ℕ) (s : ℝ) (y : E) : E := v s (TauCeti.radialRetraction (2 * R n) y)
  have hvn_glob (n : ℕ) : ODE.IsGlobalCaratheodoryField (vn n) a b :=
    hv.isGlobalCaratheodoryField_clamp (by positivity)
  let clamp_ab (t : ℝ) : ℝ := max a (min b t)
  have hclamp_mem (t : ℝ) : clamp_ab t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc a b) : clamp_ab t = t := by
    dsimp [clamp_ab]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let Φn (n : ℕ) (t : ℝ) (x : E) : E := ODE.nonautFlow (vn n) a b a x (clamp_ab t)
  have hΦn_cont (n : ℕ) : Continuous (uncurry (Φn n)) :=
    ((hvn_glob n).continuousOn_nonautFlow_prod (left_mem_Icc.mpr hab.le)).comp_continuous
      ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_fst
        |>.prodMk continuous_snd) fun p ↦ ⟨hclamp_mem p.1, mem_univ p.2⟩
  let fn (n : ℕ) (t : ℝ) (x : E) : ℝ≥0∞ :=
    ENNReal.ofReal (χ n x * min ‖v t (Φn n t x)‖ (M n))
  have hfn_meas (n : ℕ) : Measurable (uncurry (fn n)) := by
    have h1 : Measurable fun p : ℝ × E ↦ v p.1 (Φn n p.1 p.2) :=
      hv.measurable.comp (measurable_fst.prodMk (hΦn_cont n).measurable)
    exact ENNReal.measurable_ofReal.comp
      (((hχ_cd n 1).continuous.measurable.comp measurable_snd).mul
        (h1.norm.min measurable_const))
  let Fn (n : ℕ) (x : E) : ℝ≥0∞ := ∫⁻ t in Ioo a b, fn n t x
  have hFn_meas (n : ℕ) : Measurable (Fn n) := (hfn_meas n).lintegral_prod_left'
  let H (x : E) : ℝ≥0∞ := liminf (fun n ↦ Fn n x) atTop
  have hH_meas : Measurable H := Measurable.liminf hFn_meas
  set Iv : ℝ := ∫ s in Ioo a b, ∫ y, ‖v s y‖ ∂(ν s : Measure E)
  have hIv_nn : 0 ≤ Iv :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hstep (n : ℕ) : ∫⁻ x, Fn n x ∂(ν a : Measure E) ≤
      (∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) +
        volume (Ioo a b) * ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv) := by
    rw [show (∫⁻ x, Fn n x ∂(ν a : Measure E)) =
        ∫⁻ t in Ioo a b, ∫⁻ x, fn n t x ∂(ν a : Measure E) from
      (lintegral_lintegral_swap (f := fun t x ↦ fn n t x) (hfn_meas n).aemeasurable).symm]
    have hpt : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (∫⁻ x, fn n t x ∂(ν a : Measure E)) ≤
          (∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) + ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv) := by
      filter_upwards [ae_continuous_of_isLocalCaratheodoryField hv,
        ae_restrict_mem measurableSet_Ioo, hc.ae_isFiniteMeasure_and_integrable]
        with t ht_cont ht_ioo ⟨_, hvi⟩
      let ψt (y : E) : ℝ := min ‖v t y‖ (M n)
      have hψt_cont : Continuous ψt := ht_cont.norm.min continuous_const
      have hψt_nn (y : E) : 0 ≤ ψt y := le_min (norm_nonneg _) (hM_nn n)
      have hdu := abs_integral_cutoff_sub_nonautFlow_le (Ioo_subset_Icc_self ht_ioo)
        (hR_pos n) hν hc hv (hχ_cd n 1) (hχ_bd n) (hχ_zero n)
        (mul_nonneg hCχ0 (inv_nonneg.mpr (hR_pos n).le))
        (fun y ↦ by rw [(hχ_fd n y).fderiv]; exact (hχ_df n).1 y) hψt_cont (hM_nn n)
        (fun y ↦ by rw [abs_of_nonneg (hψt_nn y)]; exact min_le_right _ _)
      have hint_x : Integrable (fun x ↦ χ n x * ψt (Φn n t x)) (ν a : Measure E) :=
        (integrable_const (M n)).mono'
          ((hχ_cd n 1).continuous.mul
            (hψt_cont.comp ((hΦn_cont n).comp (Continuous.prodMk_right t)))).aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hχ_bd n x).1 (hψt_nn _))]
            exact (mul_le_mul (hχ_bd n x).2 (min_le_right _ _) (hψt_nn _) zero_le_one).trans_eq
              (one_mul _))
      have hint_y : Integrable (fun y ↦ χ n y * ψt y) (ν t : Measure E) :=
        (integrable_const (M n)).mono' ((hχ_cd n 1).continuous.mul hψt_cont).aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hχ_bd n y).1 (hψt_nn _))]
            exact (mul_le_mul (hχ_bd n y).2 (min_le_right _ _) (hψt_nn _) zero_le_one).trans_eq
              (one_mul _))
      have hle_real : ∫ x, χ n x * ψt (Φn n t x) ∂(ν a : Measure E) ≤
          (∫ y, ‖v t y‖ ∂(ν t : Measure E)) + M n * (Cχ * (R n)⁻¹) * Iv := by
        have hsub := (abs_le.mp hdu).1
        have heq_f : ∀ x, Φn n t x = ODE.nonautFlow (vn n) a b a x t := fun x ↦ by
          dsimp [Φn]; rw [hclamp_eq (Ioo_subset_Icc_self ht_ioo)]
        have h2 : ∫ y, χ n y * ψt y ∂(ν t : Measure E) ≤ ∫ y, ‖v t y‖ ∂(ν t : Measure E) :=
          integral_mono hint_y hvi.norm fun y ↦
            (mul_le_of_le_one_left (hψt_nn y) (hχ_bd n y).2).trans (min_le_left _ _)
        simp_rw [heq_f]; linarith
      rw [(ofReal_integral_eq_lintegral_ofReal hint_x
            (.of_forall fun x ↦ mul_nonneg (hχ_bd n x).1 (hψt_nn _))).symm,
          ← (by
            rw [ofReal_integral_eq_lintegral_ofReal hvi.norm (.of_forall fun _ ↦ norm_nonneg _)]
            exact lintegral_congr fun y ↦ ofReal_norm _ :
            ENNReal.ofReal (∫ y, ‖v t y‖ ∂(ν t : Measure E)) = ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)),
          ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hle_real
    calc ∫⁻ t in Ioo a b, ∫⁻ x, fn n t x ∂(ν a : Measure E)
      _ ≤ ∫⁻ t in Ioo a b,
            ((∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) +
              ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv)) := lintegral_mono_ae hpt
      _ = (∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) +
            volume (Ioo a b) * ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
  have hH_lt : ∫⁻ x, H x ∂(ν a : Measure E) < (∞ : ℝ≥0∞) := by
    have htend_err : Tendsto (fun n ↦
        (∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E)) +
          volume (Ioo a b) * ENNReal.ofReal (M n * (Cχ * (R n)⁻¹) * Iv)) atTop
        (𝓝 (∫⁻ t in Ioo a b, ∫⁻ y, ‖v t y‖ₑ ∂(ν t : Measure E))) := by
      have h0 : Tendsto (fun n ↦ M n * (Cχ * (R n)⁻¹) * Iv) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (Cχ * Iv)) atTop (𝓝 0) := by
          simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Cχ * Iv)
        refine h1.congr fun n ↦ ?_
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [M, R]; field_simp [hpos]
      simpa only [ENNReal.ofReal_zero, mul_zero, add_zero] using
        tendsto_const_nhds.add
          (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h0) (Or.inr measure_Ioo_lt_top.ne))
    refine ((lintegral_liminf_le hFn_meas).trans
      ((liminf_le_liminf (.of_forall hstep)).trans_eq htend_err.liminf_eq)).trans_lt
      hc.lintegral_lintegral_enorm_lt_top
  filter_upwards [ae_lt_top hH_meas hH_lt.ne] with x hx_fin
  have hT_mem := ODE.caraRightTime_mem_Ioc hv ⟨le_rfl, hab⟩ x
  have hle_H : ∫⁻ t in Ioo a (ODE.caraRightTime v a b a x),
      ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ ≤ H x := by
    have hlim_t : ∀ t ∈ Ioo a (ODE.caraRightTime v a b a x),
        ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ = liminf (fun n ↦ fn n t x) atTop := fun t ht ↦ by
      have hsub_t : Icc a t ⊆ Ico a (ODE.caraRightTime v a b a x) :=
        fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hmax_c := (ODE.continuousOn_caraMaxSol hv ⟨le_rfl, hab⟩ x).mono hsub_t
      obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hmax_c
      obtain ⟨N, hN⟩ := exists_nat_gt (max (max R₀ 0) ‖v t (ODE.caraMaxSol v a b a x t)‖)
      have hev : ∀ᶠ n in atTop, fn n t x = ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have hMn_gt : max (max R₀ 0) ‖v t (ODE.caraMaxSol v a b a x t)‖ < M n := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          dsimp [M]; linarith
        have hRn_ge : max R₀ 0 ≤ R n := by
          have h1 : (1 : ℝ) ≤ M n := by dsimp [M]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
          have h2 : M n ≤ R n := by dsimp [R, M]; nlinarith
          exact (le_max_left _ _).trans (hMn_gt.le.trans h2)
        have hχ1 : χ n x = 1 := hχ_one n x (mem_closedBall_zero_iff.mpr <| by
          have h0 := hR₀ a ⟨le_rfl, ht.1.le⟩; rw [ODE.caraMaxSol_init] at h0
          exact h0.trans ((le_max_left _ _).trans hRn_ge))
        have hsub_ab : Icc a t ⊆ Icc a b := Icc_subset_Icc_right (ht.2.le.trans hT_mem.2)
        have hvn_t : ODE.IsGlobalCaratheodoryField (vn n) a t := (hvn_glob n).mono hsub_ab
        have hmax_eq : EqOn (ODE.caraMaxSol v a b a x) (ODE.nonautFlow (vn n) a t a x)
            (Icc a t) := by
          refine hvn_t.eqOn_nonautFlow_of_integral ⟨le_rfl, ht.1.le⟩ hmax_c fun r hr ↦ ?_
          rw [ODE.caraMaxSol_eq_integral hv ⟨le_rfl, hab⟩ x r (hsub_t hr)]
          congr 1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hr.1] at hs
          change v s (ODE.caraMaxSol v a b a x s) =
            v s (TauCeti.radialRetraction (2 * R n) (ODE.caraMaxSol v a b a x s))
          rw [TauCeti.radialRetraction_of_norm_le]
          linarith [hR₀ s ⟨hs.1, hs.2.trans hr.2⟩, le_max_left R₀ 0, le_max_right R₀ 0]
        have hΦ_eq : EqOn (ODE.nonautFlow (vn n) a b a x) (ODE.nonautFlow (vn n) a t a x)
            (Icc a t) :=
          hvn_t.eqOn_nonautFlow_of_integral ⟨le_rfl, ht.1.le⟩
            (((hvn_glob n).continuousOn_nonautFlow (left_mem_Icc.mpr hab.le) x).mono hsub_ab)
            fun r hr ↦ (hvn_glob n).nonautFlow_eq_integral (left_mem_Icc.mpr hab.le) x r
              (hsub_ab hr)
        have hΦt : Φn n t x = ODE.caraMaxSol v a b a x t := by
          dsimp only [Φn]; rw [hclamp_eq (hsub_ab ⟨ht.1.le, le_rfl⟩)]
          exact (hΦ_eq ⟨ht.1.le, le_rfl⟩).trans (hmax_eq ⟨ht.1.le, le_rfl⟩).symm
        simp only [fn, hχ1, one_mul, hΦt, min_eq_left ((le_max_right _ _).trans hMn_gt.le),
          ofReal_norm]
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq.symm
    calc ∫⁻ t in Ioo a (ODE.caraRightTime v a b a x), ‖v t (ODE.caraMaxSol v a b a x t)‖ₑ
      _ = ∫⁻ t in Ioo a (ODE.caraRightTime v a b a x), liminf (fun n ↦ fn n t x) atTop :=
          setLIntegral_congr_fun measurableSet_Ioo hlim_t
      _ ≤ liminf (fun n ↦ ∫⁻ t in Ioo a (ODE.caraRightTime v a b a x), fn n t x) atTop :=
          lintegral_liminf_le fun n ↦ (hfn_meas n).comp (measurable_id.prodMk measurable_const)
      _ ≤ H x :=
          liminf_le_liminf (.of_forall fun n ↦ lintegral_mono_set (Ioo_subset_Ioo_right hT_mem.2))
  exact ODE.caraMaxSol_extends_of_lintegral_lt_top hv ⟨le_rfl, hab⟩ x (hle_H.trans_lt hx_fin)

end NonEscape

/-! ### 3. Local Carathéodory Flow API, Pushforward Representation, and Witness -/

section NonautFlowLocalAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity in time of `ODE.nonautFlow v a b t₀ x₀` on `[a, b]` whenever a continuous integral
solution exists on `[a, b]`. -/
theorem continuousOn_nonautFlow_of_exists {v : ℝ → E → E} {a b t₀ : ℝ} {x₀ : E}
    (hex : ∃ γ : ℝ → E, ContinuousOn γ (Icc a b) ∧
      ∀ s ∈ Icc a b, γ s = x₀ + ∫ r in t₀..s, v r (γ r)) :
    ContinuousOn (ODE.nonautFlow v a b t₀ x₀) (Icc a b) := by
  rw [ODE.nonautFlow_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Integral equation satisfied by `ODE.nonautFlow v a b t₀ x₀` on `[a, b]` whenever a continuous
integral solution exists on `[a, b]`. -/
theorem nonautFlow_eq_integral_of_exists {v : ℝ → E → E} {a b t₀ : ℝ} {x₀ : E}
    (hex : ∃ γ : ℝ → E, ContinuousOn γ (Icc a b) ∧
      ∀ s ∈ Icc a b, γ s = x₀ + ∫ r in t₀..s, v r (γ r)) :
    ∀ t ∈ Icc a b, ODE.nonautFlow v a b t₀ x₀ t =
      x₀ + ∫ r in t₀..t, v r (ODE.nonautFlow v a b t₀ x₀ r) := by
  intro t ht
  rw [ODE.nonautFlow_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2 t ht

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Absolute continuity of `ODE.nonautFlow v c d t₀ x₀` on `[c, d] ⊆ [a, b]` for a local
Carathéodory field `v` when a continuous integral solution exists on `[c, d]`. -/
theorem absolutelyContinuousOnInterval_nonautFlow_of_isLocalCaratheodoryField
    {v : ℝ → E → E} {a b c d t₀ : ℝ} {x₀ : E}
    (hv : ODE.IsLocalCaratheodoryField v a b) (hsub : Icc c d ⊆ Icc a b) (ht₀ : t₀ ∈ Icc c d)
    (hex : ∃ γ : ℝ → E, ContinuousOn γ (Icc c d) ∧
      ∀ s ∈ Icc c d, γ s = x₀ + ∫ r in t₀..s, v r (γ r)) :
    AbsolutelyContinuousOnInterval (ODE.nonautFlow v c d t₀ x₀) c d := by
  have hcont := continuousOn_nonautFlow_of_exists hex
  have hint := integrableOn_comp_of_isLocalCaratheodoryField hv hsub hcont
  exact ((ODE.ac_ae_hasDerivAt_iff_eq_add_integral_mem ht₀ hint).mpr fun t ht ↦ by
    rw [ODE.nonautFlow_init v ht₀ x₀]; exact nonautFlow_eq_integral_of_exists hex t ht).1

/-- Almost-everywhere differential equation satisfied by `ODE.nonautFlow v c d t₀ x₀` on `(c, d)`
when a continuous integral solution exists on `[c, d] ⊆ [a, b]`. -/
theorem ae_hasDerivAt_nonautFlow_of_isLocalCaratheodoryField
    {v : ℝ → E → E} {a b c d t₀ : ℝ} {x₀ : E}
    (hv : ODE.IsLocalCaratheodoryField v a b) (hsub : Icc c d ⊆ Icc a b) (ht₀ : t₀ ∈ Icc c d)
    (hex : ∃ γ : ℝ → E, ContinuousOn γ (Icc c d) ∧
      ∀ s ∈ Icc c d, γ s = x₀ + ∫ r in t₀..s, v r (γ r)) :
    ∀ᵐ t, t ∈ Ioo c d →
      HasDerivAt (ODE.nonautFlow v c d t₀ x₀) (v t (ODE.nonautFlow v c d t₀ x₀ t)) t := by
  have hcont := continuousOn_nonautFlow_of_exists hex
  have hint := integrableOn_comp_of_isLocalCaratheodoryField hv hsub hcont
  exact ((ODE.ac_ae_hasDerivAt_iff_eq_add_integral_mem ht₀ hint).mpr fun t ht ↦ by
    rw [ODE.nonautFlow_init v ht₀ x₀]; exact nonautFlow_eq_integral_of_exists hex t ht).2

/-- Uniqueness for `ODE.nonautFlow v c d t₀ x₀` on `[c, d] ⊆ [a, b]`: any continuous integral
solution of `v` on `[c, d]` anchored at `(t₀, x₀)` agrees with `ODE.nonautFlow v c d t₀ x₀` on
`[c, d]`. -/
theorem eqOn_nonautFlow_of_integral_of_isLocalCaratheodoryField
    {v : ℝ → E → E} {a b c d t₀ : ℝ} {x₀ : E}
    (hv : ODE.IsLocalCaratheodoryField v a b) (hsub : Icc c d ⊆ Icc a b)
    (ht₀ : t₀ ∈ Icc c d) {γ : ℝ → E} (hγ_cont : ContinuousOn γ (Icc c d))
    (hγ_int : ∀ s ∈ Icc c d, γ s = x₀ + ∫ r in t₀..s, v r (γ r)) :
    EqOn γ (ODE.nonautFlow v c d t₀ x₀) (Icc c d) := by
  have hex : ∃ φ : ℝ → E, ContinuousOn φ (Icc c d) ∧
      ∀ s ∈ Icc c d, φ s = x₀ + ∫ r in t₀..s, v r (φ r) := ⟨γ, hγ_cont, hγ_int⟩
  have hγ₀ : γ t₀ = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hγ_int t₀ ht₀
  exact ODE.caraLocal_eqOn hv hsub ht₀ hγ_cont (continuousOn_nonautFlow_of_exists hex)
    (fun s hs ↦ by rw [hγ₀]; exact hγ_int s hs)
    (fun s hs ↦ by
      rw [ODE.nonautFlow_init v ht₀ x₀]
      exact nonautFlow_eq_integral_of_exists hex s hs)
    (by rw [hγ₀, ODE.nonautFlow_init v ht₀ x₀])

/-- Identification of `ODE.nonautFlow v t₀ b t₀ x₀` with `ODE.caraMaxSol v a b t₀ x₀` on
`[t₀, b)` whenever a continuous integral solution exists on `[t₀, b]`. -/
theorem nonautFlow_eq_caraMaxSol {v : ℝ → E → E} {a b t₀ : ℝ} {x₀ : E}
    (hv : ODE.IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b)
    (hex : ∃ γ : ℝ → E, ContinuousOn γ (Icc t₀ b) ∧
      ∀ s ∈ Icc t₀ b, γ s = x₀ + ∫ r in t₀..s, v r (γ r)) :
    ODE.caraRightTime v a b t₀ x₀ = b ∧
      EqOn (ODE.nonautFlow v t₀ b t₀ x₀) (ODE.caraMaxSol v a b t₀ x₀) (Ico t₀ b) := by
  have h := ODE.eqOn_caraMaxSol_of_integral hv ht₀ le_rfl x₀
    ((continuousOn_nonautFlow_of_exists hex).mono Ico_subset_Icc_self)
    (fun s hs ↦ nonautFlow_eq_integral_of_exists hex s (Ico_subset_Icc_self hs))
  exact ⟨le_antisymm (ODE.caraRightTime_mem_Ioc hv ht₀ x₀).2 h.1, h.2⟩

/-- Pointwise flow semigroup property for `ODE.nonautFlow` on non-escaping initial states. -/
theorem nonautFlow_comp_of_exists {v : ℝ → E → E} {a b t₀ t₁ t₂ : ℝ} {x₀ : E}
    (hv : ODE.IsLocalCaratheodoryField v a b) (ht₀ : t₀ ∈ Ico a b) (ht₁ : t₁ ∈ Ico t₀ b)
    (ht₂ : t₂ ∈ Icc t₁ b)
    (hex : ∃ γ : ℝ → E, ContinuousOn γ (Icc t₀ b) ∧
      ∀ s ∈ Icc t₀ b, γ s = x₀ + ∫ r in t₀..s, v r (γ r)) :
    ODE.nonautFlow v t₁ b t₁ (ODE.nonautFlow v t₀ b t₀ x₀ t₁) t₂ =
      ODE.nonautFlow v t₀ b t₀ x₀ t₂ := by
  let γ : ℝ → E := ODE.nonautFlow v t₀ b t₀ x₀
  have hγ_cont : ContinuousOn γ (Icc t₀ b) := continuousOn_nonautFlow_of_exists hex
  have hγ_int : ∀ s ∈ Icc t₀ b, γ s = x₀ + ∫ r in t₀..s, v r (γ r) :=
    nonautFlow_eq_integral_of_exists hex
  have hint :=
    integrableOn_comp_of_isLocalCaratheodoryField hv (Icc_subset_Icc_left ht₀.1) hγ_cont
  have hsub : Icc t₁ b ⊆ Icc t₀ b := Icc_subset_Icc_left ht₁.1
  refine (eqOn_nonautFlow_of_integral_of_isLocalCaratheodoryField hv
    (Icc_subset_Icc_left (ht₀.1.trans ht₁.1)) ⟨le_rfl, ht₁.2.le⟩ (hγ_cont.mono hsub)
    (fun s hs ↦ ?_) ht₂).symm
  have hi1 : IntervalIntegrable (fun r ↦ v r (γ r)) volume t₀ t₁ := by
    rw [intervalIntegrable_iff]
    exact (hint.mono_set (uIcc_subset_Icc ⟨le_rfl, ht₀.2.le⟩ ⟨ht₁.1, ht₁.2.le⟩)).mono_set
      uIoc_subset_uIcc
  have hi2 : IntervalIntegrable (fun r ↦ v r (γ r)) volume t₁ s := by
    rw [intervalIntegrable_iff]
    exact (hint.mono_set (uIcc_subset_Icc ⟨ht₁.1, ht₁.2.le⟩ (hsub hs))).mono_set uIoc_subset_uIcc
  have ht₁_eq : ODE.nonautFlow v t₀ b t₀ x₀ t₁ = x₀ + ∫ r in t₀..t₁, v r (γ r) :=
    hγ_int t₁ ⟨ht₁.1, ht₁.2.le⟩
  rw [hγ_int s (hsub hs), ht₁_eq,
    add_assoc, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]

private lemma ae_tendsto_retracted_nonautFlow {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    ∀ᵐ x ∂(ν a : Measure E), ∀ᶠ n : ℕ in atTop,
      ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * ((n : ℝ) + 1)) y))
        a b a x t = ODE.nonautFlow v a b a x t := by
  filter_upwards [ae_caraRightTime_eq_right_of_isContinuityEquation hab hν hc hv] with x hx
  obtain ⟨_, γ, hγ_cont, _, hγ_int⟩ := hx
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont
  obtain ⟨N, hN⟩ := exists_nat_gt (max R₀ 0)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hRn_ge : max R₀ 0 ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hvn_glob := hv.isGlobalCaratheodoryField_clamp (by positivity : 0 ≤ 2 * ((n : ℝ) + 1))
  have hγ_eq_n : EqOn γ
      (ODE.nonautFlow
        (fun s y ↦ v s (TauCeti.radialRetraction (2 * ((n : ℝ) + 1)) y)) a b a x)
      (Icc a b) := by
    refine hvn_glob.eqOn_nonautFlow_of_integral (left_mem_Icc.mpr hab.le) hγ_cont fun s hs ↦ ?_
    rw [hγ_int s hs]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    rw [TauCeti.radialRetraction_of_norm_le]
    linarith [hR₀ r ⟨hr.1, hr.2.trans hs.2⟩, le_max_left R₀ 0, le_max_right R₀ 0]
  have hγ_eq_c := eqOn_nonautFlow_of_integral_of_isLocalCaratheodoryField hv subset_rfl
    ⟨le_rfl, hab.le⟩ hγ_cont hγ_int ht
  exact (hγ_eq_n ht).symm.trans hγ_eq_c

/-- Almost-everywhere measurability of `x ↦ ODE.nonautFlow v a b a x t` with respect to
`(ν a : Measure E)`. -/
theorem aemeasurable_nonautFlow {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E} {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    AEMeasurable (fun x ↦ ODE.nonautFlow v a b a x t) (ν a : Measure E) := by
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun (n : ℕ) (x : E) ↦
      ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * ((n : ℝ) + 1)) y)) a b a x t)
    (fun n ↦ ((hv.isGlobalCaratheodoryField_clamp
      (by positivity : 0 ≤ 2 * ((n : ℝ) + 1))).continuous_nonautFlow_state
      (left_mem_Icc.mpr hab.le) ht).measurable.aemeasurable) ?_
  filter_upwards [ae_tendsto_retracted_nonautFlow hab ht hν hc hv] with x hx
  exact tendsto_const_nhds.congr' (hx.mono fun _ h ↦ h.symm)

/-- **Characteristic-flow representation theorem (Ambrosio–Gigli–Savaré, Proposition 8.1.8)**:
if `ν : ℝ → FiniteMeasure E` is narrowly continuous on `[a, b]` (`a < b`) and solves the
continuity equation `∂ₜ νₜ + div (vₜ νₜ) = 0` with a local Carathéodory vector field `v` on
`[a, b]`, then for every `t ∈ [a, b]`, `ν t` is the pushforward of `ν a` under
`x ↦ ODE.nonautFlow v a b a x t`. -/
theorem eq_map_nonautFlow_of_isContinuityEquation {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    (ν t : Measure E) = (ν a : Measure E).map (fun x ↦ ODE.nonautFlow v a b a x t) := by
  have ham := aemeasurable_nonautFlow hab ht hν hc hv
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
  rw [integral_map ham ψ.continuous.aestronglyMeasurable]
  obtain ⟨Cχ, hCχ0, hCχ⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  have hR_pos (n : ℕ) : 0 < R n := by positivity
  choose χ χ' hχ_cd hχ_bd hχ_one hχ_zero hχ_fd hχ_df using fun n ↦ hCχ 0 (R n) (hR_pos n)
  set B : ℝ := ‖ψ‖
  have hB0 : 0 ≤ B := norm_nonneg ψ
  have hψ_bd (y : E) : |ψ y| ≤ B := by
    simpa only [Real.norm_eq_abs] using ψ.norm_coe_le_norm y
  have hχ_tend (y : E) : Tendsto (fun n ↦ χ n y) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have : ‖y‖ ≤ R n := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp [R]; linarith
    exact (hχ_one n y (mem_closedBall_zero_iff.mpr this)).symm
  have hstep (n : ℕ) :
      |∫ y, χ n y * ψ y ∂(ν t : Measure E) -
        ∫ x, χ n x *
          ψ (ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R n) y)) a b a x t)
          ∂(ν a : Measure E)| ≤
        B * (Cχ * (R n)⁻¹) * ∫ s in Ioo a b, ∫ y, ‖v s y‖ ∂(ν s : Measure E) :=
    abs_integral_cutoff_sub_nonautFlow_le ht (hR_pos n) hν hc hv (hχ_cd n 1) (hχ_bd n)
      (hχ_zero n) (mul_nonneg hCχ0 (inv_nonneg.mpr (hR_pos n).le))
      (fun y ↦ by rw [(hχ_fd n y).fderiv]; exact (hχ_df n).1 y) ψ.continuous hB0 hψ_bd
  have htend1 : Tendsto (fun n ↦ ∫ y, χ n y * ψ y ∂(ν t : Measure E)) atTop
      (𝓝 (∫ y, ψ y ∂(ν t : Measure E))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ ((hχ_cd n 1).continuous.mul ψ.continuous).aestronglyMeasurable)
      (integrable_const B)
      (fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd n y).1]
        exact (mul_le_mul (hχ_bd n y).2 (hψ_bd y) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul B))
      (.of_forall fun y ↦ by simpa only [one_mul] using (hχ_tend y).mul_const (ψ y))
  have htend2 : Tendsto (fun n ↦ ∫ x, χ n x *
      ψ (ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R n) y)) a b a x t)
        ∂(ν a : Measure E)) atTop
      (𝓝 (∫ x, ψ (ODE.nonautFlow v a b a x t) ∂(ν a : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun n ↦ ?_) (integrable_const B)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd n x).1]
        exact (mul_le_mul (hχ_bd n x).2 (hψ_bd _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul B))
      ?_
    · exact ((hχ_cd n 1).continuous.mul (ψ.continuous.comp
        ((hv.isGlobalCaratheodoryField_clamp (by positivity : 0 ≤ 2 * R n))
          |>.continuous_nonautFlow_state (left_mem_Icc.mpr hab.le) ht))).aestronglyMeasurable
    · filter_upwards [ae_tendsto_retracted_nonautFlow hab ht hν hc hv] with x hx
      have hψ_lim : Tendsto (fun n ↦
          ψ (ODE.nonautFlow (fun s y ↦ v s (TauCeti.radialRetraction (2 * R n) y)) a b a x t))
          atTop (𝓝 (ψ (ODE.nonautFlow v a b a x t))) :=
        tendsto_const_nhds.congr' (hx.mono fun _ h ↦ by simp only [R, h])
      simpa only [one_mul] using (hχ_tend x).mul hψ_lim
  have htend_rhs : Tendsto (fun n ↦
      B * (Cχ * (R n)⁻¹) * ∫ s in Ioo a b, ∫ y, ‖v s y‖ ∂(ν s : Measure E)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) *
        (B * Cχ * ∫ s in Ioo a b, ∫ y, ‖v s y‖ ∂(ν s : Measure E))) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
        (B * Cχ * ∫ s in Ioo a b, ∫ y, ‖v s y‖ ∂(ν s : Measure E))
    refine h1.congr fun n ↦ ?_
    dsimp only [R]; ring
  have hle0 := le_of_tendsto_of_tendsto (htend1.sub htend2).abs htend_rhs (.of_forall hstep)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- **Subinterval characteristic-flow representation**: starting from any `t₀ ∈ [a, b)`, for every
`t ∈ [t₀, b]`, `ν t` is the pushforward of `ν t₀` under `x ↦ ODE.nonautFlow v t₀ b t₀ x t`. -/
theorem eq_map_nonautFlow_of_isContinuityEquation_Ico {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Ico a b) (ht : t ∈ Icc t₀ b) (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    (ν t : Measure E) = (ν t₀ : Measure E).map (fun x ↦ ODE.nonautFlow v t₀ b t₀ x t) :=
  eq_map_nonautFlow_of_isContinuityEquation ht₀.2 ht (hν.mono (Icc_subset_Icc_left ht₀.1))
    (hc.mono ht₀.1 le_rfl) (hv.mono (Icc_subset_Icc_left ht₀.1))

/-- **Almost-everywhere flow semigroup identity** along a solution of the continuity equation: for
`t₀ ∈ [a, b)` and `t ∈ [t₀, b]`, `(ν a)`-almost every `x` satisfies
`ODE.nonautFlow v t₀ b t₀ (ODE.nonautFlow v a b a x t₀) t = ODE.nonautFlow v a b a x t`. -/
theorem ae_nonautFlow_trans_of_isContinuityEquation {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    {a b t₀ t : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Ico a b) (ht : t ∈ Icc t₀ b)
    (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    ∀ᵐ x ∂(ν a : Measure E),
      ODE.nonautFlow v t₀ b t₀ (ODE.nonautFlow v a b a x t₀) t = ODE.nonautFlow v a b a x t := by
  filter_upwards [ae_caraRightTime_eq_right_of_isContinuityEquation hab hν hc hv] with x hx
  obtain ⟨_, γ, hγ_cont, _, hγ_int⟩ := hx
  exact nonautFlow_comp_of_exists hv ⟨le_rfl, hab⟩ ht₀ ht ⟨γ, hγ_cont, hγ_int⟩

end NonautFlowLocalAPI

section NonVacuityWitness

/-- Explicit evaluation of `ODE.nonautFlow` for a constant velocity field `w : E`. -/
theorem nonautFlow_const_translation_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (w : E) {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (x₀ : E) :
    ODE.nonautFlow (fun _ _ ↦ w) a b t₀ x₀ t = x₀ + (t - t₀) • w := by
  have hv : ODE.IsLocalCaratheodoryField (fun (_ : ℝ) (_ : E) ↦ w) a b := by
    rw [ODE.isLocalCaratheodoryField_iff]
    refine ⟨measurable_const, fun B _ ↦ ⟨?_, fun _ ↦ 0, integrableOn_zero,
      .of_forall fun _ _ _ _ _ ↦ by simp⟩⟩
    calc ∫⁻ _ in Ioo a b, ⨆ _ ∈ B, ‖w‖ₑ
      _ ≤ ∫⁻ _ in Ioo a b, ‖w‖ₑ := lintegral_mono fun _ ↦ iSup₂_le fun _ _ ↦ le_rfl
      _ < (∞ : ℝ≥0∞) := by
          rw [setLIntegral_const]; exact ENNReal.mul_lt_top eNorm_lt_top measure_Ioo_lt_top
  refine (eqOn_nonautFlow_of_integral_of_isLocalCaratheodoryField hv subset_rfl ht₀
    (continuous_const.add
      ((continuous_id.sub continuous_const).smul continuous_const)).continuousOn
    (fun s _ ↦ by simp [intervalIntegral.integral_const]) ht).symm

/-- Non-vacuity witness on `ℝ`: the unit-speed translation of the uniform measure on `[0, 1]`
satisfies every hypothesis of `MeasureTheory.eq_map_nonautFlow_of_isContinuityEquation`, and
recovers the translated measure `(ν 0).map (· + t)` for all `t ∈ [0, 1]`. -/
theorem isContinuityEquation_const_translation_witness :
    let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let ν : ℝ → FiniteMeasure ℝ := fun t ↦ ⟨μ₀.map (· + t), inferInstance⟩
    ContinuousOn ν (Icc (0 : ℝ) 1) ∧
      TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure ℝ)) (fun _ _ ↦ (1 : ℝ)) 0 1 ∧
      ODE.IsLocalCaratheodoryField (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (ν t : Measure ℝ) = (ν 0 : Measure ℝ).map (· + t) := by
  intro μ₀ ν
  have hν_cont : ContinuousOn ν (Icc (0 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have heq (t : ℝ) : ∫ x, f x ∂(ν t : Measure ℝ) = ∫ x, f (x + t) ∂μ₀ :=
      integral_map (continuous_id.add continuous_const).measurable.aemeasurable
        f.continuous.aestronglyMeasurable
    simp_rw [heq]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
      (Eventually.of_forall fun t ↦
        (f.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ f.norm_coe_le_norm (x + t))
      (integrable_const ‖f‖)
      (Eventually.of_forall fun x ↦ (f.continuous.tendsto (x + t₀)).comp
        ((tendsto_const_nhds (x := x)).add tendsto_id))
  have hc :
      TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure ℝ)) (fun _ _ ↦ (1 : ℝ)) 0 1 := by
    change TauCeti.IsContinuityEquation (fun t ↦ μ₀.map (· + t)) (fun _ _ ↦ (1 : ℝ)) 0 1
    simpa only [smul_eq_mul, mul_one] using
      TauCeti.isContinuityEquation_map_add_smul μ₀ (1 : ℝ) 0 1
  have hv : ODE.IsLocalCaratheodoryField (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) 0 1 := by
    rw [ODE.isLocalCaratheodoryField_iff]
    refine ⟨measurable_const, fun B _ ↦ ⟨?_, fun _ ↦ 0, integrableOn_zero,
      .of_forall fun _ _ _ _ _ ↦ by simp⟩⟩
    calc ∫⁻ _ in Ioo (0 : ℝ) 1, ⨆ _ ∈ B, ‖(1 : ℝ)‖ₑ
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ‖(1 : ℝ)‖ₑ := lintegral_mono fun _ ↦ iSup₂_le fun _ _ ↦ le_rfl
      _ < (∞ : ℝ≥0∞) := by
          rw [setLIntegral_const]; exact ENNReal.mul_lt_top eNorm_lt_top measure_Ioo_lt_top
  refine ⟨hν_cont, hc, hv, fun t ht ↦ ?_⟩
  have hrep := eq_map_nonautFlow_of_isContinuityEquation zero_lt_one ht hν_cont hc hv
  have hmap : (fun x ↦ ODE.nonautFlow (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) 0 1 0 x t) =
      fun x ↦ x + t := by
    ext x
    simpa only [sub_zero, smul_eq_mul, mul_one] using
      nonautFlow_const_translation_eq (1 : ℝ) ⟨le_rfl, zero_le_one⟩ ht x
  rwa [hmap] at hrep

end NonVacuityWitness

end MeasureTheory

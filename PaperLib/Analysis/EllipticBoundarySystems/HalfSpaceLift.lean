/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.HalfSpaceTrace
public import TauCeti.Analysis.Sobolev.Trace.Extension

import PaperLib.Analysis.EllipticBoundarySystems.HalfSpaceKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Half-Space Fractional Trace Right-Inverse Lifting

This file constructs the bounded $H^{1/2}(E) \to W^{1,2}(\mathbb{R}_+ \times E)$ right-inverse
lifting operator on `TauCeti.normalHalfSpace 0`, combining the `C¹` mollifier extension from
`HalfSpaceKernel` with $L^2$ energy bounds, a hyperplane trace shift bound, and $L^2$ approximate
identity convergence.

## Main declaration

* `TauCeti.PDE.exists_halfSpace_trace_rightInverse`: bounded right-inverse lifting for
  `TauCeti.W1p.halfSpaceTrace` on `normalHalfSpace 0`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Module Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Convolution

section HalfSpaceLiftConstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrating `t ↦ t^{-(n+2)}` over `Ioo r 1` for `0 < r < 1` is bounded by `1 / r^(n+1)`. -/
private theorem lintegral_Ioo_rpow_neg_le (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫⁻ t in Ioo r 1, ENNReal.ofReal (t ^ (-((n : ℝ) + 2)))) ≤
      ENNReal.ofReal (1 / r ^ (n + 1)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-((n : ℝ) + 2))) (Icc r 1) := by
    refine ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ?_
    exact (lt_of_lt_of_le hr0 ht.1).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-((n : ℝ) + 2))) (Ioo r 1) volume :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      Real.rpow_nonneg (lt_trans hr0 ht.1).le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr1.le]
  have hne : -((n : ℝ) + 2) ≠ -1 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h0not : (0 : ℝ) ∉ uIcc r 1 := by
    rw [uIcc_of_le hr1.le]
    intro h0; linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨hne, h0not⟩)]
  have hexp : -((n : ℝ) + 2) + 1 = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.one_rpow, Real.rpow_neg hr0.le, Real.rpow_natCast]
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpos : 0 < (r ^ (n + 1))⁻¹ := inv_pos.mpr (pow_pos hr0 (n + 1))
  have hrew : (1 - (r ^ (n + 1))⁻¹) / -((n + 1 : ℕ) : ℝ) =
      ((r ^ (n + 1))⁻¹ - 1) / ((n + 1 : ℕ) : ℝ) := by field_simp; ring
  rw [hrew, one_div]
  have h1 : ((r ^ (n + 1))⁻¹ - 1) / ((n + 1 : ℕ) : ℝ) ≤ (r ^ (n + 1))⁻¹ / 1 := by
    have hnum : (r ^ (n + 1))⁻¹ - 1 ≤ (r ^ (n + 1))⁻¹ := by linarith
    have hdiv1 : ((r ^ (n + 1))⁻¹ - 1) / ((n + 1 : ℕ) : ℝ) ≤
        (r ^ (n + 1))⁻¹ / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    exact hdiv1.trans (div_le_div_of_nonneg_left hpos.le zero_lt_one hn1)
  simpa using h1

/-- Key double-integral identity bounding the `L²` energy of
`t⁻¹ * (ball average of |h(x-ty)-h(x)|^2)` over `(0, 1) × E` by the squared $H^{1/2}(E)$
Gagliardo seminorm of `h`. -/
private theorem lintegral_halfSpace_diff_energy_le {h : E → ℝ}
    (hh : AEMeasurable h (volume : Measure E)) :
    (∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((t ^ 2)⁻¹) *
        ∫⁻ x : E, ∫⁻ y in closedBall (0 : E) 1,
          ENNReal.ofReal ((h (x - t • y) - h x) ^ 2) ∂volume ∂volume) ≤
      ∫⁻ z : E × E,
        ENNReal.ofReal ((h z.1 - h z.2) ^ 2 / ‖z.1 - z.2‖ ^ (finrank ℝ E + 1))
          ∂((volume : Measure E).prod volume) := by
  set n := finrank ℝ E
  have hsub_qmp : QuasiMeasurePreserving (fun p : E × E ↦ p.1 - p.2)
      ((volume : Measure E).prod volume) volume :=
    QuasiMeasurePreserving.prod_of_left (measurable_fst.sub measurable_snd).aemeasurable
      (ae_of_all _ fun y ↦
        (measurePreserving_sub_right (volume : Measure E) y).quasiMeasurePreserving)
  have hmeas_prod :
      AEMeasurable (fun p : E × E ↦ ENNReal.ofReal ((h (p.1 - p.2) - h p.1) ^ 2))
        ((volume : Measure E).prod volume) := by
    have h1 : AEMeasurable (fun p : E × E ↦ h (p.1 - p.2))
        ((volume : Measure E).prod volume) :=
      hh.comp_quasiMeasurePreserving hsub_qmp
    have h2 : AEMeasurable (fun p : E × E ↦ h p.1) ((volume : Measure E).prod volume) :=
      hh.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    exact ((h1.sub h2).pow_const 2).ennreal_ofReal
  have hstep1 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal ((t ^ 2)⁻¹) *
        ∫⁻ x : E, ∫⁻ y in closedBall (0 : E) 1,
          ENNReal.ofReal ((h (x - t • y) - h x) ^ 2) ∂volume ∂volume =
      ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
        ∫⁻ p : E × E,
          (closedBall (0 : E) t).indicator
            (fun z ↦ ENNReal.ofReal ((h (p.1 - z) - h p.1) ^ 2)) p.2
            ∂((volume : Measure E).prod volume) := by
    have hinner (x : E) :
        (∫⁻ y in closedBall (0 : E) 1, ENNReal.ofReal ((h (x - t • y) - h x) ^ 2) ∂volume) =
        ENNReal.ofReal ((t ^ n)⁻¹) *
          ∫⁻ z : E, (closedBall (0 : E) t).indicator
            (fun z ↦ ENNReal.ofReal ((h (x - z) - h x) ^ 2)) z ∂volume := by
      rw [← lintegral_indicator measurableSet_closedBall]
      have hrew : (fun y : E ↦ (closedBall (0 : E) 1).indicator
          (fun y ↦ ENNReal.ofReal ((h (x - t • y) - h x) ^ 2)) y) =
          fun y : E ↦ (closedBall (0 : E) t).indicator
            (fun z ↦ ENNReal.ofReal ((h (x - z) - h x) ^ 2)) (t • y) := by
        ext y
        have hmem : y ∈ closedBall (0 : E) 1 ↔ t • y ∈ closedBall (0 : E) t := by
          simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
          exact ⟨fun h1 ↦ by nlinarith [ht.1], fun h1 ↦ by nlinarith [ht.1]⟩
        by_cases hy : y ∈ closedBall (0 : E) 1
        · rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mpr hy)]
      rw [hrew, Measure.lintegral_comp_smul _ _ ht.1.ne',
        abs_of_pos (inv_pos.mpr (pow_pos ht.1 n))]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have hpow : (t ^ 2)⁻¹ * (t ^ n)⁻¹ = t ^ (-((n : ℝ) + 2)) := by
      rw [Real.rpow_neg ht.1.le, Real.rpow_add ht.1, Real.rpow_natCast, Real.rpow_two, mul_inv]
      ring
    have hind_eq : (fun p : E × E ↦ (closedBall (0 : E) t).indicator
        (fun z ↦ ENNReal.ofReal ((h (p.1 - z) - h p.1) ^ 2)) p.2) =
        (Prod.snd ⁻¹' closedBall (0 : E) t).indicator
          (fun p ↦ ENNReal.ofReal ((h (p.1 - p.2) - h p.1) ^ 2)) := by
      ext ⟨x, y⟩
      by_cases hy : y ∈ closedBall (0 : E) t <;> simp [hy]
    have hmeas_ind : AEMeasurable (fun p : E × E ↦ (closedBall (0 : E) t).indicator
        (fun z ↦ ENNReal.ofReal ((h (p.1 - z) - h p.1) ^ 2)) p.2)
        ((volume : Measure E).prod volume) := by
      rw [hind_eq]
      exact hmeas_prod.indicator (measurableSet_closedBall.preimage measurable_snd)
    rw [hpow, lintegral_prod _ hmeas_ind]
  have hrew_t :
      (∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((t ^ 2)⁻¹) *
          ∫⁻ x : E, ∫⁻ y in closedBall (0 : E) 1,
            ENNReal.ofReal ((h (x - t • y) - h x) ^ 2) ∂volume ∂volume) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ∫⁻ p : E × E,
          ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
            (closedBall (0 : E) t).indicator
              (fun z ↦ ENNReal.ofReal ((h (p.1 - z) - h p.1) ^ 2)) p.2
            ∂((volume : Measure E).prod volume) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hstep1 t ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hrew_t]
  have hmeas_tp :
      AEMeasurable (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal (q.1 ^ (-((n : ℝ) + 2))) *
          (closedBall (0 : E) q.1).indicator
            (fun z ↦ ENNReal.ofReal ((h (q.2.1 - z) - h q.2.1) ^ 2)) q.2.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume : Measure E).prod volume)) := by
    have h1 : Measurable (fun q : ℝ × (E × E) ↦ ENNReal.ofReal (q.1 ^ (-((n : ℝ) + 2)))) :=
      (measurable_fst.pow_const _).ennreal_ofReal
    have hset : MeasurableSet {q : ℝ × (E × E) | ‖q.2.2‖ ≤ q.1} :=
      measurableSet_le (continuous_norm.comp (continuous_snd.comp continuous_snd)).measurable
        measurable_fst
    have h2 : AEMeasurable (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal ((h (q.2.1 - q.2.2) - h q.2.1) ^ 2))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume : Measure E).prod volume)) :=
      hmeas_prod.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hind : (fun q : ℝ × (E × E) ↦
        (closedBall (0 : E) q.1).indicator
          (fun z ↦ ENNReal.ofReal ((h (q.2.1 - z) - h q.2.1) ^ 2)) q.2.2) =
        {q : ℝ × (E × E) | ‖q.2.2‖ ≤ q.1}.indicator
          (fun q ↦ ENNReal.ofReal ((h (q.2.1 - q.2.2) - h q.2.1) ^ 2)) := by
      ext q
      by_cases hq : ‖q.2.2‖ ≤ q.1
      · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hq), indicator_of_mem hq]
      · rw [indicator_of_notMem (by rwa [mem_closedBall_zero_iff]), indicator_of_notMem hq]
    have h2_ind : AEMeasurable (fun q : ℝ × (E × E) ↦
        (closedBall (0 : E) q.1).indicator
          (fun z ↦ ENNReal.ofReal ((h (q.2.1 - z) - h q.2.1) ^ 2)) q.2.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume : Measure E).prod volume)) := by
      rw [hind]
      exact h2.indicator hset
    exact h1.aemeasurable.mul h2_ind
  rw [lintegral_lintegral_swap hmeas_tp]
  have hpt (p : E × E) :
      (∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
          (closedBall (0 : E) t).indicator
            (fun z ↦ ENNReal.ofReal ((h (p.1 - z) - h p.1) ^ 2)) p.2) ≤
        ENNReal.ofReal ((h (p.1 - p.2) - h p.1) ^ 2 / ‖p.2‖ ^ (n + 1)) := by
    by_cases hz0 : p.2 = 0
    · have hind0 (t : ℝ) : (closedBall (0 : E) t).indicator
          (fun z ↦ ENNReal.ofReal ((h (p.1 - z) - h p.1) ^ 2)) 0 = 0 := by
        by_cases h0 : (0 : E) ∈ closedBall (0 : E) t <;> simp [h0]
      simp [hz0, hind0]
    · have hnorm_pos : 0 < ‖p.2‖ := norm_pos_iff.mpr hz0
      by_cases hz1 : ‖p.2‖ < 1
      · have hset_eq : (∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
              (closedBall (0 : E) t).indicator
                (fun z ↦ ENNReal.ofReal ((h (p.1 - z) - h p.1) ^ 2)) p.2) =
            (∫⁻ t in Ico ‖p.2‖ 1, ENNReal.ofReal (t ^ (-((n : ℝ) + 2)))) *
              ENNReal.ofReal ((h (p.1 - p.2) - h p.1) ^ 2) := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ico]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem ht]
            by_cases hzt : ‖p.2‖ ≤ t
            · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hzt),
                indicator_of_mem (show t ∈ Ico ‖p.2‖ 1 from ⟨hzt, ht.2⟩)]
            · rw [indicator_of_notMem (by rwa [mem_closedBall_zero_iff]), mul_zero,
                indicator_of_notMem (fun (hmem : t ∈ Ico ‖p.2‖ 1) ↦ hzt hmem.1)]
          · rw [indicator_of_notMem ht, indicator_of_notMem
              (fun (hmem : t ∈ Ico ‖p.2‖ 1) ↦ ht ⟨lt_of_lt_of_le hnorm_pos hmem.1, hmem.2⟩)]
        rw [hset_eq, setLIntegral_congr Ioo_ae_eq_Ico.symm]
        calc
          (∫⁻ t in Ioo ‖p.2‖ 1, ENNReal.ofReal (t ^ (-((n : ℝ) + 2)))) *
              ENNReal.ofReal ((h (p.1 - p.2) - h p.1) ^ 2)
              ≤ ENNReal.ofReal (1 / ‖p.2‖ ^ (n + 1)) *
                ENNReal.ofReal ((h (p.1 - p.2) - h p.1) ^ 2) := by
              gcongr; exact lintegral_Ioo_rpow_neg_le n hnorm_pos hz1
          _ = ENNReal.ofReal ((h (p.1 - p.2) - h p.1) ^ 2 / ‖p.2‖ ^ (n + 1)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      · have hzero : (∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
              (closedBall (0 : E) t).indicator
                (fun z ↦ ENNReal.ofReal ((h (p.1 - z) - h p.1) ^ 2)) p.2) =
            ∫⁻ _t in Ioo (0 : ℝ) 1, (0 : ℝ≥0∞) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hnot : p.2 ∉ closedBall (0 : E) t := by
            rw [mem_closedBall_zero_iff]; linarith [ht.2]
          rw [indicator_of_notMem hnot, mul_zero]
        rw [hzero, lintegral_zero]
        exact bot_le
  refine (lintegral_mono hpt).trans_eq ?_
  have hmeas_lhs :
      AEMeasurable (fun p : E × E ↦
        ENNReal.ofReal ((h (p.1 - p.2) - h p.1) ^ 2 / ‖p.2‖ ^ (n + 1)))
        ((volume : Measure E).prod volume) := by
    have hden : Measurable (fun p : E × E ↦ ‖p.2‖ ^ (n + 1)) :=
      ((continuous_norm.comp continuous_snd).pow (n + 1)).measurable
    have hnum : AEMeasurable (fun p : E × E ↦ (h (p.1 - p.2) - h p.1) ^ 2)
        ((volume : Measure E).prod volume) := by
      have h1 : AEMeasurable (fun p : E × E ↦ h (p.1 - p.2))
          ((volume : Measure E).prod volume) :=
        hh.comp_quasiMeasurePreserving hsub_qmp
      have h2 : AEMeasurable (fun p : E × E ↦ h p.1) ((volume : Measure E).prod volume) :=
        hh.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
            (ν := (volume : Measure E)))
      exact (h1.sub h2).pow_const 2
    exact (hnum.div hden.aemeasurable).ennreal_ofReal
  have hmeas_rhs :
      AEMeasurable (fun z : E × E ↦
        ENNReal.ofReal ((h z.1 - h z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)))
        ((volume : Measure E).prod volume) := by
    have h1 := hh.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have h2 := hh.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have hden : Measurable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (n + 1)) :=
      (((continuous_fst.sub continuous_snd).norm).pow (n + 1)).measurable
    exact (((h1.sub h2).pow_const 2).div hden.aemeasurable).ennreal_ofReal
  rw [lintegral_prod _ hmeas_lhs, lintegral_prod _ hmeas_rhs]
  refine lintegral_congr fun x ↦ ?_
  dsimp only
  calc
    (∫⁻ y : E, ENNReal.ofReal ((h (x - y) - h x) ^ 2 / ‖y‖ ^ (n + 1)))
        = ∫⁻ y : E, ENNReal.ofReal ((h (x - (x - y)) - h x) ^ 2 / ‖x - y‖ ^ (n + 1)) :=
        (lintegral_sub_left_eq_self (μ := (volume : Measure E))
          (fun y : E ↦ ENNReal.ofReal ((h (x - y) - h x) ^ 2 / ‖y‖ ^ (n + 1))) x).symm
    _ = ∫⁻ y : E, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ (n + 1)) := by
        refine lintegral_congr fun y ↦ ?_
        rw [sub_sub_cancel]; congr 1; ring

/-- Volume-preserving conversion of an `∫⁻` on `normalHalfSpace 0` to an iterated integral over
`Ioi 0` and `E`. -/
private theorem lintegral_normalHalfSpace_eq_iterated (f : WithLp 2 (ℝ × E) → ℝ≥0∞)
    (hf : AEMeasurable (fun p : ℝ × E ↦ f (WithLp.toLp 2 (p.1, p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E))) :
    (∫⁻ w in normalHalfSpace (E := E) 0, f w) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, f (WithLp.toLp 2 (t, x)) ∂volume := by
  have hpre : WithLp.toLp 2 ⁻¹' (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      Ioi (0 : ℝ) ×ˢ (univ : Set E) := by
    ext ⟨t, x⟩; simp [mem_normalHalfSpace]
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toHomeomorph.toMeasurableEquiv
  have hmp := (WithLp.volume_preserving_toLp ℝ E).setLIntegral_comp_preimage_emb
    e.measurableEmbedding f (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  rw [← hmp, hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hf]

/-- `L²` bound on `halfSpaceExt` over `(0, 1) × E`. -/
private theorem lintegral_Ioo_halfSpaceExt_sq_le {h : E → ℝ}
    (hh : MemLp h 2 (volume : Measure E)) {M_ρ : ℝ}
    (hρ : ∀ y : E, |liftKernel E y| ≤ M_ρ) :
    let wB := ((volume : Measure E) (closedBall (0 : E) 1)).toReal
    (∫⁻ t in Ioo (0 : ℝ) 1,
      ∫⁻ x : E, ENNReal.ofReal (halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume) ≤
      ENNReal.ofReal (M_ρ ^ 2 * wB ^ 2) * ∫⁻ x : E, ENNReal.ofReal (h x ^ 2) ∂volume := by
  set wB := ((volume : Measure E) (closedBall (0 : E) 1)).toReal
  have hM_ρ : 0 ≤ M_ρ := (abs_nonneg _).trans (hρ 0)
  have hwB_eq : ENNReal.ofReal wB = (volume : Measure E) (closedBall (0 : E) 1) :=
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne
  have hslice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ x : E, ENNReal.ofReal (halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume) ≤
        ENNReal.ofReal (M_ρ ^ 2 * wB ^ 2) * ∫⁻ x : E, ENNReal.ofReal (h x ^ 2) ∂volume := by
    have hpt (x : E) :
        ENNReal.ofReal (halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ≤
          ENNReal.ofReal (M_ρ ^ 2 * wB) *
            ∫⁻ y in closedBall (0 : E) 1, ENNReal.ofReal (h (x - t • y) ^ 2) ∂volume := by
      have hsq := sq_halfSpaceExt_le hh hρ (w := WithLp.toLp 2 (t, x)) ht.1
      simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hsq
      have hhh_sq : IntegrableOn (fun y : E ↦ h (x - t • y) ^ 2) (closedBall (0 : E) 1)
          (volume : Measure E) :=
        ((hh.integrable_sq.comp_sub_left x).comp_smul ht.1.ne').integrableOn
      refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hhh_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hmeas_xy :
        AEMeasurable (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - t • p.2) ^ 2))
          ((volume : Measure E).prod ((volume : Measure E).restrict (closedBall (0 : E) 1))) := by
      have hq : QuasiMeasurePreserving (fun p : E × E ↦ p.1 - t • p.2)
          ((volume : Measure E).prod ((volume : Measure E).restrict (closedBall (0 : E) 1)))
          (volume : Measure E) :=
        QuasiMeasurePreserving.prod_of_left
          (measurable_fst.sub (measurable_const.smul measurable_snd)).aemeasurable
          (ae_of_all _ fun y ↦
            (measurePreserving_sub_right (volume : Measure E) (t • y)).quasiMeasurePreserving)
      exact ((hh.aemeasurable.comp_quasiMeasurePreserving hq).pow_const 2).ennreal_ofReal
    calc
      (∫⁻ x : E, ENNReal.ofReal (halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume)
          ≤ ∫⁻ x : E, ENNReal.ofReal (M_ρ ^ 2 * wB) *
              ∫⁻ y in closedBall (0 : E) 1, ENNReal.ofReal (h (x - t • y) ^ 2) ∂volume ∂volume :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (M_ρ ^ 2 * wB) *
            ∫⁻ x : E, ∫⁻ y in closedBall (0 : E) 1,
              ENNReal.ofReal (h (x - t • y) ^ 2) ∂volume ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (M_ρ ^ 2 * wB) *
            ∫⁻ y in closedBall (0 : E) 1, ∫⁻ x : E,
              ENNReal.ofReal (h (x - t • y) ^ 2) ∂volume ∂volume := by
          rw [lintegral_lintegral_swap hmeas_xy]
      _ = ENNReal.ofReal (M_ρ ^ 2 * wB) *
            ((volume : Measure E) (closedBall (0 : E) 1) *
              ∫⁻ x : E, ENNReal.ofReal (h x ^ 2) ∂volume) := by
          congr 1
          have htr (y : E) : (∫⁻ x : E, ENNReal.ofReal (h (x - t • y) ^ 2) ∂volume) =
              ∫⁻ x : E, ENNReal.ofReal (h x ^ 2) ∂volume :=
            lintegral_sub_right_eq_self (fun x : E ↦ ENNReal.ofReal (h x ^ 2)) (t • y)
          simp_rw [htr, lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ = ENNReal.ofReal (M_ρ ^ 2 * wB ^ 2) * ∫⁻ x : E, ENNReal.ofReal (h x ^ 2) ∂volume := by
          rw [← mul_assoc, ← hwB_eq, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  calc
    (∫⁻ t in Ioo (0 : ℝ) 1,
      ∫⁻ x : E, ENNReal.ofReal (halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume)
        ≤ ∫⁻ _t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (M_ρ ^ 2 * wB ^ 2) * ∫⁻ x : E, ENNReal.ofReal (h x ^ 2) ∂volume :=
        setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hslice)
    _ = ENNReal.ofReal (M_ρ ^ 2 * wB ^ 2) * ∫⁻ x : E, ENNReal.ofReal (h x ^ 2) ∂volume := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Combined `W^{1,2}` construction and energy estimate for `halfSpaceLiftFun h`. -/
private theorem exists_halfSpaceLift_W1p :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : Lp ℝ 2 (volume : Measure E)),
      gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ (volume : Measure E) h < ⊤ →
      ∃ U : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2,
        W1p.value U =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)] halfSpaceLiftFun h ∧
        ‖U‖ ≤ C * (‖h‖ + (gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ
          (volume : Measure E) h).toReal) := by
  obtain ⟨M_ρ, M_dρ, M_ψ, hM_ρ, hM_dρ, hM_ψ, hρ, hdρ, hψ⟩ := liftKernel_exists_bounds (E := E)
  obtain ⟨M_χ', hM_χ', hχ'⟩ := liftCutoff_exists_deriv_bound
  set wB := ((volume : Measure E) (closedBall (0 : E) 1)).toReal
  set A₁ : ℝ := (1 + 2 * M_χ' ^ 2) * (M_ρ ^ 2 * wB ^ 2)
  set A₂ : ℝ := 2 * (M_ψ + M_dρ) ^ 2 * wB
  set C : ℝ := Real.sqrt (max A₁ A₂) + 1
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun h hfin ↦ ?_⟩
  have hh : MemLp (h : E → ℝ) 2 (volume : Measure E) := Lp.memLp h
  have hc1 : ContDiffOn ℝ 1 (halfSpaceLiftFun h) (normalHalfSpace (E := E) 0) :=
    contDiffOn_halfSpaceLiftFun hh
  have hcont_u : ContinuousOn (halfSpaceLiftFun h) (normalHalfSpace (E := E) 0) :=
    hc1.continuousOn
  have hcont_g : ContinuousOn (∇ (halfSpaceLiftFun h)) (normalHalfSpace (E := E) 0) :=
    (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.continuous.comp_continuousOn
      (hc1.continuousOn_fderiv_of_isOpen (normalHalfSpace (E := E) 0).isOpen le_rfl)
  set S_h : ℝ := (gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ (volume : Measure E) h).toReal
  have hS_nn : 0 ≤ S_h := ENNReal.toReal_nonneg
  have hgag_eq :
      (∫⁻ z : E × E,
        ENNReal.ofReal ((h z.1 - h z.2) ^ 2 / ‖z.1 - z.2‖ ^ (finrank ℝ E + 1))
          ∂((volume : Measure E).prod volume)) = ENNReal.ofReal (S_h ^ 2) := by
    rw [← gagliardoSeminorm_half_sq_eq, ENNReal.ofReal_pow hS_nn,
      ENNReal.ofReal_toReal hfin.ne, ENNReal.rpow_two]
  have hnorm_h : (∫⁻ x : E, ENNReal.ofReal ((h x) ^ 2) ∂volume) = ENNReal.ofReal (‖h‖ ^ 2) := by
    rw [ofReal_norm_sq_eq_lintegral]
    refine lintegral_congr fun x ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hval_le :
      (∫⁻ w in normalHalfSpace (E := E) 0, ENNReal.ofReal (halfSpaceLiftFun h w ^ 2)) ≤
        ENNReal.ofReal (M_ρ ^ 2 * wB ^ 2) * ENNReal.ofReal (‖h‖ ^ 2) := by
    have hmeas_u : AEMeasurable (fun p : ℝ × E ↦
        ENNReal.ofReal (halfSpaceLiftFun h (WithLp.toLp 2 (p.1, p.2)) ^ 2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
      have hcomp : ContinuousOn (fun p : ℝ × E ↦ halfSpaceLiftFun h (WithLp.toLp 2 (p.1, p.2)))
          (Ioi (0 : ℝ) ×ˢ (univ : Set E)) :=
        hcont_u.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.continuousOn
          fun p hp ↦ (mem_normalHalfSpace 0 _).mpr hp.1
      have hm := (ENNReal.continuous_ofReal.comp_continuousOn (hcomp.pow 2)).aemeasurable
        (μ := (volume : Measure ℝ).prod (volume : Measure E))
        (measurableSet_Ioi.prod MeasurableSet.univ)
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at hm
    rw [lintegral_normalHalfSpace_eq_iterated _ hmeas_u]
    have hvanish :
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E,
          ENNReal.ofReal (halfSpaceLiftFun h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : E,
          ENNReal.ofReal (halfSpaceLiftFun h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0 : 0 < t
      · by_cases ht1 : t < 1
        · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
            indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht0, ht1⟩)]
        · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
            indicator_of_notMem (fun (h1 : t ∈ Ioo (0 : ℝ) 1) ↦ ht1 h1.2)]
          have hχ0 : liftCutoffBump t = 0 :=
            liftCutoff_eq_zero_of_one_le (le_trans (le_of_not_gt ht1) (le_abs_self t))
          simp [halfSpaceLiftFun_apply, hχ0]
      · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
          indicator_of_notMem (fun (h1 : t ∈ Ioo (0 : ℝ) 1) ↦ ht0 h1.1)]
    rw [hvanish]
    refine (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t _ ↦ ?_)).trans
      ((lintegral_Ioo_halfSpaceExt_sq_le hh hρ).trans_eq (by rw [hnorm_h]))
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    have hχ_le : liftCutoffBump t ^ 2 ≤ 1 := by
      have h0 := liftCutoffBump.nonneg' t
      have h1 : liftCutoffBump t ≤ 1 := liftCutoffBump.le_one
      nlinarith
    calc
      halfSpaceLiftFun h (WithLp.toLp 2 (t, x)) ^ 2
          = liftCutoffBump t ^ 2 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2 := by
          rw [halfSpaceLiftFun_apply]; simp only [WithLp.toLp_fst]; ring
      _ ≤ 1 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2 :=
          mul_le_mul_of_nonneg_right hχ_le (sq_nonneg _)
      _ = halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2 := one_mul _
  have hgrad_le :
      (∫⁻ w in normalHalfSpace (E := E) 0, ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) w‖ ^ 2)) ≤
        ENNReal.ofReal (2 * M_χ' ^ 2 * (M_ρ ^ 2 * wB ^ 2)) * ENNReal.ofReal (‖h‖ ^ 2) +
          ENNReal.ofReal A₂ * ENNReal.ofReal (S_h ^ 2) := by
    have hmeas_g : AEMeasurable (fun p : ℝ × E ↦
        ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (p.1, p.2))‖ ^ 2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
      have hcomp : ContinuousOn (fun p : ℝ × E ↦
          ∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (p.1, p.2))) (Ioi (0 : ℝ) ×ˢ (univ : Set E)) :=
        hcont_g.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.continuousOn
          fun p hp ↦ (mem_normalHalfSpace 0 _).mpr hp.1
      have hm := (ENNReal.continuous_ofReal.comp_continuousOn (hcomp.norm.pow 2)).aemeasurable
        (μ := (volume : Measure ℝ).prod (volume : Measure E))
        (measurableSet_Ioi.prod MeasurableSet.univ)
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at hm
    rw [lintegral_normalHalfSpace_eq_iterated _ hmeas_g]
    have hvanish :
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E,
          ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x))‖ ^ 2) ∂volume) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : E,
          ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x))‖ ^ 2) ∂volume := by
      have hae : (Ioi (0 : ℝ)).indicator (fun t ↦ ∫⁻ x : E,
            ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x))‖ ^ 2) ∂volume) =ᵐ[volume]
          (Ioo (0 : ℝ) 1).indicator (fun t ↦ ∫⁻ x : E,
            ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x))‖ ^ 2) ∂volume) := by
        have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
        filter_upwards [hne1] with t ht1
        by_cases ht0 : 0 < t
        · rcases lt_or_gt_of_ne ht1 with hlt | hgt
          · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
              indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht0, hlt⟩)]
          · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
              indicator_of_notMem (fun (hmem : t ∈ Ioo (0 : ℝ) 1) ↦ (not_lt.mpr hgt.le) hmem.2)]
            have h0 : ∀ x : E, ∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x)) = 0 := fun x ↦
              gradient_halfSpaceLiftFun_eq_zero_of_one_lt hgt
            simp [h0]
        · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
            indicator_of_notMem (fun (hmem : t ∈ Ioo (0 : ℝ) 1) ↦ ht0 hmem.1)]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr_ae hae
    rw [hvanish]
    have hcont_P : ContinuousOn (fun p : ℝ × E ↦
        ENNReal.ofReal (2 * M_χ' ^ 2 * halfSpaceExt h (WithLp.toLp 2 (p.1, p.2)) ^ 2))
        (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E)) := by
      have h1 : ContinuousOn (fun p : ℝ × E ↦ halfSpaceExt h (WithLp.toLp 2 (p.1, p.2)))
          (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E)) :=
        (contDiffOn_halfSpaceExt hh).continuousOn.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.continuousOn
          fun p hp ↦ (mem_normalHalfSpace 0 _).mpr hp.1.1
      exact ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (h1.pow 2))
    have hmeas_P_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        Measurable (fun x : E ↦
          ENNReal.ofReal (2 * M_χ' ^ 2 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2)) := by
      have h1 : Continuous (fun x : E ↦ halfSpaceExt h (WithLp.toLp 2 (t, x))) :=
        (contDiffOn_halfSpaceExt hh).continuousOn.comp_continuous
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
            (continuous_const.prodMk continuous_id))
          fun x ↦ (mem_normalHalfSpace 0 _).mpr ht.1
      exact (ENNReal.continuous_ofReal.comp (continuous_const.mul (h1.pow 2))).measurable
    have hmeas_P_outer : AEMeasurable (fun t : ℝ ↦ ∫⁻ x : E,
        ENNReal.ofReal (2 * M_χ' ^ 2 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hm := hcont_P.aemeasurable
        (μ := (volume : Measure ℝ).prod (volume : Measure E))
        (measurableSet_Ioo.prod MeasurableSet.univ)
      rw [← Measure.prod_restrict, Measure.restrict_univ] at hm
      exact hm.lintegral_prod_right'
    have hpt_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        (∫⁻ x : E, ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x))‖ ^ 2) ∂volume) ≤
        (∫⁻ x : E,
          ENNReal.ofReal (2 * M_χ' ^ 2 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume) +
        ENNReal.ofReal A₂ * (ENNReal.ofReal ((t ^ 2)⁻¹) *
          ∫⁻ x : E, ∫⁻ y in closedBall (0 : E) 1,
            ENNReal.ofReal ((h (x - t • y) - h x) ^ 2) ∂volume ∂volume) := by
      have hpt_x (x : E) :
          ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x))‖ ^ 2) ≤
          ENNReal.ofReal (2 * M_χ' ^ 2 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) +
          ENNReal.ofReal A₂ * (ENNReal.ofReal ((t ^ 2)⁻¹) *
            ∫⁻ y in closedBall (0 : E) 1, ENNReal.ofReal ((h (x - t • y) - h x) ^ 2) ∂volume) := by
        have h1 := norm_gradient_halfSpaceLiftFun_le hh hχ' (w := WithLp.toLp 2 (t, x)) ht.1
        have hsq1 : ‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x))‖ ^ 2 ≤
            2 * M_χ' ^ 2 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2 +
              2 * ‖∇ (halfSpaceExt h) (WithLp.toLp 2 (t, x))‖ ^ 2 := by
          have h2 : ‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x))‖ ^ 2 ≤
              (M_χ' * |halfSpaceExt h (WithLp.toLp 2 (t, x))| +
                ‖∇ (halfSpaceExt h) (WithLp.toLp 2 (t, x))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (M_χ' * |halfSpaceExt h (WithLp.toLp 2 (t, x))| -
              ‖∇ (halfSpaceExt h) (WithLp.toLp 2 (t, x))‖),
            sq_abs (halfSpaceExt h (WithLp.toLp 2 (t, x)))]
        have hsq2 := sq_norm_gradient_halfSpaceExt_le hh hψ hdρ (w := WithLp.toLp 2 (t, x)) ht.1
        simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hsq2
        have hhh_sq : IntegrableOn (fun y : E ↦ (h (x - t • y) - h x) ^ 2) (closedBall (0 : E) 1)
            (volume : Measure E) := by
          have hbase : Integrable (fun y : E ↦ h (x - t • y) ^ 2) (volume : Measure E) :=
            (hh.integrable_sq.comp_sub_left x).comp_smul ht.1.ne'
          have hloc := integrableOn_sub_smul_closedBall hh x ht.1.ne'
          have hrew : (fun y : E ↦ (h (x - t • y) - h x) ^ 2) =
              fun y ↦ h (x - t • y) ^ 2 - (2 * h x) * h (x - t • y) + h x ^ 2 := by ext y; ring
          rw [hrew]
          exact (hbase.integrableOn.sub (hloc.const_mul _)).add
            (integrableOn_const measure_closedBall_lt_top.ne)
        have hcomb : ‖∇ (halfSpaceLiftFun h) (WithLp.toLp 2 (t, x))‖ ^ 2 ≤
            2 * M_χ' ^ 2 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2 +
            A₂ * ((t ^ 2)⁻¹ * ∫ y in closedBall (0 : E) 1, (h (x - t • y) - h x) ^ 2 ∂volume) := by
          have h2le : 2 * ‖∇ (halfSpaceExt h) (WithLp.toLp 2 (t, x))‖ ^ 2 ≤
              A₂ * ((t ^ 2)⁻¹ * ∫ y in closedBall (0 : E) 1, (h (x - t • y) - h x) ^ 2 ∂volume) :=
            (mul_le_mul_of_nonneg_left hsq2 zero_le_two).trans_eq (by dsimp only [A₂, wB]; ring)
          linarith
        refine (ENNReal.ofReal_le_ofReal hcomb).trans_eq ?_
        rw [ENNReal.ofReal_add (by positivity)
            (mul_nonneg hA₂ (mul_nonneg (by positivity)
              (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _))),
          ENNReal.ofReal_mul hA₂, ENNReal.ofReal_mul (show 0 ≤ (t ^ 2)⁻¹ by positivity),
          ofReal_integral_eq_lintegral_ofReal hhh_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine (lintegral_mono hpt_x).trans_eq ?_
      rw [lintegral_add_left (hmeas_P_slice t ht), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpt_slice)).trans ?_
    rw [lintegral_add_left' hmeas_P_outer, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hP_term :
        (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : E,
          ENNReal.ofReal (2 * M_χ' ^ 2 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume) ≤
        ENNReal.ofReal (2 * M_χ' ^ 2 * (M_ρ ^ 2 * wB ^ 2)) * ENNReal.ofReal (‖h‖ ^ 2) := by
      have hfac :
          (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : E,
            ENNReal.ofReal (2 * M_χ' ^ 2 * halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume) =
          ENNReal.ofReal (2 * M_χ' ^ 2) *
            ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : E,
              ENNReal.ofReal (halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume := by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * M_χ' ^ 2),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [hfac]
      calc
        ENNReal.ofReal (2 * M_χ' ^ 2) *
            ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : E,
              ENNReal.ofReal (halfSpaceExt h (WithLp.toLp 2 (t, x)) ^ 2) ∂volume
            ≤ ENNReal.ofReal (2 * M_χ' ^ 2) *
              (ENNReal.ofReal (M_ρ ^ 2 * wB ^ 2) * ENNReal.ofReal (‖h‖ ^ 2)) := by
            gcongr
            exact (lintegral_Ioo_halfSpaceExt_sq_le hh hρ).trans_eq (by rw [hnorm_h])
        _ = ENNReal.ofReal (2 * M_χ' ^ 2 * (M_ρ ^ 2 * wB ^ 2)) * ENNReal.ofReal (‖h‖ ^ 2) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hG_term :
        ENNReal.ofReal A₂ *
          (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((t ^ 2)⁻¹) *
            ∫⁻ x : E, ∫⁻ y in closedBall (0 : E) 1,
              ENNReal.ofReal ((h (x - t • y) - h x) ^ 2) ∂volume ∂volume) ≤
        ENNReal.ofReal A₂ * ENNReal.ofReal (S_h ^ 2) := by
      gcongr
      exact (lintegral_halfSpace_diff_energy_le
        hh.aestronglyMeasurable.aemeasurable).trans_eq hgag_eq
    exact add_le_add hP_term hG_term
  have hmem_val : MemLp (halfSpaceLiftFun h) 2 (volume.restrict (normalHalfSpace (E := E) 0)) := by
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num),
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top
        (hcont_u.aestronglyMeasurable (normalHalfSpace (E := E) 0).isOpen.measurableSet),
      eLpNorm'_eq_lintegral_eNorm]
    have hl : (∫⁻ w in normalHalfSpace (E := E) 0, ‖halfSpaceLiftFun h w‖ₑ ^ (2 : ℝ)) < ⊤ := by
      have heq : (∫⁻ w in normalHalfSpace (E := E) 0, ‖halfSpaceLiftFun h w‖ₑ ^ (2 : ℝ)) =
          ∫⁻ w in normalHalfSpace (E := E) 0, ENNReal.ofReal (halfSpaceLiftFun h w ^ 2) :=
        lintegral_congr fun w ↦ by
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact lt_of_le_of_lt hval_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hl.ne
  have hmem_grad : MemLp (∇ (halfSpaceLiftFun h)) 2
      (volume.restrict (normalHalfSpace (E := E) 0)) := by
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num),
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top
        (hcont_g.aestronglyMeasurable (normalHalfSpace (E := E) 0).isOpen.measurableSet),
      eLpNorm'_eq_lintegral_eNorm]
    have hl : (∫⁻ w in normalHalfSpace (E := E) 0, ‖∇ (halfSpaceLiftFun h) w‖ₑ ^ (2 : ℝ)) < ⊤ := by
      have heq : (∫⁻ w in normalHalfSpace (E := E) 0, ‖∇ (halfSpaceLiftFun h) w‖ₑ ^ (2 : ℝ)) =
          ∫⁻ w in normalHalfSpace (E := E) 0, ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) w‖ ^ 2) :=
        lintegral_congr fun w ↦ by
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq]
      exact lt_of_le_of_lt hgrad_le (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
         ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hl.ne
  obtain ⟨U, hUv, hUg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hc1 hmem_val hmem_grad
  refine ⟨U, hUv, ?_⟩
  have hU_sq : ‖U‖ ^ 2 = ‖W1p.value U‖ ^ 2 + ‖W1p.gradient U‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u := U)
  have hval_norm : ENNReal.ofReal (‖W1p.value U‖ ^ 2) ≤
      ENNReal.ofReal (M_ρ ^ 2 * wB ^ 2 * ‖h‖ ^ 2) := by
    rw [ofReal_norm_sq_eq_lintegral]
    have hcongr : (∫⁻ w in normalHalfSpace (E := E) 0, ENNReal.ofReal (‖W1p.value U w‖ ^ 2)) =
        ∫⁻ w in normalHalfSpace (E := E) 0, ENNReal.ofReal (halfSpaceLiftFun h w ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hUv] with w hw
      rw [hw, Real.norm_eq_abs, sq_abs]
    rw [hcongr, ENNReal.ofReal_mul (by positivity)]
    exact hval_le
  have hgrad_norm : ENNReal.ofReal (‖W1p.gradient U‖ ^ 2) ≤
      ENNReal.ofReal (2 * M_χ' ^ 2 * (M_ρ ^ 2 * wB ^ 2) * ‖h‖ ^ 2 + A₂ * S_h ^ 2) := by
    rw [ofReal_norm_sq_eq_lintegral]
    have hcongr : (∫⁻ w in normalHalfSpace (E := E) 0, ENNReal.ofReal (‖W1p.gradient U w‖ ^ 2)) =
        ∫⁻ w in normalHalfSpace (E := E) 0, ENNReal.ofReal (‖∇ (halfSpaceLiftFun h) w‖ ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hUg] with w hw
      rw [hw]
    rw [hcongr, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA₂]
    exact hgrad_le
  have hv_real : ‖W1p.value U‖ ^ 2 ≤ M_ρ ^ 2 * wB ^ 2 * ‖h‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hval_norm
  have hg_real : ‖W1p.gradient U‖ ^ 2 ≤
      2 * M_χ' ^ 2 * (M_ρ ^ 2 * wB ^ 2) * ‖h‖ ^ 2 + A₂ * S_h ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hgrad_norm
  have hsum_sq : ‖U‖ ^ 2 ≤ (C * (‖h‖ + S_h)) ^ 2 := by
    have hmax1 : A₁ ≤ max A₁ A₂ := le_max_left _ _
    have hmax2 : A₂ ≤ max A₁ A₂ := le_max_right _ _
    have hmax_nn : 0 ≤ max A₁ A₂ := le_trans hA₁ hmax1
    have hC_sq : max A₁ A₂ ≤ C ^ 2 := by
      have hsq : Real.sqrt (max A₁ A₂) ^ 2 = max A₁ A₂ := Real.sq_sqrt hmax_nn
      have hsr : 0 ≤ Real.sqrt (max A₁ A₂) := Real.sqrt_nonneg _
      nlinarith
    have hsum1 : ‖U‖ ^ 2 ≤ A₁ * ‖h‖ ^ 2 + A₂ * S_h ^ 2 := by
      rw [hU_sq]; dsimp only [A₁]; linarith
    have hsum2 : A₁ * ‖h‖ ^ 2 + A₂ * S_h ^ 2 ≤ max A₁ A₂ * (‖h‖ ^ 2 + S_h ^ 2) := by
      nlinarith [sq_nonneg ‖h‖, sq_nonneg S_h]
    have hsum3 : ‖h‖ ^ 2 + S_h ^ 2 ≤ (‖h‖ + S_h) ^ 2 := by
      nlinarith [norm_nonneg h, hS_nn]
    calc
      ‖U‖ ^ 2 ≤ max A₁ A₂ * (‖h‖ ^ 2 + S_h ^ 2) := hsum1.trans hsum2
      _ ≤ max A₁ A₂ * (‖h‖ + S_h) ^ 2 := mul_le_mul_of_nonneg_left hsum3 hmax_nn
      _ ≤ C ^ 2 * (‖h‖ + S_h) ^ 2 := mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
      _ = (C * (‖h‖ + S_h)) ^ 2 := (mul_pow _ _ 2).symm
  exact le_of_sq_le_sq hsum_sq (mul_nonneg hC_pos.le (add_nonneg (norm_nonneg h) hS_nn))

/-! ### Hyperplane Trace Shift Bound and Mollifier Convergence -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise FTC + Cauchy-Schwarz bound for vertical differences of a test function. -/
private theorem sq_testFunction_sub_le {ε : ℝ} (hε : 0 ≤ ε)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (y : E) :
    (φ (WithLp.toLp 2 (ε, y)) - φ (WithLp.toLp 2 (0, y))) ^ 2 ≤
      ε * ∫ t in Ioc (0 : ℝ) ε, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))‖ ^ 2 := by
  have hφ_c1 : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hG_cont : Continuous (fun w : WithLp 2 (ℝ × E) ↦ ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖) :=
    ((InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.continuous.comp
      (hφ_c1.continuous_fderiv one_ne_zero)).norm
  let γ : ℝ → WithLp 2 (ℝ × E) := fun t ↦ WithLp.toLp 2 (t, y)
  have hγ_deriv (t : ℝ) : HasDerivAt γ (WithLp.toLp 2 ((1 : ℝ), (0 : E))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp_hasDerivAt t h1
  have hcomp_deriv (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ (φ : WithLp 2 (ℝ × E) → ℝ) (γ s))
        (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ t) (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) t :=
    (hφ_c1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hcont_d : Continuous (fun t : ℝ ↦
      fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ t) (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) :=
    (ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : E)))).continuous.comp
      ((hφ_c1.continuous_fderiv one_ne_zero).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_id.prodMk continuous_const)))
  have hG_t : Continuous (fun t : ℝ ↦ ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ t)‖) :=
    hG_cont.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hftc : ∫ t in (0 : ℝ)..ε,
      fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ t) (WithLp.toLp 2 ((1 : ℝ), (0 : E))) =
      φ (WithLp.toLp 2 (ε, y)) - φ (WithLp.toLp 2 (0, y)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp_deriv t)
      (hcont_d.intervalIntegrable 0 ε)
  have habs : |φ (WithLp.toLp 2 (ε, y)) - φ (WithLp.toLp 2 (0, y))| ≤
      ∫ t in Ioc (0 : ℝ) ε, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ t)‖ := by
    rw [← hftc, ← intervalIntegral.integral_of_le hε]
    refine (intervalIntegral.abs_integral_le_integral_abs hε).trans ?_
    refine intervalIntegral.integral_mono_on hε (hcont_d.abs.intervalIntegrable 0 ε)
      (hG_t.intervalIntegrable 0 ε) fun t _ ↦ ?_
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ t)).le_opNorm _).trans ?_
    have he1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ = 1 := by simp [WithLp.norm_toLp_fst]
    rw [he1, mul_one, ← LinearIsometryEquiv.norm_map
      (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm]
    rfl
  have hcs := sq_setIntegral_le_mul_setIntegral_sq (μ := (volume : Measure ℝ))
    (s := Ioc 0 ε) measure_Ioc_lt_top.ne
    ((hG_t.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((hG_t.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hε] at hcs
  calc
    (φ (WithLp.toLp 2 (ε, y)) - φ (WithLp.toLp 2 (0, y))) ^ 2
        = |φ (WithLp.toLp 2 (ε, y)) - φ (WithLp.toLp 2 (0, y))| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ t in Ioc (0 : ℝ) ε, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ t)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ ε * ∫ t in Ioc (0 : ℝ) ε, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ t)‖ ^ 2 := hcs

/-- Tonelli bound comparing an integral over `E × (0, ε]` to the full integral on `ℝ × E`. -/
private theorem lintegral_Ioc_prod_le_withLp {ε : ℝ} {G : WithLp 2 (ℝ × E) → ℝ≥0∞}
    (hG : Continuous G) :
    (∫⁻ y : E, ∫⁻ t in Ioc (0 : ℝ) ε, G (WithLp.toLp 2 (t, y))) ≤
      ∫⁻ w : WithLp 2 (ℝ × E), G w := by
  have hmeas_G : Measurable (fun p : E × ℝ ↦ G (WithLp.toLp 2 (p.2, p.1))) :=
    (hG.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_snd.prodMk continuous_fst))).measurable
  have hmeas_G' : Measurable (fun p : ℝ × E ↦ G (WithLp.toLp 2 (p.1, p.2))) :=
    (hG.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_fst.prodMk continuous_snd))).measurable
  calc
    (∫⁻ y : E, ∫⁻ t in Ioc (0 : ℝ) ε, G (WithLp.toLp 2 (t, y)))
        = ∫⁻ t in Ioc (0 : ℝ) ε, ∫⁻ y : E, G (WithLp.toLp 2 (t, y)) ∂volume :=
          lintegral_lintegral_swap hmeas_G.aemeasurable
    _ ≤ ∫⁻ t : ℝ, ∫⁻ y : E, G (WithLp.toLp 2 (t, y)) ∂volume := by
          gcongr; exact Measure.restrict_le_self
    _ = ∫⁻ p : ℝ × E, G (WithLp.toLp 2 (p.1, p.2)) ∂(volume.prod volume) :=
          (lintegral_prod _ hmeas_G'.aemeasurable).symm
    _ = ∫⁻ w : WithLp 2 (ℝ × E), G w := by
          rw [← Measure.volume_eq_prod]
          let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toHomeomorph.toMeasurableEquiv
          exact (WithLp.volume_preserving_toLp ℝ E).lintegral_comp_emb e.measurableEmbedding G

/-- The `L²` gradient energy of an embedded test function equals the `lintegral` of `‖∇ φ‖²`. -/
private theorem lintegral_norm_gradient_testFunction_sq
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    (∫⁻ w : WithLp 2 (ℝ × E),
        ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2)) =
      ENNReal.ofReal (‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) := by
  have hgrad_ae :
      W1p.gradient (W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 φ) =ᵐ[
        (volume : Measure (WithLp 2 (ℝ × E))).restrict (⊤ : Opens (WithLp 2 (ℝ × E)))]
        ∇ (φ : WithLp 2 (ℝ × E) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := (volume : Measure (WithLp 2 (ℝ × E)))) 2 φ
  rw [ofReal_norm_sq_eq_lintegral]
  have hvol :
      (volume : Measure (WithLp 2 (ℝ × E))).restrict
        ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) = volume := by
    simp only [Opens.coe_top, Measure.restrict_univ]
  calc
    (∫⁻ w : WithLp 2 (ℝ × E), ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2))
        = ∫⁻ w : WithLp 2 (ℝ × E), ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2)
            ∂((volume : Measure (WithLp 2 (ℝ × E))).restrict
              ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))) := by
          rw [hvol]
    _ = ∫⁻ w : WithLp 2 (ℝ × E),
          ENNReal.ofReal (‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ) w‖ ^ 2)
            ∂((volume : Measure (WithLp 2 (ℝ × E))).restrict
              ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hgrad_ae] with w hw
          rw [hw]

private theorem norm_hyperplaneTrace_sub_ofTestFunction_le {ε : ℝ} (hε : 0 ≤ ε)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ‖W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top ε
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ) -
      W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ≤
      Real.sqrt ε * ‖W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ := by
  let u : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 := W1p.ofTestFunctionₗ volume ⊤ 2 φ
  let Tε : Lp ℝ 2 (volume : Measure E) :=
    W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top ε u
  let T0 : Lp ℝ 2 (volume : Measure E) :=
    W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 u
  have hφ_c1 : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hG_cont : Continuous (fun w : WithLp 2 (ℝ × E) ↦ ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖) :=
    ((InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.continuous.comp
      (hφ_c1.continuous_fderiv one_ne_zero)).norm
  let G : WithLp 2 (ℝ × E) → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2)
  have hG_enn : Continuous G := ENNReal.continuous_ofReal.comp (hG_cont.pow 2)
  have hcongr :
      (∫⁻ y : E, ENNReal.ofReal (‖(Tε - T0) y‖ ^ 2)) =
      ∫⁻ y : E, ENNReal.ofReal ((φ (WithLp.toLp 2 (ε, y)) - φ (WithLp.toLp 2 (0, y))) ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub Tε T0,
      W1p.hyperplaneTrace_ofTestFunction_apply_ae (E := E) (p := 2) ENNReal.ofNat_ne_top ε φ,
      W1p.hyperplaneTrace_ofTestFunction_apply_ae (E := E) (p := 2) ENNReal.ofNat_ne_top 0 φ]
      with y hsub hεy h0y
    rw [hsub, Pi.sub_apply]
    change ENNReal.ofReal (‖(Tε : E → ℝ) y - (T0 : E → ℝ) y‖ ^ 2) = _
    rw [hεy, h0y, Real.norm_eq_abs, sq_abs]
  have hpt_enn (y : E) :
      ENNReal.ofReal ((φ (WithLp.toLp 2 (ε, y)) - φ (WithLp.toLp 2 (0, y))) ^ 2) ≤
        ENNReal.ofReal ε * ∫⁻ t in Ioc (0 : ℝ) ε, G (WithLp.toLp 2 (t, y)) := by
    have hint : IntegrableOn (fun t : ℝ ↦
        ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))‖ ^ 2) (Ioc 0 ε) volume := by
      have hc : Continuous (fun t : ℝ ↦
          ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))‖ ^ 2) :=
        (hG_cont.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_id.prodMk continuous_const))).pow 2
      exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine (ENNReal.ofReal_le_ofReal (sq_testFunction_sub_le hε φ y)).trans_eq ?_
    rw [ENNReal.ofReal_mul hε,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hgrad_le : ENNReal.ofReal (‖W1p.gradient u‖ ^ 2) ≤ ENNReal.ofReal (‖u‖ ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le u) 2)
  have hsq_enn : ENNReal.ofReal (‖Tε - T0‖ ^ 2) ≤ ENNReal.ofReal (ε * ‖u‖ ^ 2) := by
    calc
      ENNReal.ofReal (‖Tε - T0‖ ^ 2)
          = ∫⁻ y : E, ENNReal.ofReal
              ((φ (WithLp.toLp 2 (ε, y)) - φ (WithLp.toLp 2 (0, y))) ^ 2) := by
            rw [ofReal_norm_sq_eq_lintegral, hcongr]
      _ ≤ ∫⁻ y : E, ENNReal.ofReal ε * ∫⁻ t in Ioc (0 : ℝ) ε, G (WithLp.toLp 2 (t, y)) :=
          lintegral_mono hpt_enn
      _ = ENNReal.ofReal ε * ∫⁻ y : E, ∫⁻ t in Ioc (0 : ℝ) ε, G (WithLp.toLp 2 (t, y)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ε * ∫⁻ w : WithLp 2 (ℝ × E), G w :=
          mul_le_mul_right (lintegral_Ioc_prod_le_withLp hG_enn) _
      _ = ENNReal.ofReal ε * ENNReal.ofReal (‖W1p.gradient u‖ ^ 2) := by
          rw [lintegral_norm_gradient_testFunction_sq φ]
      _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (‖u‖ ^ 2) :=
          mul_le_mul_right hgrad_le _
      _ = ENNReal.ofReal (ε * ‖u‖ ^ 2) := (ENNReal.ofReal_mul hε).symm
  have hsq_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq_enn
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg ε) (norm_nonneg u))
  rwa [mul_pow, Real.sq_sqrt hε]

private theorem norm_hyperplaneTrace_sub_le {ε : ℝ} (hε : 0 ≤ ε)
    (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ‖W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top ε v -
      W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 v‖ ≤
      Real.sqrt ε * ‖v‖ := by
  refine (W1p.denseRange_ofTestFunctionₗ_top (E := WithLp 2 (ℝ × E))
    (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2) ENNReal.ofNat_ne_top).induction_on v
    (isClosed_le ?_ ?_) (norm_hyperplaneTrace_sub_ofTestFunction_le hε)
  · exact ((W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top ε).continuous.sub
      (W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0).continuous).norm
  · exact continuous_const.mul continuous_norm

private theorem tendsto_convolutionLp_scaledKernel (h : Lp ℝ 2 (volume : Measure E)) :
    Tendsto (fun k : ℕ ↦
      convolutionLp ENNReal.ofNat_ne_top (scaledKernel E (1 / (2 * ((k : ℝ) + 1)))) volume h)
      atTop (𝓝 h) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 1))
  have hε_pos (k : ℕ) : 0 < ε k := by positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
      h1.const_mul (1 / 2)
    rw [mul_zero] at h2
    exact h2.congr fun k ↦ by simp only [ε]; field_simp
  have hconv_eq (k : ℕ) :
      convolutionLp ENNReal.ofNat_ne_top (scaledKernel E (ε k)) volume h =
        ∫ y : E, liftKernel E y • (volume : Measure E).translateLp 2 (-(ε k • y)) h ∂volume := by
    rw [convolutionLp_apply (p := 2) ENNReal.ofNat_ne_top (integrable_scaledKernel (hε_pos k))]
    have hcomp := Measure.integral_comp_smul (volume : Measure E)
      (fun z : E ↦ liftKernel E ((ε k)⁻¹ • z) • (volume : Measure E).translateLp 2 (-z) h) (ε k)
    simp only [inv_smul_smul₀ (hε_pos k).ne',
      abs_of_pos (inv_pos.mpr (pow_pos (hε_pos k) (finrank ℝ E)))] at hcomp
    rw [hcomp, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [scaledKernel_apply, smul_smul]
  have hlim_eq : h = ∫ y : E, liftKernel E y • h ∂volume := by
    rw [integral_smul_const, liftKernel_integral, one_smul]
  change Tendsto (fun k : ℕ ↦
    convolutionLp ENNReal.ofNat_ne_top (scaledKernel E (ε k)) volume h) atTop (𝓝 h)
  simp_rw [hconv_eq]
  suffices Tendsto (fun k : ℕ ↦
      ∫ y : E, liftKernel E y • (volume : Measure E).translateLp 2 (-(ε k • y)) h ∂volume)
      atTop (𝓝 (∫ y : E, liftKernel E y • h ∂volume)) by
    rwa [← hlim_eq] at this
  refine tendsto_integral_of_dominated_convergence (fun y : E ↦ liftKernel E y * ‖h‖)
    (fun k ↦ ?_) (liftKernel_integrable.mul_const ‖h‖) (fun k ↦ ae_of_all _ fun y ↦ ?_)
    (ae_of_all _ fun y ↦ ?_)
  · exact ((liftKernel_contDiff (E := E)).continuous.smul
      ((Measure.continuous_translateLp ENNReal.ofNat_ne_top h).comp
        (continuous_const.smul continuous_id).neg)).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (liftKernel_nonneg y),
      LinearIsometryEquiv.norm_map]
  · have harg : Tendsto (fun k : ℕ ↦ -(ε k • y)) atTop (𝓝 (0 : E)) := by
      simpa using (hε_tend.smul_const y).neg
    have htr : Tendsto (fun k : ℕ ↦ (volume : Measure E).translateLp 2 (-(ε k • y)) h)
        atTop (𝓝 h) := by
      have h1 := ((Measure.continuous_translateLp ENNReal.ofNat_ne_top h).continuousAt.tendsto).comp
        harg
      rwa [Measure.translateLp_zero] at h1
    exact tendsto_const_nhds.smul htr

private theorem halfSpaceTrace_eq_of_value_ae_halfSpaceLiftFun
    (h : Lp ℝ 2 (volume : Measure E))
    {U : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2}
    (hUv : W1p.value U =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)] halfSpaceLiftFun h) :
    W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 U = h := by
  let V := W1p.extendByReflectionL 0 U
  let ε : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 1))
  have hε_pos (k : ℕ) : 0 < ε k := by positivity
  have hε_half (k : ℕ) : ε k ≤ 1 / 2 := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [ε]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
      h1.const_mul (1 / 2)
    rw [mul_zero] at h2
    exact h2.congr fun k ↦ by simp only [ε]; field_simp
  have hlim1 :
      Tendsto (fun k : ℕ ↦ W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top (ε k) V)
        atTop (𝓝 (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 U)) := by
    rw [W1p.halfSpaceTrace_apply, Metric.tendsto_atTop]
    intro δ hδ
    have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (ε k) * ‖V‖) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hε_tend).mul_const ‖V‖
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsqrt) δ hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := norm_hyperplaneTrace_sub_le (hε_pos k).le V
    have h2 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      at h2
    exact lt_of_le_of_lt h1 h2
  have heq_conv (k : ℕ) :
      W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top (ε k) V =
        convolutionLp ENNReal.ofNat_ne_top (scaledKernel E (ε k)) volume h := by
    have hsub_open : normalHalfSpace (E := E) (ε k) ≤ normalHalfSpace (E := E) 0 := fun w hw ↦
      (mem_normalHalfSpace 0 w).mpr (lt_trans (hε_pos k) ((mem_normalHalfSpace (ε k) w).mp hw))
    have hres_eq : W1p.restrictL (le_top : normalHalfSpace (E := E) (ε k) ≤ ⊤) V =
        W1p.restrictL hsub_open U := by
      apply W1p.ext_value
      apply Lp.ext
      have h1 := W1p.value_restrictL_ae (le_top : normalHalfSpace (E := E) (ε k) ≤ ⊤) V
      have h2 := W1p.value_restrictL_ae (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) V
      rw [W1p.restrictL_extendByReflectionL 0 U] at h2
      have h2' : W1p.value U =ᵐ[volume.restrict (normalHalfSpace (E := E) (ε k))] W1p.value V :=
        ae_restrict_of_ae_restrict_of_subset hsub_open h2
      exact h1.trans (h2'.symm.trans (W1p.value_restrictL_ae hsub_open U).symm)
    rw [← W1p.halfSpaceTrace_restrictL ENNReal.ofNat_ne_top (ε k) V, hres_eq]
    have hcont_ge : ContinuousOn (halfSpaceLiftFun h) {w : WithLp 2 (ℝ × E) | ε k ≤ w.fst} :=
      (contDiffOn_halfSpaceLiftFun (Lp.memLp h)).continuousOn.mono fun w hw ↦
        (mem_normalHalfSpace 0 w).mpr (lt_of_lt_of_le (hε_pos k) hw)
    have hval_ε :
        W1p.value (W1p.restrictL hsub_open U) =ᵐ[volume.restrict (normalHalfSpace (E := E) (ε k))]
          halfSpaceLiftFun h :=
      (W1p.value_restrictL_ae hsub_open U).trans
        (ae_restrict_of_ae_restrict_of_subset hsub_open hUv)
    have htr_ae := W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top (ε k)
      hcont_ge hval_ε
    have hconv_ae := convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top
      (integrable_scaledKernel (hε_pos k)) (Lp.memLp h)
    have htoLp : (Lp.memLp h).toLp (h : E → ℝ) = h := Lp.ext (Lp.memLp h).coeFn_toLp
    rw [htoLp] at hconv_ae
    refine Lp.ext ?_
    filter_upwards [htr_ae, hconv_ae] with x hx1 hx2
    rw [hx1, hx2, convolution_lsmul]
    have hχ1 : liftCutoffBump (ε k) = 1 :=
      liftCutoffBump_eq_one_of_abs_le (by rw [abs_of_pos (hε_pos k)]; exact hε_half k)
    rw [halfSpaceLiftFun_apply, halfSpaceExt_apply]
    simp only [scaledKernel_apply, WithLp.toLp_fst, WithLp.toLp_snd, hχ1, one_mul, smul_eq_mul]
    have hcomp := Measure.integral_comp_smul (volume : Measure E)
      (fun z : E ↦ liftKernel E ((ε k)⁻¹ • z) * h (x - z)) (ε k)
    simp only [inv_smul_smul₀ (hε_pos k).ne', smul_eq_mul,
      abs_of_pos (inv_pos.mpr (pow_pos (hε_pos k) (finrank ℝ E)))] at hcomp
    rw [hcomp, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  have hlim2 :
      Tendsto (fun k : ℕ ↦ W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top (ε k) V)
        atTop (𝓝 h) := by
    simp_rw [heq_conv]
    exact tendsto_convolutionLp_scaledKernel h
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Half-space $H^{1/2}(E) \to W^{1,2}(\mathbb{R}_+ \times E)$ right-inverse lifting**: on the
model half-space `normalHalfSpace 0`, there exist `C > 0` and a lifting map `lift` inverting
`W1p.halfSpaceTrace` on every `h ∈ L^2(E)` with finite $H^{1/2}$ Gagliardo seminorm, with
`‖lift h‖ ≤ C * (‖h‖ + [h]_{H^{1/2}})`. -/
theorem exists_halfSpace_trace_rightInverse :
    ∃ (C : ℝ)
      (lift : Lp ℝ 2 (volume : Measure E) →
        W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2),
      0 < C ∧
      ∀ h : Lp ℝ 2 (volume : Measure E),
        gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ (volume : Measure E) h < ⊤ →
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (lift h) = h ∧
        ‖lift h‖ ≤ C * (‖h‖ + (gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ
          (volume : Measure E) h).toReal) := by
  obtain ⟨C, hC, hW1p⟩ := exists_halfSpaceLift_W1p (E := E)
  have hex (h : Lp ℝ 2 (volume : Measure E)) :
      ∃ U : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2,
        gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ (volume : Measure E) h < ⊤ →
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 U = h ∧
        ‖U‖ ≤ C * (‖h‖ + (gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ
          (volume : Measure E) h).toReal) := by
    by_cases hfin : gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ (volume : Measure E) h < ⊤
    · obtain ⟨U, hUv, hUnorm⟩ := hW1p h hfin
      exact ⟨U, fun _ ↦ ⟨halfSpaceTrace_eq_of_value_ae_halfSpaceLiftFun h hUv, hUnorm⟩⟩
    · exact ⟨0, fun hh ↦ absurd hh hfin⟩
  choose lift hlift using hex
  exact ⟨C, lift, hC, hlift⟩

end HalfSpaceLiftConstruction

end TauCeti.PDE

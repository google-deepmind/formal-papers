/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial Superlevel Rearrangement and Calderón–Hausdorff–Young Bounds

On a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E ≥ 1`
equipped with Lebesgue measure (`volume`), this module establishes two foundational rearrangement
inequalities used in weighted Fourier analysis:

1. **Radial superlevel rearrangement bounds**
   (`MeasureTheory.lintegral_rpow_mul_decreasingRearrangement_le`,
   `MeasureTheory.lintegral_rpow_neg_mul_le_decreasingRearrangement`): comparing radial ball-volume
   power weights `V(x)^α = volume(B(0, ‖x‖))^α` on `E` against one-dimensional power weights `u^α`
   integrated against the decreasing rearrangement `volume.decreasingRearrangement g u` on `(0, ∞)`.
2. **Calderón–Hausdorff–Young rearrangement bound**
   (`MeasureTheory.decreasingRearrangement_fourier_le`): splitting an integrable function
   `f : E → ℂ` at height `c = ‖f‖*(1 / t)` via the radial retraction onto the closed ball of
   radius `c` in `ℂ` and combining `‖𝓕 f₀‖_∞ ≤ ‖f₀‖₁` with the Hausdorff–Young inequality
   (`MeasureTheory.Integrable.eLpNorm_fourier_le`).

## Main declarations

* `MeasureTheory.decreasingRearrangement_min_const`,
  `MeasureTheory.mul_decreasingRearrangement_rpow_le`: truncation and Chebyshev identities
  for `volume.decreasingRearrangement`.
* `MeasureTheory.lintegral_rpow_mul_decreasingRearrangement_le`,
  `MeasureTheory.lintegral_rpow_neg_mul_le_decreasingRearrangement`: radial superlevel
  rearrangement bounds for positive and negative powers of `volume(B(0, ‖x‖))`.
* `MeasureTheory.decreasingRearrangement_fourier_le`: pointwise Calderón–Hausdorff–Young bound on
  the decreasing rearrangement of `𝓕 f`.

## References

* Khaldi Said, *Pitt inequality for the linear structurally damped $\sigma$-evolution
  equations*, arXiv:2106.12342 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

namespace MeasureTheory

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nontrivial_of_one_le_finrank (hd : 1 ≤ Module.finrank ℝ E) : Nontrivial E :=
  not_subsingleton_iff_nontrivial.mp fun _ ↦ by
    simp [Module.finrank_zero_of_subsingleton] at hd

private def ballVol (x : E) : ℝ≥0∞ :=
  volume (Metric.ball (0 : E) ‖x‖)

private lemma measurable_ballVol : Measurable (ballVol (E := E)) :=
  (Monotone.measurable fun _ _ h ↦ measure_mono (Metric.ball_subset_ball h)).comp measurable_norm

private lemma measure_ballVol_lt (hd : 1 ≤ Module.finrank ℝ E) (t : ℝ) :
    volume {x : E | ballVol x < ENNReal.ofReal t} = ENNReal.ofReal t := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hd
  simpa [ballVol] using Measure.addHaar_setOf_addHaar_ball_norm_lt volume (ENNReal.ofReal t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lintegral_mul_Ioi {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), g (a * t) = (ENNReal.ofReal a)⁻¹ * ∫⁻ u in Ioi (0 : ℝ), g u := by
  have himg : (fun t : ℝ ↦ a * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos ha ht, fun hu ↦ ?_⟩
    refine ⟨a⁻¹ * u, mul_pos (inv_pos.mpr ha) hu, ?_⟩
    field_simp [ha.ne']
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
    (f := fun t : ℝ ↦ a * t) (f' := fun _ ↦ a) measurableSet_Ioi
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul a).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h) g
  rw [himg, abs_of_pos ha, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchg
  rw [hchg, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top, one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lintegral_half_Ioi (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), g (t / 2) = 2 * ∫⁻ u in Ioi (0 : ℝ), g u := by
  have h := lintegral_mul_Ioi (a := (1 / 2 : ℝ)) (by positivity) g
  have hhalf : (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ = 2 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, inv_inv]
    norm_num
  simpa [div_eq_mul_inv, mul_comm, hhalf] using h

end Helpers

section RearrangementAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Truncating a nonnegative extended-real function at a constant level `c` commutes with its
decreasing rearrangement. -/
theorem decreasingRearrangement_min_const (f : E → ℝ≥0∞) (c : ℝ≥0∞) (s : ℝ) :
    volume.decreasingRearrangement (fun x ↦ min (f x) c) s =
      min (volume.decreasingRearrangement f s) c := by
  refine eq_of_forall_lt_iff fun b ↦ ?_
  simp only [Measure.lt_decreasingRearrangement_iff, lt_min_iff]
  by_cases hbc : b < c
  · simp [hbc]
  · have hemp : {y : E | b < f y ∧ b < c} = ∅ := by ext y; simp [hbc]
    rw [hemp, measure_empty]
    simp [hbc]

/-- Chebyshev inequality for the decreasing rearrangement: `s * (f* s)^p ≤ ∫ f^p` for `p > 0` and
`s ≥ 0`. -/
theorem mul_decreasingRearrangement_rpow_le {f : E → ℝ≥0∞} (hf : AEMeasurable f volume)
    {p : ℝ} (hp : 0 < p) {s : ℝ} (_hs : 0 ≤ s) :
    ENNReal.ofReal s * volume.decreasingRearrangement f s ^ p ≤ ∫⁻ x : E, f x ^ p := by
  rw [← volume.lintegral_rpow_decreasingRearrangement hf hp]
  calc ENNReal.ofReal s * volume.decreasingRearrangement f s ^ p
      = ∫⁻ _ in Ioc 0 s, volume.decreasingRearrangement f s ^ p := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    _ ≤ ∫⁻ u in Ioc 0 s, volume.decreasingRearrangement f u ^ p :=
        setLIntegral_mono (by fun_prop) fun u hu ↦
          ENNReal.rpow_le_rpow (volume.antitone_decreasingRearrangement f hu.2) hp.le
    _ ≤ ∫⁻ u in Ioi 0, volume.decreasingRearrangement f u ^ p :=
        lintegral_mono_set Ioc_subset_Ioi_self

/-- **Lower radial rearrangement bound**: for `1 ≤ d = Module.finrank ℝ E`, `α ≥ 0`, and any
measurable `g : E → ℝ≥0∞`,
`∫⁻ u in Ioi 0, (ENNReal.ofReal u) ^ α * volume.decreasingRearrangement g u ≤
  ENNReal.ofReal (2 ^ (1 + α)) * ∫⁻ x, volume (Metric.ball 0 ‖x‖) ^ α * g x`. -/
theorem lintegral_rpow_mul_decreasingRearrangement_le (hd : 1 ≤ Module.finrank ℝ E)
    {α : ℝ} (hα : 0 ≤ α) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ α * volume.decreasingRearrangement g u ≤
      ENNReal.ofReal (2 ^ (1 + α)) * ∫⁻ x : E, volume (Metric.ball (0 : E) ‖x‖) ^ α * g x := by
  set φ : E → ℝ≥0∞ := fun x ↦ ballVol x ^ α * g x
  have hφ_meas : Measurable φ := (measurable_ballVol.pow_const α).mul hg
  have hpt : ∀ t : ℝ, 0 < t →
      (ENNReal.ofReal t) ^ α * volume.decreasingRearrangement g (2 * t) ≤
        volume.decreasingRearrangement φ t := by
    intro t ht
    have hta_pos : 0 < (ENNReal.ofReal t) ^ α :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top
    have hta_top : (ENNReal.ofReal t) ^ α ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top
    refine le_of_forall_lt fun b hb ↦ ?_
    rw [Measure.lt_decreasingRearrangement_iff]
    set c' : ℝ≥0∞ := b / (ENNReal.ofReal t) ^ α
    have hc' : c' < volume.decreasingRearrangement g (2 * t) :=
      (ENNReal.div_lt_iff (Or.inl hta_pos.ne') (Or.inl hta_top)).mpr (by rwa [mul_comm])
    rw [Measure.lt_decreasingRearrangement_iff] at hc'
    have hsub : {x : E | c' < g x} ⊆
        {x : E | b < φ x} ∪ {x : E | ballVol x < ENNReal.ofReal t} := by
      intro x hx
      simp only [mem_ofPred_eq, mem_union, φ] at hx ⊢
      by_contra hnot
      push Not at hnot
      have h1 : (ENNReal.ofReal t) ^ α ≤ ballVol x ^ α := ENNReal.rpow_le_rpow hnot.2 hα
      have h2 : b = (ENNReal.ofReal t) ^ α * c' :=
        (ENNReal.mul_div_cancel'
          (fun h ↦ absurd h hta_pos.ne') (fun h ↦ absurd h hta_top)).symm
      have h3 : (ENNReal.ofReal t) ^ α * c' < ballVol x ^ α * g x :=
        (ENNReal.mul_lt_mul_right hta_pos.ne' hta_top hx).trans_le
          (mul_le_mul_left h1 _)
      exact not_lt_of_ge hnot.1 (h2.symm ▸ h3)
    have hlt_sum : ENNReal.ofReal t + ENNReal.ofReal t <
        volume {x : E | b < φ x} + ENNReal.ofReal t := by
      calc ENNReal.ofReal t + ENNReal.ofReal t
          = ENNReal.ofReal (2 * t) := by
            rw [← ENNReal.ofReal_add ht.le ht.le, two_mul]
        _ < volume {x : E | c' < g x} := hc'
        _ ≤ volume ({x : E | b < φ x} ∪ {x : E | ballVol x < ENNReal.ofReal t}) :=
            measure_mono hsub
        _ ≤ volume {x : E | b < φ x} + volume {x : E | ballVol x < ENNReal.ofReal t} :=
            measure_union_le _ _
        _ = volume {x : E | b < φ x} + ENNReal.ofReal t := by
            rw [measure_ballVol_lt hd t]
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hlt_sum
  have hscale : ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ α * volume.decreasingRearrangement g u =
      ENNReal.ofReal (2 ^ (1 + α)) *
        ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t) ^ α * volume.decreasingRearrangement g (2 * t) := by
    have hchg := lintegral_mul_Ioi (a := (2 : ℝ)) zero_lt_two
      (fun u : ℝ ↦ (ENNReal.ofReal u) ^ α * volume.decreasingRearrangement g u)
    have hcongr : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal (2 * t)) ^ α * volume.decreasingRearrangement g (2 * t) =
        ENNReal.ofReal (2 ^ α) * ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t) ^ α * volume.decreasingRearrangement g (2 * t) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hα,
        ENNReal.ofReal_rpow_of_pos zero_lt_two, mul_assoc]
    rw [hcongr] at hchg
    calc ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ α * volume.decreasingRearrangement g u
        = ENNReal.ofReal (2 : ℝ) * ((ENNReal.ofReal (2 : ℝ))⁻¹ *
            ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ α * volume.decreasingRearrangement g u) := by
          rw [← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr zero_lt_two).ne' ENNReal.ofReal_ne_top,
            one_mul]
      _ = ENNReal.ofReal (2 : ℝ) * (ENNReal.ofReal (2 ^ α) * ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t) ^ α * volume.decreasingRearrangement g (2 * t)) := by
          rw [hchg]
      _ = ENNReal.ofReal (2 ^ (1 + α)) * ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t) ^ α * volume.decreasingRearrangement g (2 * t) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two, Real.rpow_add zero_lt_two,
            Real.rpow_one]
  calc ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ α * volume.decreasingRearrangement g u
      = ENNReal.ofReal (2 ^ (1 + α)) *
          ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t) ^ α * volume.decreasingRearrangement g (2 * t) :=
        hscale
    _ ≤ ENNReal.ofReal (2 ^ (1 + α)) *
          ∫⁻ t in Ioi (0 : ℝ), volume.decreasingRearrangement φ t :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hpt) _
    _ = ENNReal.ofReal (2 ^ (1 + α)) * ∫⁻ x : E, volume (Metric.ball (0 : E) ‖x‖) ^ α * g x := by
        rw [volume.lintegral_decreasingRearrangement hφ_meas.aemeasurable]
        rfl

/-- **Upper radial rearrangement bound**: for `1 ≤ d = Module.finrank ℝ E`, `α ≥ 0`, and any
measurable `g : E → ℝ≥0∞`,
`∫⁻ x, volume (Metric.ball 0 ‖x‖) ^ (-α) * g x ≤
  2 * ∫⁻ u in Ioi 0, (ENNReal.ofReal u) ^ (-α) * volume.decreasingRearrangement g u`. -/
theorem lintegral_rpow_neg_mul_le_decreasingRearrangement (hd : 1 ≤ Module.finrank ℝ E)
    {α : ℝ} (hα : 0 ≤ α) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : E, volume (Metric.ball (0 : E) ‖x‖) ^ (-α) * g x ≤
      2 * ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ (-α) * volume.decreasingRearrangement g u := by
  set φ : E → ℝ≥0∞ := fun x ↦ ballVol x ^ (-α) * g x
  have hφ_meas : Measurable φ := (measurable_ballVol.pow_const (-α)).mul hg
  have hpt : ∀ t : ℝ, 0 < t →
      volume.decreasingRearrangement φ t ≤
        (ENNReal.ofReal (t / 2)) ^ (-α) * volume.decreasingRearrangement g (t / 2) := by
    intro t ht
    have ht2 : 0 < t / 2 := half_pos ht
    set c := volume.decreasingRearrangement g (t / 2)
    set L := (ENNReal.ofReal (t / 2)) ^ (-α) * c
    rw [Measure.decreasingRearrangement_le_iff]
    have hsub : {x : E | L < φ x} ⊆
        {x : E | c < g x} ∪ {x : E | ballVol x < ENNReal.ofReal (t / 2)} := by
      intro x hx
      simp only [mem_ofPred_eq, mem_union, L, φ] at hx ⊢
      by_contra hnot
      push Not at hnot
      have h1 : ballVol x ^ (-α) ≤ (ENNReal.ofReal (t / 2)) ^ (-α) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hnot.2 hα)
      exact not_lt_of_ge (mul_le_mul' h1 hnot.1) hx
    calc volume {x : E | L < φ x}
        ≤ volume ({x : E | c < g x} ∪ {x : E | ballVol x < ENNReal.ofReal (t / 2)}) :=
          measure_mono hsub
      _ ≤ volume {x : E | c < g x} + volume {x : E | ballVol x < ENNReal.ofReal (t / 2)} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
          gcongr
          · exact volume.measure_setOf_decreasingRearrangement_lt_le g (t / 2)
          · exact (measure_ballVol_lt hd (t / 2)).le
      _ = ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_add ht2.le ht2.le, add_halves]
  have hscale : ∫⁻ t in Ioi (0 : ℝ),
      (ENNReal.ofReal (t / 2)) ^ (-α) * volume.decreasingRearrangement g (t / 2) =
      2 * ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ (-α) * volume.decreasingRearrangement g u :=
    lintegral_half_Ioi (fun u : ℝ ↦ (ENNReal.ofReal u) ^ (-α) * volume.decreasingRearrangement g u)
  calc ∫⁻ x : E, volume (Metric.ball (0 : E) ‖x‖) ^ (-α) * g x
      = ∫⁻ t in Ioi (0 : ℝ), volume.decreasingRearrangement φ t :=
        (volume.lintegral_decreasingRearrangement hφ_meas.aemeasurable).symm
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal (t / 2)) ^ (-α) * volume.decreasingRearrangement g (t / 2) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = 2 * ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ (-α) * volume.decreasingRearrangement g u :=
        hscale

/-- **Pointwise Calderón–Hausdorff–Young rearrangement estimate**: for `1 < r₂ ≤ 2`, every
integrable `f : E → ℂ`, and every `t > 0`,
`(𝓕 f)*(t) ≤ ∫₀^{1/t} f*(s) ds + (2 / t)^(1 - 1/r₂) (∫₀^∞ min(f*(s), f*(1/t))^{r₂} ds)^(1/r₂)`. -/
theorem decreasingRearrangement_fourier_le {f : E → ℂ} (hf : Integrable f volume)
    {r₂ : ℝ} (hr₂_gt : 1 < r₂) (hr₂_le : r₂ ≤ 2) {t : ℝ} (ht : 0 < t) :
    volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t ≤
      eHardyOp (volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ)) t⁻¹ +
        (ENNReal.ofReal (2 / t)) ^ (1 - 1 / r₂) *
          (∫⁻ s in Ioi (0 : ℝ),
            min (volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s)
              (volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) t⁻¹) ^ r₂) ^ (1 / r₂) := by
  have htinv : 0 < t⁻¹ := inv_pos.mpr ht
  have ht2 : 0 < t / 2 := half_pos ht
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂_gt
  set p : ℝ≥0∞ := ENNReal.ofReal r₂
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hr₂_gt.le
  have hp2 : p ≤ 2 := by simpa [p] using ENNReal.ofReal_le_ofReal hr₂_le
  have hp_ne_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  set q : ℝ := r₂ / (r₂ - 1)
  have hrc : r₂.HolderConjugate q :=
    (Real.holderConjugate_iff (p := r₂) (q := q)).mpr ⟨hr₂_gt, by
      dsimp only [q]; field_simp [(sub_pos.mpr hr₂_gt).ne']; ring⟩
  have hq_pos : 0 < q := zero_lt_one.trans (by
    rw [one_lt_div (sub_pos.mpr hr₂_gt)]
    linarith)
  have hq_inv : 1 / q = 1 - 1 / r₂ := by
    have hsum := hrc.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have hq_conj : p.conjExponent = ENNReal.ofReal q := by
    have h1 := (ENNReal.HolderConjugate.conjExponent hp1).one_sub_inv
    have hp_inv : p⁻¹ = ENNReal.ofReal (r₂⁻¹) := ENNReal.ofReal_inv_of_pos hr₂_pos |>.symm
    have hq_inv_eq : 1 - r₂⁻¹ = q⁻¹ := by
      have := hrc.inv_add_inv_eq_one
      linarith
    have hsub_ofReal : (1 : ℝ≥0∞) - ENNReal.ofReal r₂⁻¹ = ENNReal.ofReal (1 - r₂⁻¹) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (inv_nonneg.mpr hr₂_pos.le)]
    rw [hp_inv, hsub_ofReal, hq_inv_eq, ENNReal.ofReal_inv_of_pos hq_pos] at h1
    exact (inv_inj.mp h1).symm
  set c := volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) t⁻¹
  rcases eq_or_ne c ∞ with hc | hc
  · have htop : eHardyOp (volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ)) t⁻¹ = ∞ := by
      rw [eHardyOp_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hge : ∫⁻ _ in Ioc 0 t⁻¹, c ≤
          ∫⁻ s in Ioc 0 t⁻¹, volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s :=
        setLIntegral_mono (by fun_prop) fun s hs ↦
          volume.antitone_decreasingRearrangement _ hs.2
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, hc,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr htinv).ne', top_le_iff] at hge
      exact hge
    rw [htop, top_add]
    exact le_top
  · have hcr : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    have hce : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc
    set f₁ : E → ℂ := fun x ↦ TauCeti.radialRetraction c.toReal (f x)
    set f₀ : E → ℂ := f - f₁
    have hf₁_meas : AEStronglyMeasurable f₁ volume :=
      (TauCeti.lipschitzWith_radialRetraction hcr).continuous.comp_aestronglyMeasurable
        hf.aestronglyMeasurable
    have hf₁_le : ∀ x : E, ‖f₁ x‖ ≤ ‖f x‖ := fun x ↦ by
      simp [f₁, TauCeti.norm_radialRetraction hcr]
    have hf₀_le : ∀ x : E, ‖f₀ x‖ ≤ ‖f x‖ := fun x ↦ by
      have hsub := TauCeti.norm_sub_radialRetraction hcr (f x)
      change ‖f x - f₁ x‖ ≤ ‖f x‖
      rw [hsub]
      exact max_le (sub_le_self _ hcr) (norm_nonneg _)
    have hf₁_int : Integrable f₁ volume := hf.norm.mono' hf₁_meas (ae_of_all _ hf₁_le)
    have hf₀_int : Integrable f₀ volume :=
      hf.norm.mono' (hf.aestronglyMeasurable.sub hf₁_meas) (ae_of_all _ hf₀_le)
    have hfourier_sum : 𝓕 f = 𝓕 f₀ + 𝓕 f₁ := by
      have heq : f = f₀ + f₁ := (sub_add_cancel f f₁).symm
      rw [heq]
      exact hf₀_int.fourier_add hf₁_int
    have hsplit : volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t ≤
        volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f₀ ξ‖ₑ) (t / 2) +
          volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f₁ ξ‖ₑ) (t / 2) := by
      have hle : (fun ξ ↦ ‖𝓕 f ξ‖ₑ) ≤
          (fun ξ ↦ ‖𝓕 f₀ ξ‖ₑ) + (fun ξ ↦ ‖𝓕 f₁ ξ‖ₑ) := fun ξ ↦ by
        dsimp only [Pi.add_apply]
        rw [hfourier_sum, Pi.add_apply]
        exact eNorm_add_le _ _
      calc volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t
          ≤ volume.decreasingRearrangement
              ((fun ξ ↦ ‖𝓕 f₀ ξ‖ₑ) + (fun ξ ↦ ‖𝓕 f₁ ξ‖ₑ)) (t / 2 + t / 2) := by
            rw [add_halves]
            exact volume.decreasingRearrangement_mono_ae (ae_of_all _ hle) _
        _ ≤ _ := volume.decreasingRearrangement_add_le _ _ ht2.le ht2.le
    have hterm₀ : volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f₀ ξ‖ₑ) (t / 2) ≤
        eHardyOp (volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ)) t⁻¹ := by
      have hess : volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f₀ ξ‖ₑ) (t / 2) ≤
          eLpNorm (𝓕 f₀) ∞ volume := by
        rw [eLpNorm_exponent_top hf₀_int.continuous_fourier.aestronglyMeasurable,
          eLpNormEssSup_eq_essSup_eNorm]
        exact volume.decreasingRearrangement_le_essSup _ (t / 2)
      refine hess.trans ((TauCeti.eLpNorm_fourier_top_le f₀).trans ?_)
      rw [eLpNorm_one_eq_lintegral_eNorm hf₀_int.aestronglyMeasurable, eHardyOp_def,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← volume.integratedDecreasingRearrangement_apply,
        volume.integratedDecreasingRearrangement_eq_lintegral_sub
          hf.aestronglyMeasurable.eNorm t⁻¹]
      have hpt0 : ∀ x : E, ‖f₀ x‖ₑ = ‖f x‖ₑ - c := fun x ↦ by
        dsimp only [f₀, f₁, Pi.sub_apply]
        rw [← ofReal_norm, ← ofReal_norm, TauCeti.norm_sub_radialRetraction hcr,
          ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le,
          ENNReal.ofReal_sub _ hcr, hce]
      exact (lintegral_congr hpt0).le.trans le_self_add
    have hterm₁ : volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f₁ ξ‖ₑ) (t / 2) ≤
        (ENNReal.ofReal (2 / t)) ^ (1 - 1 / r₂) *
          (∫⁻ s in Ioi (0 : ℝ),
            min (volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s) c ^ r₂) ^ (1 / r₂) := by
      have hcheb : ENNReal.ofReal (t / 2) *
          (volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f₁ ξ‖ₑ) (t / 2)) ^ q ≤
          (eLpNorm (𝓕 f₁) (ENNReal.ofReal q) volume) ^ q := by
        have h1 := mul_decreasingRearrangement_rpow_le
          hf₁_int.continuous_fourier.aestronglyMeasurable.eNorm hq_pos ht2.le
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
          ENNReal.ofReal_ne_top hf₁_int.continuous_fourier.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq_pos.le, one_div, ENNReal.rpow_inv_rpow hq_pos.ne']
        exact h1
      have hhy := ENNReal.rpow_le_rpow
        (hq_conj ▸ hf₁_int.eLpNorm_fourier_le hp1 hp2) hq_pos.le
      have hcomb := hcheb.trans hhy
      rw [← ENNReal.rpow_inv_le_iff hq_pos] at hcomb
      have hpow : (ENNReal.ofReal (t / 2) *
          (volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f₁ ξ‖ₑ) (t / 2)) ^ q) ^ q⁻¹ =
          (ENNReal.ofReal (2 / t)) ^ (-(1 - 1 / r₂)) *
            volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f₁ ξ‖ₑ) (t / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq_pos.le),
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one,
          ← one_div, hq_inv, show t / 2 = (2 / t)⁻¹ by field_simp,
          ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.inv_rpow, ← ENNReal.rpow_neg]
      rw [hpow] at hcomb
      have hrearr : volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f₁ ξ‖ₑ) (t / 2) ≤
          (ENNReal.ofReal (2 / t)) ^ (1 - 1 / r₂) * eLpNorm f₁ p volume := by
        have hmul := mul_le_mul_right hcomb ((ENNReal.ofReal (2 / t)) ^ (1 - 1 / r₂))
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top, add_neg_cancel, ENNReal.rpow_zero, one_mul] at hmul
        exact hmul
      refine hrearr.trans (mul_le_mul_right ?_ _)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp1).ne' hp_ne_top
        hf₁_meas, ENNReal.toReal_ofReal hr₂_pos.le,
        ← volume.lintegral_rpow_decreasingRearrangement hf₁_meas.eNorm hr₂_pos]
      have hf₁_rearr : volume.decreasingRearrangement (fun x ↦ ‖f₁ x‖ₑ) =
          fun s ↦ min (volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s) c := by
        ext s
        have hfn : (fun x ↦ ‖f₁ x‖ₑ) = fun x ↦ min ‖f x‖ₑ c := by
          ext x
          rw [← ofReal_norm, ← ofReal_norm, TauCeti.norm_radialRetraction hcr,
            ENNReal.ofReal_min, hce]
        rw [hfn]
        exact decreasingRearrangement_min_const (fun x ↦ ‖f x‖ₑ) c s
      rw [hf₁_rearr]
    exact hsplit.trans (add_le_add hterm₀ hterm₁)

end RearrangementAPI

end MeasureTheory

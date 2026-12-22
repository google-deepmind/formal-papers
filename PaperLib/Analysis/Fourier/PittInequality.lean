/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Fourier.RadialRearrangement
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.DecreasingRearrangement
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pitt's Weighted Fourier Inequality on Euclidean Spaces (`1 < r₂ ≤ 2`)

On a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E ≥ 1`
equipped with Lebesgue measure (`volume`), this module proves **Pitt's weighted Fourier
inequality** in the sub-Hilbertian input regime `1 < r₂ ≤ 2`, `r₂ ≤ r₁ < ∞`
(`MeasureTheory.exists_pitt_inequality_const_of_le_two`) and its symmetric conjugate-exponent
specialization (`MeasureTheory.exists_pitt_inequality_conj_const`).

Following Benedetto–Heinig (2003), the proof combines radial superlevel-set rearrangement
inequalities and Calderón's `(L¹, L^∞)` `K`-functional Hausdorff–Young bound
(`PaperLib.Analysis.Fourier.RadialRearrangement`), Bradley's two-weight Hardy inequality
(`PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley`), and Minkowski's integral
inequality (`TauCeti.MeasureTheory.Integral.MinkowskiIntegral`).

## Main declarations

* `MeasureTheory.lintegral_eHardyOp_pitt_bound`: two-weight Hardy inequality for the forward
  Hardy operator `eHardyOp` on `(0, ∞)` with Pitt power weights.
* `MeasureTheory.exists_pitt_inequality_const_of_le_two`: Pitt's weighted Fourier inequality for
  `1 < r₂ ≤ 2`, `r₂ ≤ r₁ < ∞`, and `0 < s₂` (or `s₁ = s₂ = 0`) for all integrable `f : E → ℂ`.
* `MeasureTheory.exists_pitt_inequality_conj_const`: symmetric conjugate-exponent specialization
  `r₂ = m ∈ (1, 2]`, `r₁ = m / (m - 1)`, `s₁ = s₂ = s` for all integrable `f : E → ℂ`.
* `MeasureTheory.pitt_inequality_gaussian_witness`,
  `MeasureTheory.not_pitt_inequality_borderline`: non-vacuity and borderline sharpness witnesses.

## References

* Khaldi Said, *Pitt inequality for the linear structurally damped $\sigma$-evolution
  equations*, arXiv:2106.12342 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

namespace MeasureTheory

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nontrivial_of_one_le_finrank (hd : 1 ≤ Module.finrank ℝ E) : Nontrivial E :=
  not_subsingleton_iff_nontrivial.mp fun _ ↦ by
    simp [Module.finrank_zero_of_subsingleton] at hd

private lemma unitBallVol_pos (hd : 1 ≤ Module.finrank ℝ E) :
    0 < volume.real (Metric.ball (0 : E) 1) := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hd
  exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne'
    measure_ball_lt_top.ne

private lemma ballVol_eq_ofReal_norm_rpow {x : E} (hx : x ≠ 0) :
    volume (Metric.ball (0 : E) ‖x‖) = ENNReal.ofReal (‖x‖ ^ (Module.finrank ℝ E : ℝ) *
      volume.real (Metric.ball (0 : E) 1)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfin : volume (Metric.ball (0 : E) ‖x‖) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, Real.rpow_natCast]
  congr 1
  exact Measure.addHaar_real_ball_of_pos volume (0 : E) hxpos

private lemma ae_ne_zero_of_one_le_finrank (hd : 1 ≤ Module.finrank ℝ E) :
    ∀ᵐ x : E ∂volume, x ≠ 0 := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hd
  simp [ae_iff]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lintegral_ofReal_rpow_Ioo' {a s : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    ∫⁻ x in Ioo (0 : ℝ) a, (ENNReal.ofReal x) ^ s = ENNReal.ofReal (a ^ (s + 1) / (s + 1)) := by
  rw [← TauCeti.lintegral_ofReal_rpow_Ioo hs ha]
  exact setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
    ENNReal.ofReal_rpow_of_pos hx.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rpow_lt_top_of_ne_zero {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxtop : x ≠ ∞) (y : ℝ) :
    x ^ y < ⊤ := by
  rcases le_or_gt 0 y with hy | hy
  · exact ENNReal.rpow_lt_top_of_nonneg hy hxtop
  · rw [show y = -(-y) by ring, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.inv_ne_top.mpr hx0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lintegral_mul_Ioi {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), g (a * t) = (ENNReal.ofReal a)⁻¹ * ∫⁻ u in Ioi (0 : ℝ), g u := by
  have himg : (fun t : ℝ ↦ a * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos ha ht, fun hu ↦ ⟨a⁻¹ * u, mul_pos (inv_pos.mpr ha) hu, ?_⟩⟩
    field_simp [ha.ne']
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
    (f := fun t : ℝ ↦ a * t) (f' := fun _ ↦ a) measurableSet_Ioi
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul a).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h) g
  rw [himg, abs_of_pos ha, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchg
  rw [hchg, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- Tail-energy bound for the truncated rearrangement integral on `(0, ∞)` when `s₂ > 0`. -/
private lemma lintegral_trunc_rpow_bound {r₁ r₂ s₁ s₂ d : ℝ} (hd : 0 < d) (hr₂ : 1 < r₂)
    (hr₁₂ : r₂ ≤ r₁) (hs₂ : 0 < s₂) (hscale : s₁ = s₂ + d * (1 / r₁ + 1 / r₂ - 1)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f_star : ℝ → ℝ≥0∞}, Antitone f_star → Measurable f_star →
      ∫⁻ v in Ioi (0 : ℝ),
        (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
          (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ (r₁ / r₂) ≤
        C * (∫⁻ u in Ioi (0 : ℝ),
          (ENNReal.ofReal u) ^ (r₂ * s₂ / d) * f_star u ^ r₂) ^ (r₁ / r₂) := by
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂
  have hr₁_pos : 0 < r₁ := hr₂_pos.trans_le hr₁₂
  have hq_ge : 1 ≤ r₁ / r₂ := (one_le_div hr₂_pos).mpr hr₁₂
  have hq_pos : 0 < r₁ / r₂ := zero_lt_one.trans_le hq_ge
  set q := r₁ / r₂
  have hexp_pos : 0 < 1 + r₂ * s₂ / d := by positivity
  set C₁ : ℝ≥0∞ := (ENNReal.ofReal (1 + r₂ * s₂ / d)) ^ (q - 1)
  set C₂ : ℝ≥0∞ := (ENNReal.ofReal (r₁ * s₂ / d))⁻¹
  refine ⟨ENNReal.ofReal (2 ^ q) * (C₁ + C₂), ?_, fun {f_star} hf_anti hf_meas ↦ ?_⟩
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq_ge) ENNReal.ofReal_ne_top
    · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · set I := ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ (r₂ * s₂ / d) * f_star u ^ r₂
    have hsplit_v : ∀ v : ℝ, 0 < v →
        (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ q ≤
          (ENNReal.ofReal (2 ^ q)) *
            ((ENNReal.ofReal v * f_star v ^ r₂) ^ q +
              (∫⁻ s in Ioi v, f_star s ^ r₂) ^ q) := by
      intro v hv
      rw [← Ioc_union_Ioi_eq_Ioi hv.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
      have h1 : ∫⁻ s in Ioc 0 v, min (f_star s) (f_star v) ^ r₂ ≤
          ENNReal.ofReal v * f_star v ^ r₂ := by
        calc ∫⁻ s in Ioc 0 v, min (f_star s) (f_star v) ^ r₂
            ≤ ∫⁻ _ in Ioc 0 v, f_star v ^ r₂ :=
              setLIntegral_mono (by fun_prop) fun _ _ ↦
                ENNReal.rpow_le_rpow (min_le_right _ _) hr₂_pos.le
          _ = ENNReal.ofReal v * f_star v ^ r₂ := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      have h2 : ∫⁻ s in Ioi v, min (f_star s) (f_star v) ^ r₂ ≤ ∫⁻ s in Ioi v, f_star s ^ r₂ :=
        setLIntegral_mono (by fun_prop) fun _ _ ↦
          ENNReal.rpow_le_rpow (min_le_left _ _) hr₂_pos.le
      calc (_ + _) ^ q
          ≤ (ENNReal.ofReal v * f_star v ^ r₂ + ∫⁻ s in Ioi v, f_star s ^ r₂) ^ q :=
            ENNReal.rpow_le_rpow (add_le_add h1 h2) hq_pos.le
        _ ≤ (ENNReal.ofReal (2 ^ q)) *
              ((ENNReal.ofReal v * f_star v ^ r₂) ^ q + (∫⁻ s in Ioi v, f_star s ^ r₂) ^ q) := by
            have hrpow := ENNReal.rpow_add_le_mul_rpow_add_rpow
              (ENNReal.ofReal v * f_star v ^ r₂) (∫⁻ s in Ioi v, f_star s ^ r₂) hq_ge
            have htwo : (2 : ℝ≥0∞) ^ (q - 1) ≤ ENNReal.ofReal (2 ^ q) := by
              rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
            exact hrpow.trans (mul_le_mul_left htwo _)
    have hpart1 : ∫⁻ v in Ioi (0 : ℝ),
        (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
          (ENNReal.ofReal v * f_star v ^ r₂) ^ q ≤ C₁ * I ^ q := by
      have hpt1 : ∀ v : ℝ, 0 < v →
          (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
            (ENNReal.ofReal v * f_star v ^ r₂) ^ q ≤
          C₁ * I ^ (q - 1) * ((ENNReal.ofReal v) ^ (r₂ * s₂ / d) * f_star v ^ r₂) := by
        intro v hv
        have hvp : ENNReal.ofReal v ≠ 0 ∧ ENNReal.ofReal v ≠ ∞ :=
          ⟨(ENNReal.ofReal_pos.mpr hv).ne', ENNReal.ofReal_ne_top⟩
        have hint_pow : ∫⁻ u in Ioc 0 v, (ENNReal.ofReal u) ^ (r₂ * s₂ / d) =
            (ENNReal.ofReal (1 + r₂ * s₂ / d))⁻¹ * (ENNReal.ofReal v) ^ (1 + r₂ * s₂ / d) := by
          have hgt : -1 < r₂ * s₂ / d := by linarith [show 0 < r₂ * s₂ / d by positivity]
          have hioo := lintegral_ofReal_rpow_Ioo' hgt hv.le
          have hset_eq : ∫⁻ u in Ioc 0 v, (ENNReal.ofReal u) ^ (r₂ * s₂ / d) =
              ∫⁻ u in Ioo 0 v, (ENNReal.ofReal u) ^ (r₂ * s₂ / d) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          rw [hset_eq, hioo, ENNReal.ofReal_div_of_pos (by linarith), div_eq_mul_inv, mul_comm,
            ENNReal.ofReal_rpow_of_pos hv]
          ring_nf
        have hweak : f_star v ^ r₂ ≤
            ENNReal.ofReal (1 + r₂ * s₂ / d) * (ENNReal.ofReal v) ^ (-(1 + r₂ * s₂ / d)) * I := by
          have hlow : (ENNReal.ofReal v) ^ (1 + r₂ * s₂ / d) * f_star v ^ r₂ ≤
              ENNReal.ofReal (1 + r₂ * s₂ / d) * I := by
            calc (ENNReal.ofReal v) ^ (1 + r₂ * s₂ / d) * f_star v ^ r₂
                = ENNReal.ofReal (1 + r₂ * s₂ / d) *
                    ((∫⁻ u in Ioc 0 v, (ENNReal.ofReal u) ^ (r₂ * s₂ / d)) * f_star v ^ r₂) := by
                  rw [hint_pow, ← mul_assoc, ← mul_assoc,
                    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hexp_pos).ne'
                      ENNReal.ofReal_ne_top,
                    one_mul]
              _ ≤ ENNReal.ofReal (1 + r₂ * s₂ / d) *
                    ∫⁻ u in Ioc 0 v, (ENNReal.ofReal u) ^ (r₂ * s₂ / d) * f_star u ^ r₂ := by
                  gcongr
                  rw [← lintegral_mul_const _ (by fun_prop)]
                  exact setLIntegral_mono (by fun_prop) fun u hu ↦
                    mul_le_mul_right (ENNReal.rpow_le_rpow (hf_anti hu.2) hr₂_pos.le) _
              _ ≤ ENNReal.ofReal (1 + r₂ * s₂ / d) * I :=
                  mul_le_mul_right (lintegral_mono_set Ioc_subset_Ioi_self) _
          have hmul := mul_le_mul_right hlow ((ENNReal.ofReal v) ^ (-(1 + r₂ * s₂ / d)))
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ hvp.1 hvp.2, neg_add_cancel,
            ENNReal.rpow_zero, one_mul] at hmul
          exact hmul.trans_eq (by ring)
        have hweak_q : (f_star v ^ r₂) ^ (q - 1) ≤
            C₁ * (ENNReal.ofReal v) ^ (-(1 + r₂ * s₂ / d) * (q - 1)) * I ^ (q - 1) := by
          have h1 := ENNReal.rpow_le_rpow hweak (sub_nonneg.mpr hq_ge)
          rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hq_ge),
            ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hq_ge)] at h1
          exact h1.trans_eq (by dsimp only [C₁]; rw [← ENNReal.rpow_mul])
        have hq_split : (f_star v ^ r₂) ^ q = (f_star v ^ r₂) ^ (q - 1) * f_star v ^ r₂ := by
          calc (f_star v ^ r₂) ^ q
              = (f_star v ^ r₂) ^ ((q - 1) + 1) := by ring_nf
            _ = (f_star v ^ r₂) ^ (q - 1) * (f_star v ^ r₂) ^ (1 : ℝ) :=
                ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq_ge) zero_le_one
            _ = (f_star v ^ r₂) ^ (q - 1) * f_star v ^ r₂ := by rw [ENNReal.rpow_one]
        have hexp_eq : (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) + q +
            -(1 + r₂ * s₂ / d) * (q - 1) = r₂ * s₂ / d := by
          dsimp only [q]
          rw [hscale]
          field_simp [hd.ne', hr₂_pos.ne', hr₁_pos.ne']
          ring
        calc (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
              (ENNReal.ofReal v * f_star v ^ r₂) ^ q
            = (ENNReal.ofReal v) ^ ((r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) + q) *
                ((f_star v ^ r₂) ^ (q - 1) * f_star v ^ r₂) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← mul_assoc,
                ← ENNReal.rpow_add _ _ hvp.1 hvp.2, hq_split]
          _ ≤ (ENNReal.ofReal v) ^ ((r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) + q) *
                ((C₁ * (ENNReal.ofReal v) ^ (-(1 + r₂ * s₂ / d) * (q - 1)) * I ^ (q - 1)) *
                  f_star v ^ r₂) := by
              gcongr
          _ = C₁ * I ^ (q - 1) *
                (((ENNReal.ofReal v) ^ ((r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) + q) *
                  (ENNReal.ofReal v) ^ (-(1 + r₂ * s₂ / d) * (q - 1))) * f_star v ^ r₂) := by
              ring
          _ = C₁ * I ^ (q - 1) * ((ENNReal.ofReal v) ^ (r₂ * s₂ / d) * f_star v ^ r₂) := by
              rw [← ENNReal.rpow_add _ _ hvp.1 hvp.2, hexp_eq]
      refine (setLIntegral_mono' measurableSet_Ioi hpt1).trans_eq ?_
      rw [lintegral_const_mul _ (by fun_prop), mul_assoc]
      congr 1
      calc I ^ (q - 1) * I
          = I ^ (q - 1) * I ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = I ^ ((q - 1) + 1) :=
            (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq_ge) zero_le_one).symm
        _ = I ^ q := by ring_nf
    have hpart2 : ∫⁻ v in Ioi (0 : ℝ),
        (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
          (∫⁻ s in Ioi v, f_star s ^ r₂) ^ q ≤ C₂ * I ^ q := by
      let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
      have hmink := TauCeti.lintegral_mul_setLIntegral_rpow_le (μ := μ₀) (ν := μ₀)
        (R := fun v s : ℝ ↦ v < s) (measurableSet_lt measurable_fst measurable_snd)
        (w := fun v : ℝ ↦ (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2))
        (by fun_prop) (g := fun s : ℝ ↦ f_star s ^ r₂) (hf_meas.pow_const r₂).aemeasurable hq_ge
      have hrewrite_lhs : ∀ v : ℝ, 0 < v →
          ∫⁻ s in {s | v < s}, f_star s ^ r₂ ∂μ₀ = ∫⁻ s in Ioi v, f_star s ^ r₂ := by
        intro v hv
        change ∫⁻ s in Ioi v, f_star s ^ r₂ ∂(volume.restrict (Ioi (0 : ℝ))) = _
        rw [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hv.le]
      have hrewrite_rhs : ∀ s : ℝ, 0 < s →
          (∫⁻ v, {v | v < s}.indicator
            (fun v : ℝ ↦ (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2)) v ∂μ₀) ^ q⁻¹ =
          (ENNReal.ofReal (r₁ * s₂ / d)) ^ (-q⁻¹) * (ENNReal.ofReal s) ^ (r₂ * s₂ / d) := by
        intro s hs
        have hset : ∫⁻ v, {v | v < s}.indicator
            (fun v : ℝ ↦ (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2)) v ∂μ₀ =
            ∫⁻ v in Ioo 0 s, (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) := by
          change ∫⁻ v, (Iio s).indicator _ v ∂(volume.restrict (Ioi (0 : ℝ))) = _
          rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
            show Iio s ∩ Ioi (0 : ℝ) = Ioo 0 s by ext x; simp [and_comm]]
        have hα_eq : r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2 = r₁ * s₂ / d - 1 := by
          rw [hscale]
          field_simp [hd.ne', hr₂_pos.ne', hr₁_pos.ne']
          ring
        have hα_gt : -1 < r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2 := by
          linarith [show 0 < r₁ * s₂ / d by positivity]
        have hioo := lintegral_ofReal_rpow_Ioo' hα_gt hs.le
        rw [hset, hioo, hα_eq]
        simp only [sub_add_cancel]
        rw [ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, mul_comm,
          ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq_pos.le),
          ← ENNReal.ofReal_rpow_of_pos (p := r₁ * s₂ / d) hs,
          ← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
        congr 2
        dsimp only [q]
        field_simp [hr₁_pos.ne', hr₂_pos.ne']
      have hlhs_eq : ∫⁻ v in Ioi (0 : ℝ),
          (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
            (∫⁻ s in Ioi v, f_star s ^ r₂) ^ q =
          ∫⁻ v, (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
            (∫⁻ s in {s | v < s}, f_star s ^ r₂ ∂μ₀) ^ q ∂μ₀ :=
        setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by rw [hrewrite_lhs v hv]
      rw [hlhs_eq]
      refine hmink.trans ?_
      have hrhs_eq : ∫⁻ s, f_star s ^ r₂ *
          (∫⁻ v, {v | v < s}.indicator
            (fun v : ℝ ↦
              (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2)) v ∂μ₀) ^ q⁻¹ ∂μ₀ =
          (ENNReal.ofReal (r₁ * s₂ / d)) ^ (-q⁻¹) * I := by
        change ∫⁻ s in Ioi (0 : ℝ), f_star s ^ r₂ *
            (∫⁻ v, {v | v < s}.indicator
              (fun v : ℝ ↦
                (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2)) v ∂μ₀) ^ q⁻¹ = _
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        rw [hrewrite_rhs s hs]
        ring
      rw [hrhs_eq, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
        neg_mul, inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_neg_one]
    have hmeas_tail : Measurable fun v : ℝ ↦ ∫⁻ s in Ioi v, f_star s ^ r₂ :=
      Antitone.measurable fun v₁ v₂ h ↦ lintegral_mono_set (Ioi_subset_Ioi h)
    calc ∫⁻ v in Ioi (0 : ℝ),
          (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
            (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ q
        ≤ ∫⁻ v in Ioi (0 : ℝ),
            (ENNReal.ofReal (2 ^ q)) *
              ((ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
                (ENNReal.ofReal v * f_star v ^ r₂) ^ q +
               (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
                (∫⁻ s in Ioi v, f_star s ^ r₂) ^ q) :=
          setLIntegral_mono' measurableSet_Ioi fun v hv ↦ by
            have := mul_le_mul_right (hsplit_v v hv)
              ((ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2))
            exact this.trans_eq (by ring)
      _ = ENNReal.ofReal (2 ^ q) *
            ((∫⁻ v in Ioi (0 : ℝ),
                (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
                  (ENNReal.ofReal v * f_star v ^ r₂) ^ q) +
             (∫⁻ v in Ioi (0 : ℝ),
                (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
                  (∫⁻ s in Ioi v, f_star s ^ r₂) ^ q)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
      _ ≤ ENNReal.ofReal (2 ^ q) * (C₁ * I ^ q + C₂ * I ^ q) := by
          gcongr
      _ = ENNReal.ofReal (2 ^ q) * (C₁ + C₂) * I ^ q := by ring

end Helpers

section PittTheorem

/-- **Two-weight Hardy bound for Pitt power weights**: for `d > 0`, `1 < r₂ ≤ r₁ < ∞`,
`r₁ * s₁ < d`, `r₂ / (r₂ - 1) * s₂ < d`, and `s₁ = s₂ + d * (1 / r₁ + 1 / r₂ - 1)`, there exists a
finite constant `C` such that the forward Hardy operator `eHardyOp` satisfies the weighted
`(L^{r₂}, L^{r₁})` inequality for every measurable `f_star : ℝ → ℝ≥0∞`. -/
theorem lintegral_eHardyOp_pitt_bound {r₁ r₂ s₁ s₂ d : ℝ} (hd : 0 < d) (hr₂ : 1 < r₂)
    (hr₁₂ : r₂ ≤ r₁) (hs₁_sub : r₁ * s₁ < d) (hs₂_sub : r₂ / (r₂ - 1) * s₂ < d)
    (hscale : s₁ = s₂ + d * (1 / r₁ + 1 / r₂ - 1)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f_star : ℝ → ℝ≥0∞}, Measurable f_star →
      (∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ (r₂ * s₂ / d) * f_star u ^ r₂ < ⊤) →
      ∫⁻ v in Ioi (0 : ℝ),
        (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ ≤
        C * (∫⁻ u in Ioi (0 : ℝ),
          (ENNReal.ofReal u) ^ (r₂ * s₂ / d) * f_star u ^ r₂) ^ (r₁ / r₂) := by
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂
  have hr₁_pos : 0 < r₁ := hr₂_pos.trans_le hr₁₂
  let h : ℝ → ℝ≥0∞ := fun v ↦ (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2)
  let ω : ℝ → ℝ≥0∞ := fun u ↦ (ENNReal.ofReal u) ^ (r₂ * s₂ / d)
  have h1_lt : r₁ * s₁ / d - 2 < -1 := by
    have : r₁ * s₁ / d < 1 := (div_lt_one hd).mpr hs₁_sub
    linarith
  have h1_pos : 0 < 1 - r₁ * s₁ / d := by linarith
  have hsub1 : 0 < r₂ - 1 := sub_pos.mpr hr₂
  have hlt1 : r₂ * s₂ / (d * (r₂ - 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    calc r₂ * s₂ = (r₂ / (r₂ - 1) * s₂) * (r₂ - 1) := by field_simp [hsub1.ne']
      _ < d * (r₂ - 1) := mul_lt_mul_of_pos_right hs₂_sub hsub1
  have h2_pos : 0 < 1 - r₂ * s₂ / (d * (r₂ - 1)) := by linarith
  have h2_gt : -1 < -(r₂ * s₂ / (d * (r₂ - 1))) := by linarith
  have hB_le : hardyBradleyConst r₂ r₁ h ω ≤
      (ENNReal.ofReal (1 - r₁ * s₁ / d)) ^ (-(1 / r₁)) *
        (ENNReal.ofReal (1 - r₂ * s₂ / (d * (r₂ - 1)))) ^ (-(1 - 1 / r₂)) := by
    rw [hardyBradleyConst_def]
    refine iSup_le fun ⟨t, ht⟩ ↦ ?_
    have ht_pos : 0 < t := ht
    have hint1 : ∫⁻ s in Ioi t, h s =
        (ENNReal.ofReal (1 - r₁ * s₁ / d))⁻¹ * (ENNReal.ofReal t) ^ (r₁ * s₁ / d - 1) := by
      have hioi := TauCeti.lintegral_ofReal_rpow_Ioi_of_lt h1_lt ht_pos
      have heq : -t ^ (r₁ * s₁ / d - 2 + 1) / (r₁ * s₁ / d - 2 + 1) =
          t ^ (r₁ * s₁ / d - 1) / (1 - r₁ * s₁ / d) := by
        have hexp : r₁ * s₁ / d - 2 + 1 = -(1 - r₁ * s₁ / d) := by ring
        rw [hexp, div_neg, neg_div, neg_neg]
        congr 1; congr 1; ring
      have hcongr1 : ∫⁻ s in Ioi t, h s = ∫⁻ s in Ioi t, ENNReal.ofReal (s ^ (r₁ * s₁ / d - 2)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          dsimp only [h]
          exact ENNReal.ofReal_rpow_of_pos (ht_pos.trans hs)
      rw [hcongr1, hioi, heq, ENNReal.ofReal_div_of_pos h1_pos, div_eq_mul_inv, mul_comm,
        ENNReal.ofReal_rpow_of_pos ht_pos]
    have hint2 : ∫⁻ s in Ioo 0 t, (ω s) ^ (-(1 / (r₂ - 1))) =
        (ENNReal.ofReal (1 - r₂ * s₂ / (d * (r₂ - 1))))⁻¹ *
          (ENNReal.ofReal t) ^ (1 - r₂ * s₂ / (d * (r₂ - 1))) := by
      have hcongr : ∫⁻ s in Ioo 0 t, (ω s) ^ (-(1 / (r₂ - 1))) =
          ∫⁻ s in Ioo 0 t, (ENNReal.ofReal s) ^ (-(r₂ * s₂ / (d * (r₂ - 1)))) :=
        setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          dsimp only [ω]
          rw [← ENNReal.rpow_mul]
          congr 1
          field_simp [hd.ne', hsub1.ne']
      have hioo := lintegral_ofReal_rpow_Ioo' h2_gt ht_pos.le
      have heq1 : -(r₂ * s₂ / (d * (r₂ - 1))) + 1 = 1 - r₂ * s₂ / (d * (r₂ - 1)) := by ring
      rw [hcongr, hioo, heq1, ENNReal.ofReal_div_of_pos h2_pos, div_eq_mul_inv, mul_comm,
        ENNReal.ofReal_rpow_of_pos ht_pos]
    rw [hint1, hint2, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr₁_pos.le),
      ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr (div_le_one_of_le₀ hr₂.le hr₂_pos.le)),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.inv_rpow, ENNReal.inv_rpow,
      ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
    have hpow_zero : (r₁ * s₁ / d - 1) * (1 / r₁) +
        (1 - r₂ * s₂ / (d * (r₂ - 1))) * (1 - 1 / r₂) = 0 := by
      rw [hscale]
      field_simp [hd.ne', hr₁_pos.ne', hr₂_pos.ne', hsub1.ne']
      ring
    refine (calc (ENNReal.ofReal (1 - r₁ * s₁ / d)) ^ (-(1 / r₁)) *
          (ENNReal.ofReal t) ^ ((r₁ * s₁ / d - 1) * (1 / r₁)) *
          ((ENNReal.ofReal (1 - r₂ * s₂ / (d * (r₂ - 1)))) ^ (-(1 - 1 / r₂)) *
            (ENNReal.ofReal t) ^ ((1 - r₂ * s₂ / (d * (r₂ - 1))) * (1 - 1 / r₂)))
        = (ENNReal.ofReal (1 - r₁ * s₁ / d)) ^ (-(1 / r₁)) *
            (ENNReal.ofReal (1 - r₂ * s₂ / (d * (r₂ - 1)))) ^ (-(1 - 1 / r₂)) *
            ((ENNReal.ofReal t) ^ ((r₁ * s₁ / d - 1) * (1 / r₁)) *
              (ENNReal.ofReal t) ^ ((1 - r₂ * s₂ / (d * (r₂ - 1))) * (1 - 1 / r₂))) := by ring
      _ = (ENNReal.ofReal (1 - r₁ * s₁ / d)) ^ (-(1 / r₁)) *
            (ENNReal.ofReal (1 - r₂ * s₂ / (d * (r₂ - 1)))) ^ (-(1 - 1 / r₂)) := by
          rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_ne_top,
            hpow_zero, ENNReal.rpow_zero, mul_one]).le
  have hB_lt : hardyBradleyConst r₂ r₁ h ω < ⊤ := by
    refine hB_le.trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · exact rpow_lt_top_of_ne_zero (ENNReal.ofReal_pos.mpr h1_pos).ne' ENNReal.ofReal_ne_top _
    · exact rpow_lt_top_of_ne_zero (ENNReal.ofReal_pos.mpr h2_pos).ne' ENNReal.ofReal_ne_top _
  set K := ENNReal.ofReal (r₂ ^ (1 / r₁) * (r₂ / (r₂ - 1)) ^ (1 - 1 / r₂)) ^ r₁ *
    hardyBradleyConst r₂ r₁ h ω ^ r₁
  refine ⟨K, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr₁_pos.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hr₁_pos.le hB_lt.ne), fun {f_star} hf_meas hf_fin ↦ ?_⟩
  have hbrad := lintegral_eHardyOp_rpow_mul_le hr₂ hr₁₂ (h := h) (ω := ω) (f := f_star)
    (by fun_prop) (by fun_prop) hf_meas.aemeasurable hB_lt
    (by simpa [ω, mul_comm] using hf_fin)
  have hbrad_rpow := ENNReal.rpow_le_rpow hbrad hr₁_pos.le
  rw [one_div, ENNReal.rpow_inv_rpow hr₁_pos.ne', ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le,
    ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le, ← ENNReal.rpow_mul, ← one_div,
    one_div_mul_eq_div] at hbrad_rpow
  have hlhs : ∫⁻ v in Ioi (0 : ℝ), (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ =
      ∫⁻ t in Ioi (0 : ℝ), eHardyOp f_star t ^ r₁ * h t :=
    setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ mul_comm _ _
  have hrhs : ∫⁻ s in Ioi (0 : ℝ), f_star s ^ r₂ * ω s =
      ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ (r₂ * s₂ / d) * f_star u ^ r₂ :=
    setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ mul_comm _ _
  change _ ≤ K * (∫⁻ s in Ioi (0 : ℝ), f_star s ^ r₂ * ω s) ^ (r₁ / r₂) at hbrad_rpow
  rw [← hlhs, hrhs] at hbrad_rpow
  exact hbrad_rpow


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Pitt's weighted Fourier inequality (`1 < r₂ ≤ 2`)**: for `1 ≤ d = Module.finrank ℝ E`,
`1 < r₂ ≤ 2`, `r₂ ≤ r₁ < ∞`, `s₁ ≥ 0`, `s₂ > 0` (or `s₁ = s₂ = 0`), `r₁ * s₁ < d`,
`(r₂ / (r₂ - 1)) * s₂ < d`, and `s₁ = s₂ + d * (1 / r₁ + 1 / r₂ - 1)`, there exists `c > 0` such
that `‖‖ξ‖ ^ (-s₁) • 𝓕 f ξ‖_{L^{r₁}(E)} ≤ c * ‖‖x‖ ^ s₂ • f x‖_{L^{r₂}(E)}` for every
integrable `f : E → ℂ`. -/
theorem exists_pitt_inequality_const_of_le_two (hd : 1 ≤ Module.finrank ℝ E)
    {r₁ r₂ s₁ s₂ : ℝ} (hr₂_gt : 1 < r₂) (hr₂_le : r₂ ≤ 2) (hr₁₂ : r₂ ≤ r₁)
    (hs₁_nonneg : 0 ≤ s₁) (hs₂_case : s₁ = 0 ∧ s₂ = 0 ∨ 0 < s₂)
    (hs₁_sub : r₁ * s₁ < (Module.finrank ℝ E : ℝ))
    (hs₂_sub : r₂ / (r₂ - 1) * s₂ < (Module.finrank ℝ E : ℝ))
    (hscale : s₁ = s₂ + (Module.finrank ℝ E : ℝ) * (1 / r₁ + 1 / r₂ - 1)) :
    ∃ c > 0, ∀ f : E → ℂ, Integrable f volume →
      eLpNorm (fun ξ ↦ ‖ξ‖ ^ (-s₁) • 𝓕 f ξ) (ENNReal.ofReal r₁) volume ≤
        ENNReal.ofReal c * eLpNorm (fun x ↦ ‖x‖ ^ s₂ • f x) (ENNReal.ofReal r₂) volume := by
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂_gt
  have hr₁_pos : 0 < r₁ := hr₂_pos.trans_le hr₁₂
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rcases hs₂_case with ⟨rfl, rfl⟩ | hs₂_pos
  · -- Endpoint `s₁ = s₂ = 0`: `1 / r₁ + 1 / r₂ = 1`, Hausdorff–Young inequality (`c = 1`).
    have hconj : 1 / r₁ + 1 / r₂ = 1 := by
      have h0 : d * (1 / r₁ + 1 / r₂ - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact absurd h1 hd_pos.ne'
      · linarith
    have hrc_enn : (ENNReal.ofReal r₂).HolderConjugate (ENNReal.ofReal r₁) := by
      rw [ENNReal.holderConjugate_iff]
      have h1 : (ENNReal.ofReal r₂)⁻¹ = ENNReal.ofReal (1 / r₂) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hr₂_pos]
      have h2 : (ENNReal.ofReal r₁)⁻¹ = ENNReal.ofReal (1 / r₁) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hr₁_pos]
      rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity), add_comm, hconj,
        ENNReal.ofReal_one]
    have hp_conj : (ENNReal.ofReal r₂).conjExponent = ENNReal.ofReal r₁ :=
      hrc_enn.conjExponent_eq
    refine ⟨1, zero_lt_one, fun f hf ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul, ← hp_conj]
    have hsimp1 : (fun ξ : E ↦ ‖ξ‖ ^ (-(0 : ℝ)) • 𝓕 f ξ) = 𝓕 f := by ext ξ; simp
    have hsimp2 : (fun x : E ↦ ‖x‖ ^ (0 : ℝ) • f x) = f := by ext x; simp
    rw [hsimp1, hsimp2]
    exact hf.eLpNorm_fourier_le (ENNReal.one_le_ofReal.mpr hr₂_gt.le)
      (by simpa using ENNReal.ofReal_le_ofReal hr₂_le)
  · -- Main regime `s₂ > 0`: combine radial rearrangements, Calderón–HY, Bradley, and Minkowski.
    set ω₀ : ℝ := volume.real (Metric.ball (0 : E) 1)
    have hω₀_pos : 0 < ω₀ := unitBallVol_pos hd
    obtain ⟨C_brad, hC_brad_top, hbrad_all⟩ :=
      lintegral_eHardyOp_pitt_bound hd_pos hr₂_gt hr₁₂ hs₁_sub hs₂_sub hscale
    obtain ⟨C_tail, hC_tail_top, htail_all⟩ :=
      lintegral_trunc_rpow_bound hd_pos hr₂_gt hr₁₂ hs₂_pos hscale
    set K_tot : ℝ≥0∞ :=
      2 * (ENNReal.ofReal (2 ^ r₁) *
        (C_brad + ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) * C_tail)) *
        (ENNReal.ofReal (2 ^ (1 + r₂ * s₂ / d)) ^ (r₁ / r₂)) *
        (ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d + r₁ * s₂ / d)))
    have hK_top : K_tot ≠ ∞ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ?_) ?_)
        ENNReal.ofReal_ne_top
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr
            ⟨hC_brad_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC_tail_top⟩)
      · exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg hr₁_pos.le hr₂_pos.le) ENNReal.ofReal_ne_top
    let c_raw : ℝ := (K_tot ^ (1 / r₁)).toReal
    refine ⟨max c_raw 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun f hf ↦ ?_⟩
    set W_in := eLpNorm (fun x ↦ ‖x‖ ^ s₂ • f x) (ENNReal.ofReal r₂) volume
    rcases eq_or_ne W_in ⊤ with hW_top | hW_fin
    · rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).ne']
      exact le_top
    · let f_star : ℝ → ℝ≥0∞ := volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ)
      have hf_anti : Antitone f_star := volume.antitone_decreasingRearrangement _
      have hf_meas : Measurable f_star := volume.measurable_decreasingRearrangement _
      set I : ℝ≥0∞ := ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal u) ^ (r₂ * s₂ / d) * f_star u ^ r₂
      have hI_le : I ≤ ENNReal.ofReal (2 ^ (1 + r₂ * s₂ / d)) *
          (ENNReal.ofReal (ω₀ ^ (r₂ * s₂ / d))) * W_in ^ r₂ := by
        have hlow := lintegral_rpow_mul_decreasingRearrangement_le hd
          (α := r₂ * s₂ / d) (by positivity)
          ((hf.aestronglyMeasurable.measurable_mk.eNorm).pow_const r₂)
        have hrearr_pow : ∀ u : ℝ, 0 < u →
            volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ ^ r₂) u = f_star u ^ r₂ := fun u _ ↦
          volume.decreasingRearrangement_rpow (fun x ↦ ‖f x‖ₑ) hr₂_pos u
        have hcongr_ae : volume.decreasingRearrangement
            (fun x ↦ ‖hf.aestronglyMeasurable.mk f x‖ₑ ^ r₂) =
            volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ ^ r₂) :=
          volume.decreasingRearrangement_congr_ae
            (hf.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx ↦ by simp [hx])
        have hlhs_I : I = ∫⁻ u in Ioi (0 : ℝ),
            (ENNReal.ofReal u) ^ (r₂ * s₂ / d) *
              volume.decreasingRearrangement
                (fun x ↦ ‖hf.aestronglyMeasurable.mk f x‖ₑ ^ r₂) u :=
          setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hcongr_ae, hrearr_pow u hu]
        have hrhs_W : ∫⁻ x : E, volume (Metric.ball (0 : E) ‖x‖) ^ (r₂ * s₂ / d) *
            ‖hf.aestronglyMeasurable.mk f x‖ₑ ^ r₂ ≤
            ENNReal.ofReal (ω₀ ^ (r₂ * s₂ / d)) * W_in ^ r₂ := by
          dsimp only [W_in]
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun x : E ↦ ‖x‖ ^ s₂ • f x)
            (ENNReal.ofReal_pos.mpr hr₂_pos).ne'
            ENNReal.ofReal_ne_top
            (((measurable_norm.pow_const s₂).aestronglyMeasurable).smul hf.aestronglyMeasurable),
            ENNReal.toReal_ofReal hr₂_pos.le, one_div,
            ENNReal.rpow_inv_rpow hr₂_pos.ne', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono_ae ((ae_ne_zero_of_one_le_finrank hd).and
            hf.aestronglyMeasurable.ae_eq_mk |>.mono fun x ⟨hx, hmk⟩ ↦ ?_)
          rw [← hmk, ballVol_eq_ofReal_norm_rpow hx,
            ENNReal.ofReal_rpow_of_pos
              (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _) hω₀_pos),
            Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) hω₀_pos.le,
            ← Real.rpow_mul (norm_nonneg x),
            show d * (r₂ * s₂ / d) = r₂ * s₂ by field_simp [hd_pos.ne'],
            ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) _),
            eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
            ENNReal.mul_rpow_of_nonneg _ _ hr₂_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _) hr₂_pos.le,
            ← Real.rpow_mul (norm_nonneg x), mul_comm s₂ r₂]
          ring_nf
          exact le_rfl
        rw [hlhs_I]
        exact hlow.trans ((mul_le_mul_right hrhs_W _).trans_eq (by ring))
      have hI_fin : I < ⊤ := hI_le.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.rpow_lt_top_of_nonneg hr₂_pos.le hW_fin))
      have hLHS_le : eLpNorm (fun ξ ↦ ‖ξ‖ ^ (-s₁) • 𝓕 f ξ) (ENNReal.ofReal r₁) volume ^ r₁ ≤
          2 * ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
            ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t) ^ (-r₁ * s₁ / d) *
              volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t ^ r₁ := by
        have hmeas_lhs : AEStronglyMeasurable (fun ξ : E ↦ ‖ξ‖ ^ (-s₁) • 𝓕 f ξ) volume :=
          ((measurable_norm.pow_const (-s₁)).aestronglyMeasurable).smul
            hf.continuous_fourier.aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr₁_pos).ne'
          ENNReal.ofReal_ne_top hmeas_lhs, ENNReal.toReal_ofReal hr₁_pos.le, one_div,
          ENNReal.rpow_inv_rpow hr₁_pos.ne']
        have hupp := lintegral_rpow_neg_mul_le_decreasingRearrangement hd
          (α := r₁ * s₁ / d) (by positivity)
          (hf.continuous_fourier.measurable.eNorm.pow_const r₁)
        have hpt_lhs : ∀ᵐ ξ : E ∂volume,
            ‖‖ξ‖ ^ (-s₁) • 𝓕 f ξ‖ₑ ^ r₁ ≤
              ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
                (volume (Metric.ball (0 : E) ‖ξ‖) ^ (-(r₁ * s₁ / d)) * ‖𝓕 f ξ‖ₑ ^ r₁) := by
          filter_upwards [ae_ne_zero_of_one_le_finrank hd] with ξ hξ
          have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          have hreal : ω₀ ^ (r₁ * s₁ / d) * (‖ξ‖ ^ d * ω₀) ^ (-(r₁ * s₁ / d)) =
              ‖ξ‖ ^ (-(r₁ * s₁)) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hξpos.le _) hω₀_pos.le,
              ← Real.rpow_mul hξpos.le,
              show d * -(r₁ * s₁ / d) = -(r₁ * s₁) by field_simp [hd_pos.ne']]
            calc ω₀ ^ (r₁ * s₁ / d) * (‖ξ‖ ^ (-(r₁ * s₁)) * ω₀ ^ (-(r₁ * s₁ / d)))
                = (ω₀ ^ (r₁ * s₁ / d) * ω₀ ^ (-(r₁ * s₁ / d))) * ‖ξ‖ ^ (-(r₁ * s₁)) := by ring
              _ = 1 * ‖ξ‖ ^ (-(r₁ * s₁)) := by
                  rw [← Real.rpow_add hω₀_pos, add_neg_cancel, Real.rpow_zero]
              _ = ‖ξ‖ ^ (-(r₁ * s₁)) := one_mul _
          rw [ballVol_eq_ofReal_norm_rpow hξ,
            ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hξpos _) hω₀_pos),
            ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hω₀_pos.le _), hreal,
            eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hξpos.le _),
            ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hξpos.le _) hr₁_pos.le,
            ← Real.rpow_mul hξpos.le, neg_mul, mul_comm s₁ r₁]
        have hrearr_fourier : ∀ t : ℝ, 0 < t →
            volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ ^ r₁) t =
              volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t ^ r₁ := fun t _ ↦
          volume.decreasingRearrangement_rpow (fun ξ ↦ ‖𝓕 f ξ‖ₑ) hr₁_pos t
        calc ∫⁻ ξ : E, ‖‖ξ‖ ^ (-s₁) • 𝓕 f ξ‖ₑ ^ r₁
            ≤ ∫⁻ ξ : E, ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
                (volume (Metric.ball (0 : E) ‖ξ‖) ^ (-(r₁ * s₁ / d)) * ‖𝓕 f ξ‖ₑ ^ r₁) :=
              lintegral_mono_ae hpt_lhs
          _ = ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
                ∫⁻ ξ : E, volume (Metric.ball (0 : E) ‖ξ‖) ^ (-(r₁ * s₁ / d)) * ‖𝓕 f ξ‖ₑ ^ r₁ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
                (2 * ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t) ^ (-(r₁ * s₁ / d)) *
                  volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ ^ r₁) t) :=
              mul_le_mul_right hupp _
          _ = 2 * ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
                ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t) ^ (-r₁ * s₁ / d) *
                  volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t ^ r₁ := by
              rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
                rw [hrearr_fourier t ht, show -(r₁ * s₁ / d) = -r₁ * s₁ / d by ring]]
              ring
      have hmid_le : ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t) ^ (-r₁ * s₁ / d) *
          volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t ^ r₁ ≤
          ENNReal.ofReal (2 ^ r₁) *
            ((∫⁻ v in Ioi (0 : ℝ), (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) *
                eHardyOp f_star v ^ r₁) +
              ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) *
                ∫⁻ v in Ioi (0 : ℝ),
                  (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
                    (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ (r₁ / r₂)) := by
        have hchg := lintegral_Ioi_zero_inv_comp
          (fun t : ℝ ↦ (ENNReal.ofReal t) ^ (-r₁ * s₁ / d) *
            volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t ^ r₁)
        rw [← hchg]
        refine (setLIntegral_mono' measurableSet_Ioi
          (g := fun v : ℝ ↦ ENNReal.ofReal (2 ^ r₁) *
            ((ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ +
              ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) *
                ((ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
                  (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ (r₁ / r₂))))
          fun v hv ↦ ?_).trans ?_
        · have hv_pos : 0 < v := hv
          have hfinv := decreasingRearrangement_fourier_le hf hr₂_gt hr₂_le (inv_pos.mpr hv_pos)
          rw [inv_inv] at hfinv
          have hpow1 := ENNReal.rpow_le_rpow hfinv hr₁_pos.le
          have hadd := ENNReal.rpow_add_le_mul_rpow_add_rpow
            (eHardyOp f_star v)
            ((ENNReal.ofReal (2 / v⁻¹)) ^ (1 - 1 / r₂) *
              (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ (1 / r₂))
            (hr₂_gt.trans_le hr₁₂).le
          have htwo : (2 : ℝ≥0∞) ^ (r₁ - 1) ≤ ENNReal.ofReal (2 ^ r₁) := by
            rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
          have hterm2_simp : ((ENNReal.ofReal (2 / v⁻¹)) ^ (1 - 1 / r₂) *
              (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ (1 / r₂)) ^ r₁ =
              ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) *
                (ENNReal.ofReal v) ^ (r₁ * (1 - 1 / r₂)) *
                (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ (r₁ / r₂) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              div_inv_eq_mul, ENNReal.ofReal_mul zero_le_two,
              ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg (sub_nonneg.mpr
                (div_le_one_of_le₀ hr₂_gt.le hr₂_pos.le)) hr₁_pos.le),
              ENNReal.ofReal_rpow_of_pos zero_lt_two, one_div_mul_eq_div,
              mul_comm (1 - 1 / r₂) r₁]
          have hv_exp : (ENNReal.ofReal v⁻¹) ^ (-r₁ * s₁ / d) * ENNReal.ofReal (v⁻¹ ^ 2) =
              (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) := by
            rw [ENNReal.ofReal_inv_of_pos hv_pos, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
              inv_pow, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hv_pos),
              ← Real.rpow_natCast v 2, Nat.cast_ofNat,
              ← ENNReal.ofReal_rpow_of_pos (p := 2) hv_pos,
              ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hv_pos).ne' ENNReal.ofReal_ne_top]
            congr 1; norm_num; ring
          calc (ENNReal.ofReal v⁻¹) ^ (-r₁ * s₁ / d) *
                volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) v⁻¹ ^ r₁ *
                ENNReal.ofReal (v⁻¹ ^ 2)
              = ((ENNReal.ofReal v⁻¹) ^ (-r₁ * s₁ / d) * ENNReal.ofReal (v⁻¹ ^ 2)) *
                  volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) v⁻¹ ^ r₁ := by ring
            _ ≤ (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) *
                  (ENNReal.ofReal (2 ^ r₁) *
                    (eHardyOp f_star v ^ r₁ +
                      ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) *
                        (ENNReal.ofReal v) ^ (r₁ * (1 - 1 / r₂)) *
                        (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ (r₁ / r₂))) := by
                rw [hv_exp]
                gcongr
                exact hpow1.trans (hadd.trans ((mul_le_mul_left htwo _).trans_eq (by
                  rw [hterm2_simp])))
            _ = ENNReal.ofReal (2 ^ r₁) *
                  ((ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ +
                    ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) *
                      ((ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) *
                        (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) ^ (r₁ / r₂))) := by
                have hv_comb : (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) *
                    (ENNReal.ofReal v) ^ (r₁ * (1 - 1 / r₂)) =
                    (ENNReal.ofReal v) ^ (r₁ * s₁ / d + r₁ * (1 - 1 / r₂) - 2) := by
                  rw [← ENNReal.rpow_add _ _
                    (ENNReal.ofReal_pos.mpr hv_pos).ne' ENNReal.ofReal_ne_top]
                  congr 1; ring
                calc _ = ENNReal.ofReal (2 ^ r₁) *
                        ((ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ +
                          ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) *
                            (((ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) *
                              (ENNReal.ofReal v) ^ (r₁ * (1 - 1 / r₂))) *
                              (∫⁻ s in Ioi (0 : ℝ),
                                min (f_star s) (f_star v) ^ r₂) ^ (r₁ / r₂))) := by
                      ring
                  _ = _ := by rw [hv_comb]
        · have hmeas_hardy : Measurable (eHardyOp f_star) :=
            Monotone.measurable fun _ _ hab ↦ by
              rw [eHardyOp_def, eHardyOp_def]
              exact lintegral_mono_set (Ioo_subset_Ioo_right hab)
          have hmeas_min :
              Measurable (fun v : ℝ ↦ ∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ r₂) :=
            Antitone.measurable fun _ _ hab ↦ lintegral_mono fun s ↦
              ENNReal.rpow_le_rpow (min_le_min_left _ (hf_anti hab)) hr₂_pos.le
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
            lintegral_const_mul _ (by fun_prop)]
      have hbrad_f := hbrad_all hf_meas hI_fin
      have htail_f := htail_all hf_anti hf_meas
      have hIq_le : I ^ (r₁ / r₂) ≤
          (ENNReal.ofReal (2 ^ (1 + r₂ * s₂ / d)) ^ (r₁ / r₂)) *
            ENNReal.ofReal (ω₀ ^ (r₁ * s₂ / d)) * W_in ^ r₁ := by
        have h1 := ENNReal.rpow_le_rpow hI_le (div_nonneg hr₁_pos.le hr₂_pos.le)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hr₁_pos.le hr₂_pos.le),
          ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hr₁_pos.le hr₂_pos.le),
          ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hω₀_pos _),
          ← Real.rpow_mul hω₀_pos.le,
          show r₂ * (r₁ / r₂) = r₁ by field_simp [hr₂_pos.ne'],
          show r₂ * s₂ / d * (r₁ / r₂) = r₁ * s₂ / d by field_simp [hr₂_pos.ne']] at h1
        exact h1
      have htot_rpow : eLpNorm (fun ξ ↦ ‖ξ‖ ^ (-s₁) • 𝓕 f ξ) (ENNReal.ofReal r₁) volume ^ r₁ ≤
          K_tot * W_in ^ r₁ := by
        calc eLpNorm (fun ξ ↦ ‖ξ‖ ^ (-s₁) • 𝓕 f ξ) (ENNReal.ofReal r₁) volume ^ r₁
            ≤ 2 * ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
                (ENNReal.ofReal (2 ^ r₁) * (C_brad * I ^ (r₁ / r₂) +
                  ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) * (C_tail * I ^ (r₁ / r₂)))) :=
              hLHS_le.trans (mul_le_mul_right (hmid_le.trans (mul_le_mul_right
                (add_le_add hbrad_f (mul_le_mul_right htail_f _)) _)) _)
          _ = 2 * (ENNReal.ofReal (2 ^ r₁) *
                (C_brad + ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) * C_tail)) *
                ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) * I ^ (r₁ / r₂) := by ring
          _ ≤ 2 * (ENNReal.ofReal (2 ^ r₁) *
                (C_brad + ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) * C_tail)) *
                ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
                ((ENNReal.ofReal (2 ^ (1 + r₂ * s₂ / d)) ^ (r₁ / r₂)) *
                  ENNReal.ofReal (ω₀ ^ (r₁ * s₂ / d)) * W_in ^ r₁) := by
              gcongr
          _ = K_tot * W_in ^ r₁ := by
              dsimp only [K_tot]
              have hω_comb : ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
                  ENNReal.ofReal (ω₀ ^ (r₁ * s₂ / d)) =
                  ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d + r₁ * s₂ / d)) := by
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hω₀_pos.le _),
                  ← Real.rpow_add hω₀_pos]
              calc _ = (2 * (ENNReal.ofReal (2 ^ r₁) *
                        (C_brad + ENNReal.ofReal (2 ^ (r₁ * (1 - 1 / r₂))) * C_tail)) *
                      ENNReal.ofReal (2 ^ (1 + r₂ * s₂ / d)) ^ (r₁ / r₂)) *
                      (ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
                        ENNReal.ofReal (ω₀ ^ (r₁ * s₂ / d))) * W_in ^ r₁ := by ring
                _ = _ := by rw [hω_comb]
      have hroot := ENNReal.rpow_le_rpow htot_rpow (one_div_nonneg.mpr hr₁_pos.le)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hr₁_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr₁_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hr₁_pos.ne', ENNReal.rpow_one] at hroot
      have hK_eq : K_tot ^ (1 / r₁) = ENNReal.ofReal c_raw :=
        (ENNReal.ofReal_toReal
          (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr₁_pos.le) hK_top)).symm
      exact hroot.trans
        (mul_le_mul_left (hK_eq.le.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _)

/-- **Symmetric conjugate-exponent Pitt inequality (`1 < m ≤ 2`)**:
for `1 ≤ d = Module.finrank ℝ E`, `1 < m ≤ 2`, `m' = m / (m - 1)`, and `0 ≤ s < d * (1 - 1 / m)`,
there exists `c > 0` such that
`‖‖ξ‖ ^ (-s) • 𝓕 f ξ‖_{L^{m'}(E)} ≤ c * ‖‖x‖ ^ s • f x‖_{L^m(E)}` for all integrable `f : E → ℂ`. -/
theorem exists_pitt_inequality_conj_const (hd : 1 ≤ Module.finrank ℝ E)
    {m s : ℝ} (hm_gt : 1 < m) (hm_le : m ≤ 2) (hs_nonneg : 0 ≤ s)
    (hs_sub : m / (m - 1) * s < (Module.finrank ℝ E : ℝ)) :
    ∃ c > 0, ∀ f : E → ℂ, Integrable f volume →
      eLpNorm (fun ξ ↦ ‖ξ‖ ^ (-s) • 𝓕 f ξ) (ENNReal.ofReal (m / (m - 1))) volume ≤
        ENNReal.ofReal c * eLpNorm (fun x ↦ ‖x‖ ^ s • f x) (ENNReal.ofReal m) volume := by
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm1 : 0 < m - 1 := sub_pos.mpr hm_gt
  have hm'_ge : m ≤ m / (m - 1) := by
    rw [le_div_iff₀ hm1]
    nlinarith
  have hscale : s = s + (Module.finrank ℝ E : ℝ) * (1 / (m / (m - 1)) + 1 / m - 1) := by
    have : 1 / (m / (m - 1)) + 1 / m - 1 = 0 := by field_simp [hm_pos.ne', hm1.ne']; ring
    rw [this, mul_zero, add_zero]
  rcases eq_or_lt_of_le hs_nonneg with rfl | hs_pos
  · exact exists_pitt_inequality_const_of_le_two hd hm_gt hm_le hm'_ge le_rfl
      (Or.inl ⟨rfl, rfl⟩) (by simpa using hs_sub) (by simpa using hs_sub) hscale
  · exact exists_pitt_inequality_const_of_le_two hd hm_gt hm_le hm'_ge hs_pos.le
      (Or.inr hs_pos) hs_sub hs_sub hscale

/-- **Non-vacuity witness on `ℝ`**: the standard Gaussian `x ↦ exp(-π x²)` is a nontrivial
Schwartz function whose Fourier transform has positive `L²` norm equal to its input `L²` norm. -/
theorem pitt_inequality_gaussian_witness :
    ∃ f : 𝓢(ℝ, ℂ),
      0 < eLpNorm (𝓕 (f : ℝ → ℂ)) 2 volume ∧
      eLpNorm (𝓕 (f : ℝ → ℂ)) 2 volume = eLpNorm (f : ℝ → ℂ) 2 volume := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  refine ⟨g, ?_, ?_⟩
  · have hplanch := g.integrable.eLpNorm_fourier_two_eq (g.memLp 2 (by norm_num) volume)
    rw [hplanch, pos_iff_ne_zero]
    intro hzero
    have hae : (g : ℝ → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num)).mp hzero
    have heq : (g : ℝ → ℂ) = 0 :=
      (g.continuous.ae_eq_iff_eq volume continuous_const).mp hae
    have h0 := congrFun heq 0
    simp [g, SchwartzMap.gaussian_apply] at h0
  · exact g.integrable.eLpNorm_fourier_two_eq (g.memLp 2 (by norm_num) volume)

/-- **Borderline sharpness witness on `ℝ`**: at the critical threshold `r₁ * s₁ = d` (`d = 1`,
`r₁ = r₂ = 2`, `s₁ = s₂ = 1 / 2`), Pitt's inequality fails on Schwartz space because
`ξ ↦ |ξ| ^ (-1/2) * exp(-π ξ²)` is not square-integrable near `0`. -/
theorem not_pitt_inequality_borderline :
    ¬ (∃ c > 0, ∀ f : 𝓢(ℝ, ℂ),
      eLpNorm (fun ξ : ℝ ↦ ‖ξ‖ ^ (-(1 / 2 : ℝ)) • 𝓕 (f : ℝ → ℂ) ξ) 2 volume ≤
        ENNReal.ofReal c * eLpNorm (fun x : ℝ ↦ ‖x‖ ^ (1 / 2 : ℝ) • (f : ℝ → ℂ) x) 2 volume) := by
  rintro ⟨c, hc, hbound⟩
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  have hfg := hbound g
  have hrhs_lt : eLpNorm (fun x : ℝ ↦ ‖x‖ ^ (1 / 2 : ℝ) • (g : ℝ → ℂ) x) 2 volume < ⊤ := by
    have hmul : MemLp (fun x : ℝ ↦ ‖x‖ ^ (1 / 2 : ℝ) • (g : ℝ → ℂ) x) 2 volume := by
      have h0 : MemLp (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖) 2 volume :=
        (g.memLp 2 (by norm_num) volume).norm
      have h1 : MemLp
          (fun x : ℝ ↦ ‖((SchwartzMap.smulLeftCLM ℂ Complex.ofRealCLM g) : ℝ → ℂ) x‖)
          2 volume :=
        ((SchwartzMap.smulLeftCLM ℂ Complex.ofRealCLM g).memLp 2 (by norm_num) volume).norm
      refine (h0.add h1).mono'
        (((measurable_norm.pow_const (1 / 2 : ℝ)).smul
          g.continuous.measurable).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [SchwartzMap.smulLeftCLM_apply_apply Complex.ofRealCLM.hasTemperateGrowth,
        Complex.ofRealCLM_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases hx1 : ‖x‖ ≤ 1
      · have hle : ‖x‖ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hx1 (by norm_num)
        nlinarith [norm_nonneg ((g : ℝ → ℂ) x), norm_nonneg x]
      · push Not at hx1
        have hle : ‖x‖ ^ (1 / 2 : ℝ) ≤ ‖x‖ :=
          Real.rpow_le_self_of_one_le hx1.le (by norm_num)
        nlinarith [norm_nonneg ((g : ℝ → ℂ) x), norm_nonneg x]
    exact hmul.eLpNorm_lt_top
  have hlhs_top :
      eLpNorm (fun ξ : ℝ ↦ ‖ξ‖ ^ (-(1 / 2 : ℝ)) • 𝓕 (g : ℝ → ℂ) ξ) 2 volume = ⊤ := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℝ ↦ ‖ξ‖ ^ (-(1 / 2 : ℝ)) • 𝓕 (g : ℝ → ℂ) ξ) volume :=
      ((measurable_norm.pow_const (-(1 / 2 : ℝ))).smul
        g.integrable.continuous_fourier.measurable).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
      ENNReal.toReal_ofNat, ENNReal.rpow_eq_top_iff]
    refine Or.inr ⟨?_, by norm_num⟩
    have hfourier_g : ∀ ξ : ℝ, 𝓕 (g : ℝ → ℂ) ξ = Complex.exp (-Real.pi * (ξ : ℂ) ^ 2) := by
      intro ξ
      have h1 := fourier_gaussian_innerProductSpace (V := ℝ) (b := (Real.pi : ℂ))
        (by simpa using Real.pi_pos) ξ
      have hpi : ((Real.pi : ℂ) / (Real.pi : ℂ)) ^ (Module.finrank ℝ ℝ / 2 : ℂ) = 1 := by
        rw [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow]
      rw [hpi, one_mul] at h1
      convert h1 using 2
      · ext x; simp [g, SchwartzMap.gaussian_apply]
      · simp only [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
        push_cast; ring
    have hlow : ∫⁻ ξ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (-2 * Real.pi)) * ENNReal.ofReal (ξ ^ (-1 : ℝ)) ≤
        ∫⁻ ξ : ℝ, ‖‖ξ‖ ^ (-(1 / 2 : ℝ)) • 𝓕 (g : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
      refine (setLIntegral_mono' measurableSet_Ioo fun ξ hξ ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hξpos : 0 < ξ := hξ.1
      have hξle1 : ξ ≤ 1 := hξ.2.le
      rw [hfourier_g ξ, eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg _) _) 2,
        ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
        Real.norm_eq_abs, abs_of_pos hξpos,
        show -(1 / 2 : ℝ) * 2 = -1 by norm_num, mul_comm]
      refine mul_le_mul_right ?_ _
      rw [← ofReal_norm, Complex.norm_exp, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (Real.exp_nonneg _) 2,
        ← Real.rpow_two, ← Real.exp_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hre : (-Real.pi * (ξ : ℂ) ^ 2).re = -Real.pi * ξ ^ 2 := by simp [sq]
      rw [hre]
      refine Real.exp_le_exp.mpr ?_
      have hsq : ξ ^ 2 ≤ 1 := by nlinarith
      have hpi_sq : Real.pi * ξ ^ 2 ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le hsq
      linarith
    have hdiv : ∫⁻ ξ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (-2 * Real.pi)) * ENNReal.ofReal (ξ ^ (-1 : ℝ)) = ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.mul_eq_top]
      refine Or.inl ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ?_⟩
      refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
      set ε : ℝ := 1 / (b.toReal + 1)
      have hε_pos : 0 < ε := by positivity
      have hb_lt : b < ENNReal.ofReal (1 ^ (-1 + ε + 1) / (-1 + ε + 1)) := by
        have heq : 1 ^ (-1 + ε + 1) / (-1 + ε + 1) = b.toReal + 1 := by
          rw [Real.one_rpow, show -1 + ε + 1 = ε by ring, one_div_div, div_one]
        rw [heq, ← ENNReal.ofReal_toReal hb.ne_top]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        linarith [ENNReal.toReal_nonneg (a := b),
          ENNReal.toReal_ofReal (show 0 ≤ b.toReal by positivity)]
      refine hb_lt.trans_le ?_
      rw [← TauCeti.lintegral_ofReal_rpow_Ioo (s := -1 + ε) (by linarith) zero_le_one]
      refine setLIntegral_mono' measurableSet_Ioo fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_
      exact Real.rpow_le_rpow_of_exponent_ge hξ.1 hξ.2.le (by linarith)
    exact top_le_iff.mp (hdiv ▸ hlow)
  rw [hlhs_top] at hfg
  exact not_lt_of_ge hfg (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrhs_lt)

end PittTheorem

end MeasureTheory

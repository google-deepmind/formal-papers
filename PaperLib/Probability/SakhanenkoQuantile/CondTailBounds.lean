/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SakhanenkoQuantile.CondCenterBounds

import PaperLib.Probability.Concentration.KmtCondDev
import PaperLib.Probability.Concentration.KmtQuantileCoupling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tail Relative Bounds and Quantile Inversion for Conditional Kernels

This module proves two-sided relative Gaussian tail bounds and moderate-deviation quantile
inversion bounds on `2 * √vs < d` for nonnegative probability densities satisfying a local
Gaussian exponential sandwich and exponential outer-tail decay.

## Main declarations

* `ProbabilityTheory.gaussianQ_ge_two_thirds_vs_div_d_mul_phi`: Mills' ratio lower bound for
  scaled Gaussian tails `gaussianQ (d / √vs)` on `2 * √vs < d`.
* `ProbabilityTheory.exp_neg_gamma_Bsq_le_mul_gaussianQ`: absorbs exponential outer-tail terms
  `exp (-γ * Bsq)` into `(24 * √(γ / 2) / γ / √Bsq) * gaussianQ (d / √vs)`.
* `ProbabilityTheory.integral_pow3_exp_neg_Ioi_le`, `ProbabilityTheory.condTail_rem_int_le`:
  gamma/cubic remainder integral bounds for tail exponential linearization.
* `ProbabilityTheory.condTail_rel_bounds`: two-sided relative tail comparison
  `exp (-CT * (...)) * gaussianQ (d / √vs) ≤ ∫_{Ioi d} g ≤ exp (CT * (...)) * gaussianQ (d / √vs)`.
* `ProbabilityTheory.condDev_tail_of_rel_bounds`: moderate-deviation quantile-coupling inequality
  from two-sided relative Gaussian tail bounds.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section TailBounds

/-- Mills' ratio lower bound for scaled Gaussian tails `gaussianQ (d / √vs)` on `2 * √vs < d`. -/
theorem gaussianQ_ge_two_thirds_vs_div_d_mul_phi {vs d : ℝ} (hvs : 0 < vs)
    (hd : 2 * Real.sqrt vs < d) :
    (2 / 3) * (vs / d) * ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs)))) ≤
      gaussianQ (d / Real.sqrt vs) := by
  have hsvs : 0 < Real.sqrt vs := Real.sqrt_pos.mpr hvs
  have hd_pos : 0 < d := by linarith
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set u : ℝ := d / Real.sqrt vs
  have hu_pos : 0 < u := div_pos hd_pos hsvs
  have hQ : gaussianQ u = Real.exp (-(u ^ 2 / 2)) * (millsRatio u / Real.sqrt (2 * Real.pi)) := by
    have h1 := exp_mul_gaussianQ_eq_millsRatio_div u
    have h2 : Real.exp (-(u ^ 2 / 2)) * (Real.exp (u ^ 2 / 2) * gaussianQ u) = gaussianQ u := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [← h1, h2]
  have hm : (2 / 3) * (1 / u) ≤ millsRatio u := by
    have h1 := inv_add_one_le_millsRatio hu_pos.le
    have hu_gt2 : 2 < u := (lt_div_iff₀ hsvs).mpr hd
    have h2 : (2 / 3) * (1 / u) ≤ 1 / (u + 1) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact h2.trans h1
  have hu2 : u ^ 2 / 2 = d ^ 2 / (2 * vs) := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt hvs.le]; ring
  have hpref : (2 / 3) * (vs / d) * (Real.sqrt (2 * Real.pi * vs))⁻¹ =
      (2 / 3) * (1 / u) / Real.sqrt (2 * Real.pi) := by
    have hsq : Real.sqrt (2 * Real.pi * vs) = Real.sqrt (2 * Real.pi) * Real.sqrt vs :=
      Real.sqrt_mul (by positivity) vs
    have hvs_eq : vs = Real.sqrt vs * Real.sqrt vs := (Real.mul_self_sqrt hvs.le).symm
    dsimp only [u]; rw [hsq, mul_inv]; nth_rw 1 [hvs_eq]
    field_simp [hd_pos.ne', hsvs.ne', hpi_pos.ne']
  rw [hQ, hu2]
  calc (2 / 3) * (vs / d) * ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs))))
      = ((2 / 3) * (1 / u) / Real.sqrt (2 * Real.pi)) * Real.exp (-(d ^ 2 / (2 * vs))) := by
        rw [← mul_assoc, hpref]
    _ = Real.exp (-(d ^ 2 / (2 * vs))) * ((2 / 3) * (1 / u) / Real.sqrt (2 * Real.pi)) := by ring
    _ ≤ Real.exp (-(d ^ 2 / (2 * vs))) * (millsRatio u / Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hpi_pos.le) (Real.exp_pos _).le

/-- Compares `exp (-γ * Bsq)` against `gaussianQ (d / √vs)` in the moderate-deviation regime. -/
theorem exp_neg_gamma_Bsq_le_mul_gaussianQ {B₀sq Bsq vs γ d : ℝ}
    (hB₀sq : 0 < B₀sq) (hBsq : 0 < Bsq)
    (hvs_lo : (1 / 2 : ℝ) * B₀sq ≤ vs) (hvs_hi : vs ≤ 2 * B₀sq)
    (hγ : 0 < γ) (hd_lo : 2 * Real.sqrt vs < d)
    (hd_hi : d ≤ Real.sqrt (γ / 2) * Real.sqrt Bsq * Real.sqrt B₀sq) :
    Real.exp (-γ * Bsq) ≤
      (24 * Real.sqrt (γ / 2) / γ / Real.sqrt Bsq) * gaussianQ (d / Real.sqrt vs) := by
  set B := Real.sqrt Bsq
  set B₀ := Real.sqrt B₀sq
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq
  have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr hB₀sq
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq.le
  have hB₀_sq : B₀ ^ 2 = B₀sq := Real.sq_sqrt hB₀sq.le
  have hvs_pos : 0 < vs := by linarith
  have hd_pos : 0 < d := by linarith [Real.sqrt_pos.mpr hvs_pos]
  have hQ_lo := gaussianQ_ge_two_thirds_vs_div_d_mul_phi hvs_pos hd_lo
  have hsqrt_v : Real.sqrt (2 * Real.pi * vs) ≤ 4 * B₀ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hpi := Real.pi_lt_four
    nlinarith [hvs_hi, hB₀_sq]
  have hpref : (12 * Real.sqrt (γ / 2) * B)⁻¹ ≤
      (2 / 3) * (vs / d) * (Real.sqrt (2 * Real.pi * vs))⁻¹ := by
    have h1 : B₀ / (2 * Real.sqrt (γ / 2) * B) ≤ vs / d := by
      have hden_pos : 0 < 2 * Real.sqrt (γ / 2) * B := by positivity
      rw [div_le_div_iff₀ hden_pos hd_pos]
      calc B₀ * d ≤ B₀ * (Real.sqrt (γ / 2) * B * B₀) := mul_le_mul_of_nonneg_left hd_hi hB₀_pos.le
        _ = (2 * Real.sqrt (γ / 2) * B) * ((1 / 2 : ℝ) * B₀sq) := by rw [← hB₀_sq]; ring
        _ ≤ (2 * Real.sqrt (γ / 2) * B) * vs := mul_le_mul_of_nonneg_left hvs_lo hden_pos.le
        _ = vs * (2 * Real.sqrt (γ / 2) * B) := by ring
    have h2 : (4 * B₀)⁻¹ ≤ (Real.sqrt (2 * Real.pi * vs))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_v
    calc (12 * Real.sqrt (γ / 2) * B)⁻¹
        = (2 / 3) * (B₀ / (2 * Real.sqrt (γ / 2) * B)) * (4 * B₀)⁻¹ := by
          field_simp [hB₀_pos.ne', (Real.sqrt_pos.mpr (half_pos hγ)).ne', hB_pos.ne']; ring
      _ ≤ (2 / 3) * (vs / d) * (Real.sqrt (2 * Real.pi * vs))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
  have hexp_ge : Real.exp (-(γ / 2 * Bsq)) ≤ Real.exp (-(d ^ 2 / (2 * vs))) := by
    refine Real.exp_le_exp.mpr ?_
    have hd2 : d ^ 2 ≤ (γ / 2) * Bsq * B₀sq := by
      have h1 := pow_le_pow_left₀ hd_pos.le hd_hi 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (half_pos hγ).le, hB_sq, hB₀_sq] at h1; exact h1
    rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
    calc d ^ 2 ≤ (γ / 2) * Bsq * B₀sq := hd2
      _ = (γ / 2 * Bsq) * B₀sq := by ring
      _ ≤ (γ / 2 * Bsq) * (2 * vs) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hQ_half : Real.exp (-(γ / 2 * Bsq)) ≤
      (12 * Real.sqrt (γ / 2) * B) * gaussianQ (d / Real.sqrt vs) := by
    have h1 := (mul_le_mul hpref hexp_ge (Real.exp_pos _).le (by positivity)).trans (by
      simpa only [mul_assoc] using hQ_lo)
    rw [inv_mul_le_iff₀ (by positivity)] at h1; exact h1
  have hinv_half : Real.exp (-(γ / 2 * Bsq)) ≤ 2 / (γ * Bsq) := by
    have h1 := exp_neg_le_inv_of_pos (by positivity : 0 < γ / 2 * Bsq)
    refine h1.trans_eq ?_; ring
  have hsplit : Real.exp (-γ * Bsq) = Real.exp (-(γ / 2 * Bsq)) * Real.exp (-(γ / 2 * Bsq)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  calc Real.exp (-(γ / 2 * Bsq)) * Real.exp (-(γ / 2 * Bsq))
      ≤ (2 / (γ * Bsq)) * ((12 * Real.sqrt (γ / 2) * B) * gaussianQ (d / Real.sqrt vs)) :=
        mul_le_mul hinv_half hQ_half (Real.exp_pos _).le (by positivity)
    _ = (24 * Real.sqrt (γ / 2) / γ / B) * gaussianQ (d / Real.sqrt vs) := by
        rw [← hB_sq]; field_simp [hγ.ne', hB_pos.ne']; ring

/-- Elementary gamma integral upper bound `∫_{0}^∞ r^3 e^{-a r} dr ≤ 96 / a^4` for `0 < a`. -/
theorem integral_pow3_exp_neg_Ioi_le {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ 3 * Real.exp (-a * r) ≤ 96 / a ^ 4 := by
  have ha2 : 0 < a / 2 := by positivity
  have hdom : IntegrableOn (fun r : ℝ ↦ (48 / a ^ 3) * Real.exp (-(a / 2) * r)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul _
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      r ^ 3 * Real.exp (-a * r) ≤ (48 / a ^ 3) * Real.exp (-(a / 2) * r) := fun r hr ↦ by
    have hr0 : 0 ≤ r := le_of_lt hr
    have hu : 0 ≤ a * r / 2 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hpow : (a * r / 2) ^ 3 / 6 ≤ Real.exp (a * r / 2) := by
      have h1 : 0 ≤ a * r / 2 := hu
      have h2 : 0 ≤ (a * r / 2) ^ 2 / 2 := by positivity
      norm_num at hsum; linarith
    have hr3 : r ^ 3 ≤ (48 / a ^ 3) * Real.exp (a * r / 2) := by
      have h1 : (a * r / 2) ^ 3 / 6 = r ^ 3 / (48 / a ^ 3) := by field_simp [ha.ne']; ring
      rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < 48 / a ^ 3)] at hpow; linarith
    have hexp_eq : Real.exp (a * r / 2) * Real.exp (-a * r) = Real.exp (-(a / 2) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc r ^ 3 * Real.exp (-a * r)
        ≤ (48 / a ^ 3) * Real.exp (a * r / 2) * Real.exp (-a * r) :=
          mul_le_mul_of_nonneg_right hr3 (Real.exp_pos _).le
      _ = (48 / a ^ 3) * (Real.exp (a * r / 2) * Real.exp (-a * r)) := by ring
      _ = (48 / a ^ 3) * Real.exp (-(a / 2) * r) := by rw [hexp_eq]
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ 3 * Real.exp (-a * r)) (Ioi 0) :=
    hdom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by
      have hr0 : 0 ≤ r := le_of_lt hr
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 3) (Real.exp_pos _).le)]
      exact hpt r hr)
  have hbase : ∫ r in Ioi (0 : ℝ), Real.exp (-(a / 2) * r) = 2 / a := by
    have h1 := integral_mul_exp_neg_Ioi ha2
    rw [integral_const_mul] at h1; field_simp [ha.ne'] at h1 ⊢; linarith
  calc ∫ r in Ioi (0 : ℝ), r ^ 3 * Real.exp (-a * r)
      ≤ ∫ r in Ioi (0 : ℝ), (48 / a ^ 3) * Real.exp (-(a / 2) * r) :=
        setIntegral_mono_on hint hdom measurableSet_Ioi hpt
    _ = (48 / a ^ 3) * ∫ r in Ioi (0 : ℝ), Real.exp (-(a / 2) * r) := integral_const_mul _ _
    _ = (48 / a ^ 3) * (2 / a) := by rw [hbase]
    _ = 96 / a ^ 4 := by field_simp [ha.ne']; ring

/-- Linearized cubic tail remainder bound integrated over `(d, c₂ * B * B₀]`. -/
theorem condTail_rem_int_le {B₀sq Bsq vs c₂ CE d : ℝ}
    (hB₀sq : 0 < B₀sq) (hBsq : 0 < Bsq) (hCE : 0 ≤ CE) (hvs_pos : 0 < vs)
    (hvs_hi : vs ≤ 2 * B₀sq) (hd_lo : 2 * Real.sqrt vs < d) :
    ∫ r in Ioc d (c₂ * Real.sqrt Bsq * Real.sqrt B₀sq),
        (4 * CE * (r - d) ^ 3 / (Real.sqrt Bsq * (Real.sqrt B₀sq) ^ 3)) *
          (((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs)))) *
            Real.exp (-(d / vs) * (r - d))) ≤
      (216 * CE / Real.sqrt Bsq) * gaussianQ (d / Real.sqrt vs) := by
  set B := Real.sqrt Bsq
  set B₀ := Real.sqrt B₀sq
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq
  have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr hB₀sq
  have hB₀_sq : B₀ ^ 2 = B₀sq := Real.sq_sqrt hB₀sq.le
  have hd_pos : 0 < d := by linarith [Real.sqrt_pos.mpr hvs_pos]
  set φd := (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs)))
  set Q := gaussianQ (d / Real.sqrt vs)
  have hQ_phi : (vs / d) * φd ≤ (3 / 2) * Q := by
    have h1 := gaussianQ_ge_two_thirds_vs_div_d_mul_phi hvs_pos hd_lo
    dsimp only [Q, φd] at h1 ⊢; linarith
  have hshift : ∫ r in Ioc d (c₂ * B * B₀),
      (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) * (φd * Real.exp (-(d / vs) * (r - d))) =
      ∫ w in Ioc 0 (c₂ * B * B₀ - d),
        (4 * CE * w ^ 3 / (B * B₀ ^ 3)) * (φd * Real.exp (-(d / vs) * w)) := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_add_right_eq_self (fun r : ℝ ↦ (Ioc d (c₂ * B * B₀)).indicator
        (fun x ↦ (4 * CE * (x - d) ^ 3 / (B * B₀ ^ 3)) *
          (φd * Real.exp (-(d / vs) * (x - d)))) r) d]
    congr 1; ext w
    by_cases hw : w ∈ Ioc 0 (c₂ * B * B₀ - d)
    · have hwd : w + d ∈ Ioc d (c₂ * B * B₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hwd, add_sub_cancel_right]
    · have hwd : w + d ∉ Ioc d (c₂ * B * B₀) := fun h ↦ hw ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hwd]
  rw [hshift]
  have hint_w : IntegrableOn (fun w : ℝ ↦ w ^ 3 * Real.exp (-(d / vs) * w)) (Ioi 0) := by
    have ha : 0 < d / vs := div_pos hd_pos hvs_pos
    have hdom : IntegrableOn
        (fun w : ℝ ↦ (48 / (d / vs) ^ 3) * Real.exp (-(d / vs / 2) * w)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(d / vs / 2) < 0) 0).const_mul _
    refine hdom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ ?_)
    have hw0 : 0 < w := hw
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw0.le 3) (Real.exp_pos _).le)]
    have hu : 0 ≤ (d / vs) * w / 2 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hpow : ((d / vs) * w / 2) ^ 3 / 6 ≤ Real.exp ((d / vs) * w / 2) := by
      have h1 : 0 ≤ (d / vs) * w / 2 := hu
      have h2 : 0 ≤ ((d / vs) * w / 2) ^ 2 / 2 := by positivity
      norm_num at hsum; linarith
    have hw3 : w ^ 3 ≤ (48 / (d / vs) ^ 3) * Real.exp ((d / vs) * w / 2) := by
      have h1 : ((d / vs) * w / 2) ^ 3 / 6 = w ^ 3 / (48 / (d / vs) ^ 3) := by
        field_simp [ha.ne']; ring
      rw [h1, div_le_iff₀ (by positivity)] at hpow; linarith
    have hexp : Real.exp ((d / vs) * w / 2) * Real.exp (-(d / vs) * w) =
        Real.exp (-(d / vs / 2) * w) := by rw [← Real.exp_add]; congr 1; ring
    calc w ^ 3 * Real.exp (-(d / vs) * w)
        ≤ (48 / (d / vs) ^ 3) * Real.exp ((d / vs) * w / 2) * Real.exp (-(d / vs) * w) :=
          mul_le_mul_of_nonneg_right hw3 (Real.exp_pos _).le
      _ = (48 / (d / vs) ^ 3) * (Real.exp ((d / vs) * w / 2) * Real.exp (-(d / vs) * w)) := by ring
      _ = (48 / (d / vs) ^ 3) * Real.exp (-(d / vs / 2) * w) := by rw [hexp]
  have hfactor : ∀ w : ℝ, (4 * CE * w ^ 3 / (B * B₀ ^ 3)) * (φd * Real.exp (-(d / vs) * w)) =
      (4 * CE / (B * B₀ ^ 3) * φd) * (w ^ 3 * Real.exp (-(d / vs) * w)) := fun w ↦ by ring
  simp_rw [hfactor]; rw [integral_const_mul]
  have hsub : ∫ w in Ioc 0 (c₂ * B * B₀ - d), w ^ 3 * Real.exp (-(d / vs) * w) ≤
      ∫ w in Ioi (0 : ℝ), w ^ 3 * Real.exp (-(d / vs) * w) :=
    setIntegral_mono_set hint_w ((ae_restrict_mem measurableSet_Ioi).mono fun w (hw : 0 < w) ↦
      mul_nonneg (pow_nonneg hw.le 3) (Real.exp_pos _).le)
      (Eventually.of_forall fun w hw ↦ hw.1)
  have hIoi := integral_pow3_exp_neg_Ioi_le (div_pos hd_pos hvs_pos)
  have hvsd3 : (vs / d) ^ 3 ≤ (3 / 8 : ℝ) * B₀ ^ 3 := by
    have h1 : vs / d ≤ Real.sqrt vs / 2 := by
      rw [div_le_div_iff₀ hd_pos (by norm_num)]
      have hsq : Real.sqrt vs * Real.sqrt vs = vs := Real.mul_self_sqrt hvs_pos.le
      nlinarith [Real.sqrt_nonneg vs]
    have h2 : (vs / d) ^ 3 ≤ (Real.sqrt vs / 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have h3 : vs * Real.sqrt vs ≤ 3 * B₀ ^ 3 := by
      have hsq : Real.sqrt vs ≤ 3 / 2 * B₀ := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      calc vs * Real.sqrt vs ≤ (2 * B₀sq) * (3 / 2 * B₀) :=
            mul_le_mul hvs_hi hsq (Real.sqrt_nonneg _) (by positivity)
        _ = 3 * (B₀sq * B₀) := by ring
        _ = 3 * B₀ ^ 3 := by rw [← hB₀_sq]; ring
    have h4 : (Real.sqrt vs / 2) ^ 3 = (vs * Real.sqrt vs) / 8 := by
      rw [div_pow, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt hvs_pos.le]
      norm_num
    linarith
  have h4eq : 96 / (d / vs) ^ 4 = 96 * (vs / d) ^ 3 * (vs / d) := by
    field_simp [hd_pos.ne', hvs_pos.ne']
  calc (4 * CE / (B * B₀ ^ 3) * φd) *
          ∫ w in Ioc 0 (c₂ * B * B₀ - d), w ^ 3 * Real.exp (-(d / vs) * w)
      ≤ (4 * CE / (B * B₀ ^ 3) * φd) * (96 / (d / vs) ^ 4) :=
        mul_le_mul_of_nonneg_left (hsub.trans hIoi) (by dsimp only [φd]; positivity)
    _ = (384 * CE / (B * B₀ ^ 3)) * (vs / d) ^ 3 * ((vs / d) * φd) := by rw [h4eq]; ring
    _ ≤ (384 * CE / (B * B₀ ^ 3)) * ((3 / 8 : ℝ) * B₀ ^ 3) * ((3 / 2 : ℝ) * Q) := by
        have h1 := mul_le_mul_of_nonneg_left hvsd3 (by positivity : 0 ≤ 384 * CE / (B * B₀ ^ 3))
        exact mul_le_mul h1 hQ_phi (by dsimp only [φd]; positivity) (by positivity)
    _ = (216 * CE / B) * Q := by field_simp [hB_pos.ne', hB₀_pos.ne']; ring

/-- Two-sided relative Gaussian tail comparison on `2 * √vs < d ≤ √(γ / 2) * √Bsq * √B₀sq`
for any nonnegative probability density satisfying a local Gaussian sandwich and outer exponential
tail decay. -/
theorem condTail_rel_bounds {B₀sq Bsq vs c₂ η CE CF Cout γ d : ℝ}
    (hB₀sq : 0 < B₀sq) (hBsq : 0 < Bsq) (h1B : 1 ≤ Real.sqrt Bsq)
    (hvs_lo : (1 / 2 : ℝ) * B₀sq ≤ vs) (hvs_hi : vs ≤ 2 * B₀sq)
    (hc₂ : 0 < c₂) (hCE : 0 < CE) (hCF : 0 ≤ CF) (hCout : 0 ≤ Cout)
    (hCE_c2 : 16 * CE * c₂ ≤ 1) (hγ_pos : 0 < γ) (hγ_c2 : γ ≤ c₂ ^ 2 / 4) (hγ_η : γ ≤ η)
    (hd_lo : 2 * Real.sqrt vs < d)
    (hd_hi : d ≤ Real.sqrt (γ / 2) * Real.sqrt Bsq * Real.sqrt B₀sq)
    (hB_tail : 2 * (216 * CE + 48 * Real.sqrt (γ / 2) / γ) ≤ Real.sqrt Bsq)
    {g : ℝ → ℝ} (hg_int : Integrable g volume) (hg_nn : ∀ r : ℝ, 0 ≤ g r)
    (hsand : ∀ r ∈ Ioc d (c₂ * Real.sqrt Bsq * Real.sqrt B₀sq),
      ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
          Real.exp (-(CF / Real.sqrt Bsq +
            CE * r ^ 3 / (Real.sqrt Bsq * (Real.sqrt B₀sq) ^ 3))) ≤ g r ∧
      g r ≤ ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
          Real.exp (CF / Real.sqrt Bsq +
            CE * r ^ 3 / (Real.sqrt Bsq * (Real.sqrt B₀sq) ^ 3)))
    (hout : ∫ r in Ioi (c₂ * Real.sqrt Bsq * Real.sqrt B₀sq), g r ≤
      (Cout / Real.sqrt Bsq) * Real.exp (-η * Bsq)) :
    let CT := CF + 4 * CE + 2 * (216 * CE + 48 * Real.sqrt (γ / 2) / γ) +
      24 * Cout * Real.sqrt (γ / 2) / γ
    Real.exp (-CT * (1 / Real.sqrt Bsq + d ^ 3 / (Real.sqrt Bsq * (Real.sqrt B₀sq) ^ 3))) *
        gaussianQ (d / Real.sqrt vs) ≤
      ∫ r in Ioi d, g r ∧
    ∫ r in Ioi d, g r ≤
      Real.exp (CT * (1 / Real.sqrt Bsq + d ^ 3 / (Real.sqrt Bsq * (Real.sqrt B₀sq) ^ 3))) *
        gaussianQ (d / Real.sqrt vs) := by
  intro CT
  set B := Real.sqrt Bsq
  set B₀ := Real.sqrt B₀sq
  set A_rem := 216 * CE + 48 * Real.sqrt (γ / 2) / γ
  set A_out := 24 * Cout * Real.sqrt (γ / 2) / γ
  have hCT_def : CT = CF + 4 * CE + 2 * A_rem + A_out := rfl
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq
  have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr hB₀sq
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq.le
  have hB₀_sq : B₀ ^ 2 = B₀sq := Real.sq_sqrt hB₀sq.le
  have hvs_pos : 0 < vs := by linarith only [hB₀sq, hvs_lo]
  have hd_pos : 0 < d := by linarith only [Real.sqrt_pos.mpr hvs_pos, hd_lo]
  have hd_le_c2 : d ≤ c₂ * B * B₀ := by
    have hsq : Real.sqrt (γ / 2) ≤ c₂ / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hγ_c2]⟩
    calc d ≤ Real.sqrt (γ / 2) * B * B₀ := hd_hi
      _ ≤ (c₂ / 2) * B * B₀ := by gcongr
      _ ≤ c₂ * B * B₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hc₂]) hB_pos.le)
            hB₀_pos.le
  set φ : ℝ → ℝ := fun r ↦ (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))
  have hφ_nn : ∀ r : ℝ, 0 ≤ φ r := fun r ↦ by dsimp only [φ]; positivity
  have hφ_int : Integrable φ volume := integrable_gaussian_scaled hvs_pos
  set Q : ℝ := gaussianQ (d / Real.sqrt vs)
  have hQ_eq : ∫ r in Ioi d, φ r = Q := integral_gaussian_scaled_Ioi hvs_pos d
  have hQ_pos : 0 < Q := by
    have h1 := gaussianQ_ge_two_thirds_vs_div_d_mul_phi hvs_pos hd_lo
    have h2 : 0 < (2 / 3) * (vs / d) * φ d := by dsimp only [φ]; positivity
    exact h2.trans_le h1
  have hexp_Q : Real.exp (-γ * Bsq) ≤ (24 * Real.sqrt (γ / 2) / γ / B) * Q :=
    exp_neg_gamma_Bsq_le_mul_gaussianQ hB₀sq hBsq hvs_lo hvs_hi hγ_pos hd_lo hd_hi
  have hsplit_g : ∫ r in Ioi d, g r =
      (∫ r in Ioc d (c₂ * B * B₀), g r) + ∫ r in Ioi (c₂ * B * B₀), g r := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hg_int.integrableOn hg_int.integrableOn, Ioc_union_Ioi_eq_Ioi hd_le_c2]
  have hsplit_φ : Q = (∫ r in Ioc d (c₂ * B * B₀), φ r) + ∫ r in Ioi (c₂ * B * B₀), φ r := by
    rw [← hQ_eq, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hφ_int.integrableOn hφ_int.integrableOn, Ioc_union_Ioi_eq_Ioi hd_le_c2]
  have hrem_int := condTail_rem_int_le hB₀sq hBsq hCE.le hvs_pos hvs_hi hd_lo (c₂ := c₂)
  have hr3_le : ∀ r : ℝ, d ≤ r → r ^ 3 ≤ 4 * d ^ 3 + 4 * (r - d) ^ 3 := fun r hr ↦ by
    have hid : 4 * (d ^ 3 + (r - d) ^ 3) - r ^ 3 = 3 * (d + (r - d)) * (d - (r - d)) ^ 2 := by
      ring
    have hnn : 0 ≤ 3 * (d + (r - d)) * (d - (r - d)) ^ 2 := by
      have : 0 ≤ r - d := sub_nonneg.mpr hr
      positivity
    linarith only [hid, hnn]
  have hφ_shift : ∀ r : ℝ, φ r =
      φ d * Real.exp (-(d / vs) * (r - d)) * Real.exp (-((r - d) ^ 2 / (2 * vs))) := fun r ↦ by
    dsimp only [φ]
    rw [mul_assoc _ (Real.exp _), mul_assoc _ (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    congr 2; field_simp [hvs_pos.ne']; ring
  have h4CE_r : ∀ r ∈ Ioc d (c₂ * B * B₀),
      4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3) ≤ (r - d) ^ 2 / (2 * vs) := fun r hr ↦ by
    have hw_nn : 0 ≤ r - d := sub_nonneg.mpr hr.1.le
    have hw_le : r - d ≤ c₂ * B * B₀ := by linarith only [hr.2, hd_pos]
    have hid : 4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3) =
        (4 * CE * c₂) * ((r - d) / (c₂ * B * B₀)) * ((r - d) ^ 2 / B₀sq) := by
      rw [← hB₀_sq]; field_simp [hc₂.ne', hB_pos.ne', hB₀_pos.ne']
    have h1 : 4 * CE * c₂ ≤ 1 / 4 := by linarith only [hCE_c2]
    have h2 : (r - d) / (c₂ * B * B₀) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hw_le
    have h12 : (4 * CE * c₂) * ((r - d) / (c₂ * B * B₀)) ≤ 1 / 4 := by
      nlinarith only [show 0 ≤ 4 * CE * c₂ by positivity,
        show 0 ≤ (r - d) / (c₂ * B * B₀) by positivity, h1, h2]
    have h3 : (1 / 4 : ℝ) * ((r - d) ^ 2 / B₀sq) ≤ (r - d) ^ 2 / (2 * vs) := by
      rw [show (1 / 4 : ℝ) * ((r - d) ^ 2 / B₀sq) = (r - d) ^ 2 / (4 * B₀sq) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [sq_nonneg (r - d), hvs_hi]
    rw [hid]; exact (mul_le_mul_of_nonneg_right h12 (by positivity)).trans h3
  have hint_shift_rem : IntegrableOn
      (fun r : ℝ ↦ (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) *
        (φ d * Real.exp (-(d / vs) * (r - d)))) (Ioc d (c₂ * B * B₀)) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hout_φ : ∫ r in Ioi (c₂ * B * B₀), φ r ≤ (48 * Real.sqrt (γ / 2) / γ / B) * Q := by
    rw [integral_gaussian_scaled_Ioi hvs_pos]
    have h1 := gaussianQ_le_two_mul_exp (by positivity : 0 ≤ c₂ * B * B₀ / Real.sqrt vs)
    have hsq : (c₂ * B * B₀ / Real.sqrt vs) ^ 2 / 2 = c₂ ^ 2 * Bsq * B₀sq / (2 * vs) := by
      rw [div_pow, mul_pow, mul_pow, hB_sq, hB₀_sq, Real.sq_sqrt hvs_pos.le]; ring
    rw [hsq] at h1
    have hge : γ * Bsq ≤ c₂ ^ 2 * Bsq * B₀sq / (2 * vs) := by
      rw [le_div_iff₀ (by positivity)]
      calc γ * Bsq * (2 * vs) ≤ (c₂ ^ 2 / 4) * Bsq * (4 * B₀sq) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hγ_c2 hBsq.le) (by linarith only [hvs_hi])
              (by positivity) (by positivity)
        _ = c₂ ^ 2 * Bsq * B₀sq := by ring
    have h2 : 2 * Real.exp (-(c₂ ^ 2 * Bsq * B₀sq / (2 * vs))) ≤ 2 * Real.exp (-γ * Bsq) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hge])) (by norm_num)
    calc gaussianQ (c₂ * B * B₀ / Real.sqrt vs)
        ≤ 2 * Real.exp (-γ * Bsq) := h1.trans h2
      _ ≤ 2 * ((24 * Real.sqrt (γ / 2) / γ / B) * Q) :=
          mul_le_mul_of_nonneg_left hexp_Q (by norm_num)
      _ = (48 * Real.sqrt (γ / 2) / γ / B) * Q := by ring
  constructor
  · have hpt_lo : ∀ r ∈ Ioc d (c₂ * B * B₀),
        Real.exp (-(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3))) *
          (φ r - (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) *
            (φ d * Real.exp (-(d / vs) * (r - d)))) ≤ g r := fun r hr ↦ by
      have hlo := (hsand r hr).1
      have hexp_ge : Real.exp (-(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3))) *
          Real.exp (-(4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3))) ≤
          Real.exp (-(CF / B + CE * r ^ 3 / (B * B₀ ^ 3))) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left (hr3_le r hr.1.le)
          (by positivity : 0 ≤ CE / (B * B₀ ^ 3))
        have h1 : CE / (B * B₀ ^ 3) * r ^ 3 = CE * r ^ 3 / (B * B₀ ^ 3) := by ring
        have h2 : CE / (B * B₀ ^ 3) * (4 * d ^ 3 + 4 * (r - d) ^ 3) =
            4 * CE * d ^ 3 / (B * B₀ ^ 3) + 4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3) := by ring
        linarith only [hmul, h1, h2]
      have h1m : 1 - 4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3) ≤
          Real.exp (-(4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3))) := by
        linarith only [Real.add_one_le_exp (-(4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)))]
      have hφ_le : φ r ≤ φ d * Real.exp (-(d / vs) * (r - d)) := by
        rw [hφ_shift r]
        have hle1 : Real.exp (-((r - d) ^ 2 / (2 * vs))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        exact (mul_le_mul_of_nonneg_left hle1
          (mul_nonneg (hφ_nn d) (Real.exp_pos _).le)).trans (by rw [mul_one])
      have hinner : φ r - (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) *
            (φ d * Real.exp (-(d / vs) * (r - d))) ≤
          φ r * Real.exp (-(4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3))) := by
        have hr_sub_nn : 0 ≤ r - d := sub_nonneg.mpr hr.1.le
        have ha : φ r * (1 - 4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) ≤
            φ r * Real.exp (-(4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3))) :=
          mul_le_mul_of_nonneg_left h1m (hφ_nn r)
        have hb : (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) * φ r ≤
            (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) * (φ d * Real.exp (-(d / vs) * (r - d))) :=
          mul_le_mul_of_nonneg_left hφ_le (by positivity)
        linarith only [ha, hb]
      calc Real.exp (-(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3))) *
              (φ r - (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) *
                (φ d * Real.exp (-(d / vs) * (r - d))))
          ≤ Real.exp (-(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3))) *
              (φ r * Real.exp (-(4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)))) :=
            mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
        _ = φ r * (Real.exp (-(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3))) *
              Real.exp (-(4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)))) := by ring
        _ ≤ φ r * Real.exp (-(CF / B + CE * r ^ 3 / (B * B₀ ^ 3))) :=
            mul_le_mul_of_nonneg_left hexp_ge (hφ_nn r)
        _ ≤ g r := hlo
    have hsub_g : ∫ r in Ioc d (c₂ * B * B₀), g r ≤ ∫ r in Ioi d, g r :=
      setIntegral_mono_set hg_int.integrableOn (ae_of_all _ hg_nn)
        (Eventually.of_forall fun r h ↦ h.1)
    have hmono := setIntegral_mono_on
      ((hφ_int.integrableOn.sub hint_shift_rem).const_mul _) hg_int.integrableOn
      measurableSet_Ioc hpt_lo
    rw [integral_const_mul] at hmono
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub hφ_int.integrableOn hint_shift_rem] at hmono
    have hφ_in : Q * (1 - (48 * Real.sqrt (γ / 2) / γ) / B) ≤
        ∫ r in Ioc d (c₂ * B * B₀), φ r := by
      have hid : Q * (1 - (48 * Real.sqrt (γ / 2) / γ) / B) =
          Q - (48 * Real.sqrt (γ / 2) / γ / B) * Q := by ring
      linarith only [hsplit_φ, hout_φ, hid]
    have hbrack : (1 - A_rem / B) * Q ≤
        (∫ r in Ioc d (c₂ * B * B₀), φ r) -
          ∫ r in Ioc d (c₂ * B * B₀),
            (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) * (φ d * Real.exp (-(d / vs) * (r - d))) := by
      have hid : Q * (1 - (48 * Real.sqrt (γ / 2) / γ) / B) - (216 * CE / B) * Q =
          (1 - A_rem / B) * Q := by dsimp only [A_rem]; ring
      linarith only [hφ_in, hrem_int, hid]
    have htail_le : A_rem / B ≤ 1 / 2 := by
      rw [div_le_iff₀ hB_pos]; dsimp only [A_rem, B]; linarith only [hB_tail]
    have hexp_1m : Real.exp (-2 * (A_rem / B)) ≤ 1 - A_rem / B :=
      exp_neg_two_mul_le_one_sub (by dsimp only [A_rem]; positivity) htail_le
    have harg_le : -CT * (1 / B + d ^ 3 / (B * B₀ ^ 3)) ≤
        -(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) + -2 * (A_rem / B) := by
      have hnn0 : 0 ≤ 4 * CE / B := by positivity
      have hnn1 : 0 ≤ A_out / B := by dsimp only [A_out]; positivity
      have hnn2 : 0 ≤ (CF + 2 * A_rem + A_out) * (d ^ 3 / (B * B₀ ^ 3)) := by
        dsimp only [A_rem, A_out]; positivity
      have hid : -CT * (1 / B + d ^ 3 / (B * B₀ ^ 3)) =
          (-(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) + -2 * (A_rem / B)) -
            (4 * CE / B + A_out / B + (CF + 2 * A_rem + A_out) * (d ^ 3 / (B * B₀ ^ 3))) := by
        rw [hCT_def]; ring
      rw [hid]
      exact sub_le_self _ (add_nonneg (add_nonneg hnn0 hnn1) hnn2)
    calc Real.exp (-CT * (1 / B + d ^ 3 / (B * B₀ ^ 3))) * Q
        ≤ Real.exp (-(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3))) *
            Real.exp (-2 * (A_rem / B)) * Q := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg_le) hQ_pos.le
      _ ≤ Real.exp (-(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3))) * ((1 - A_rem / B) * Q) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_1m hQ_pos.le)
            (Real.exp_pos _).le
      _ ≤ Real.exp (-(CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3))) *
            ((∫ r in Ioc d (c₂ * B * B₀), φ r) -
              ∫ r in Ioc d (c₂ * B * B₀),
                (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) *
                  (φ d * Real.exp (-(d / vs) * (r - d)))) :=
          mul_le_mul_of_nonneg_left hbrack (Real.exp_pos _).le
      _ ≤ ∫ r in Ioc d (c₂ * B * B₀), g r := hmono
      _ ≤ ∫ r in Ioi d, g r := hsub_g
  · have hpt_hi : ∀ r ∈ Ioc d (c₂ * B * B₀),
        g r ≤ Real.exp (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) *
            (φ r + (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) *
              (φ d * Real.exp (-(d / vs) * (r - d)))) := fun r hr ↦ by
      have hhi := (hsand r hr).2
      set r3 := 4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)
      have hr3_nn : 0 ≤ r3 := by
        have : 0 ≤ r - d := sub_nonneg.mpr hr.1.le
        dsimp only [r3]; positivity
      have hexp_le : Real.exp (CF / B + CE * r ^ 3 / (B * B₀ ^ 3)) ≤
          Real.exp (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) * Real.exp r3 := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left (hr3_le r hr.1.le)
          (by positivity : 0 ≤ CE / (B * B₀ ^ 3))
        linarith [show CE / (B * B₀ ^ 3) * r ^ 3 = CE * r ^ 3 / (B * B₀ ^ 3) by ring,
          show CE / (B * B₀ ^ 3) * (4 * d ^ 3 + 4 * (r - d) ^ 3) =
            4 * CE * d ^ 3 / (B * B₀ ^ 3) + r3 by dsimp only [r3]; ring]
      have hexp_r3 : Real.exp r3 ≤ 1 + r3 * Real.exp r3 := by
        have h1 : Real.exp r3 - 1 ≤ r3 * Real.exp r3 := by
          have := abs_sub_le_of_exp_sandwich (A := 1) (y := Real.exp r3) (e := r3)
            (by norm_num) hr3_nn
            (by rw [one_mul]; exact Real.exp_le_exp.mpr (neg_le_self hr3_nn)) (by rw [one_mul])
          rw [one_mul, abs_of_nonneg (by linarith only [Real.one_le_exp hr3_nn])] at this
          exact this
        linarith only [h1]
      have hφ_exp : φ r * Real.exp r3 ≤ φ d * Real.exp (-(d / vs) * (r - d)) := by
        rw [hφ_shift r, mul_assoc, ← Real.exp_add]
        have hle1 : Real.exp (-((r - d) ^ 2 / (2 * vs)) + r3) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [h4CE_r r hr])
        exact (mul_le_mul_of_nonneg_left hle1
          (mul_nonneg (hφ_nn d) (Real.exp_pos _).le)).trans (by rw [mul_one])
      have hinner : φ r * Real.exp r3 ≤ φ r + r3 * (φ d * Real.exp (-(d / vs) * (r - d))) := calc
        φ r * Real.exp r3 ≤ φ r * (1 + r3 * Real.exp r3) :=
          mul_le_mul_of_nonneg_left hexp_r3 (hφ_nn r)
        _ = φ r + r3 * (φ r * Real.exp r3) := by ring
        _ ≤ φ r + r3 * (φ d * Real.exp (-(d / vs) * (r - d))) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hφ_exp hr3_nn)
      calc g r ≤ φ r * Real.exp (CF / B + CE * r ^ 3 / (B * B₀ ^ 3)) := hhi
        _ ≤ φ r * (Real.exp (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) * Real.exp r3) :=
            mul_le_mul_of_nonneg_left hexp_le (hφ_nn r)
        _ = Real.exp (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) * (φ r * Real.exp r3) := by ring
        _ ≤ Real.exp (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) *
              (φ r + r3 * (φ d * Real.exp (-(d / vs) * (r - d)))) :=
            mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
    have hmono := setIntegral_mono_on hg_int.integrableOn
      ((hφ_int.integrableOn.add hint_shift_rem).const_mul _) measurableSet_Ioc hpt_hi
    rw [integral_const_mul] at hmono
    simp only [Pi.add_apply] at hmono
    rw [integral_add hφ_int.integrableOn hint_shift_rem] at hmono
    have hφ_sub : ∫ r in Ioc d (c₂ * B * B₀), φ r ≤ Q := by
      rw [← hQ_eq]
      exact setIntegral_mono_set hφ_int.integrableOn (ae_of_all _ hφ_nn)
        (Eventually.of_forall fun r h ↦ h.1)
    have hin_hi : ∫ r in Ioc d (c₂ * B * B₀), g r ≤
        Real.exp (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) * (1 + 216 * CE / B) * Q := by
      have hsum : (∫ r in Ioc d (c₂ * B * B₀), φ r) +
          ∫ r in Ioc d (c₂ * B * B₀),
            (4 * CE * (r - d) ^ 3 / (B * B₀ ^ 3)) * (φ d * Real.exp (-(d / vs) * (r - d))) ≤
          (1 + 216 * CE / B) * Q := by linarith only [hφ_sub, hrem_int]
      calc ∫ r in Ioc d (c₂ * B * B₀), g r
          ≤ Real.exp (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) * ((1 + 216 * CE / B) * Q) :=
            hmono.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)
        _ = Real.exp (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) * (1 + 216 * CE / B) * Q := by ring
    have hout_hi : ∫ r in Ioi (c₂ * B * B₀), g r ≤ (A_out / B) * Q := by
      have hη_exp : Real.exp (-η * Bsq) ≤ Real.exp (-γ * Bsq) :=
        Real.exp_le_exp.mpr (by
          rw [neg_mul, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_right hγ_η hBsq.le))
      have hCB : Cout / B ≤ Cout := div_le_self hCout h1B
      calc ∫ r in Ioi (c₂ * B * B₀), g r
          ≤ (Cout / B) * Real.exp (-η * Bsq) := hout
        _ ≤ Cout * Real.exp (-γ * Bsq) :=
            mul_le_mul hCB hη_exp (Real.exp_pos _).le hCout
        _ ≤ Cout * ((24 * Real.sqrt (γ / 2) / γ / B) * Q) :=
            mul_le_mul_of_nonneg_left hexp_Q hCout
        _ = (A_out / B) * Q := by dsimp only [A_out]; ring
    set E1 : ℝ := Real.exp (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) * Real.exp (216 * CE / B)
    have hE1_ge1 : 1 ≤ E1 := by
      dsimp only [E1]; rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)
    have hin_E1 : ∫ r in Ioc d (c₂ * B * B₀), g r ≤ E1 * Q := by
      refine hin_hi.trans ?_
      have h1 : 1 + 216 * CE / B ≤ Real.exp (216 * CE / B) := by
        linarith only [Real.add_one_le_exp (216 * CE / B)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hQ_pos.le
    rw [hsplit_g]
    calc (∫ r in Ioc d (c₂ * B * B₀), g r) + ∫ r in Ioi (c₂ * B * B₀), g r
        ≤ E1 * Q + (A_out / B) * Q := add_le_add hin_E1 hout_hi
      _ ≤ E1 * (1 + A_out / B) * Q := by
          have h1 : A_out / B ≤ E1 * (A_out / B) :=
            le_mul_of_one_le_left (by dsimp only [A_out]; positivity) hE1_ge1
          nlinarith only [h1, hQ_pos]
      _ ≤ E1 * Real.exp (A_out / B) * Q := by
          have h1 : 1 + A_out / B ≤ Real.exp (A_out / B) := by
            linarith only [Real.add_one_le_exp (A_out / B)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by dsimp only [E1]; positivity)) hQ_pos.le
      _ ≤ Real.exp (CT * (1 / B + d ^ 3 / (B * B₀ ^ 3))) * Q := by
          dsimp only [E1]; rw [← Real.exp_add, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQ_pos.le
          have hnn0 : 0 ≤ 4 * CE / B := by positivity
          have hnn1 : 0 ≤ (216 * CE + 96 * Real.sqrt (γ / 2) / γ) / B := by positivity
          have hnn2 : 0 ≤ (CF + 2 * A_rem + A_out) * (d ^ 3 / (B * B₀ ^ 3)) := by
            dsimp only [A_rem, A_out]; positivity
          have hid : CT * (1 / B + d ^ 3 / (B * B₀ ^ 3)) =
              (CF / B + 4 * CE * d ^ 3 / (B * B₀ ^ 3)) + 216 * CE / B + A_out / B +
                (4 * CE / B + (216 * CE + 96 * Real.sqrt (γ / 2) / γ) / B +
                (CF + 2 * A_rem + A_out) * (d ^ 3 / (B * B₀ ^ 3))) := by
            rw [hCT_def]; dsimp only [A_rem]; ring
          rw [hid]
          exact le_add_of_nonneg_right (add_nonneg (add_nonneg hnn0 hnn1) hnn2)

/-- Quantile-coupling deviation bound in the moderate-deviation tail `2 * √vs < d` from a
two-sided relative Gaussian tail bound. -/
theorem condDev_tail_of_rel_bounds {B₀sq Bsq vs CT d q_tgt : ℝ}
    (hB₀sq : 0 < B₀sq) (hBsq : 0 < Bsq)
    (hvs_lo : (1 / 2 : ℝ) * B₀sq ≤ vs) (hvs_hi : vs ≤ 2 * B₀sq)
    (hCT_pos : 0 < CT)
    (hB_D : 4 * (8 * CT) ≤ Real.sqrt Bsq)
    (hd_lo : 2 * Real.sqrt vs < d)
    (hd_hi : d ≤ (1 / (4 * (8 * CT))) * Real.sqrt Bsq * Real.sqrt B₀sq)
    {p : ℝ} (hp : p = gaussianQ (q_tgt / Real.sqrt B₀sq))
    (hrel : Real.exp (-CT * (1 / Real.sqrt Bsq + d ^ 3 / (Real.sqrt Bsq * (Real.sqrt B₀sq) ^ 3))) *
          gaussianQ (d / Real.sqrt vs) ≤ p ∧
      p ≤ Real.exp (CT * (1 / Real.sqrt Bsq + d ^ 3 / (Real.sqrt Bsq * (Real.sqrt B₀sq) ^ 3))) *
          gaussianQ (d / Real.sqrt vs)) :
    |q_tgt - d / Real.sqrt (vs / B₀sq)| ≤
      (8 * CT) * (Real.sqrt B₀sq / Real.sqrt Bsq) * (1 + d ^ 2 / B₀sq) := by
  set B := Real.sqrt Bsq
  set B₀ := Real.sqrt B₀sq
  set a := vs / B₀sq
  set y := d / Real.sqrt a
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq
  have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr hB₀sq
  have hB₀_sq : B₀ ^ 2 = B₀sq := Real.sq_sqrt hB₀sq.le
  have hvs_pos : 0 < vs := by linarith
  have ha_pos : 0 < a := by positivity
  have hsqrt_a_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsqrt_a_le : Real.sqrt a ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by dsimp only [a]; rw [div_le_iff₀ hB₀sq]; linarith⟩
  have hd_pos : 0 < d := by linarith [Real.sqrt_pos.mpr hvs_pos]
  have hd_gt_B₀ : B₀ < d := by
    have h1 : B₀sq < 2 * B₀sq := by linarith
    have h2 : B₀ ^ 2 < (2 * Real.sqrt vs) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hvs_pos.le, hB₀_sq]; linarith
    have h3 : B₀ < 2 * Real.sqrt vs := by nlinarith [hB₀_pos, Real.sqrt_nonneg vs]
    exact h3.trans hd_lo
  have hy_div : y / B₀ = d / Real.sqrt vs := by
    dsimp only [y, a, B₀]
    rw [Real.sqrt_div hvs_pos.le B₀sq, div_div_eq_mul_div, mul_comm, div_div]
    field_simp [hB₀_pos.ne', (Real.sqrt_pos.mpr hvs_pos).ne']
  set Q := gaussianQ (d / Real.sqrt vs)
  have hQ_pos : 0 < Q := by
    have h1 := gaussianQ_ge_two_thirds_vs_div_d_mul_phi hvs_pos hd_lo
    have h2 : 0 < (2 / 3) * (vs / d) *
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs)))) := by positivity
    exact h2.trans_le h1
  set D := 8 * CT
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set δ := D * (B₀ / B) * (1 + d ^ 2 / B₀sq)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_half_d : δ ≤ d / 2 := by
    have h1 : D * (B₀ / B) ≤ d / 4 := by
      have hdb : 4 * D ≤ B := hB_D
      calc D * (B₀ / B) = (4 * D / B) * (B₀ / 4) := by ring
        _ ≤ 1 * (B₀ / 4) := mul_le_mul_of_nonneg_right ((div_le_one hB_pos).mpr hdb) (by positivity)
        _ = B₀ / 4 := one_mul _
        _ ≤ d / 4 := by linarith
    have h2 : D * (B₀ / B) * (d ^ 2 / B₀sq) ≤ d / 4 := by
      calc D * (B₀ / B) * (d ^ 2 / B₀sq) = d * (D * d / (B * B₀)) := by
            rw [← hB₀_sq]; field_simp [hB₀_pos.ne', hB_pos.ne']
        _ ≤ d * (1 / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h := mul_le_mul_of_nonneg_left hd_hi (by positivity : 0 ≤ 4 * D)
            nlinarith [show 4 * D * (1 / (4 * D) * B * B₀) = B * B₀ by field_simp [hD_pos.ne']]
        _ = d / 4 := by ring
    dsimp only [δ]; linarith
  have hy_ge_half_d : d / 2 ≤ y := by
    dsimp only [y]; rw [div_le_div_iff₀ (by norm_num) hsqrt_a_pos]; nlinarith
  have hrate_gt : CT * (1 / B + d ^ 3 / (B * B₀ ^ 3)) < δ * d / (4 * B₀sq) := by
    have hid : δ * d / (4 * B₀sq) = 2 * CT * (d / (B * B₀) + d ^ 3 / (B * B₀ ^ 3)) := by
      dsimp only [δ, D]; rw [← hB₀_sq]; field_simp [hB_pos.ne', hB₀_pos.ne']; ring
    rw [hid]
    have h1 : 1 / B < d / (B * B₀) := by
      rw [div_lt_div_iff₀ hB_pos (by positivity)]
      calc 1 * (B * B₀) = B * B₀ := one_mul _
        _ < B * d := mul_lt_mul_of_pos_left hd_gt_B₀ hB_pos
        _ = d * B := mul_comm _ _
    have h1' : 0 < 1 / B := by positivity
    have h2 : 0 ≤ d ^ 3 / (B * B₀ ^ 3) := by positivity
    nlinarith [hCT_pos, h1, h1', h2]
  have hexp_drop_hi : gaussianQ ((y + δ) / B₀) ≤ Real.exp (-(δ * d / (4 * B₀sq))) * Q := by
    have hvw : y / B₀ ≤ (y + δ) / B₀ := div_le_div_of_nonneg_right (by linarith) hB₀_pos.le
    have h1 := gaussianQ_le_exp_mul_gaussianQ hvw
    rw [hy_div] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQ_pos.le)
    have hprod : -((y + δ) / B₀ - d / Real.sqrt vs) * ((y + δ) / B₀ + d / Real.sqrt vs) / 2 =
        -(δ * (2 * y + δ) / (2 * B₀sq)) := by
      rw [← hy_div]; field_simp [hB₀_pos.ne']; rw [hB₀_sq]; ring
    rw [hprod]
    have hge : δ * d / (4 * B₀sq) ≤ δ * (2 * y + δ) / (2 * B₀sq) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ_pos hB₀sq, show d / 2 ≤ 2 * y + δ by linarith]
    linarith
  have hexp_drop_lo : Q ≤ Real.exp (-(δ * d / (4 * B₀sq))) * gaussianQ ((y - δ) / B₀) := by
    have hvw : (y - δ) / B₀ ≤ y / B₀ := div_le_div_of_nonneg_right (by linarith) hB₀_pos.le
    have h1 := gaussianQ_le_exp_mul_gaussianQ hvw
    rw [hy_div] at h1
    have hQlo_nn : 0 ≤ gaussianQ ((y - δ) / B₀) := by
      have hq := integral_gaussian_scaled_Ioi (by norm_num : (0 : ℝ) < 1) ((y - δ) / B₀)
      rw [Real.sqrt_one, div_one] at hq; rw [← hq]
      exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQlo_nn)
    have hprod : -(d / Real.sqrt vs - (y - δ) / B₀) * (d / Real.sqrt vs + (y - δ) / B₀) / 2 =
        -(δ * (2 * y - δ) / (2 * B₀sq)) := by
      rw [← hy_div]; field_simp [hB₀_pos.ne']; rw [hB₀_sq]; ring
    rw [hprod]
    have hge : δ * d / (4 * B₀sq) ≤ δ * (2 * y - δ) / (2 * B₀sq) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ_pos hB₀sq, show d / 2 ≤ 2 * y - δ by linarith]
    linarith
  have hQ_hi : gaussianQ ((y + δ) / B₀) < gaussianQ (q_tgt / B₀) := by
    rw [← hp]
    have hexp_lt : Real.exp (-(δ * d / (4 * B₀sq))) <
        Real.exp (-CT * (1 / B + d ^ 3 / (B * B₀ ^ 3))) := Real.exp_lt_exp.mpr (by linarith)
    exact hexp_drop_hi.trans_lt ((mul_lt_mul_of_pos_right hexp_lt hQ_pos).trans_le hrel.1)
  have hQ_lo : gaussianQ (q_tgt / B₀) < gaussianQ ((y - δ) / B₀) := by
    rw [← hp]
    have h1 : Real.exp (CT * (1 / B + d ^ 3 / (B * B₀ ^ 3))) * Q <
        Real.exp (δ * d / (4 * B₀sq)) * Q :=
      mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hrate_gt) hQ_pos
    have h2 : Real.exp (δ * d / (4 * B₀sq)) * Q ≤ gaussianQ ((y - δ) / B₀) := by
      have hm := mul_le_mul_of_nonneg_left hexp_drop_lo (Real.exp_pos (δ * d / (4 * B₀sq))).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
    exact hrel.2.trans_lt (h1.trans_le h2)
  have hanti : Antitone gaussianQ := fun a b hab ↦ by
    simp only [gaussianQ_eq_one_sub_cdf]
    exact sub_le_sub_left ((cdf (gaussianReal 0 1)).mono hab) 1
  have hq_hi : q_tgt < y + δ := by
    by_contra hle
    exact absurd (hanti (div_le_div_of_nonneg_right (not_lt.mp hle) hB₀_pos.le)) hQ_hi.not_ge
  have hq_lo : y - δ < q_tgt := by
    by_contra hle
    exact absurd (hanti (div_le_div_of_nonneg_right (not_lt.mp hle) hB₀_pos.le)) hQ_lo.not_ge
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TailBounds

end ProbabilityTheory

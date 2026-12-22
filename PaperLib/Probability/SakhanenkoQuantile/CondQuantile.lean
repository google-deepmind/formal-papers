/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SakhanenkoQuantile.CondDensityApprox

import PaperLib.Probability.SakhanenkoQuantile.CondCenterBounds
import PaperLib.Probability.SakhanenkoQuantile.CondTailBounds
import TauCeti.Probability.Quantile

/-!
# Conditional Quantile Coupling Deviation Inequality

This module establishes the Sakhanenko two-sum conditional quantile coupling deviation inequality on
the moderate-deviation window for `ProbabilityTheory.smoothCondKernel` and
`ProbabilityTheory.condQuantileMap` applied to two independent smooth Sakhanenko sums
`(finsetSumLaw μ₁, finsetSumLaw μ₂)`.

## Main declarations

* `ProbabilityTheory.sakhanenko_condQuantile_cdf_eq_dev_le`: general-scale conditional CDF-inversion
  deviation bound whenever `cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) t = cdf (gaussianReal 0 B₀sq) v₀`
  on `|s|, |t| ≤ c₂ * lam * Bsq` and `c₃ ≤ lam * B`.
* `ProbabilityTheory.sakhanenko_condQuantile_dev_le`: Sakhanenko conditional quantile inequality for
  both `condQuantileMap (smoothCondKernel ν₁ ν₂ α₁ α₂) B₀sq.toNNReal s v₀` and the corresponding
  upper quantile `(smoothCondKernel ν₁ ν₂ α₁ α₂ s).upperQuantile (cdf (gaussianReal 0 B₀sq) v₀)`.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Sakhanenko Conditional Quantile Inequality -/

section Helpers

private lemma condQuantile_hy_shift {B₀sq Bsq B B₀ vs t₀ s t : ℝ}
    (hB₀sq_pos : 0 < B₀sq) (hBsq_pos : 0 < Bsq) (hB_pos : 0 < B) (hB₀_pos : 0 < B₀)
    (hB_sq : B ^ 2 = Bsq) (hB₀_sq : B₀ ^ 2 = B₀sq)
    (h2B_le : 2 * B ≤ B₀) (h4Bsq : 4 * Bsq ≤ B₀sq)
    (hvs_lo : (1 / 2 : ℝ) * B₀sq ≤ vs) (hvs_sub : |vs - B₀sq| ≤ 200 * |s|)
    (ht₀_bd : |t₀| ≤ 100 * s ^ 2 * B / B₀ ^ 3) :
    |(t - t₀) / Real.sqrt (vs / B₀sq) - t| ≤
      39 * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) := by
  set a := vs / B₀sq
  have ha_pos : 0 < a := div_pos (by linarith only [hB₀sq_pos, hvs_lo]) hB₀sq_pos
  have ha_lo : 1 / 2 ≤ a := by dsimp only [a]; rw [le_div_iff₀ hB₀sq_pos]; linarith only [hvs_lo]
  have hsqrt_a_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsqrt_a_ge : (1 / 2 : ℝ) ≤ Real.sqrt a :=
    Real.le_sqrt_of_sq_le (by linarith only [ha_lo])
  have hden_ge1 : 1 ≤ Real.sqrt a * (1 + Real.sqrt a) := by
    have h1 : Real.sqrt a * (1 + Real.sqrt a) = Real.sqrt a + a := by
      rw [mul_add, mul_one, Real.mul_self_sqrt ha_pos.le]
    linarith only [h1, ha_lo, hsqrt_a_ge]
  have hid' : (t - t₀) / Real.sqrt a - t =
      t * ((1 - a) / (Real.sqrt a * (1 + Real.sqrt a))) - t₀ / Real.sqrt a := by
    have hne1 : Real.sqrt a ≠ 0 := hsqrt_a_pos.ne'
    have hne2 : 1 + Real.sqrt a ≠ 0 := by positivity
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
    field_simp [hne1, hne2]
    linear_combination -t * hsq
  have h1a : |(1 - a) / (Real.sqrt a * (1 + Real.sqrt a))| ≤ 200 * |s| / B₀sq := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.sqrt a * (1 + Real.sqrt a))]
    calc |1 - a| / (Real.sqrt a * (1 + Real.sqrt a))
        ≤ |1 - a| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden_ge1
      _ = |a - 1| := by rw [div_one, abs_sub_comm]
      _ = |vs - B₀sq| / B₀sq := by
          dsimp only [a]
          rw [show vs / B₀sq - 1 = (vs - B₀sq) / B₀sq by field_simp [hB₀sq_pos.ne'],
            abs_div, abs_of_pos hB₀sq_pos]
      _ ≤ 200 * |s| / B₀sq := div_le_div_of_nonneg_right hvs_sub hB₀sq_pos.le
  have hterm1 : |t * ((1 - a) / (Real.sqrt a * (1 + Real.sqrt a)))| ≤
      25 * (B₀ / B) * (t ^ 2 / Bsq + s ^ 2 / Bsq) := by
    have h2st : 2 * |s| * |t| ≤ t ^ 2 + s ^ 2 := by
      rw [← sq_abs s, ← sq_abs t]; nlinarith only [sq_nonneg (|s| - |t|)]
    have h2B : 1 ≤ B₀ / B := (one_le_div hB_pos).mpr (by linarith only [h2B_le, hB_pos])
    have hts_nn : 0 ≤ t ^ 2 / Bsq + s ^ 2 / Bsq := by positivity
    rw [abs_mul]
    calc |t| * |(1 - a) / (Real.sqrt a * (1 + Real.sqrt a))|
        ≤ |t| * (200 * |s| / B₀sq) := mul_le_mul_of_nonneg_left h1a (abs_nonneg t)
      _ = 100 * (2 * |s| * |t|) / B₀sq := by ring
      _ ≤ 100 * (t ^ 2 + s ^ 2) / (4 * Bsq) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) h4Bsq
      _ = 25 * (t ^ 2 / Bsq + s ^ 2 / Bsq) := by ring
      _ ≤ 25 * (B₀ / B) * (t ^ 2 / Bsq + s ^ 2 / Bsq) := by nlinarith only [h2B, hts_nn]
  have hterm2 : |t₀ / Real.sqrt a| ≤ 14 * (B₀ / B) * (s ^ 2 / Bsq) := by
    have ht₀_7 : |t₀| ≤ 7 * (B₀ / B) * (s ^ 2 / Bsq) := by
      have hB₀4 : 16 * Bsq ^ 2 ≤ B₀ ^ 4 := by
        have h1 : B₀ ^ 4 = B₀sq ^ 2 := by rw [← hB₀_sq]; ring
        rw [h1]; nlinarith only [h4Bsq, hBsq_pos]
      calc |t₀| ≤ 100 * s ^ 2 * B / B₀ ^ 3 := ht₀_bd
        _ = 100 * (Bsq ^ 2 / B₀ ^ 4) * (B₀ / B) * (s ^ 2 / Bsq) := by
            rw [← hB_sq]; field_simp [hB_pos.ne', hB₀_pos.ne']
        _ ≤ 100 * (Bsq ^ 2 / (16 * Bsq ^ 2)) * (B₀ / B) * (s ^ 2 / Bsq) := by
            gcongr
        _ = (25 / 4) * (B₀ / B) * (s ^ 2 / Bsq) := by field_simp [hBsq_pos.ne']; ring
        _ ≤ 7 * (B₀ / B) * (s ^ 2 / Bsq) := by
            have hnn : 0 ≤ (B₀ / B) * (s ^ 2 / Bsq) := by positivity
            linarith only [hnn]
    rw [abs_div, abs_of_pos hsqrt_a_pos]
    calc |t₀| / Real.sqrt a ≤ |t₀| / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (abs_nonneg t₀) (by norm_num) hsqrt_a_ge
      _ = 2 * |t₀| := by ring
      _ ≤ 2 * (7 * (B₀ / B) * (s ^ 2 / Bsq)) := by linarith only [ht₀_7]
      _ = 14 * (B₀ / B) * (s ^ 2 / Bsq) := by ring
  rw [hid']
  calc |t * ((1 - a) / (Real.sqrt a * (1 + Real.sqrt a))) - t₀ / Real.sqrt a|
      ≤ |t * ((1 - a) / (Real.sqrt a * (1 + Real.sqrt a)))| + |t₀ / Real.sqrt a| := abs_sub _ _
    _ ≤ 25 * (B₀ / B) * (t ^ 2 / Bsq + s ^ 2 / Bsq) + 14 * (B₀ / B) * (s ^ 2 / Bsq) :=
        add_le_add hterm1 hterm2
    _ ≤ 39 * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) := by
        have hnn1 : 0 ≤ (B₀ / B) := by positivity
        have hnn2 : 0 ≤ (B₀ / B) * (t ^ 2 / Bsq) := by positivity
        have hnn3 : 0 ≤ (B₀ / B) * (s ^ 2 / Bsq) := by positivity
        linarith only [hnn1, hnn2, hnn3]

private lemma integral_Iic_add_left (f : ℝ → ℝ) (t₀ d₀ : ℝ) :
    (∫ r in Iic d₀, f (t₀ + r)) = ∫ x in Iic (t₀ + d₀), f x := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self
      (fun r : ℝ ↦ (Iic d₀).indicator (fun w ↦ f (t₀ + w)) r) (-t₀)]
  congr 1; ext x
  by_cases hx : x ≤ t₀ + d₀
  · have hx₁ : x ∈ Iic (t₀ + d₀) := hx
    have hx₂ : x + -t₀ ∈ Iic d₀ := by simp only [mem_Iic]; linarith only [hx]
    rw [Set.indicator_of_mem hx₂, Set.indicator_of_mem hx₁, show t₀ + (x + -t₀) = x by ring]
  · have hx₁ : x ∉ Iic (t₀ + d₀) := hx
    have hx₂ : x + -t₀ ∉ Iic d₀ := by simp only [mem_Iic]; exact fun h ↦ hx (by linarith only [h])
    rw [Set.indicator_of_notMem hx₂, Set.indicator_of_notMem hx₁]

private lemma integral_Ioi_add_left (f : ℝ → ℝ) (t₀ d₀ : ℝ) :
    (∫ r in Ioi d₀, f (t₀ + r)) = ∫ x in Ioi (t₀ + d₀), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self
      (fun r : ℝ ↦ (Ioi d₀).indicator (fun w ↦ f (t₀ + w)) r) (-t₀)]
  congr 1; ext x
  by_cases hx : t₀ + d₀ < x
  · have hx₁ : x ∈ Ioi (t₀ + d₀) := hx
    have hx₂ : x + -t₀ ∈ Ioi d₀ := by simp only [mem_Ioi]; linarith only [hx]
    rw [Set.indicator_of_mem hx₂, Set.indicator_of_mem hx₁, show t₀ + (x + -t₀) = x by ring]
  · have hx₁ : x ∉ Ioi (t₀ + d₀) := hx
    have hx₂ : x + -t₀ ∉ Ioi d₀ := by simp only [mem_Ioi]; exact fun h ↦ hx (by linarith only [h])
    rw [Set.indicator_of_notMem hx₂, Set.indicator_of_notMem hx₁]

private lemma integral_Iio_add_left (f : ℝ → ℝ) (t₀ d₀ : ℝ) :
    (∫ r in Iio d₀, f (t₀ + r)) = ∫ x in Iio (t₀ + d₀), f x := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio,
    ← integral_add_right_eq_self
      (fun r : ℝ ↦ (Iio d₀).indicator (fun w ↦ f (t₀ + w)) r) (-t₀)]
  congr 1; ext x
  by_cases hx : x < t₀ + d₀
  · have hx₁ : x ∈ Iio (t₀ + d₀) := hx
    have hx₂ : x + -t₀ ∈ Iio d₀ := by simp only [mem_Iio]; linarith only [hx]
    rw [Set.indicator_of_mem hx₂, Set.indicator_of_mem hx₁, show t₀ + (x + -t₀) = x by ring]
  · have hx₁ : x ∉ Iio (t₀ + d₀) := hx
    have hx₂ : x + -t₀ ∉ Iio d₀ := by simp only [mem_Iio]; exact fun h ↦ hx (by linarith only [h])
    rw [Set.indicator_of_notMem hx₂, Set.indicator_of_notMem hx₁]

private lemma integral_Ioi_sub_left (f : ℝ → ℝ) (t₀ d₀ : ℝ) :
    (∫ r in Ioi d₀, f (t₀ - r)) = ∫ x in Iio (t₀ - d₀), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
    ← integral_sub_left_eq_self
      (fun r : ℝ ↦ (Ioi d₀).indicator (fun w ↦ f (t₀ - w)) r) volume t₀]
  congr 1; ext x
  by_cases hx : x < t₀ - d₀
  · have hx₁ : x ∈ Iio (t₀ - d₀) := hx
    have hx₂ : t₀ - x ∈ Ioi d₀ := by simp only [mem_Ioi]; linarith only [hx]
    rw [Set.indicator_of_mem hx₂, Set.indicator_of_mem hx₁, sub_sub_cancel]
  · have hx₁ : x ∉ Iio (t₀ - d₀) := hx
    have hx₂ : t₀ - x ∉ Ioi d₀ := by simp only [mem_Ioi]; exact fun h ↦ hx (by linarith only [h])
    rw [Set.indicator_of_notMem hx₂, Set.indicator_of_notMem hx₁]

end Helpers

section MainTheorem

private lemma sakhanenko_condQuantile_cdf_eq_dev_le_one {mu : ℝ} (hmu : 0 < mu) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ} {μ₂ : Fin n₂ → Measure ℝ},
        IsSmoothSakhanenkoSum μ₁ 1 mu → IsSmoothSakhanenkoSum μ₂ 1 mu →
        let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
        let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
        let Bsq := B₁sq * B₂sq / B₀sq; let B := Real.sqrt Bsq; let B₀ := Real.sqrt B₀sq
        let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq)
        c₃ ≤ B →
        ∀ {s t v₀ : ℝ},
          |s| ≤ c₂ * Bsq → |t| ≤ c₂ * Bsq →
          cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) t = cdf (gaussianReal 0 B₀sq.toNNReal) v₀ →
          |t - v₀| ≤ c₁ * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) := by
  obtain ⟨c₀, c₂, η, CE, CF, Cout, C₃, hc₀, hc₂, hη, hCE, hCF, hCout, h1C₃, hCE_c2, hsnd⟩ :=
    sakhanenko_smoothCondDensity_sandwich hmu
  set γ : ℝ := min (c₂ ^ 2 / 4) η
  have hγ_pos : 0 < γ := lt_min (by positivity) hη
  have hγ_c2 : γ ≤ c₂ ^ 2 / 4 := min_le_left _ _
  have hγ_η : γ ≤ η := min_le_right _ _
  set Cctr : ℝ := 8 * CF + 792 * CE + 2 * Cout + 16 / c₂ ^ 2
  have hCctr_pos : 0 < Cctr := by dsimp only [Cctr]; positivity
  set A_rem : ℝ := 216 * CE + 48 * Real.sqrt (γ / 2) / γ
  set A_out : ℝ := 24 * Cout * Real.sqrt (γ / 2) / γ
  set CT : ℝ := CF + 4 * CE + 2 * A_rem + A_out
  have hCT_pos : 0 < CT := by dsimp only [CT, A_rem, A_out]; positivity
  set D : ℝ := 8 * CT
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set c₁' : ℝ := 39 + max (2000 * Cctr) D
  set c₂' : ℝ := min c₀ (min (1 / 25) (min (c₂ / 2)
    (min (Real.sqrt (γ / 2) / 2) (1 / (8 * D)))))
  set c₃' : ℝ := max C₃ (max CF (max (2000 * Cctr) (max (2 * A_rem) (4 * D))))
  have hc₁'_pos : 0 < c₁' := by dsimp only [c₁']; positivity
  have hc₂'_pos : 0 < c₂' := lt_min hc₀ (lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  have hc₃'_pos : 0 < c₃' := by dsimp only [c₃']; positivity
  have hc₂'_0 : c₂' ≤ c₀ := min_le_left _ _
  have hc₂'_r1 :
      c₂' ≤ min (1 / 25) (min (c₂ / 2) (min (Real.sqrt (γ / 2) / 2) (1 / (8 * D)))) :=
    min_le_right _ _
  have hc₂'_25 : c₂' ≤ 1 / 25 := hc₂'_r1.trans (min_le_left _ _)
  have hc₂'_r2 : c₂' ≤ min (c₂ / 2) (min (Real.sqrt (γ / 2) / 2) (1 / (8 * D))) :=
    hc₂'_r1.trans (min_le_right _ _)
  have hc₂'_c2_half : c₂' ≤ c₂ / 2 := hc₂'_r2.trans (min_le_left _ _)
  have hc₂'_r3 : c₂' ≤ min (Real.sqrt (γ / 2) / 2) (1 / (8 * D)) :=
    hc₂'_r2.trans (min_le_right _ _)
  have hc₂'_γ_half : c₂' ≤ Real.sqrt (γ / 2) / 2 := hc₂'_r3.trans (min_le_left _ _)
  have hc₂'_8D : c₂' ≤ 1 / (8 * D) := hc₂'_r3.trans (min_le_right _ _)
  have hc₃'_C₃ : C₃ ≤ c₃' := le_max_left _ _
  have hc₃'_r1 : max CF (max (2000 * Cctr) (max (2 * A_rem) (4 * D))) ≤ c₃' := le_max_right _ _
  have hc₃'_CF : CF ≤ c₃' := (le_max_left _ _).trans hc₃'_r1
  have hc₃'_r2 : max (2000 * Cctr) (max (2 * A_rem) (4 * D)) ≤ c₃' :=
    (le_max_right _ _).trans hc₃'_r1
  have hc₃'_ctr : 2000 * Cctr ≤ c₃' := (le_max_left _ _).trans hc₃'_r2
  have hc₃'_r3 : max (2 * A_rem) (4 * D) ≤ c₃' := (le_max_right _ _).trans hc₃'_r2
  have hc₃'_tail : 2 * A_rem ≤ c₃' := (le_max_left _ _).trans hc₃'_r3
  have hc₃'_D : 4 * D ≤ c₃' := (le_max_right _ _).trans hc₃'_r3
  refine ⟨c₁', c₂', c₃', hc₁'_pos, hc₂'_pos, hc₃'_pos, ?_⟩
  intro n₁ n₂ μ₁ μ₂ hsm₁ hsm₂ ν₁ ν₂ B₁sq B₂sq B₀sq Bsq B B₀ α₁ α₂ hc₃ s t v₀ hs_bd ht_bd hcdf
  have hs₁ := hsm₁.1; have hs₂ := hsm₂.1
  have _ := hs₁.isProbabilityMeasure_sum; have _ := hs₂.isProbabilityMeasure_sum
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  obtain ⟨⟨hB₀sq_pos, hBsq_pos, hB_pos, hB₀_pos, _, _, _, _, hα₀_pos⟩,
    _, _, ⟨_, _, h2B_le, h4Bsq, _⟩⟩ := coupled_param_identities hB₁ hB₂
  change 0 < B₀sq at hB₀sq_pos; change 0 < Bsq at hBsq_pos
  change 0 < B at hB_pos; change 0 < B₀ at hB₀_pos
  change 2 * B ≤ B₀ at h2B_le; change 4 * Bsq ≤ B₀sq at h4Bsq
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq_pos.le
  have hB₀_sq : B₀ ^ 2 = B₀sq := Real.sq_sqrt hB₀sq_pos.le
  have hB_C₃ : C₃ ≤ B := hc₃'_C₃.trans hc₃
  have hB_CF : CF ≤ B := hc₃'_CF.trans hc₃
  have hB_ctr : 2000 * Cctr ≤ B := hc₃'_ctr.trans hc₃
  have hB_tail : 2 * A_rem ≤ B := hc₃'_tail.trans hc₃
  have hB_D : 4 * D ≤ B := hc₃'_D.trans hc₃
  have h1_le_B : 1 ≤ B := h1C₃.trans hB_C₃
  have hs_c₀ : |s| ≤ c₀ * Bsq := hs_bd.trans (mul_le_mul_of_nonneg_right hc₂'_0 hBsq_pos.le)
  have hs_25 : |s| ≤ (1 / 25 : ℝ) * Bsq :=
    hs_bd.trans (mul_le_mul_of_nonneg_right hc₂'_25 hBsq_pos.le)
  obtain ⟨t₀, vs, ht₀_bd, hvs_lo, hvs_hi, hvs_sub, hmarg_pos, hinner, hout_hi, hout_lo⟩ :=
    hsnd hsm₁ hsm₂ hB_C₃ hs_c₀
  change |t₀| ≤ 100 * s ^ 2 * B / B₀ ^ 3 at ht₀_bd
  change (1 / 2 : ℝ) * B₀sq ≤ vs at hvs_lo
  change vs ≤ 2 * B₀sq at hvs_hi
  change |vs - B₀sq| ≤ 200 * |s| at hvs_sub
  have hvs_pos : 0 < vs := by linarith only [hB₀sq_pos, hvs_lo]
  have ht₀_le_s : |t₀| ≤ |s| := by
    have hB₀3 : 8 * Bsq * B ≤ B₀ ^ 3 := by
      have h1 : B₀ ^ 3 = B₀sq * B₀ := by rw [← hB₀_sq]; ring
      rw [show 8 * Bsq * B = (4 * Bsq) * (2 * B) by ring, h1]
      exact mul_le_mul h4Bsq h2B_le (by positivity) (by positivity)
    calc |t₀| ≤ 100 * s ^ 2 * B / B₀ ^ 3 := ht₀_bd
      _ ≤ 100 * s ^ 2 * B / (8 * Bsq * B) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hB₀3
      _ = (25 / 2) * (|s| / Bsq) * |s| := by
          rw [← sq_abs s]; field_simp [hB_pos.ne', hBsq_pos.ne']; ring
      _ ≤ (25 / 2) * (1 / 25 : ℝ) * |s| := by
          have hdiv : |s| / Bsq ≤ 1 / 25 := (div_le_iff₀ hBsq_pos).mpr hs_25
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (abs_nonneg s)
      _ = (1 / 2 : ℝ) * |s| := by ring
      _ ≤ |s| := by linarith only [abs_nonneg s]
  have hBsq_le_BB₀ : Bsq ≤ B * B₀ := by
    have h1 : B ≤ B₀ := by linarith only [h2B_le, hB_pos]
    rw [← hB_sq]; calc B ^ 2 = B * B := sq B
      _ ≤ B * B₀ := mul_le_mul_of_nonneg_left h1 hB_pos.le
  set u := t - t₀
  have hu_le_2c₂ : |u| ≤ 2 * c₂' * B * B₀ := calc
    |u| ≤ |t| + |t₀| := abs_sub _ _
    _ ≤ c₂' * Bsq + c₂' * Bsq := add_le_add ht_bd (ht₀_le_s.trans hs_bd)
    _ = 2 * c₂' * Bsq := by ring
    _ ≤ 2 * c₂' * (B * B₀) := mul_le_mul_of_nonneg_left hBsq_le_BB₀ (by positivity)
    _ = 2 * c₂' * B * B₀ := by ring
  have hc₂'_c2 : 2 * c₂' ≤ c₂ := by linarith only [hc₂'_c2_half]
  have hc₂'_γ : 2 * c₂' ≤ Real.sqrt (γ / 2) := by linarith only [hc₂'_γ_half]
  have hc₂'_D : 2 * c₂' ≤ 1 / (4 * D) := calc
    2 * c₂' ≤ 2 * (1 / (8 * D)) := mul_le_mul_of_nonneg_left hc₂'_8D (by norm_num)
    _ = 1 / (4 * D) := by field_simp [hD_pos.ne']; ring
  have hu_le_c2 : |u| ≤ c₂ * B * B₀ :=
    hu_le_2c₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂'_c2 hB_pos.le)
      hB₀_pos.le)
  have hu_le_γ : |u| ≤ Real.sqrt (γ / 2) * B * B₀ :=
    hu_le_2c₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂'_γ hB_pos.le)
      hB₀_pos.le)
  have hu_le_D : |u| ≤ (1 / (4 * D)) * B * B₀ :=
    hu_le_2c₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂'_D hB_pos.le)
      hB₀_pos.le)
  set a := vs / B₀sq; set y := u / Real.sqrt a
  have ha_pos : 0 < a := by positivity
  have hy_shift : |y - t| ≤ 39 * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) :=
    condQuantile_hy_shift hB₀sq_pos hBsq_pos hB_pos hB₀_pos hB_sq hB₀_sq h2B_le h4Bsq
      hvs_lo hvs_sub ht₀_bd
  set f := smoothCondDensity ν₁ ν₂ α₁ α₂ s
  have hf_int : Integrable f volume := integrable_smoothCondDensity ν₁ ν₂ α₁ α₂ s
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := smoothCondDensity_nonneg ν₁ ν₂ α₁ α₂ s
  have hf_one : ∫ x : ℝ, f x = 1 := integral_smoothCondDensity_eq_one ν₁ ν₂ α₁ α₂ s
  have hy_dev : |y - v₀| ≤ max (2000 * Cctr) D * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) := by
    by_cases hctr : |u| ≤ 2 * Real.sqrt vs
    · set g_pos : ℝ → ℝ := fun r ↦ f (t₀ + r)
      have hg_int : Integrable g_pos volume := hf_int.comp_add_left t₀
      have hcdf_u : cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) t = ∫ r in Iic u, g_pos r := by
        dsimp only [g_pos]
        rw [cdf_smoothCondKernel_eq, integral_Iic_add_left f t₀ u,
          show t₀ + u = t by dsimp only [u]; ring]
      have hs_pos : ∀ r : ℝ, |r| ≤ c₂ * B * B₀ →
          ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
              Real.exp (-(CF / B + CE * |r| ^ 3 / (B * B₀ ^ 3))) ≤ g_pos r ∧
          g_pos r ≤ ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
              Real.exp (CF / B + CE * |r| ^ 3 / (B * B₀ ^ 3)) := fun r hr ↦ by
        simpa only [g_pos, f, add_sub_cancel_left] using hinner (t₀ + r) (by simpa)
      have hout_hi_g : ∫ r in Ioi (c₂ * B * B₀), g_pos r ≤ Cout / B := by
        have hexp1 : Real.exp (-η * Bsq) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [hη, hBsq_pos])
        calc ∫ r in Ioi (c₂ * B * B₀), g_pos r
            = ∫ x in Ioi (t₀ + c₂ * B * B₀), f x := by
                dsimp only [g_pos]; exact integral_Ioi_add_left f t₀ (c₂ * B * B₀)
          _ ≤ (Cout / B) * Real.exp (-η * Bsq) := hout_hi
          _ ≤ (Cout / B) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = Cout / B := mul_one _
      have hout_lo_g : ∫ r in Iio (-(c₂ * B * B₀)), g_pos r ≤ Cout / B := by
        have hexp1 : Real.exp (-η * Bsq) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [hη, hBsq_pos])
        calc ∫ r in Iio (-(c₂ * B * B₀)), g_pos r
            = ∫ x in Iio (t₀ - c₂ * B * B₀), f x := by
                dsimp only [g_pos]
                rw [integral_Iio_add_left f t₀ (-(c₂ * B * B₀)), ← sub_eq_add_neg]
          _ ≤ (Cout / B) * Real.exp (-η * Bsq) := hout_lo
          _ ≤ (Cout / B) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = Cout / B := mul_one _
      have herr := condCdf_center_error hB₀sq_pos hBsq_pos h1_le_B hvs_lo hvs_hi hc₂ hCF.le hCE.le
        hCE_c2 hB_CF hg_int (fun r ↦ hf_nn (t₀ + r)) hs_pos hout_hi_g hout_lo_g u
      rw [← hcdf_u, hcdf, abs_sub_comm] at herr
      have hdev := condDev_center_of_cdf_err hB₀sq_pos hBsq_pos hvs_lo hCctr_pos hB_ctr
        herr hctr
      have h1_le : 1 ≤ 1 + t ^ 2 / Bsq + s ^ 2 / Bsq := by
        have hnn : 0 ≤ t ^ 2 / Bsq + s ^ 2 / Bsq := by positivity
        linarith only [hnn]
      have hm : 2000 * Cctr ≤ max (2000 * Cctr) D := le_max_left _ _
      calc |y - v₀| ≤ 2000 * Cctr * (B₀ / B) := hdev
        _ ≤ max (2000 * Cctr) D * (B₀ / B) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ ≤ max (2000 * Cctr) D * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) :=
            le_mul_of_one_le_right (by positivity) h1_le
    · have hgt : 2 * Real.sqrt vs < |u| := lt_of_not_ge hctr
      have hu2_le : u ^ 2 / B₀sq ≤ t ^ 2 / Bsq + s ^ 2 / Bsq := by
        have h1 : u ^ 2 ≤ 2 * t ^ 2 + 2 * t₀ ^ 2 := by
          dsimp only [u]; nlinarith only [sq_nonneg (t + t₀)]
        have h2 : t₀ ^ 2 ≤ s ^ 2 := by
          rw [← sq_abs t₀, ← sq_abs s]
          exact sq_le_sq' (by linarith only [abs_nonneg t₀, ht₀_le_s]) ht₀_le_s
        calc u ^ 2 / B₀sq ≤ (2 * t ^ 2 + 2 * s ^ 2) / (4 * Bsq) :=
              div_le_div₀ (by positivity) (by linarith only [h1, h2]) (by positivity) h4Bsq
          _ = (t ^ 2 / Bsq + s ^ 2 / Bsq) / 2 := by ring
          _ ≤ t ^ 2 / Bsq + s ^ 2 / Bsq := half_le_self (by positivity)
      rcases le_total 0 u with hu0 | hu0
      · have hdu : u = |u| := (abs_of_nonneg hu0).symm
        set g_pos : ℝ → ℝ := fun r ↦ f (t₀ + r)
        have hg_int : Integrable g_pos volume := hf_int.comp_add_left t₀
        have hIoi_eq : ∫ r in Ioi u, g_pos r = gaussianQ (v₀ / B₀) := by
          have hsum : (∫ x in Iic t, f x) + ∫ x in Ioi t, f x = 1 := by
            rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
              hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioi, setIntegral_univ, hf_one]
          have hsh : ∫ r in Ioi u, g_pos r = ∫ x in Ioi t, f x := by
            dsimp only [g_pos]
            rw [integral_Ioi_add_left f t₀ u, show t₀ + u = t by dsimp only [u]; ring]
          rw [hsh]
          have hcdf_g : cdf (gaussianReal 0 B₀sq.toNNReal) v₀ = 1 - gaussianQ (v₀ / B₀) :=
            cdf_gaussianReal_toNNReal_eq hB₀sq_pos v₀
          rw [← cdf_smoothCondKernel_eq ν₁ ν₂ α₁ α₂ s t, hcdf, hcdf_g] at hsum
          linarith only [hsum]
        have hout_g : ∫ r in Ioi (c₂ * B * B₀), g_pos r ≤ (Cout / B) * Real.exp (-η * Bsq) := by
          dsimp only [g_pos]; rw [integral_Ioi_add_left f t₀ (c₂ * B * B₀)]; exact hout_hi
        have hs_g : ∀ r ∈ Ioc u (c₂ * B * B₀),
            ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
                Real.exp (-(CF / B + CE * r ^ 3 / (B * B₀ ^ 3))) ≤ g_pos r ∧
            g_pos r ≤ ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
                Real.exp (CF / B + CE * r ^ 3 / (B * B₀ ^ 3)) := fun r hr ↦ by
          have hr_pos : 0 < r := lt_of_le_of_lt hu0 hr.1
          have hres := hinner (t₀ + r) (by rw [add_sub_cancel_left, abs_of_pos hr_pos]; exact hr.2)
          simpa only [g_pos, f, add_sub_cancel_left, abs_of_pos hr_pos] using hres
        have hrel := condTail_rel_bounds hB₀sq_pos hBsq_pos h1_le_B hvs_lo hvs_hi hc₂ hCE hCF.le
          hCout.le hCE_c2 hγ_pos hγ_c2 hγ_η (hdu ▸ hgt) (hdu ▸ hu_le_γ) hB_tail hg_int
          (fun r ↦ hf_nn (t₀ + r)) hs_g hout_g
        dsimp only at hrel
        rw [hIoi_eq] at hrel
        have hdev := condDev_tail_of_rel_bounds hB₀sq_pos hBsq_pos hvs_lo hvs_hi hCT_pos hB_D
          (hdu ▸ hgt) (hdu ▸ hu_le_D) rfl hrel
        rw [abs_sub_comm] at hdev
        calc |y - v₀| ≤ D * (B₀ / B) * (1 + u ^ 2 / B₀sq) := hdev
          _ ≤ max (2000 * Cctr) D * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
                (by linarith only [hu2_le]) (by positivity) (by positivity)
      · have hdu : -u = |u| := (abs_of_nonpos hu0).symm
        set d := -u
        set g_neg : ℝ → ℝ := fun r ↦ f (t₀ - r)
        have hg_int : Integrable g_neg volume := by
          have h1 : g_neg = fun r ↦ f (-(r - t₀)) := by
            ext r; dsimp only [g_neg]; rw [neg_sub]
          rw [h1]; exact (hf_int.comp_neg).comp_sub_right t₀
        have hIoi_eq : ∫ r in Ioi d, g_neg r = gaussianQ (-v₀ / B₀) := by
          have hsh : ∫ r in Ioi d, g_neg r = ∫ x in Iio t, f x := by
            dsimp only [g_neg]
            rw [integral_Ioi_sub_left f t₀ d, show t₀ - d = t by dsimp only [d, u]; ring]
          have hIio_eq : ∫ x in Iio t, f x = ∫ x in Iic t, f x := by
            rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
          have hB₀sq_ne : B₀sq.toNNReal ≠ 0 := by
            intro h0; linarith only [hB₀sq_pos, Real.toNNReal_eq_zero.mp h0]
          have hcdf_neg : cdf (gaussianReal 0 B₀sq.toNNReal) v₀ =
              1 - cdf (gaussianReal 0 B₀sq.toNNReal) (-v₀) := by
            rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hB₀sq_ne v₀,
              TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hB₀sq_ne (-v₀),
              sub_zero, sub_zero, neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
              sub_sub_cancel]
          rw [hsh, hIio_eq, ← cdf_smoothCondKernel_eq ν₁ ν₂ α₁ α₂ s t, hcdf, hcdf_neg,
            cdf_gaussianReal_toNNReal_eq hB₀sq_pos (-v₀), sub_sub_cancel]
        have hout_g : ∫ r in Ioi (c₂ * B * B₀), g_neg r ≤ (Cout / B) * Real.exp (-η * Bsq) := by
          dsimp only [g_neg]; rw [integral_Ioi_sub_left f t₀ (c₂ * B * B₀)]; exact hout_lo
        have hs_g : ∀ r ∈ Ioc d (c₂ * B * B₀),
            ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
                Real.exp (-(CF / B + CE * r ^ 3 / (B * B₀ ^ 3))) ≤ g_neg r ∧
            g_neg r ≤ ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
                Real.exp (CF / B + CE * r ^ 3 / (B * B₀ ^ 3)) := fun r hr ↦ by
          have hd_nn : 0 ≤ d := by dsimp only [d]; linarith only [hu0]
          have hr_pos : 0 < r := lt_of_le_of_lt hd_nn hr.1
          have hsub : |(t₀ - r) - t₀| = r := by
            rw [show (t₀ - r) - t₀ = -r by ring, abs_neg, abs_of_pos hr_pos]
          have hres := hinner (t₀ - r) (by rw [hsub]; exact hr.2)
          simpa only [g_neg, f, hsub, neg_sq,
            show (t₀ - r - t₀) ^ 2 = r ^ 2 by ring] using hres
        have hrel := condTail_rel_bounds hB₀sq_pos hBsq_pos h1_le_B hvs_lo hvs_hi hc₂ hCE hCF.le
          hCout.le hCE_c2 hγ_pos hγ_c2 hγ_η (hdu ▸ hgt) (hdu ▸ hu_le_γ) hB_tail hg_int
          (fun r ↦ hf_nn (t₀ - r)) hs_g hout_g
        dsimp only at hrel
        rw [hIoi_eq] at hrel
        have hdev := condDev_tail_of_rel_bounds hB₀sq_pos hBsq_pos hvs_lo hvs_hi hCT_pos hB_D
          (hdu ▸ hgt) (hdu ▸ hu_le_D) rfl hrel
        have habs_eq : |-v₀ - d / Real.sqrt a| = |y - v₀| := by
          rw [show -v₀ - d / Real.sqrt a = y - v₀ by dsimp only [y, d]; ring]
        have hd_sq : d ^ 2 = u ^ 2 := by dsimp only [d]; ring
        rw [habs_eq, hd_sq] at hdev
        calc |y - v₀| ≤ D * (B₀ / B) * (1 + u ^ 2 / B₀sq) := hdev
          _ ≤ max (2000 * Cctr) D * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
                (by linarith only [hu2_le]) (by positivity) (by positivity)
  have htri : |t - v₀| ≤ |y - t| + |y - v₀| := by
    rw [abs_sub_comm y t]; exact abs_sub_le t y v₀
  calc |t - v₀| ≤ 39 * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) +
          max (2000 * Cctr) D * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) :=
        htri.trans (add_le_add hy_shift hy_dev)
    _ = c₁' * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) := by dsimp only [c₁']; ring

/-- General-scale Sakhanenko conditional CDF-inversion deviation inequality for two independent
smooth Sakhanenko sums `(finsetSumLaw μ₁, finsetSumLaw μ₂)`. -/
theorem sakhanenko_condQuantile_cdf_eq_dev_le {mu : ℝ} (hmu : 0 < mu) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ} {μ₂ : Fin n₂ → Measure ℝ} {lam : ℝ},
        IsSmoothSakhanenkoSum μ₁ lam mu → IsSmoothSakhanenkoSum μ₂ lam mu →
        let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
        let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
        let Bsq := B₁sq * B₂sq / B₀sq; let B := Real.sqrt Bsq; let B₀ := Real.sqrt B₀sq
        let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq)
        c₃ ≤ lam * B →
        ∀ {s t v₀ : ℝ},
          |s| ≤ c₂ * lam * Bsq → |t| ≤ c₂ * lam * Bsq →
          cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) t = cdf (gaussianReal 0 B₀sq.toNNReal) v₀ →
          |t - v₀| ≤ c₁ / lam * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hdev1⟩ := sakhanenko_condQuantile_cdf_eq_dev_le_one hmu
  obtain ⟨c₀, _, _, _, _, _, C₃_s, hc₀, _, _, _, _, _, _, _, h_sand⟩ :=
    sakhanenko_smoothCondDensity_sandwich hmu
  refine ⟨c₁, min c₂ c₀, max c₃ C₃_s, hc₁, lt_min hc₂ hc₀, lt_of_lt_of_le hc₃ (le_max_left _ _),
    ?_⟩
  intro n₁ n₂ μ₁ μ₂ lam hsm₁ hsm₂ ν₁ ν₂ B₁sq B₂sq B₀sq Bsq B B₀ α₁ α₂ hc₃_le s t v₀
    hs_bd ht_bd hcdf
  have hs₁ := hsm₁.1; have hs₂ := hsm₂.1
  have hlam : 0 < lam := hs₁.lam_pos
  have _ := hs₁.isProbabilityMeasure_coord; have _ := hs₂.isProbabilityMeasure_coord
  have _ := hs₁.isProbabilityMeasure_sum; have _ := hs₂.isProbabilityMeasure_sum
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  obtain ⟨⟨hB₀sq_pos, hBsq_pos, hB_pos, hB₀_pos, _, _, _, _, hα₀_pos⟩, _, _, _⟩ :=
    coupled_param_identities hB₁ hB₂
  change 0 < B₀sq at hB₀sq_pos; change 0 < Bsq at hBsq_pos
  change 0 < B at hB_pos; change 0 < B₀ at hB₀_pos
  let μ₁' : Fin n₁ → Measure ℝ := fun i ↦ (μ₁ i).map (fun x : ℝ ↦ lam * x)
  let μ₂' : Fin n₂ → Measure ℝ := fun i ↦ (μ₂ i).map (fun x : ℝ ↦ lam * x)
  have hsm₁' : IsSmoothSakhanenkoSum μ₁' 1 mu := by
    simpa only [div_self hlam.ne'] using hsm₁.smul hlam
  have hsm₂' : IsSmoothSakhanenkoSum μ₂' 1 mu := by
    simpa only [div_self hlam.ne'] using hsm₂.smul hlam
  have hlaw₁' : finsetSumLaw μ₁' = ν₁.map (fun x : ℝ ↦ lam * x) :=
    IsSakhanenkoSum.finsetSumLaw_smul μ₁ lam
  have hlaw₂' : finsetSumLaw μ₂' = ν₂.map (fun x : ℝ ↦ lam * x) :=
    IsSakhanenkoSum.finsetSumLaw_smul μ₂ lam
  have hB₁' : ∫ x, x ^ 2 ∂finsetSumLaw μ₁' = lam ^ 2 * B₁sq := by
    rw [hlaw₁', integral_map (measurable_const_mul lam).aemeasurable (by fun_prop)]
    simp_rw [mul_pow, integral_const_mul]; rfl
  have hB₂' : ∫ x, x ^ 2 ∂finsetSumLaw μ₂' = lam ^ 2 * B₂sq := by
    rw [hlaw₂', integral_map (measurable_const_mul lam).aemeasurable (by fun_prop)]
    simp_rw [mul_pow, integral_const_mul]; rfl
  have hB₀sq' : ∫ x, x ^ 2 ∂finsetSumLaw μ₁' + ∫ x, x ^ 2 ∂finsetSumLaw μ₂' = lam ^ 2 * B₀sq := by
    rw [hB₁', hB₂']; dsimp only [B₀sq]; ring
  have hBsq' : (∫ x, x ^ 2 ∂finsetSumLaw μ₁') * (∫ x, x ^ 2 ∂finsetSumLaw μ₂') /
      (∫ x, x ^ 2 ∂finsetSumLaw μ₁' + ∫ x, x ^ 2 ∂finsetSumLaw μ₂') = lam ^ 2 * Bsq := by
    rw [hB₁', hB₂']; dsimp only [Bsq, B₀sq]; field_simp [hlam.ne', hB₀sq_pos.ne']
  have hB' : Real.sqrt ((∫ x, x ^ 2 ∂finsetSumLaw μ₁') * (∫ x, x ^ 2 ∂finsetSumLaw μ₂') /
      (∫ x, x ^ 2 ∂finsetSumLaw μ₁' + ∫ x, x ^ 2 ∂finsetSumLaw μ₂')) = lam * B := by
    rw [hBsq', Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  have hB₀' : Real.sqrt (∫ x, x ^ 2 ∂finsetSumLaw μ₁' + ∫ x, x ^ 2 ∂finsetSumLaw μ₂') =
      lam * B₀ := by
    rw [hB₀sq', Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  have hα₁' : Real.sqrt ((∫ x, x ^ 2 ∂finsetSumLaw μ₁') / (∫ x, x ^ 2 ∂finsetSumLaw μ₂')) = α₁ := by
    rw [hB₁', hB₂']; dsimp only [α₁]; congr 1; field_simp [hlam.ne']
  have hα₂' : Real.sqrt ((∫ x, x ^ 2 ∂finsetSumLaw μ₂') / (∫ x, x ^ 2 ∂finsetSumLaw μ₁')) = α₂ := by
    rw [hB₁', hB₂']; dsimp only [α₂]; congr 1; field_simp [hlam.ne']
  have hB₀sq'_pos : 0 < lam ^ 2 * B₀sq := by positivity
  have hB₀sq_ne : B₀sq.toNNReal ≠ 0 := by
    intro h0; linarith only [hB₀sq_pos, Real.toNNReal_eq_zero.mp h0]
  have hB₀sq'_ne : (lam ^ 2 * B₀sq).toNNReal ≠ 0 := by
    intro h0; linarith only [hB₀sq'_pos, Real.toNNReal_eq_zero.mp h0]
  have hs'_c2 : |lam * s| ≤ c₂ * (lam ^ 2 * Bsq) := by
    rw [abs_mul, abs_of_pos hlam]
    calc lam * |s| ≤ lam * (min c₂ c₀ * lam * Bsq) := mul_le_mul_of_nonneg_left hs_bd hlam.le
      _ ≤ lam * (c₂ * lam * Bsq) := by gcongr; exact min_le_left _ _
      _ = c₂ * (lam ^ 2 * Bsq) := by ring
  have hs'_c0 : |lam * s| ≤ c₀ * (lam ^ 2 * Bsq) := by
    rw [abs_mul, abs_of_pos hlam]
    calc lam * |s| ≤ lam * (min c₂ c₀ * lam * Bsq) := mul_le_mul_of_nonneg_left hs_bd hlam.le
      _ ≤ lam * (c₀ * lam * Bsq) := by gcongr; exact min_le_right _ _
      _ = c₀ * (lam ^ 2 * Bsq) := by ring
  have ht'_c2 : |lam * t| ≤ c₂ * (lam ^ 2 * Bsq) := by
    rw [abs_mul, abs_of_pos hlam]
    calc lam * |t| ≤ lam * (min c₂ c₀ * lam * Bsq) := mul_le_mul_of_nonneg_left ht_bd hlam.le
      _ ≤ lam * (c₂ * lam * Bsq) := by gcongr; exact min_le_left _ _
      _ = c₂ * (lam ^ 2 * Bsq) := by ring
  have hC₃_s : C₃_s ≤ lam * B := (le_max_right _ _).trans hc₃_le
  have hc₃_1 : c₃ ≤ lam * B := (le_max_left _ _).trans hc₃_le
  have hmarg_pos' :
      0 < smoothMargDensity (finsetSumLaw μ₁') (finsetSumLaw μ₂') α₁ α₂ (lam * s) := by
    have hsand' := h_sand hsm₁' hsm₂'
    dsimp only at hsand'
    rw [hB', hBsq', hα₁', hα₂'] at hsand'
    obtain ⟨_, _, _, _, _, _, hmp, _⟩ := hsand' hC₃_s hs'_c0
    exact hmp
  have hmarg_pos : 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s := by
    rw [hlaw₁', hlaw₂', smoothMargDensity_map_mul ν₁ ν₂ hlam s] at hmarg_pos'
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hlam)).mp hmarg_pos'
  have hcdf_lhs : cdf (smoothCondKernel (finsetSumLaw μ₁') (finsetSumLaw μ₂') α₁ α₂ (lam * s))
      (lam * t) = cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) t := by
    rw [hlaw₁', hlaw₂']
    exact cdf_smoothCondKernel_map_mul hα₀_pos hlam hmarg_pos
  have hcdf_rhs : cdf (gaussianReal 0 (lam ^ 2 * B₀sq).toNNReal) (lam * v₀) =
      cdf (gaussianReal 0 B₀sq.toNNReal) v₀ := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hB₀sq'_ne (lam * v₀),
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hB₀sq_ne v₀, sub_zero, sub_zero,
      Real.coe_toNNReal _ hB₀sq'_pos.le, Real.coe_toNNReal B₀sq hB₀sq_pos.le,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le,
      mul_div_mul_left v₀ B₀ hlam.ne']
  have hdev := hdev1 hsm₁' hsm₂'
  dsimp only at hdev
  rw [hB', hB₀', hBsq', hB₀sq', hα₁', hα₂'] at hdev
  have hres := hdev hc₃_1 (s := lam * s) (t := lam * t) (v₀ := lam * v₀) hs'_c2 ht'_c2
    (by rw [hcdf_lhs, hcdf_rhs, hcdf])
  rw [show lam * B₀ / (lam * B) = B₀ / B by field_simp [hlam.ne', hB_pos.ne'],
    show (lam * t) ^ 2 / (lam ^ 2 * Bsq) = t ^ 2 / Bsq by field_simp [hlam.ne', hBsq_pos.ne'],
    show (lam * s) ^ 2 / (lam ^ 2 * Bsq) = s ^ 2 / Bsq by field_simp [hlam.ne', hBsq_pos.ne'],
    show lam * t - lam * v₀ = lam * (t - v₀) by ring, abs_mul, abs_of_pos hlam] at hres
  calc |t - v₀| = (lam * |t - v₀|) / lam := by field_simp [hlam.ne']
    _ ≤ (c₁ * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq)) / lam :=
        div_le_div_of_nonneg_right hres hlam.le
    _ = c₁ / lam * (B₀ / B) * (1 + t ^ 2 / Bsq + s ^ 2 / Bsq) := by ring

/-- **Sakhanenko Conditional Quantile Inequality**: for every `mu > 0`, there exist constants
`c₁, c₂, c₃ > 0` depending only on `mu` such that for any two independent smooth Sakhanenko sums
`IsSmoothSakhanenkoSum μ₁ lam mu` and `IsSmoothSakhanenkoSum μ₂ lam mu` satisfying `c₃ ≤ lam * B`,
if `|s| ≤ c₂ * lam * Bsq` then both
`q := condQuantileMap (smoothCondKernel ν₁ ν₂ α₁ α₂) B₀sq.toNNReal s v₀`
and the corresponding upper quantile `uq` satisfy
`|q - v₀| ≤ c₁ / lam * (B₀ / B) * (1 + q ^ 2 / Bsq + s ^ 2 / Bsq)` on `|q| ≤ c₂ * lam * Bsq`. -/
theorem sakhanenko_condQuantile_dev_le {mu : ℝ} (hmu : 0 < mu) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ} {μ₂ : Fin n₂ → Measure ℝ} {lam : ℝ},
        IsSmoothSakhanenkoSum μ₁ lam mu → IsSmoothSakhanenkoSum μ₂ lam mu →
        let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
        let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
        let Bsq := B₁sq * B₂sq / B₀sq; let B := Real.sqrt Bsq; let B₀ := Real.sqrt B₀sq
        let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq)
        let κ := smoothCondKernel ν₁ ν₂ α₁ α₂
        c₃ ≤ lam * B →
        ∀ (s v₀ : ℝ),
          let q := condQuantileMap κ B₀sq.toNNReal s v₀
          let uq := (κ s).upperQuantile (cdf (gaussianReal 0 B₀sq.toNNReal) v₀)
          |s| ≤ c₂ * lam * Bsq →
          (|q| ≤ c₂ * lam * Bsq →
            |q - v₀| ≤ c₁ / lam * (B₀ / B) * (1 + q ^ 2 / Bsq + s ^ 2 / Bsq)) ∧
          (|uq| ≤ c₂ * lam * Bsq →
            |uq - v₀| ≤ c₁ / lam * (B₀ / B) * (1 + uq ^ 2 / Bsq + s ^ 2 / Bsq)) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hdev⟩ := sakhanenko_condQuantile_cdf_eq_dev_le hmu
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, ?_⟩
  intro n₁ n₂ μ₁ μ₂ lam hsm₁ hsm₂ ν₁ ν₂ B₁sq B₂sq B₀sq Bsq B B₀ α₁ α₂ κ hc₃_le s v₀ q uq hs_bd
  have hs₁ := hsm₁.1; have hs₂ := hsm₂.1
  have _ := hs₁.isProbabilityMeasure_sum; have _ := hs₂.isProbabilityMeasure_sum
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  have hB₀sq_pos : 0 < B₀sq := add_pos hB₁ hB₂
  have hB₀sq_ne : B₀sq.toNNReal ≠ 0 := by
    intro h0; linarith only [hB₀sq_pos, Real.toNNReal_eq_zero.mp h0]
  have _ : IsProbabilityMeasure (κ s) := inferInstance
  have _ : NullSingletonClass (κ s) := inferInstance
  have ht_mem : cdf (gaussianReal 0 B₀sq.toNNReal) v₀ ∈ Ioo 0 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 hB₀sq_ne v₀,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 hB₀sq_ne v₀⟩
  have hq_cdf : cdf (κ s) q = cdf (gaussianReal 0 B₀sq.toNNReal) v₀ :=
    cdf_condQuantileMap_of_noAtoms κ hB₀sq_ne s v₀
  have huq_cdf : cdf (κ s) uq = cdf (gaussianReal 0 B₀sq.toNNReal) v₀ :=
    Measure.cdf_upperQuantile (κ s) ht_mem.1 ht_mem.2
  exact ⟨fun hq ↦ hdev hsm₁ hsm₂ hc₃_le hs_bd hq hq_cdf,
    fun huq ↦ hdev hsm₁ hsm₂ hc₃_le hs_bd huq huq_cdf⟩

end MainTheorem

end ProbabilityTheory

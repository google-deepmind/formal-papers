/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Shields–Williams Radial Integral Estimates

This module establishes the classical Shields–Williams radial integral asymptotics on `(0, 1)`
in linear, squared-weight, and polar-Jacobian forms:

* Integrability criteria `Complex.integrableOn_Ioo_shieldsWilliams` and
  `Complex.integrableOn_Ioo_pow_shieldsWilliams`.
* Uniform two-sided bounds `∫ r in Ioo 0 1, (1 - r) ^ a / (1 - r * ρ) ^ b ≍ (1 - ρ) ^ (a + 1 - b)`
  for `a > -1`, `b > a + 1`, and `ρ ∈ [0, 1)` (`Complex.shieldsWilliams_radial_integral`).
* Squared-weight and polar-Jacobian variants `Complex.shieldsWilliams_radial_integral_sq` and
  `Complex.shieldsWilliams_radial_integral_pow_sq`.

## References

* Hongxin Chen, Xuejun Zhang, *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf
  \mathbb{C}^{n}$*, arXiv:2505.08661 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set

namespace Complex

private lemma integrableOn_Ioo_one_sub_rpow {a u : ℝ} (ha : -1 < a) (hu : u ∈ Ico (0 : ℝ) 1) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) ^ a) (Ioo u 1) volume := by
  have hsub : IntervalIntegrable (fun t : ℝ ↦ t ^ a) volume 0 (1 - u) :=
    intervalIntegral.intervalIntegrable_rpow' ha
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp
    (by simpa [sub_self] using (hsub.comp_sub_left 1).symm)

private lemma integral_Ioo_one_sub_rpow {a u : ℝ} (ha : -1 < a) (hu : u ∈ Ico (0 : ℝ) 1) :
    ∫ r in Ioo u 1, (1 - r) ^ a = (1 - u) ^ (a + 1) / (a + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ a) 1, sub_self,
    integral_rpow (Or.inl ha), Real.zero_rpow (by linarith), sub_zero]

/-- Integrability of the Shields–Williams radial kernel `(1 - r) ^ a / (1 - r * ρ) ^ b` on
`Ioo (0 : ℝ) 1` whenever `-1 < a`, `a + 1 < b`, and `ρ ∈ [0, 1)`. -/
theorem integrableOn_Ioo_shieldsWilliams {a b ρ : ℝ} (ha : -1 < a) (hab : a + 1 < b)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) ^ a / (1 - r * ρ) ^ b) (Ioo 0 1) volume := by
  have hpos_den : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hb : 0 < b := by linarith
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ a / (1 - r * ρ) ^ b) (Ioo 0 1) := by
    refine ContinuousOn.div
      (ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
        fun r hr ↦ Or.inl (sub_ne_zero.mpr hr.2.ne'))
      (ContinuousOn.rpow_const
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
        fun r hr ↦ Or.inl (by nlinarith [hr.1, hr.2, hρ.1, hρ.2]))
      fun r hr ↦ (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2, hρ.1, hρ.2]) b).ne'
  refine ((integrableOn_Ioo_one_sub_rpow ha ⟨le_rfl, zero_lt_one⟩).const_mul
    ((1 - ρ) ^ b)⁻¹).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hden : 1 - ρ ≤ 1 - r * ρ := by nlinarith [hr.1, hr.2, hρ.1, hρ.2]
  have hpow : (1 - ρ) ^ b ≤ (1 - r * ρ) ^ b := Real.rpow_le_rpow hpos_den.le hden hb.le
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h1r.le a)
    (Real.rpow_nonneg (hpos_den.trans_le hden).le b)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.rpow_pos_of_pos hpos_den b) hpow) (Real.rpow_nonneg h1r.le a)

/-- Shields–Williams radial integral estimate (Shields–Williams 1971, Lemma 6): for `a > -1` and
`b > a + 1`, `∫ r in Ioo 0 1, (1 - r) ^ a / (1 - r * ρ) ^ b ≍ (1 - ρ) ^ (a + 1 - b)` uniformly
for `ρ ∈ [0, 1)`. -/
theorem shieldsWilliams_radial_integral {a b : ℝ} (ha : -1 < a) (hab : a + 1 < b) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
      C₁ * (1 - ρ) ^ (a + 1 - b) ≤
        ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ a / (1 - r * ρ) ^ b ∧
      ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ a / (1 - r * ρ) ^ b ≤
        C₂ * (1 - ρ) ^ (a + 1 - b) := by
  have hb : 0 < b := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hba1 : 0 < b - a - 1 := by linarith
  refine ⟨((2 : ℝ) ^ b * (a + 1))⁻¹, by positivity, (b - a - 1)⁻¹ + (a + 1)⁻¹, by positivity,
    fun ρ hρ ↦ ?_⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hint := integrableOn_Ioo_shieldsWilliams ha hab hρ
  have hrpow_sub : (1 - ρ) ^ (a + 1) / (1 - ρ) ^ b = (1 - ρ) ^ (a + 1 - b) :=
    (Real.rpow_sub h1ρ (a + 1) b).symm
  constructor
  · have hsub : Ioo ρ 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hρ.1
    have hmono1 :
        ∫ r in Ioo ρ 1, ((2 * (1 - ρ)) ^ b)⁻¹ * (1 - r) ^ a ≤
          ∫ r in Ioo ρ 1, (1 - r) ^ a / (1 - r * ρ) ^ b := by
      refine setIntegral_mono_on ((integrableOn_Ioo_one_sub_rpow ha hρ).const_mul _)
        (hint.mono_set hsub) measurableSet_Ioo fun r hr ↦ ?_
      have h1rρ : 0 < 1 - r * ρ := by nlinarith [hr.1, hr.2, hρ.1, hρ.2]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (Real.rpow_pos_of_pos h1rρ b)
          (Real.rpow_le_rpow h1rρ.le (by nlinarith [hr.1, hr.2, hρ.1, hρ.2]) hb.le))
        (Real.rpow_nonneg (sub_pos.mpr hr.2).le a)
    have hmono2 :
        ∫ r in Ioo ρ 1, (1 - r) ^ a / (1 - r * ρ) ^ b ≤
          ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ a / (1 - r * ρ) ^ b := by
      refine setIntegral_mono_set hint ?_ (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le a)
        (Real.rpow_nonneg (by nlinarith [hr.1, hr.2, hρ.1, hρ.2] : (0 : ℝ) ≤ 1 - r * ρ) b)
    have heval :
        ∫ r in Ioo ρ 1, ((2 * (1 - ρ)) ^ b)⁻¹ * (1 - r) ^ a =
          ((2 : ℝ) ^ b * (a + 1))⁻¹ * (1 - ρ) ^ (a + 1 - b) := by
      rw [integral_const_mul, integral_Ioo_one_sub_rpow ha hρ,
        Real.mul_rpow (by norm_num) h1ρ.le, ← hrpow_sub, mul_inv, mul_inv]; ring
    linarith [heval, hmono1.trans hmono2]
  · have hsplit :
        ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ a / (1 - r * ρ) ^ b =
          (∫ r in Ioo (0 : ℝ) ρ, (1 - r) ^ a / (1 - r * ρ) ^ b) +
          (∫ r in Ioo ρ 1, (1 - r) ^ a / (1 - r * ρ) ^ b) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← intervalIntegral.integral_of_le hρ.1, ← intervalIntegral.integral_of_le hρ.2.le]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hρ.1).mpr
          (hint.mono_set (Ioo_subset_Ioo_right hρ.2.le)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hρ.2.le).mpr
          (hint.mono_set (Ioo_subset_Ioo_left hρ.1)))).symm
    have hpiece1 :
        ∫ r in Ioo (0 : ℝ) ρ, (1 - r) ^ a / (1 - r * ρ) ^ b ≤
          (b - a - 1)⁻¹ * (1 - ρ) ^ (a + 1 - b) := by
      have hint_ab : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (a - b)) (Ioo 0 ρ) volume := by
        have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - b)) volume (1 - ρ) 1 :=
          (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by
            rw [uIcc_of_le (by linarith [hρ.1] : 1 - ρ ≤ 1)] at ht
            dsimp only [id]; linarith [ht.1])).intervalIntegrable
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hρ.1).mp
          (by simpa [sub_zero] using (h1.comp_sub_left 1).symm)
      have hle1 :
          ∫ r in Ioo (0 : ℝ) ρ, (1 - r) ^ a / (1 - r * ρ) ^ b ≤
            ∫ r in Ioo (0 : ℝ) ρ, (1 - r) ^ (a - b) := by
        refine setIntegral_mono_on (hint.mono_set (Ioo_subset_Ioo_right hρ.2.le)) hint_ab
          measurableSet_Ioo fun r hr ↦ ?_
        have h1r : 0 < 1 - r := by linarith [hr.2, hρ.2]
        calc (1 - r) ^ a / (1 - r * ρ) ^ b
            ≤ (1 - r) ^ a / (1 - r) ^ b :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg h1r.le a)
                (Real.rpow_pos_of_pos h1r b)
                (Real.rpow_le_rpow h1r.le (by nlinarith [hr.1, hr.2, hρ.2]) hb.le)
          _ = (1 - r) ^ (a - b) := (Real.rpow_sub h1r a b).symm
      have heval1 :
          ∫ r in Ioo (0 : ℝ) ρ, (1 - r) ^ (a - b) =
            ((1 - ρ) ^ (a + 1 - b) - 1) / (b - a - 1) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.1,
          intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (a - b)) 1, sub_zero,
          integral_rpow (Or.inr ⟨by linarith, fun hmem ↦ by
            rw [uIcc_of_le (by linarith [hρ.1] : 1 - ρ ≤ 1)] at hmem; linarith [hmem.1]⟩),
          Real.one_rpow, show a - b + 1 = a + 1 - b by ring]
        have hne : a + 1 - b ≠ 0 := by linarith
        have hne' : b - a - 1 ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      have hbound1 : ((1 - ρ) ^ (a + 1 - b) - 1) / (b - a - 1) ≤
          (b - a - 1)⁻¹ * (1 - ρ) ^ (a + 1 - b) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hba1.le)
      exact hle1.trans (heval1.le.trans hbound1)
    have hpiece2 :
        ∫ r in Ioo ρ 1, (1 - r) ^ a / (1 - r * ρ) ^ b ≤
          (a + 1)⁻¹ * (1 - ρ) ^ (a + 1 - b) := by
      have hle2 :
          ∫ r in Ioo ρ 1, (1 - r) ^ a / (1 - r * ρ) ^ b ≤
            ∫ r in Ioo ρ 1, ((1 - ρ) ^ b)⁻¹ * (1 - r) ^ a := by
        refine setIntegral_mono_on (hint.mono_set (Ioo_subset_Ioo_left hρ.1))
          ((integrableOn_Ioo_one_sub_rpow ha hρ).const_mul _) measurableSet_Ioo fun r hr ↦ ?_
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.rpow_pos_of_pos h1ρ b)
            (Real.rpow_le_rpow h1ρ.le (by nlinarith [hr.1, hr.2, hρ.1, hρ.2]) hb.le))
          (Real.rpow_nonneg (sub_pos.mpr hr.2).le a)
      have heval2 :
          ∫ r in Ioo ρ 1, ((1 - ρ) ^ b)⁻¹ * (1 - r) ^ a =
            (a + 1)⁻¹ * (1 - ρ) ^ (a + 1 - b) := by
        rw [integral_const_mul, integral_Ioo_one_sub_rpow ha hρ, ← hrpow_sub]; ring
      exact hle2.trans heval2.le
    rw [hsplit]; linarith

/-- Squared-weight variant of the Shields–Williams radial integral estimate: for `a > -1` and
`b > a + 1`, `∫ r in Ioo 0 1, (1 - r ^ 2) ^ a / (1 - r * ρ) ^ b ≍ (1 - ρ) ^ (a + 1 - b)`
uniformly for `ρ ∈ [0, 1)`. -/
theorem shieldsWilliams_radial_integral_sq {a b : ℝ} (ha : -1 < a) (hab : a + 1 < b) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
      C₁ * (1 - ρ) ^ (a + 1 - b) ≤
        ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ a / (1 - r * ρ) ^ b ∧
      ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ a / (1 - r * ρ) ^ b ≤
        C₂ * (1 - ρ) ^ (a + 1 - b) := by
  obtain ⟨B₁, hB₁, B₂, hB₂, hSW⟩ := shieldsWilliams_radial_integral ha hab
  set m : ℝ := min 1 ((2 : ℝ) ^ a)
  set M : ℝ := max 1 ((2 : ℝ) ^ a)
  have hm : 0 < m := lt_min one_pos (Real.rpow_pos_of_pos two_pos a)
  have hM : 0 < M := lt_max_of_lt_left one_pos
  have hcmp : ∀ r ∈ Ioo (0 : ℝ) 1,
      m * (1 - r) ^ a ≤ (1 - r ^ 2) ^ a ∧ (1 - r ^ 2) ^ a ≤ M * (1 - r) ^ a := by
    intro r hr
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.mul_rpow h1r.le (by linarith [hr.1])]
    have h1r_pow : 0 ≤ (1 - r) ^ a := Real.rpow_nonneg h1r.le a
    rcases le_total 0 a with ha0 | ha0
    · have h1 : (1 : ℝ) ≤ (1 + r) ^ a := by
        simpa using Real.rpow_le_rpow zero_le_one (by linarith [hr.1] : (1 : ℝ) ≤ 1 + r) ha0
      have h2 : (1 + r) ^ a ≤ (2 : ℝ) ^ a :=
        Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) ha0
      exact ⟨by nlinarith [min_le_left 1 ((2 : ℝ) ^ a)],
        by nlinarith [le_max_right 1 ((2 : ℝ) ^ a)]⟩
    · have h1 : (2 : ℝ) ^ a ≤ (1 + r) ^ a :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hr.1]) (by linarith [hr.2]) ha0
      have h2 : (1 + r) ^ a ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
          (by linarith [hr.1] : (1 : ℝ) ≤ 1 + r) ha0
      exact ⟨by nlinarith [min_le_right 1 ((2 : ℝ) ^ a)],
        by nlinarith [le_max_left 1 ((2 : ℝ) ^ a)]⟩
  refine ⟨m * B₁, by positivity, M * B₂, by positivity, fun ρ hρ ↦ ?_⟩
  have hint := integrableOn_Ioo_shieldsWilliams ha hab hρ
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2) ^ a / (1 - r * ρ) ^ b) (Ioo 0 1) :=
    ContinuousOn.div
      (ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
        fun r hr ↦ Or.inl (by nlinarith [hr.1, hr.2]))
      (ContinuousOn.rpow_const
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
        fun r hr ↦ Or.inl (by nlinarith [hr.1, hr.2, hρ.1, hρ.2]))
      fun r hr ↦ (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2, hρ.1, hρ.2]) b).ne'
  have hint_sq :
      IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ a / (1 - r * ρ) ^ b) (Ioo 0 1) volume := by
    refine (hint.const_mul M).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hden_pos : 0 < (1 - r * ρ) ^ b :=
      Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2, hρ.1, hρ.2]) b
    have hnum_nn : 0 ≤ (1 - r ^ 2) ^ a := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) a
    rw [Real.norm_of_nonneg (div_nonneg hnum_nn hden_pos.le), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcmp r hr).2 hden_pos.le
  have hlow : m * ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ a / (1 - r * ρ) ^ b ≤
      ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ a / (1 - r * ρ) ^ b := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint.const_mul m) hint_sq measurableSet_Ioo fun r hr ↦ ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcmp r hr).1
      (Real.rpow_nonneg (by nlinarith [hr.1, hr.2, hρ.1, hρ.2]) b)
  have hup : ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ a / (1 - r * ρ) ^ b ≤
      M * ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ a / (1 - r * ρ) ^ b := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_sq (hint.const_mul M) measurableSet_Ioo fun r hr ↦ ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcmp r hr).2
      (Real.rpow_nonneg (by nlinarith [hr.1, hr.2, hρ.1, hρ.2]) b)
  obtain ⟨hSW1, hSW2⟩ := hSW ρ hρ
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sq_image_Ioo_zero_one :
    (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext t
  simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨r, ⟨hr0, hr1⟩, h⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨ht0, ht1⟩ ↦ ?_⟩
  exact ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, by rw [Real.sqrt_lt' (by norm_num)]; simpa using ht1⟩,
    Real.sq_sqrt ht0.le⟩

private lemma integrableOn_Ioo_pow_shieldsWilliams_t (n : ℕ) {a b s : ℝ} (ha : -1 < a)
    (hab : a + 1 < b) (hs : s ∈ Ico (0 : ℝ) 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b) (Ioo 0 1) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b)
      (Ioo 0 1) :=
    ContinuousOn.div
      ((continuous_pow (n - 1)).continuousOn.mul
        (ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
          fun t ht ↦ Or.inl (sub_ne_zero.mpr ht.2.ne')))
      (ContinuousOn.rpow_const
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
        fun t ht ↦ Or.inl (by nlinarith [ht.1, ht.2, hs.1, hs.2]))
      fun t ht ↦ (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2, hs.1, hs.2]) b).ne'
  refine (integrableOn_Ioo_shieldsWilliams ha hab hs).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hden : 0 < (1 - t * s) ^ b :=
    Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2, hs.1, hs.2]) b
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg ht.1.le _)
    (Real.rpow_nonneg (sub_pos.mpr ht.2).le a)) hden.le), mul_div_assoc]
  exact mul_le_of_le_one_left
    (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le a) hden.le)
    (pow_le_one₀ ht.1.le ht.2.le)

/-- Integrability of the polar-Jacobian Shields–Williams kernel
`r ^ (2 * n - 1) * (1 - r ^ 2) ^ a / (1 - r ^ 2 * s) ^ b` on `Ioo (0 : ℝ) 1` when `n ≠ 0`,
`-1 < a`, `a + 1 < b`, and `s ∈ [0, 1)`. -/
theorem integrableOn_Ioo_pow_shieldsWilliams {n : ℕ} [NeZero n] {a b s : ℝ} (ha : -1 < a)
    (hab : a + 1 < b) (hs : s ∈ Ico (0 : ℝ) 1) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 * n - 1) * (1 - r ^ 2) ^ a / (1 - r ^ 2 * s) ^ b)
      (Ioo 0 1) volume := by
  have hint_t := integrableOn_Ioo_pow_shieldsWilliams_t n ha hab hs
  rw [← sq_image_Ioo_zero_one] at hint_t
  have hsub := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo
    (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by nlinarith [hr₁.1, hr₂.1])
    (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b)).mp hint_t
  refine IntegrableOn.congr_fun (hsub.const_mul (2 : ℝ)⁻¹) (fun r hr ↦ ?_) measurableSet_Ioo
  have h2n : 2 * n - 1 = 2 * (n - 1) + 1 := by
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n); omega
  rw [smul_eq_mul, abs_of_pos (by linarith [hr.1] : 0 < 2 * r), h2n, pow_succ r (2 * (n - 1)),
    pow_mul]
  ring

/-- Polar-Jacobian variant of the Shields–Williams radial integral estimate: for `n ≠ 0`, `a > -1`,
and `b > a + 1`,
`∫ r in Ioo 0 1, r ^ (2 * n - 1) * (1 - r ^ 2) ^ a / (1 - r ^ 2 * s) ^ b ≍ (1 - s) ^ (a + 1 - b)`
uniformly for `s ∈ [0, 1)`. -/
theorem shieldsWilliams_radial_integral_pow_sq {n : ℕ} [NeZero n] {a b : ℝ} (ha : -1 < a)
    (hab : a + 1 < b) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ s ∈ Set.Ico (0 : ℝ) 1,
      C₁ * (1 - s) ^ (a + 1 - b) ≤
        ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (2 * n - 1) * (1 - r ^ 2) ^ a / (1 - r ^ 2 * s) ^ b ∧
      ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (2 * n - 1) * (1 - r ^ 2) ^ a / (1 - r ^ 2 * s) ^ b ≤
        C₂ * (1 - s) ^ (a + 1 - b) := by
  have hb : 0 < b := by linarith
  have ha1 : 0 < a + 1 := by linarith
  obtain ⟨_, _, B₂, hB₂, hSW⟩ := shieldsWilliams_radial_integral ha hab
  refine ⟨((2 : ℝ) ^ (n + a + b + 1) * (a + 1))⁻¹, by positivity, B₂ / 2, by positivity,
    fun s hs ↦ ?_⟩
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hbase := integrableOn_Ioo_shieldsWilliams ha hab hs
  have hint_t := integrableOn_Ioo_pow_shieldsWilliams_t n ha hab hs
  have hsub_eq :
      ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n - 1) * (1 - r ^ 2) ^ a / (1 - r ^ 2 * s) ^ b =
        (2 : ℝ)⁻¹ * ∫ t in Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b := by
    have heq := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
      (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by nlinarith [hr₁.1, hr₂.1])
      (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b)
    rw [sq_image_Ioo_zero_one] at heq
    rw [heq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h2n : 2 * n - 1 = 2 * (n - 1) + 1 := by
      have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n); omega
    rw [smul_eq_mul, abs_of_pos (by linarith [hr.1] : 0 < 2 * r), h2n, pow_succ r (2 * (n - 1)),
      pow_mul]
    ring
  rw [hsub_eq]
  constructor
  · set u : ℝ := (1 + s) / 2
    have hu : u ∈ Ico (0 : ℝ) 1 := ⟨by dsimp only [u]; linarith [hs.1],
      by dsimp only [u]; linarith [hs.2]⟩
    have hsub : Ioo u 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hu.1
    set K : ℝ := (2 : ℝ)⁻¹ ^ (n - 1) * ((2 * (1 - s)) ^ b)⁻¹
    have hmono1 :
        ∫ t in Ioo u 1, K * (1 - t) ^ a ≤
          ∫ t in Ioo u 1, t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b := by
      refine setIntegral_mono_on ((integrableOn_Ioo_one_sub_rpow ha hu).const_mul K)
        (hint_t.mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_
      have ht_half : (2 : ℝ)⁻¹ ≤ t := by dsimp only [u] at ht; linarith [ht.1, hs.1]
      have ht_gt_s : s < t := by dsimp only [u] at ht; linarith [ht.1, hs.2]
      have h1ts_pos : 0 < 1 - t * s := by nlinarith [ht.1, ht.2, hs.1, hs.2, hu.1]
      have hpow_t : (2 : ℝ)⁻¹ ^ (n - 1) ≤ t ^ (n - 1) :=
        pow_le_pow_left₀ (by norm_num) ht_half (n - 1)
      have hpow_d : ((2 * (1 - s)) ^ b)⁻¹ ≤ ((1 - t * s) ^ b)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos h1ts_pos b)
          (Real.rpow_le_rpow h1ts_pos.le (by nlinarith [ht_gt_s, hs.1, hs.2]) hb.le)
      calc K * (1 - t) ^ a
          ≤ (t ^ (n - 1) * ((1 - t * s) ^ b)⁻¹) * (1 - t) ^ a :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hpow_t hpow_d (by positivity) (by positivity))
              (Real.rpow_nonneg (sub_pos.mpr ht.2).le a)
        _ = t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b := by ring
    have hmono2 :
        ∫ t in Ioo u 1, t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b ≤
          ∫ t in Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b := by
      refine setIntegral_mono_set hint_t ?_ (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact div_nonneg
        (mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le a))
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hs.1, hs.2]) b)
    have heval :
        (2 : ℝ)⁻¹ * ∫ t in Ioo u 1, K * (1 - t) ^ a =
          ((2 : ℝ) ^ (n + a + b + 1) * (a + 1))⁻¹ * (1 - s) ^ (a + 1 - b) := by
      have h1u : 1 - u = (1 - s) / 2 := by dsimp only [u]; ring
      rw [integral_const_mul, integral_Ioo_one_sub_rpow ha hu, h1u,
        Real.div_rpow h1s.le (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [K]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h1s.le, inv_pow]
      have hrpow_sub : (1 - s) ^ (a + 1) * ((1 - s) ^ b)⁻¹ = (1 - s) ^ (a + 1 - b) := by
        rw [← div_eq_mul_inv, Real.rpow_sub h1s]
      have h2pow : (2 : ℝ) ^ ((n : ℝ) + a + b + 1) =
          (2 : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ b * (2 : ℝ) ^ (a + 1) := by
        have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
        have hexp : (n : ℝ) + a + b + 1 = 1 + ((n - 1 : ℕ) : ℝ) + b + (a + 1) := by
          rw [Nat.cast_sub hn]; push_cast; ring
        rw [hexp, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
          Real.rpow_one, Real.rpow_natCast]
      rw [h2pow, ← hrpow_sub]
      have h2n1 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
      have h2b : (2 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos two_pos b).ne'
      have h2a1 : (2 : ℝ) ^ (a + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos (a + 1)).ne'
      field_simp [two_ne_zero, h2n1, h2b, h2a1, ha1.ne']
    have hcomb := mul_le_mul_of_nonneg_left (hmono1.trans hmono2) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    linarith [heval, hcomb]
  · have hle :
        ∫ t in Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ a / (1 - t * s) ^ b ≤
          ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ a / (1 - t * s) ^ b := by
      refine setIntegral_mono_on hint_t hbase measurableSet_Ioo fun t ht ↦ ?_
      rw [mul_div_assoc]
      exact mul_le_of_le_one_left
        (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le a)
          (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hs.1, hs.2]) b))
        (pow_le_one₀ ht.1.le ht.2.le)
    linarith [(hSW s hs).2]

end Complex

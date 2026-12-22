/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interpolation.ApproxSpace

/-!
# Bilateral Bernstein–Jackson Inequalities and Sequential Quasi-Completeness

Building on `PaperLib.Analysis.Interpolation.ApproxSpace`, this module establishes:

1. **Sharp bilateral Bernstein–Jackson inequalities**: `eFunctionalStrict_le_approxScaleENorm`,
   `approxScaleENorm_interToSum_le`, `kTwoMethodENorm_interToSum_le`, and
   `eFunctionalStrict_le_kTwoMethodENorm`.
2. **Sequential quasi-completeness**: `KTwoSpace.isQuasiComplete` and
   `ApproxScaleSpace.isQuasiComplete` under `C.IsSeparated` and component completeness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Interpolation.GroupCouple.eFunctionalStrict_le_approxScaleENorm`,
  `Interpolation.GroupCouple.approxScaleENorm_interToSum_le`,
  `Interpolation.GroupCouple.kTwoMethodENorm_interToSum_le`,
  `Interpolation.GroupCouple.eFunctionalStrict_le_kTwoMethodENorm`
* `Interpolation.GroupCouple.KTwoSpace.isQuasiComplete`,
  `Interpolation.GroupCouple.ApproxScaleSpace.isQuasiComplete`

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §3.4, §3.10, §3.11, and §7.1.
* J. Peetre and G. Sparr, *Interpolation of normed Abelian groups*, Ann. Mat. Pura Appl. (4)
  92 (1972), 217–262.
* Oleh Lopushansky, *Some exact constants for bilateral approximations in quasi-normed groups*,
  arXiv:2405.09775 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Interpolation

/-! ### 1. Multiplicative Haar measure helpers -/

private lemma lintegral_Iic_rpow_multHaar_ar {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Iic a, ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ α * α⁻¹) := by
  have h1 : ∫⁻ u in Iic (1 : ℝ), ENNReal.ofReal (u ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Iic (by fun_prop) Real.measurable_exp]
    have hpre : Real.exp ⁻¹' Iic (1 : ℝ) = Iic 0 := by ext x; simp [Real.exp_le_one_iff]
    rw [hpre]
    have hfun : ∀ x : ℝ, ENNReal.ofReal (Real.exp x ^ α) =
        ENNReal.ofReal (Real.exp (α * x)) := fun x ↦ by rw [← Real.exp_mul, mul_comm]
    simp_rw [hfun]
    exact TauCeti.lintegral_Iic_ofReal_exp_mul hα
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Iic (by fun_prop) (measurable_const_mul a)]
  have hpre : (a * ·) ⁻¹' Iic a = Iic 1 := by ext u; simp [mul_le_iff_le_one_right ha]
  rw [hpre]
  have hcongr : ∀ᵐ u ∂TauCeti.multHaar.restrict (Iic 1),
      ENNReal.ofReal ((a * u) ^ α) = ENNReal.ofReal (a ^ α) * ENNReal.ofReal (u ^ α) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_Ioi_rpow_neg_multHaar_ar {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ (-α) * α⁻¹) := by
  have h1 : ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Ioi (by fun_prop) Real.measurable_exp]
    have hpre : Real.exp ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by ext x; simp [Real.one_lt_exp_iff]
    rw [hpre]
    have hfun : ∀ x : ℝ, ENNReal.ofReal (Real.exp x ^ (-α)) =
        ENNReal.ofReal (Real.exp (-α * x)) := fun x ↦ by rw [← Real.exp_mul, mul_comm]
    simp_rw [hfun]
    exact TauCeti.lintegral_Ioi_ofReal_exp_neg_mul hα
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Ioi (by fun_prop) (measurable_const_mul a)]
  have hpre : (a * ·) ⁻¹' Ioi a = Ioi 1 := by ext u; simp [lt_mul_iff_one_lt_right ha]
  rw [hpre]
  have hcongr : ∀ᵐ u ∂TauCeti.multHaar.restrict (Ioi 1),
      ENNReal.ofReal ((a * u) ^ (-α)) =
        ENNReal.ofReal (a ^ (-α)) * ENNReal.ofReal (u ^ (-α)) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

namespace GroupCouple

section Bilateral

variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

/-! ### 2. Sharp bilateral Bernstein–Jackson inequalities -/

/-- **Sharp Jackson inequality on `GroupCouple`**: for `0 < s`, `0 < τ ≤ ∞`, and every `t > 0`,
`ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u ≤ c * C.approxScaleENorm s τ u`, where
`c = 1` when `τ = ∞` and `c = (τ.toReal * s) ^ (τ.toReal)⁻¹` when `0 < τ < ∞`. -/
theorem eFunctionalStrict_le_approxScaleENorm {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : C.SumType) :
    ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u ≤
      ENNReal.ofReal (if τ = ∞ then 1 else (τ.toReal * s) ^ (τ.toReal)⁻¹) *
        C.approxScaleENorm s τ u := by
  rw [C.approxScaleENorm_eq_strict hs]
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp only [↓reduceIte, ENNReal.ofReal_one, one_mul, ENNReal.top_ne_zero]
    exact le_iSup₂_of_le t ht le_rfl
  · simp only [hτ, hτtop, ↓reduceIte]
    set p := τ.toReal
    have hp : 0 < p := ENNReal.toReal_pos hτ hτtop
    have hps : 0 < p * s := mul_pos hp hs
    have hE_le : ∀ r : ℝ, 0 < r → r ≤ t → C.eFunctionalStrict t u ≤ C.eFunctionalStrict r u :=
      fun r _ hrt ↦ C.antitone_eFunctionalStrict u hrt
    have hsub : (∫⁻ r in Iic t, (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r u) ^ p
        ∂TauCeti.multHaar) ≥
        ENNReal.ofReal (t ^ (p * s) * (p * s)⁻¹) * C.eFunctionalStrict t u ^ p := by
      have hmono : ∫⁻ r in Iic t, ENNReal.ofReal (r ^ (p * s)) * C.eFunctionalStrict t u ^ p
            ∂TauCeti.multHaar ≤
          ∫⁻ r in Iic t, (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r u) ^ p
            ∂TauCeti.multHaar := by
        refine setLIntegral_mono_ae' measurableSet_Iic ?_
        filter_upwards [TauCeti.ae_pos_multHaar] with r hr hrt
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr s), ← Real.rpow_mul hr.le,
          mul_comm s p]
        gcongr
        exact hE_le r hr hrt
      have heval : ∫⁻ r in Iic t, ENNReal.ofReal (r ^ (p * s)) * C.eFunctionalStrict t u ^ p
            ∂TauCeti.multHaar =
          ENNReal.ofReal (t ^ (p * s) * (p * s)⁻¹) * C.eFunctionalStrict t u ^ p := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_Iic_rpow_multHaar_ar ht hps]
      exact heval ▸ hmono
    have hpow_le : (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u) ^ p ≤
        ENNReal.ofReal (p * s) *
          ∫⁻ r, (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r u) ^ p ∂TauCeti.multHaar := by
      have htot := hsub.trans (setLIntegral_le_lintegral (Iic t)
        (fun r ↦ (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r u) ^ p))
      have hmul : ENNReal.ofReal (p * s) *
            (ENNReal.ofReal (t ^ (p * s) * (p * s)⁻¹) * C.eFunctionalStrict t u ^ p) ≤
          ENNReal.ofReal (p * s) *
            ∫⁻ r, (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r u) ^ p ∂TauCeti.multHaar := by
        gcongr
      have hps_eq : p * s * (t ^ (p * s) * (p * s)⁻¹) = (t ^ s) ^ p := by
        rw [← Real.rpow_mul ht.le, mul_comm s p]; field_simp [hps.ne']
      rw [← mul_assoc, ← ENNReal.ofReal_mul hps.le, hps_eq,
        ← ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht s),
        ← ENNReal.mul_rpow_of_nonneg _ _ hp.le] at hmul
      exact hmul
    have hrpow := ENNReal.rpow_le_rpow hpow_le (one_div_pos.mpr hp).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos hps] at hrpow
    simpa only [one_div] using hrpow

/-- **Sharp Bernstein inequality on `C.InterType`**: for `0 < s`, `0 < τ ≤ ∞`, and
`x : C.InterType`,
`C.approxScaleENorm s τ (C.interToSum x) ≤ c⁻¹ * ENNReal.ofReal (‖C.interFst x‖^s * ‖C.interSnd x‖)`
with `c⁻¹ = 1` when `τ = ∞` and `c⁻¹ = (τ.toReal * s) ^ (-(τ.toReal)⁻¹)` when `0 < τ < ∞`. -/
theorem approxScaleENorm_interToSum_le {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    (x : C.InterType) :
    C.approxScaleENorm s τ (C.interToSum x) ≤
      ENNReal.ofReal (if τ = ∞ then 1 else (τ.toReal * s) ^ (-(τ.toReal)⁻¹)) *
        ENNReal.ofReal (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) := by
  have h0_nn : 0 ≤ ‖C.interFst x‖ := C.quasi₀.norm_nonneg _
  have h1_nn : 0 ≤ ‖C.interSnd x‖ := C.quasi₁.norm_nonneg _
  have hE_le : ∀ t : ℝ, 0 < t → C.eFunctionalStrict t (C.interToSum x) ≤
      if t ≤ ‖C.interFst x‖ then ENNReal.ofReal ‖C.interSnd x‖ else 0 := by
    intro t ht
    split_ifs with hle
    · exact C.eFunctionalStrict_le_of_decomp (a₀ := 0) (a₁ := C.interSnd x)
        (by simp [C.interToSum_eq_sndToSum]) (by simpa [C.quasi₀.norm_zero] using ht)
    · push Not at hle
      simpa [C.quasi₁.norm_zero] using
        C.eFunctionalStrict_le_of_decomp (a₀ := C.interFst x) (a₁ := 0) (by simp) hle
  rw [C.approxScaleENorm_eq_strict hs]
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp only [↓reduceIte, ENNReal.ofReal_one, one_mul, ENNReal.top_ne_zero]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    have hmul : ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t (C.interToSum x) ≤
        ENNReal.ofReal (t ^ s) *
          (if t ≤ ‖C.interFst x‖ then ENNReal.ofReal ‖C.interSnd x‖ else 0) := by
      gcongr; exact hE_le t ht
    refine hmul.trans ?_
    split_ifs with hle
    · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le hle hs.le) h1_nn)
    · simp
  · simp only [hτ, hτtop, ↓reduceIte]
    set p := τ.toReal
    have hp : 0 < p := ENNReal.toReal_pos hτ hτtop
    have hps : 0 < p * s := mul_pos hp hs
    by_cases hzero : ‖C.interFst x‖ = 0
    · have hae : ∀ᵐ t ∂TauCeti.multHaar,
          (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t (C.interToSum x)) ^ p = 0 := by
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        have hnot : ¬ (t ≤ ‖C.interFst x‖) := by linarith
        have hEt : C.eFunctionalStrict t (C.interToSum x) = 0 := by
          have h1 := hE_le t ht
          simp only [hnot, ↓reduceIte, nonpos_iff_eq_zero] at h1
          exact h1
        rw [hEt, mul_zero, ENNReal.zero_rpow_of_pos hp]
      rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]
      exact zero_le
    · have ha0 : 0 < ‖C.interFst x‖ := lt_of_le_of_ne h0_nn (Ne.symm hzero)
      have hlin : ∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t (C.interToSum x)) ^ p
            ∂TauCeti.multHaar ≤
          ENNReal.ofReal ((p * s)⁻¹ * (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) ^ p) := by
        have hpt : ∀ᵐ t ∂TauCeti.multHaar,
            (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t (C.interToSum x)) ^ p ≤
              (Iic ‖C.interFst x‖).indicator
                (fun t ↦ ENNReal.ofReal (t ^ (p * s)) * ENNReal.ofReal (‖C.interSnd x‖ ^ p)) t := by
          filter_upwards [TauCeti.ae_pos_multHaar] with t ht
          by_cases hle : t ≤ ‖C.interFst x‖
          · rw [indicator_of_mem (mem_Iic.mpr hle), ENNReal.mul_rpow_of_nonneg _ _ hp.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht s), ← Real.rpow_mul ht.le,
              mul_comm s p, ← ENNReal.ofReal_rpow_of_nonneg h1_nn hp.le]
            gcongr
            have h1 := hE_le t ht
            simpa only [hle, ↓reduceIte] using h1
          · have hEt : C.eFunctionalStrict t (C.interToSum x) = 0 := by
              have h1 := hE_le t ht
              simp only [hle, ↓reduceIte, nonpos_iff_eq_zero] at h1
              exact h1
            rw [indicator_of_notMem (by simpa using hle), hEt, mul_zero,
              ENNReal.zero_rpow_of_pos hp]
        refine (lintegral_mono_ae hpt).trans ?_
        rw [lintegral_indicator measurableSet_Iic, lintegral_mul_const _ (by fun_prop),
          lintegral_Iic_rpow_multHaar_ar ha0 hps, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (Real.rpow_nonneg h0_nn s) h1_nn, ← Real.rpow_mul h0_nn, mul_comm s p]
        ring_nf; exact le_rfl
      calc (∫⁻ t, (ENNReal.ofReal (t ^ s) *
              C.eFunctionalStrict t (C.interToSum x)) ^ p ∂TauCeti.multHaar) ^ (1 / p)
          ≤ ENNReal.ofReal ((p * s)⁻¹ *
              (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hlin (one_div_pos.mpr hp).le
        _ = ENNReal.ofReal ((p * s) ^ (-p⁻¹)) *
              ENNReal.ofReal (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) := by
            have hprod_nn : 0 ≤ ‖C.interFst x‖ ^ s * ‖C.interSnd x‖ :=
              mul_nonneg (Real.rpow_nonneg h0_nn s) h1_nn
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp).le,
              Real.mul_rpow (inv_pos.mpr hps).le (Real.rpow_nonneg hprod_nn p),
              ← Real.rpow_mul hprod_nn, mul_one_div_cancel hp.ne', Real.rpow_one, one_div,
              Real.inv_rpow hps.le, ← Real.rpow_neg hps.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg hps.le _)]

/-- **Exact `K_2` intersection bound on `C.InterType`**: for `0 < θ < 1`, `0 < q ≤ ∞`, and
`x : C.InterType`, `C.kTwoMethodENorm θ q (C.interToSum x) ≤
  c * ENNReal.ofReal (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ)`
where `c = 1` if `q = ∞` and `c = (q.toReal * θ * (1 - θ)) ^ (-q.toReal⁻¹)` if `0 < q < ∞`. -/
theorem kTwoMethodENorm_interToSum_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq : q ≠ 0) (x : C.InterType) :
    C.kTwoMethodENorm θ q (C.interToSum x) ≤
      ENNReal.ofReal (if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ (-q.toReal⁻¹)) *
        ENNReal.ofReal (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h0_nn : 0 ≤ ‖C.interFst x‖ := C.quasi₀.norm_nonneg _
  have h1_nn : 0 ≤ ‖C.interSnd x‖ := C.quasi₁.norm_nonneg _
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [kTwoMethodENorm_def, ENNReal.top_ne_zero, ↓reduceIte, ENNReal.ofReal_one, one_mul]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    have hmin : ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x) ≤
        ENNReal.ofReal (t ^ (-θ)) *
          ENNReal.ofReal (min ‖C.interFst x‖ (t * ‖C.interSnd x‖)) := by
      gcongr; exact C.kTwoFunctional_interToSum_le ht.le x
    refine hmin.trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h0 : ‖C.interFst x‖ = 0 ∨ ‖C.interSnd x‖ = 0
    · rcases h0 with h | h
      · have hle : min ‖C.interFst x‖ (t * ‖C.interSnd x‖) ≤ 0 := h ▸ min_le_left _ _
        have hm0 : min ‖C.interFst x‖ (t * ‖C.interSnd x‖) = 0 :=
          le_antisymm hle (le_min h0_nn (mul_nonneg ht.le h1_nn))
        rw [hm0, mul_zero, h, Real.zero_rpow h1θ.ne', zero_mul]
      · have hle : min ‖C.interFst x‖ (t * ‖C.interSnd x‖) ≤ 0 :=
          (min_le_right _ _).trans_eq (by rw [h, mul_zero])
        have hm0 : min ‖C.interFst x‖ (t * ‖C.interSnd x‖) = 0 :=
          le_antisymm hle (le_min h0_nn (mul_nonneg ht.le h1_nn))
        rw [hm0, mul_zero, h, Real.zero_rpow hθ0.ne', mul_zero]
    · push Not at h0
      have ha0 : 0 < ‖C.interFst x‖ := lt_of_le_of_ne h0_nn (Ne.symm h0.1)
      have ha1 : 0 < ‖C.interSnd x‖ := lt_of_le_of_ne h1_nn (Ne.symm h0.2)
      have h1 : t ^ (-θ) * min ‖C.interFst x‖ (t * ‖C.interSnd x‖) ≤
          (t ^ (-θ) * ‖C.interFst x‖) ^ (1 - θ) * (t ^ (-θ) * (t * ‖C.interSnd x‖)) ^ θ := by
        calc t ^ (-θ) * min ‖C.interFst x‖ (t * ‖C.interSnd x‖)
            = (t ^ (-θ) * min ‖C.interFst x‖ (t * ‖C.interSnd x‖)) ^ (1 - θ) *
                (t ^ (-θ) * min ‖C.interFst x‖ (t * ‖C.interSnd x‖)) ^ θ := by
              rw [← Real.rpow_add (mul_pos (Real.rpow_pos_of_pos ht _)
                (lt_min ha0 (mul_pos ht ha1))), sub_add_cancel, Real.rpow_one]
          _ ≤ (t ^ (-θ) * ‖C.interFst x‖) ^ (1 - θ) *
                (t ^ (-θ) * (t * ‖C.interSnd x‖)) ^ θ :=
              mul_le_mul
                (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (min_le_left _ _)
                  (Real.rpow_nonneg ht.le _)) h1θ.le)
                (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (min_le_right _ _)
                  (Real.rpow_nonneg ht.le _)) hθ0.le)
                (by positivity) (by positivity)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) h0_nn,
        Real.mul_rpow (Real.rpow_nonneg ht.le _) (mul_nonneg ht.le h1_nn),
        Real.mul_rpow ht.le h1_nn, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
      have ht_cancel : t ^ (-θ * (1 - θ)) * (t ^ (-θ * θ) * t ^ θ) = 1 := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]
        have he : -θ * (1 - θ) + (-θ * θ + θ) = 0 := by ring
        rw [he, Real.rpow_zero]
      calc (t ^ (-θ * (1 - θ)) * ‖C.interFst x‖ ^ (1 - θ)) *
              (t ^ (-θ * θ) * (t ^ θ * ‖C.interSnd x‖ ^ θ))
          = (t ^ (-θ * (1 - θ)) * (t ^ (-θ * θ) * t ^ θ)) *
              (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) := by ring
        _ = ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ := by rw [ht_cancel, one_mul]
  · simp only [kTwoMethodENorm_def, hq, hqtop, ↓reduceIte]
    set p := q.toReal
    have hp : 0 < p := ENNReal.toReal_pos hq hqtop
    by_cases hzero : ‖C.interFst x‖ = 0 ∨ ‖C.interSnd x‖ = 0
    · have hpt_zero : ∀ t : ℝ, 0 < t → C.kTwoFunctional t (C.interToSum x) = 0 := fun t ht ↦ by
        rcases hzero with h | h
        · have h1 := (C.kTwoFunctional_interToSum_le ht.le x)
          rw [h, min_eq_left (mul_nonneg ht.le h1_nn), ENNReal.ofReal_zero] at h1
          exact nonpos_iff_eq_zero.mp h1
        · have h1 := (C.kTwoFunctional_interToSum_le ht.le x)
          rw [h, mul_zero, min_eq_right h0_nn, ENNReal.ofReal_zero] at h1
          exact nonpos_iff_eq_zero.mp h1
      have hae : ∀ᵐ t ∂TauCeti.multHaar,
          (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p = 0 := by
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        rw [hpt_zero t ht, mul_zero, ENNReal.zero_rpow_of_pos hp]
      rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]
      exact zero_le
    · push Not at hzero
      have ha0 : 0 < ‖C.interFst x‖ := lt_of_le_of_ne h0_nn (Ne.symm hzero.1)
      have ha1 : 0 < ‖C.interSnd x‖ := lt_of_le_of_ne h1_nn (Ne.symm hzero.2)
      set α := ‖C.interFst x‖ / ‖C.interSnd x‖
      have hα : 0 < α := div_pos ha0 ha1
      have hlin : ∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p
            ∂TauCeti.multHaar ≤
          ENNReal.ofReal ((p * θ * (1 - θ))⁻¹ *
            (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) ^ p) := by
        have hsplit : ∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p
              ∂TauCeti.multHaar =
            (∫⁻ t in Iic α, (ENNReal.ofReal (t ^ (-θ)) *
                C.kTwoFunctional t (C.interToSum x)) ^ p ∂TauCeti.multHaar) +
              ∫⁻ t in Ioi α, (ENNReal.ofReal (t ^ (-θ)) *
                C.kTwoFunctional t (C.interToSum x)) ^ p ∂TauCeti.multHaar := by
          rw [← lintegral_add_compl
            (fun t ↦ (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p)
            measurableSet_Iic, compl_Iic]
        have hleft : ∫⁻ t in Iic α,
              (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p
              ∂TauCeti.multHaar ≤
            ENNReal.ofReal ((p * (1 - θ))⁻¹ *
              (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) ^ p) := by
          have hmono : ∫⁻ t in Iic α,
                (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p
                ∂TauCeti.multHaar ≤
              ∫⁻ t in Iic α,
                ENNReal.ofReal (t ^ (p * (1 - θ))) * ENNReal.ofReal (‖C.interSnd x‖ ^ p)
                ∂TauCeti.multHaar := by
            refine setLIntegral_mono_ae' measurableSet_Iic ?_
            filter_upwards [TauCeti.ae_pos_multHaar] with t ht _
            have hle : ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x) ≤
                ENNReal.ofReal (t ^ (-θ)) * ENNReal.ofReal (t * ‖C.interSnd x‖) := by
              gcongr
              exact (C.kTwoFunctional_interToSum_le ht.le x).trans
                (ENNReal.ofReal_le_ofReal (min_le_right _ _))
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)] at hle
            refine (ENNReal.rpow_le_rpow hle hp.le).trans_eq ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
            congr 1
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow ht.le h1_nn, ← Real.rpow_mul ht.le, ← mul_assoc]
            congr 1
            calc t ^ (-θ * p) * t ^ p
                = t ^ (-θ * p + p) := (Real.rpow_add ht _ _).symm
              _ = t ^ (p * (1 - θ)) := by congr 1; ring
          refine hmono.trans ?_
          rw [lintegral_mul_const _ (by fun_prop),
            lintegral_Iic_rpow_multHaar_ar hα (mul_pos hp h1θ),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [α]
          rw [Real.div_rpow h0_nn h1_nn,
            Real.mul_rpow (Real.rpow_nonneg h0_nn _) (Real.rpow_nonneg h1_nn _),
            ← Real.rpow_mul h0_nn, ← Real.rpow_mul h1_nn]
          have heq1 : ‖C.interSnd x‖ ^ (θ * p) =
              ‖C.interSnd x‖ ^ p / ‖C.interSnd x‖ ^ (p * (1 - θ)) := by
            rw [eq_div_iff (Real.rpow_pos_of_pos ha1 _).ne', ← Real.rpow_add ha1]
            congr 1; ring
          have hmul_eq : (1 - θ) * p = p * (1 - θ) := mul_comm _ _
          have h1s : (‖C.interSnd x‖ ^ (p * (1 - θ))) ≠ 0 :=
            (Real.rpow_pos_of_pos ha1 _).ne'
          rw [heq1, hmul_eq]
          exact le_of_eq (by field_simp [h1s])
        have hright : ∫⁻ t in Ioi α,
              (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p
              ∂TauCeti.multHaar ≤
            ENNReal.ofReal ((p * θ)⁻¹ *
              (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) ^ p) := by
          have hmono : ∫⁻ t in Ioi α,
                (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p
                ∂TauCeti.multHaar ≤
              ∫⁻ t in Ioi α,
                ENNReal.ofReal (t ^ (-(p * θ))) * ENNReal.ofReal (‖C.interFst x‖ ^ p)
                ∂TauCeti.multHaar := by
            refine setLIntegral_mono_ae' measurableSet_Ioi ?_
            filter_upwards [TauCeti.ae_pos_multHaar] with t ht _
            have hle : ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x) ≤
                ENNReal.ofReal (t ^ (-θ)) * ENNReal.ofReal ‖C.interFst x‖ := by
              gcongr
              exact (C.kTwoFunctional_interToSum_le ht.le x).trans
                (ENNReal.ofReal_le_ofReal (min_le_left _ _))
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)] at hle
            refine (ENNReal.rpow_le_rpow hle hp.le).trans_eq ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
              Real.mul_rpow (by positivity) h0_nn, ← Real.rpow_mul ht.le,
              show (-θ * p : ℝ) = -(p * θ) by ring,
              ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
          refine hmono.trans ?_
          rw [lintegral_mul_const _ (by fun_prop),
            lintegral_Ioi_rpow_neg_multHaar_ar hα (mul_pos hp hθ0),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [α]
          rw [Real.rpow_neg hα.le, Real.div_rpow h0_nn h1_nn, inv_div,
            Real.mul_rpow (Real.rpow_nonneg h0_nn _) (Real.rpow_nonneg h1_nn _),
            ← Real.rpow_mul h0_nn, ← Real.rpow_mul h1_nn]
          have heq0 : ‖C.interFst x‖ ^ ((1 - θ) * p) =
              ‖C.interFst x‖ ^ p / ‖C.interFst x‖ ^ (p * θ) := by
            rw [eq_div_iff (Real.rpow_pos_of_pos ha0 _).ne', ← Real.rpow_add ha0]
            congr 1; ring
          have hmul_eq : θ * p = p * θ := mul_comm _ _
          have h0s : (‖C.interFst x‖ ^ (p * θ)) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
          rw [heq0, hmul_eq]
          exact le_of_eq (by field_simp [h0s])
        calc (∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p
                ∂TauCeti.multHaar)
            = _ := hsplit
          _ ≤ ENNReal.ofReal ((p * (1 - θ))⁻¹ *
                (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) ^ p) +
              ENNReal.ofReal ((p * θ)⁻¹ *
                (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) ^ p) := add_le_add hleft hright
          _ = ENNReal.ofReal ((p * θ * (1 - θ))⁻¹ *
                (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) ^ p) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; field_simp [hp.ne', hθ0.ne', h1θ.ne']; ring
      calc (∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.interToSum x)) ^ p
              ∂TauCeti.multHaar) ^ (1 / p)
          ≤ ENNReal.ofReal ((p * θ * (1 - θ))⁻¹ *
              (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hlin (one_div_pos.mpr hp).le
        _ = ENNReal.ofReal ((p * θ * (1 - θ)) ^ (-p⁻¹)) *
              ENNReal.ofReal (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) := by
            have hprod_nn : 0 ≤ ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ :=
              mul_nonneg (Real.rpow_nonneg h0_nn _) (Real.rpow_nonneg h1_nn _)
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp).le,
              Real.mul_rpow (inv_pos.mpr (by positivity : 0 < p * θ * (1 - θ))).le
                (Real.rpow_nonneg hprod_nn p),
              ← Real.rpow_mul hprod_nn, mul_one_div_cancel hp.ne', Real.rpow_one, one_div,
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ENNReal.ofReal_mul (by positivity)]

/-- Jackson bound via the `K_2` interpolation scale (yielding factor `2 ^ ((s + 1) / 2)` from
`K_2 ≤ √2 K_∞` alongside the sharp `(τ s)^{1/τ}` constant). -/
theorem eFunctionalStrict_le_kTwoMethodENorm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq : q ≠ 0) {t : ℝ} (ht : 0 < t) (u : C.SumType) :
    ENNReal.ofReal (t ^ ((1 - θ) / θ)) * C.eFunctionalStrict t u ≤
      ENNReal.ofReal (2 ^ (1 / (2 * θ)) *
        (if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ (q.toReal * θ)⁻¹)) *
        C.kTwoMethodENorm θ q u ^ θ⁻¹ := by
  set s := (1 - θ) / θ
  have hs : 0 < s := div_pos (sub_pos.mpr hθ1) hθ0
  set τ : ℝ≥0∞ := if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal)
  have hτ0 : τ ≠ 0 := by
    rcases eq_or_ne q ∞ with rfl | hqtop
    · simp [τ]
    · simp only [τ, hqtop, ↓reduceIte]
      exact (ENNReal.ofReal_pos.mpr (mul_pos hθ0 (ENNReal.toReal_pos hq hqtop))).ne'
  have hJ := C.eFunctionalStrict_le_approxScaleENorm hs hτ0 ht u
  have hB := ENNReal.rpow_le_rpow (C.approxScaleENorm_rpow_le_kTwoMethodENorm hθ0 hθ1 hq u)
    (inv_pos.mpr hθ0).le
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hθ0).le] at hB
  have hJB : ENNReal.ofReal (if τ = ∞ then 1 else (τ.toReal * s) ^ (τ.toReal)⁻¹) *
        C.approxScaleENorm s τ u ≤
      ENNReal.ofReal (if τ = ∞ then 1 else (τ.toReal * s) ^ (τ.toReal)⁻¹) *
        (ENNReal.ofReal (if q = ∞ then (1 : ℝ) else θ ^ q.toReal⁻¹) ^ θ⁻¹ *
          C.kTwoMethodENorm θ q u ^ θ⁻¹) := by
    gcongr
  refine hJ.trans (hJB.trans ?_)
  rw [← mul_assoc]
  have hconst : ENNReal.ofReal (if τ = ∞ then 1 else (τ.toReal * s) ^ (τ.toReal)⁻¹) *
        ENNReal.ofReal (if q = ∞ then (1 : ℝ) else θ ^ q.toReal⁻¹) ^ θ⁻¹ ≤
      ENNReal.ofReal (2 ^ (1 / (2 * θ)) *
        (if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ (q.toReal * θ)⁻¹)) := by
    rcases eq_or_ne q ∞ with rfl | hqtop
    · simp only [τ, ↓reduceIte, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by positivity))
    · have hp : 0 < q.toReal := ENNReal.toReal_pos hq hqtop
      simp only [τ, hqtop, ↓reduceIte, ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_pos hθ0 hp).le]
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hθ0 _), ← Real.rpow_mul hθ0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos (mul_pos hθ0 hp) hs).le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (θ * q.toReal * s) ^ (θ * q.toReal)⁻¹ * θ ^ (q.toReal⁻¹ * θ⁻¹) =
          (q.toReal * θ * (1 - θ)) ^ (q.toReal * θ)⁻¹ := by
        have hts : θ * q.toReal * s = q.toReal * (1 - θ) := by
          dsimp [s]; field_simp [hθ0.ne']
        rw [hts, mul_comm q.toReal⁻¹ θ⁻¹, ← mul_inv, mul_comm θ q.toReal,
          ← Real.mul_rpow (mul_pos hp (sub_pos.mpr hθ1)).le hθ0.le]
        congr 1; ring
      rw [h1]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two (by positivity))
  gcongr

/-! ### 3. Sequential quasi-completeness of `KTwoSpace` and `ApproxScaleSpace` -/

private lemma kTwoFunctional_le_kTwoMethodENorm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq : q ≠ 0) (u : C.SumType) :
    C.kTwoFunctional 1 u ≤
      ENNReal.ofReal (if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ q.toReal⁻¹) *
        C.kTwoMethodENorm θ q u := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [kTwoMethodENorm_def, ↓reduceIte, ENNReal.ofReal_one, one_mul, ENNReal.top_ne_zero]
    have h1 := le_iSup₂_of_le (1 : ℝ) one_pos le_rfl
      (f := fun t _ ↦ ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t u)
    simpa using h1
  · simp only [kTwoMethodENorm_def, hq, hqtop, ↓reduceIte]
    set p := q.toReal
    have hp : 0 < p := ENNReal.toReal_pos hq hqtop
    have hsplit : (∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p
        ∂TauCeti.multHaar) ≥
        ENNReal.ofReal ((p * θ * (1 - θ))⁻¹) * C.kTwoFunctional 1 u ^ p := by
      have hleft : ∫⁻ v in Iic (1 : ℝ),
            (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p ∂TauCeti.multHaar ≥
          ENNReal.ofReal (p * (1 - θ))⁻¹ * C.kTwoFunctional 1 u ^ p := by
        have hmono : ∫⁻ v in Iic (1 : ℝ),
              ENNReal.ofReal (v ^ (p * (1 - θ))) * C.kTwoFunctional 1 u ^ p ∂TauCeti.multHaar ≤
            ∫⁻ v in Iic (1 : ℝ),
              (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p ∂TauCeti.multHaar := by
          refine setLIntegral_mono_ae' measurableSet_Iic ?_
          filter_upwards [TauCeti.ae_pos_multHaar] with v hv hv1
          have hmin : ENNReal.ofReal v * C.kTwoFunctional 1 u ≤ C.kTwoFunctional v u := by
            simpa [div_one, min_eq_right hv1] using C.min_mul_kTwoFunctional_le one_pos hv.le u
          have h1 : ENNReal.ofReal (v ^ (-θ)) * (ENNReal.ofReal v * C.kTwoFunctional 1 u) ≤
              ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u := by gcongr
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _)] at h1
          have hr := ENNReal.rpow_le_rpow h1 hp.le
          refine le_trans (le_of_eq ?_) hr
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
            ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hv _) hv)]
          congr 2
          rw [Real.mul_rpow (Real.rpow_nonneg hv.le _) hv.le, ← Real.rpow_mul hv.le,
            ← Real.rpow_add hv]
          congr 1; ring
        rw [lintegral_mul_const _ (by fun_prop),
          lintegral_Iic_rpow_multHaar_ar one_pos (mul_pos hp h1θ)] at hmono
        simpa using hmono
      have hright : ∫⁻ v in Ioi (1 : ℝ),
            (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p ∂TauCeti.multHaar ≥
          ENNReal.ofReal (p * θ)⁻¹ * C.kTwoFunctional 1 u ^ p := by
        have hmono : ∫⁻ v in Ioi (1 : ℝ),
              ENNReal.ofReal (v ^ (-(p * θ))) * C.kTwoFunctional 1 u ^ p ∂TauCeti.multHaar ≤
            ∫⁻ v in Ioi (1 : ℝ),
              (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p ∂TauCeti.multHaar := by
          refine setLIntegral_mono_ae' measurableSet_Ioi ?_
          filter_upwards [TauCeti.ae_pos_multHaar] with v hv hv1
          have hmin : C.kTwoFunctional 1 u ≤ C.kTwoFunctional v u :=
            C.monotone_kTwoFunctional u (le_of_lt hv1)
          have h1 : ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional 1 u ≤
              ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u := by gcongr
          have hr := ENNReal.rpow_le_rpow h1 hp.le
          refine le_trans (le_of_eq ?_) hr
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hv _), ← Real.rpow_mul hv.le,
            show (-θ * p : ℝ) = -(p * θ) by ring]
        rw [lintegral_mul_const _ (by fun_prop),
          lintegral_Ioi_rpow_neg_multHaar_ar one_pos (mul_pos hp hθ0)] at hmono
        simpa using hmono
      have hsplit_int :
          (∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p ∂TauCeti.multHaar) =
            (∫⁻ v in Iic (1 : ℝ),
              (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p ∂TauCeti.multHaar) +
            ∫⁻ v in Ioi (1 : ℝ),
              (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p ∂TauCeti.multHaar := by
        rw [← lintegral_add_compl
          (fun v ↦ (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p)
          measurableSet_Iic, compl_Iic]
      rw [hsplit_int]
      refine le_trans ?_ (add_le_add hleft hright)
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      exact le_of_eq (by field_simp [hp.ne', hθ0.ne', h1θ.ne']; ring)
    have hmul : ENNReal.ofReal (p * θ * (1 - θ)) *
          (ENNReal.ofReal ((p * θ * (1 - θ))⁻¹) * C.kTwoFunctional 1 u ^ p) ≤
        ENNReal.ofReal (p * θ * (1 - θ)) *
          ∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p ∂TauCeti.multHaar := by
      gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity : p * θ * (1 - θ) ≠ 0), ENNReal.ofReal_one, one_mul] at hmul
    have hr := ENNReal.rpow_le_rpow hmul (one_div_pos.mpr hp).le
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le,
      ENNReal.ofReal_rpow_of_pos (by positivity), one_div] at hr
    simpa only [one_div] using hr

/-- **Completeness of `KTwoSpace θ q`** (under `C.IsSeparated` and sequential quasi-completeness
of `A₀` and `A₁`). -/
theorem KTwoSpace.isQuasiComplete (hsep : C.IsSeparated) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq : q ≠ 0) (hc₀ : NormedSpace.IsQuasiComplete A₀)
    (hc₁ : NormedSpace.IsQuasiComplete A₁) :
    NormedSpace.IsQuasiComplete (C.KTwoSpace θ q) := by
  have hQ := KTwoSpace.isQuasiNormedGroup (C := C) (θ := θ) hsep hq
  rw [NormedSpace.isQuasiComplete_iff]
  intro u hu
  rw [NormedSpace.isQuasiCauchy_iff] at hu
  set p₀ := NormedSpace.aokiRolewiczExponent C.K₀
  set p₁ := NormedSpace.aokiRolewiczExponent C.K₁
  have hp₀ : 0 < p₀ := NormedSpace.aokiRolewiczExponent_pos C.one_le_K₀
  have hp₁ : 0 < p₁ := NormedSpace.aokiRolewiczExponent_pos C.one_le_K₁
  have hN_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < (1 / 2 : ℝ) ^ k :=
    fun k ↦ hu ((1 / 2 : ℝ) ^ k) (by positivity)
  choose N_seq hN_seq using hN_ex
  let n : ℕ → ℕ := Nat.rec (N_seq 0) fun k prev ↦ max (prev + 1) (N_seq (k + 1))
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [n]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hn_ge : ∀ k : ℕ, N_seq k ≤ n k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hstep_norm : ∀ k : ℕ, ‖u (n (k + 1)) - u (n k)‖ < (1 / 2 : ℝ) ^ k := fun k ↦
    hN_seq k (n (k + 1)) ((hn_ge k).trans (hn_strict (Nat.lt_succ_self k)).le) (n k) (hn_ge k)
  let c_K : ℝ := if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ q.toReal⁻¹
  have hc_K : 0 < c_K := by
    dsimp [c_K]; split_ifs
    · exact one_pos
    · exact Real.rpow_pos_of_pos
        (mul_pos (mul_pos (ENNReal.toReal_pos hq ‹_›) hθ0) (sub_pos.mpr hθ1)) _
  have hdecomp : ∀ k : ℕ, ∃ (a₀ : A₀) (a₁ : A₁),
      C.fstToSum a₀ + C.sndToSum a₁ = (u (n (k + 1))).toSum - (u (n k)).toSum ∧
      ‖a₀‖ ≤ 2 * c_K * (1 / 2 : ℝ) ^ k ∧ ‖a₁‖ ≤ 2 * c_K * (1 / 2 : ℝ) ^ k := by
    intro k
    have hk_le : C.kTwoFunctional 1 ((u (n (k + 1))).toSum - (u (n k)).toSum) <
        ENNReal.ofReal (2 * c_K * (1 / 2 : ℝ) ^ k) := by
      have h1 := kTwoFunctional_le_kTwoMethodENorm C hθ0 hθ1 hq
        ((u (n (k + 1))).toSum - (u (n k)).toSum)
      rw [← KTwoSpace.toSum_sub, ← KTwoSpace.ofReal_norm] at h1
      refine h1.trans_lt ?_
      rw [← ENNReal.ofReal_mul hc_K.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      calc c_K * ‖u (n (k + 1)) - u (n k)‖
          < c_K * (1 / 2 : ℝ) ^ k := mul_lt_mul_of_pos_left (hstep_norm k) hc_K
        _ < 2 * c_K * (1 / 2 : ℝ) ^ k := by linarith [mul_pos hc_K (pow_pos (one_half_pos) k)]
    simp only [kTwoFunctional_def, iInf_lt_iff] at hk_le
    obtain ⟨a₀, a₁, hsum, hlt⟩ := hk_le
    have hlt_real : Real.sqrt (‖a₀‖ ^ 2 + (max (1 : ℝ) 0 * ‖a₁‖) ^ 2) <
        2 * c_K * (1 / 2 : ℝ) ^ k :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    have ha₀ : ‖a₀‖ ≤ 2 * c_K * (1 / 2 : ℝ) ^ k :=
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans hlt_real.le
    have ha₁ : ‖a₁‖ ≤ 2 * c_K * (1 / 2 : ℝ) ^ k := by
      have hsq : ‖a₁‖ ^ 2 ≤ ‖a₀‖ ^ 2 + (max (1 : ℝ) 0 * ‖a₁‖) ^ 2 := by
        simp only [max_eq_left zero_le_one, one_mul]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact (Real.le_sqrt_of_sq_le hsq).trans hlt_real.le
    exact ⟨a₀, a₁, hsum, ha₀, ha₁⟩
  choose a₀ a₁ ha_sum ha₀_bd ha₁_bd using hdecomp
  have hsumm₀ : Summable (fun k : ℕ ↦ ‖a₀ k‖ ^ p₀) := by
    have hgeom : Summable (fun k : ℕ ↦ (2 * c_K) ^ p₀ * ((1 / 2 : ℝ) ^ p₀) ^ k) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one (by norm_num) (by norm_num) hp₀)).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (C.quasi₀.norm_nonneg _) p₀)
      (fun k ↦ ?_) hgeom
    calc ‖a₀ k‖ ^ p₀ ≤ (2 * c_K * (1 / 2 : ℝ) ^ k) ^ p₀ :=
          Real.rpow_le_rpow (C.quasi₀.norm_nonneg _) (ha₀_bd k) hp₀.le
      _ = (2 * c_K) ^ p₀ * ((1 / 2 : ℝ) ^ p₀) ^ k := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ),
            ← Real.rpow_mul (by positivity), mul_comm (k : ℝ), Real.rpow_mul (by positivity),
            Real.rpow_natCast]
  have hsumm₁ : Summable (fun k : ℕ ↦ ‖a₁ k‖ ^ p₁) := by
    have hgeom : Summable (fun k : ℕ ↦ (2 * c_K) ^ p₁ * ((1 / 2 : ℝ) ^ p₁) ^ k) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one (by norm_num) (by norm_num) hp₁)).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (C.quasi₁.norm_nonneg _) p₁)
      (fun k ↦ ?_) hgeom
    calc ‖a₁ k‖ ^ p₁ ≤ (2 * c_K * (1 / 2 : ℝ) ^ k) ^ p₁ :=
          Real.rpow_le_rpow (C.quasi₁.norm_nonneg _) (ha₁_bd k) hp₁.le
      _ = (2 * c_K) ^ p₁ * ((1 / 2 : ℝ) ^ p₁) ^ k := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ),
            ← Real.rpow_mul (by positivity), mul_comm (k : ℝ), Real.rpow_mul (by positivity),
            Real.rpow_natCast]
  obtain ⟨l₀, hl₀⟩ := C.quasi₀.exists_quasiTendsto_partialSum_of_summable_rpow hc₀ hsumm₀
  obtain ⟨l₁, hl₁⟩ := C.quasi₁.exists_quasiTendsto_partialSum_of_summable_rpow hc₁ hsumm₁
  rw [NormedSpace.quasiTendsto_iff] at hl₀ hl₁
  set limitSum : C.SumType := (u (n 0)).toSum + (C.fstToSum l₀ + C.sndToSum l₁)
  have htel : ∀ M : ℕ, (u (n M)).toSum = (u (n 0)).toSum +
      (C.fstToSum (∑ k ∈ Finset.range M, a₀ k) + C.sndToSum (∑ k ∈ Finset.range M, a₁ k)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_add]
      calc (u (n (M + 1))).toSum
          = (u (n M)).toSum + ((u (n (M + 1))).toSum - (u (n M)).toSum) :=
            (add_sub_cancel _ _).symm
        _ = (u (n 0)).toSum + (C.fstToSum (∑ k ∈ Finset.range M, a₀ k) +
              C.sndToSum (∑ k ∈ Finset.range M, a₁ k)) +
              (C.fstToSum (a₀ M) + C.sndToSum (a₁ M)) := by rw [ha_sum M, ih]
        _ = _ := by abel
  have hK2_lim : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun M : ℕ ↦ C.kTwoFunctional t (limitSum - (u (n M)).toSum)) atTop (𝓝 0) := by
    intro t ht
    have hbd : ∀ M : ℕ, C.kTwoFunctional t (limitSum - (u (n M)).toSum) ≤
        ENNReal.ofReal (Real.sqrt (‖l₀ - ∑ k ∈ Finset.range M, a₀ k‖ ^ 2 +
          (t * ‖l₁ - ∑ k ∈ Finset.range M, a₁ k‖) ^ 2)) := fun M ↦ by
      have hdiff : limitSum - (u (n M)).toSum =
          C.fstToSum (l₀ - ∑ k ∈ Finset.range M, a₀ k) +
            C.sndToSum (l₁ - ∑ k ∈ Finset.range M, a₁ k) := by
        rw [htel M, map_sub, map_sub]; dsimp only [limitSum]; abel
      simpa [max_eq_left ht] using C.kTwoFunctional_le_of_decomp (t := t) hdiff.symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) hbd
    have hl₀' : Tendsto (fun M : ℕ ↦ ‖l₀ - ∑ k ∈ Finset.range M, a₀ k‖) atTop (𝓝 0) := by
      simpa only [C.quasi₀.norm_sub_rev] using hl₀
    have hl₁' : Tendsto (fun M : ℕ ↦ ‖l₁ - ∑ k ∈ Finset.range M, a₁ k‖) atTop (𝓝 0) := by
      simpa only [C.quasi₁.norm_sub_rev] using hl₁
    have hsq : Tendsto (fun M : ℕ ↦
        Real.sqrt (‖l₀ - ∑ k ∈ Finset.range M, a₀ k‖ ^ 2 +
          (t * ‖l₁ - ∑ k ∈ Finset.range M, a₁ k‖) ^ 2)) atTop (𝓝 0) := by
      simpa using ((hl₀'.pow 2).add ((hl₁'.const_mul t).pow 2)).sqrt
    exact (ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto).comp hsq
  have hliminf_mul : ∀ {c : ℝ≥0∞}, c ≠ ∞ → ∀ g : ℕ → ℝ≥0∞,
      liminf (fun M ↦ c * g M) atTop = c * liminf g atTop := fun {c} hc g ↦ by
    have hm : Monotone (c * ·) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h bot_le
    exact (hm.map_liminf_of_continuousAt (F := atTop) g
      (ENNReal.Tendsto.const_mul (tendsto_id : Tendsto id (𝓝 (liminf g atTop)) _)
        (Or.inr hc))).symm
  have hFatou : ∀ N₀ : ℕ, C.kTwoMethodENorm θ q (limitSum - (u (n N₀)).toSum) ≤
      ENNReal.ofReal (max C.K₀ C.K₁) *
        liminf (fun M : ℕ ↦ C.kTwoMethodENorm θ q ((u (n M)).toSum - (u (n N₀)).toSum))
          atTop := by
    intro N₀
    have hpt_t : ∀ t : ℝ, 0 < t → C.kTwoFunctional t (limitSum - (u (n N₀)).toSum) ≤
        ENNReal.ofReal (max C.K₀ C.K₁) *
          liminf (fun M : ℕ ↦ C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum))
            atTop := by
      intro t ht
      have htri : ∀ M : ℕ, C.kTwoFunctional t (limitSum - (u (n N₀)).toSum) ≤
          ENNReal.ofReal (max C.K₀ C.K₁) *
            (C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum) +
             C.kTwoFunctional t (limitSum - (u (n M)).toSum)) := fun M ↦ by
        have hadd : ((u (n M)).toSum - (u (n N₀)).toSum) + (limitSum - (u (n M)).toSum) =
            limitSum - (u (n N₀)).toSum := by abel
        simpa [hadd] using C.kTwoFunctional_add_le t
          ((u (n M)).toSum - (u (n N₀)).toSum) (limitSum - (u (n M)).toSum)
      have hlim_rhs : Tendsto (fun M : ℕ ↦
          ENNReal.ofReal (max C.K₀ C.K₁) * C.kTwoFunctional t (limitSum - (u (n M)).toSum))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul
          (a := ENNReal.ofReal (max C.K₀ C.K₁)) (hK2_lim t ht.le) (Or.inr ENNReal.ofReal_ne_top)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have h1 : ∀ᶠ M in atTop, C.kTwoFunctional t (limitSum - (u (n N₀)).toSum) ≤
          ENNReal.ofReal (max C.K₀ C.K₁) * C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum) +
            (ε : ℝ≥0∞) := by
        filter_upwards [(ENNReal.tendsto_nhds_zero.mp hlim_rhs) ε (ENNReal.coe_pos.mpr hε)]
          with M hM
        exact (htri M).trans (by rw [mul_add]; gcongr)
      have hle_liminf : C.kTwoFunctional t (limitSum - (u (n N₀)).toSum) ≤
          liminf (fun M : ℕ ↦ ENNReal.ofReal (max C.K₀ C.K₁) *
            C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum) + (ε : ℝ≥0∞)) atTop :=
        le_liminf_of_le (by isBoundedDefault) h1
      refine hle_liminf.trans ?_
      have hadd_mono : Monotone (fun x : ℝ≥0∞ ↦ x + (ε : ℝ≥0∞)) :=
        fun _ _ h ↦ add_le_add_left h _
      have hadd_map := (hadd_mono.map_liminf_of_continuousAt (F := atTop)
        (fun M ↦ ENNReal.ofReal (max C.K₀ C.K₁) *
          C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum))
        (continuous_id.add continuous_const).continuousAt).symm
      dsimp only [Function.comp_def] at hadd_map
      rw [hadd_map, hliminf_mul ENNReal.ofReal_ne_top]
    rcases eq_or_ne q ∞ with rfl | hqtop
    · simp only [kTwoMethodENorm_def, ENNReal.top_ne_zero, ↓reduceIte]
      refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
      have hstep1 : ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (limitSum - (u (n N₀)).toSum) ≤
          ENNReal.ofReal (t ^ (-θ)) * (ENNReal.ofReal (max C.K₀ C.K₁) *
            liminf (fun M ↦ C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum)) atTop) := by
        gcongr; exact hpt_t t ht
      refine hstep1.trans ?_
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (t ^ (-θ))), mul_assoc,
        ← hliminf_mul ENNReal.ofReal_ne_top]
      gcongr
      refine liminf_le_liminf (Eventually.of_forall fun M ↦ ?_)
        (by isBoundedDefault) (by isBoundedDefault)
      exact le_iSup₂_of_le t ht le_rfl
    · simp only [kTwoMethodENorm_def, hq, hqtop, ↓reduceIte]
      set p := q.toReal
      have hp : 0 < p := ENNReal.toReal_pos hq hqtop
      have hmeas : ∀ M : ℕ, Measurable (fun t : ℝ ↦
          (ENNReal.ofReal (t ^ (-θ)) *
            C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum)) ^ p) := fun M ↦
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-θ))).mul
          (C.measurable_kTwoFunctional _)).pow_const p
      have hFatou_int : ∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) *
            C.kTwoFunctional t (limitSum - (u (n N₀)).toSum)) ^ p ∂TauCeti.multHaar ≤
          ENNReal.ofReal (max C.K₀ C.K₁) ^ p *
            liminf (fun M ↦ ∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) *
              C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum)) ^ p ∂TauCeti.multHaar)
              atTop := by
        have h1 : ∀ᵐ t ∂TauCeti.multHaar,
            (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (limitSum - (u (n N₀)).toSum)) ^ p ≤
              ENNReal.ofReal (max C.K₀ C.K₁) ^ p *
                liminf (fun M ↦ (ENNReal.ofReal (t ^ (-θ)) *
                  C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum)) ^ p) atTop := by
          filter_upwards [TauCeti.ae_pos_multHaar] with t ht
          have hmul_pt : ENNReal.ofReal (t ^ (-θ)) *
                C.kTwoFunctional t (limitSum - (u (n N₀)).toSum) ≤
              ENNReal.ofReal (t ^ (-θ)) * (ENNReal.ofReal (max C.K₀ C.K₁) *
                liminf (fun M ↦ C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum))
                  atTop) := by
            gcongr; exact hpt_t t ht
          have hpow := ENNReal.rpow_le_rpow hmul_pt hp.le
          refine hpow.trans_eq ?_
          rw [show ENNReal.ofReal (t ^ (-θ)) * (ENNReal.ofReal (max C.K₀ C.K₁) *
                liminf (fun M ↦ C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum)) atTop) =
              ENNReal.ofReal (max C.K₀ C.K₁) * (ENNReal.ofReal (t ^ (-θ)) *
                liminf (fun M ↦ C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum)) atTop)
              by ring,
            ← hliminf_mul ENNReal.ofReal_ne_top,
            ENNReal.mul_rpow_of_nonneg _ _ hp.le]
          congr 1
          have hmono_p : Monotone (fun x : ℝ≥0∞ ↦ x ^ p) :=
            fun _ _ h ↦ ENNReal.rpow_le_rpow h hp.le
          exact hmono_p.map_liminf_of_continuousAt
            (fun M ↦ ENNReal.ofReal (t ^ (-θ)) *
              C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum))
            ENNReal.continuous_rpow_const.continuousAt
        calc ∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) *
                C.kTwoFunctional t (limitSum - (u (n N₀)).toSum)) ^ p ∂TauCeti.multHaar
            ≤ ∫⁻ t, ENNReal.ofReal (max C.K₀ C.K₁) ^ p *
                liminf (fun M ↦ (ENNReal.ofReal (t ^ (-θ)) *
                  C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum)) ^ p) atTop
                ∂TauCeti.multHaar := lintegral_mono_ae h1
          _ = ENNReal.ofReal (max C.K₀ C.K₁) ^ p *
                ∫⁻ t, liminf (fun M ↦ (ENNReal.ofReal (t ^ (-θ)) *
                  C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum)) ^ p) atTop
                  ∂TauCeti.multHaar := lintegral_const_mul _ (Measurable.liminf hmeas)
          _ ≤ ENNReal.ofReal (max C.K₀ C.K₁) ^ p *
                liminf (fun M ↦ ∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) *
                  C.kTwoFunctional t ((u (n M)).toSum - (u (n N₀)).toSum)) ^ p
                  ∂TauCeti.multHaar) atTop := by
              gcongr; exact lintegral_liminf_le hmeas
      have hr := ENNReal.rpow_le_rpow hFatou_int (one_div_pos.mpr hp).le
      refine hr.trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      congr 1
      have hmono_inv : Monotone (fun x : ℝ≥0∞ ↦ x ^ (1 / p)) :=
        fun _ _ h ↦ ENNReal.rpow_le_rpow h (one_div_pos.mpr hp).le
      exact hmono_inv.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt
  have hlim_tail : ∀ k : ℕ,
      C.kTwoMethodENorm θ q (limitSum - (u (n k)).toSum) ≤
        ENNReal.ofReal (max C.K₀ C.K₁ * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hbd_M : ∀ M ≥ k,
        C.kTwoMethodENorm θ q ((u (n M)).toSum - (u (n k)).toSum) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro M hMk
      rw [← KTwoSpace.toSum_sub, ← KTwoSpace.ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      exact (hN_seq k (n M) ((hn_ge k).trans (hn_strict.monotone hMk)) (n k) (hn_ge k)).le
    have hli : liminf (fun M : ℕ ↦
          C.kTwoMethodENorm θ q ((u (n M)).toSum - (u (n k)).toSum)) atTop ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
      obtain ⟨M, hMb, hMc⟩ := (hb.and (eventually_atTop.mpr ⟨k, hbd_M⟩)).exists
      exact hMb.trans hMc
    refine (hFatou k).trans ?_
    rw [ENNReal.ofReal_mul (C.K₀_pos.trans_le (le_max_left _ _)).le]
    gcongr
  have hlim_mem : limitSum ∈ C.kTwoSubgroup θ q := by
    rw [C.mem_kTwoSubgroup_iff]
    have hsum_eq : limitSum = (limitSum - (u (n 0)).toSum) + (u (n 0)).toSum := by abel
    rw [hsum_eq]
    refine (C.kTwoMethodENorm_add_le θ q _ _).trans_lt ?_
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact (hlim_tail 0).trans_lt ENNReal.ofReal_lt_top
    · exact C.mem_kTwoSubgroup_iff.mp (u (n 0)).mem
  let l : C.KTwoSpace θ q := ⟨limitSum, hlim_mem⟩
  refine ⟨l, ?_⟩
  rw [NormedSpace.quasiTendsto_iff_forall_lt hQ.norm_nonneg]
  intro ε hε
  have hKpos : 0 < C.kTwoQuasiModulus q := C.kTwoQuasiModulus_pos q
  obtain ⟨N₁, hN₁⟩ := hu (ε / (2 * C.kTwoQuasiModulus q)) (by positivity)
  have hsub_tend : Tendsto (fun k : ℕ ↦ ‖u (n k) - l‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (max C.K₀ C.K₁))
      (fun k ↦ hQ.norm_nonneg _) (fun k ↦ ?_)
    rw [hQ.norm_sub_rev,
      ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (C.K₀_pos.trans_le (le_max_left _ _)).le
        (by positivity)),
      KTwoSpace.ofReal_norm, KTwoSpace.toSum_sub]
    simpa [l] using hlim_tail k
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hsub_tend) (ε / (2 * C.kTwoQuasiModulus q))
    (by positivity)
  let k := max N₁ k₀
  have hnk : N₁ ≤ n k := (le_max_left N₁ k₀).trans (hn_strict.id_le k)
  have hnk_dist : ‖u (n k) - l‖ < ε / (2 * C.kTwoQuasiModulus q) := by
    have hk := hk₀ k (le_max_right N₁ k₀)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hQ.norm_nonneg _)] using hk
  refine ⟨N₁, fun m hm ↦ ?_⟩
  calc ‖u m - l‖
      ≤ C.kTwoQuasiModulus q * (‖u m - u (n k)‖ + ‖u (n k) - l‖) :=
        hQ.norm_sub_le_sub_add_sub (u m) (u (n k)) l
    _ < C.kTwoQuasiModulus q *
          (ε / (2 * C.kTwoQuasiModulus q) + ε / (2 * C.kTwoQuasiModulus q)) :=
        mul_lt_mul_of_pos_left (add_lt_add (hN₁ m hm (n k) hnk) hnk_dist) hKpos
    _ = ε := by field_simp [hKpos.ne']; ring

/-- **Completeness of `ApproxScaleSpace s τ`** for `s > 0` and `τ ≠ 0`
(under `C.IsSeparated` and sequential quasi-completeness of `A₀` and `A₁`). -/
theorem ApproxScaleSpace.isQuasiComplete (hsep : C.IsSeparated) {s : ℝ} (hs : 0 < s)
    {τ : ℝ≥0∞} (hτ : τ ≠ 0) (hc₀ : NormedSpace.IsQuasiComplete A₀)
    (hc₁ : NormedSpace.IsQuasiComplete A₁) :
    NormedSpace.IsQuasiComplete (C.ApproxScaleSpace s τ) := by
  let θ : ℝ := (s + 1)⁻¹
  have hs1 : 0 < s + 1 := by linarith
  have hθ0 : 0 < θ := inv_pos.mpr hs1
  have hθ1 : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hs_eq : (1 - θ) / θ = s := by
    dsimp [θ]; field_simp [hs1.ne']; ring
  let q : ℝ≥0∞ := if τ = ∞ then ∞ else ENNReal.ofReal (τ.toReal * (s + 1))
  have hq0 : q ≠ 0 := by
    rcases eq_or_ne τ ∞ with rfl | hτtop
    · simp [q]
    · simp only [q, hτtop, ↓reduceIte]
      exact (ENNReal.ofReal_pos.mpr (mul_pos (ENNReal.toReal_pos hτ hτtop) hs1)).ne'
  have hτ_eq : (if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal)) = τ := by
    rcases eq_or_ne τ ∞ with rfl | hτtop
    · simp [q]
    · have hqtop : q ≠ ∞ := by
        simp only [q, hτtop, ↓reduceIte, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true]
      have hqt : q.toReal = τ.toReal * (s + 1) := by
        simp only [q, hτtop, ↓reduceIte,
          ENNReal.toReal_ofReal (mul_pos (ENNReal.toReal_pos hτ hτtop) hs1).le]
      simp only [hqtop, ↓reduceIte, hqt]
      dsimp [θ]
      rw [mul_left_comm, inv_mul_cancel₀ hs1.ne', mul_one, ENNReal.ofReal_toReal hτtop]
  have hKcomp := KTwoSpace.isQuasiComplete (C := C) hsep hθ0 hθ1 hq0 hc₀ hc₁
  have hQA := ApproxScaleSpace.isQuasiNormedGroup (C := C) (s := s) hsep hτ
  have hQK := KTwoSpace.isQuasiNormedGroup (C := C) (θ := θ) hsep hq0
  let c₁ : ℝ := Real.sqrt 2 * (if q = ∞ then (1 : ℝ) else θ ^ (-q.toReal⁻¹))
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]; split_ifs
    · positivity
    · exact mul_pos (Real.sqrt_pos.mpr two_pos) (Real.rpow_pos_of_pos hθ0 _)
  let c₂ : ℝ := if q = ∞ then (1 : ℝ) else θ ^ q.toReal⁻¹
  have hc₂_pos : 0 < c₂ := by
    dsimp [c₂]; split_ifs
    · exact one_pos
    · exact Real.rpow_pos_of_pos hθ0 _
  have hmemK : ∀ x : C.ApproxScaleSpace s τ, x.toSum ∈ C.kTwoSubgroup θ q := fun x ↦ by
    rw [C.mem_kTwoSubgroup_iff]
    have hle := C.kTwoMethodENorm_rpow_le_approxScaleENorm hθ0 hθ1 hq0 x.toSum
    rw [hs_eq, hτ_eq] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hθ0.le (C.mem_approxScaleSubgroup_iff.mp x.mem).ne))
  have htoK : ∀ x : C.ApproxScaleSpace s τ,
      ENNReal.ofReal ‖(⟨x.toSum, hmemK x⟩ : C.KTwoSpace θ q)‖ ≤
        ENNReal.ofReal c₁ * ENNReal.ofReal ‖x‖ ^ θ := fun x ↦ by
    rw [KTwoSpace.ofReal_norm, ApproxScaleSpace.ofReal_norm]
    have hle := C.kTwoMethodENorm_rpow_le_approxScaleENorm hθ0 hθ1 hq0 x.toSum
    rwa [hs_eq, hτ_eq] at hle
  have hmemA : ∀ y : C.KTwoSpace θ q, y.toSum ∈ C.approxScaleSubgroup s τ := fun y ↦ by
    rw [C.mem_approxScaleSubgroup_iff]
    have hle := C.approxScaleENorm_rpow_le_kTwoMethodENorm hθ0 hθ1 hq0 y.toSum
    rw [hs_eq, hτ_eq] at hle
    have hlt := hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (C.mem_kTwoSubgroup_iff.mp y.mem))
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hθ0] at hlt
    exact (lt_irrefl ∞ hlt)
  have htoA : ∀ y : C.KTwoSpace θ q,
      ENNReal.ofReal ‖(⟨y.toSum, hmemA y⟩ : C.ApproxScaleSpace s τ)‖ ^ θ ≤
        ENNReal.ofReal c₂ * ENNReal.ofReal ‖y‖ := fun y ↦ by
    rw [ApproxScaleSpace.ofReal_norm, KTwoSpace.ofReal_norm]
    have hle := C.approxScaleENorm_rpow_le_kTwoMethodENorm hθ0 hθ1 hq0 y.toSum
    rwa [hs_eq, hτ_eq] at hle
  rw [NormedSpace.isQuasiComplete_iff]
  intro u hu
  rw [NormedSpace.isQuasiCauchy_iff] at hu
  let v : ℕ → C.KTwoSpace θ q := fun m ↦ ⟨(u m).toSum, hmemK (u m)⟩
  have hv : NormedSpace.IsQuasiCauchy v := by
    rw [NormedSpace.isQuasiCauchy_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ((ε / c₁) ^ θ⁻¹) (by positivity)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hdiff : v m - v k = ⟨(u m - u k).toSum, hmemK (u m - u k)⟩ := by
      apply KTwoSpace.ext; rfl
    have hle_e := htoK (u m - u k)
    rw [← hdiff, ENNReal.ofReal_rpow_of_nonneg (hQA.norm_nonneg _) hθ0.le,
      ← ENNReal.ofReal_mul hc₁_pos.le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₁_pos.le
        (Real.rpow_nonneg (hQA.norm_nonneg _) θ))] at hle_e
    calc ‖v m - v k‖
        ≤ c₁ * ‖u m - u k‖ ^ θ := hle_e
      _ < c₁ * ((ε / c₁) ^ θ⁻¹) ^ θ := by
          refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hQA.norm_nonneg _)
            (hN m hm k hk) hθ0) hc₁_pos
      _ = ε := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ0.ne', Real.rpow_one,
            mul_div_cancel₀ _ hc₁_pos.ne']
  rw [NormedSpace.isQuasiComplete_iff] at hKcomp
  obtain ⟨lK, hlK⟩ := hKcomp v hv
  rw [NormedSpace.quasiTendsto_iff_forall_lt hQK.norm_nonneg] at hlK
  let l : C.ApproxScaleSpace s τ := ⟨lK.toSum, hmemA lK⟩
  refine ⟨l, ?_⟩
  rw [NormedSpace.quasiTendsto_iff_forall_lt hQA.norm_nonneg]
  intro ε hε
  obtain ⟨N, hN⟩ := hlK (ε ^ θ / c₂) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hdiff : u m - l = ⟨(v m - lK).toSum, hmemA (v m - lK)⟩ := by
    apply ApproxScaleSpace.ext; rfl
  have hle_e := htoA (v m - lK)
  rw [← hdiff, ENNReal.ofReal_rpow_of_nonneg (hQA.norm_nonneg _) hθ0.le,
    ← ENNReal.ofReal_mul hc₂_pos.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₂_pos.le (hQK.norm_nonneg _))] at hle_e
  have hrpow : ‖u m - l‖ ^ θ < ε ^ θ :=
    hle_e.trans_lt (calc c₂ * ‖v m - lK‖ < c₂ * (ε ^ θ / c₂) :=
        mul_lt_mul_of_pos_left (hN m hm) hc₂_pos
      _ = ε ^ θ := mul_div_cancel₀ _ hc₂_pos.ne')
  exact (Real.rpow_lt_rpow_iff (hQA.norm_nonneg _) hε.le hθ0).mp hrpow

end Bilateral

end GroupCouple

end Interpolation

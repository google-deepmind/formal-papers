/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Fourier.PittInequality
import PaperLib.Analysis.Fourier.RadialRearrangement
import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.DecreasingRearrangement
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pitt's Weighted Fourier Inequality on Schwartz Space

On a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E ≥ 1`
equipped with Lebesgue measure (`volume`), this module proves **Pitt's weighted Fourier
inequality** on Schwartz space `𝓢(E, ℂ)` for the full exponent range `1 < r₂ ≤ r₁ < ∞` and
nonnegative weights `s₁, s₂ ≥ 0` (`MeasureTheory.exists_pitt_inequality_schwartz`), extending
`MeasureTheory.exists_pitt_inequality_const_of_le_two` via Parseval duality on `𝓢(E, ℂ)` (`r₁ ≥ 2`)
and dyadic Lorentz summation (`1 < r₂ ≤ r₁ < 2`, `s₂ = 0 < s₁`).

## Main declarations

* `MeasureTheory.exists_pitt_inequality_schwartz`: Pitt's weighted Fourier inequality for all
  `1 < r₂ ≤ r₁ < ∞` and `s₁, s₂ ≥ 0` on Schwartz space `𝓢(E, ℂ)`.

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
  rw [ae_iff]
  simp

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

end Helpers

section SchwartzPitt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Subcritical unweighted-input Pitt inequality for `1 < r₂ ≤ r₁ < 2` and `s₂ = 0 < s₁`,
proved via Calderón–Plancherel rearrangement splitting and dyadic Lorentz summation. -/
private lemma exists_pitt_inequality_zero_s₂_lt_two (hd : 1 ≤ Module.finrank ℝ E)
    {r₁ r₂ s₁ : ℝ} (hr₂_gt : 1 < r₂) (hr₁₂ : r₂ ≤ r₁) (hr₁_lt : r₁ < 2)
    (hs₁_pos : 0 < s₁) (hs₁_sub : r₁ * s₁ < (Module.finrank ℝ E : ℝ))
    (hscale : s₁ = (Module.finrank ℝ E : ℝ) * (1 / r₁ + 1 / r₂ - 1)) :
    ∃ c > 0, ∀ f : E → ℂ, Integrable f volume →
      eLpNorm (fun ξ ↦ ‖ξ‖ ^ (-s₁) • 𝓕 f ξ) (ENNReal.ofReal r₁) volume ≤
        ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal r₂) volume := by
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂_gt
  have hr₁_pos : 0 < r₁ := hr₂_pos.trans_le hr₁₂
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set ω₀ : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω₀_pos : 0 < ω₀ := unitBallVol_pos hd
  have hscale0 : s₁ = 0 + d * (1 / r₁ + 1 / r₂ - 1) := by simpa using hscale
  have hs₂_sub0 : r₂ / (r₂ - 1) * (0 : ℝ) < d := by simpa using hd_pos
  obtain ⟨C_brad, hC_brad_top, hbrad_all⟩ :=
    lintegral_eHardyOp_pitt_bound hd_pos hr₂_gt hr₁₂ hs₁_sub hs₂_sub0 hscale0
  have hgap : 0 < r₁ / r₂ - r₁ / 2 := by
    have : r₁ / 2 < r₁ / r₂ := div_lt_div_of_pos_left hr₁_pos (by linarith) (by linarith : r₂ < 2)
    linarith
  set ρ : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-(r₁ / r₂ - r₁ / 2)))
  have hρ_lt_one : ρ < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C_dyad : ℝ≥0∞ := (1 - ρ)⁻¹
  have hC_dyad_top : C_dyad ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ_lt_one).ne'
  set C_tail0 : ℝ≥0∞ := 1 + C_dyad
  set K_tot : ℝ≥0∞ :=
    2 * (ENNReal.ofReal (2 ^ r₁) *
      (C_brad + ENNReal.ofReal (2 ^ (r₁ / 2)) * C_tail0)) *
      ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d))
  have hK_top : K_tot ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ?_) ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hC_brad_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨by simp, hC_dyad_top⟩)⟩)
  let c_raw : ℝ := (K_tot ^ (1 / r₁)).toReal
  refine ⟨max c_raw 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun f hf ↦ ?_⟩
  set W_in := eLpNorm f (ENNReal.ofReal r₂) volume
  rcases eq_or_ne W_in ⊤ with hW_top | hW_fin
  · rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).ne']
    exact le_top
  · let f_star : ℝ → ℝ≥0∞ := volume.decreasingRearrangement (fun x ↦ ‖f x‖ₑ)
    have hf_anti : Antitone f_star := volume.antitone_decreasingRearrangement _
    have hf_meas : Measurable f_star := volume.measurable_decreasingRearrangement _
    set I : ℝ≥0∞ := ∫⁻ u in Ioi (0 : ℝ), f_star u ^ r₂
    have hI_eq : I = W_in ^ r₂ := by
      dsimp only [I, W_in]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr₂_pos).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr₂_pos.le,
        one_div, ENNReal.rpow_inv_rpow hr₂_pos.ne',
        ← volume.lintegral_rpow_decreasingRearrangement hf.aestronglyMeasurable.eNorm hr₂_pos]
    have hI_lt : I < ⊤ := hI_eq ▸ ENNReal.rpow_lt_top_of_nonneg hr₂_pos.le hW_fin
    have hI_fin : ∫⁻ u in Ioi (0 : ℝ),
        (ENNReal.ofReal u) ^ (r₂ * (0 : ℝ) / d) * f_star u ^ r₂ < ⊤ := by
      simpa [I] using hI_lt
    have hweak_int : ∫⁻ v in Ioi (0 : ℝ),
        (ENNReal.ofReal v) ^ (r₁ / r₂ - 1) * f_star v ^ r₁ ≤ I ^ (r₁ / r₂) := by
      have hdiff_nonneg : 0 ≤ r₁ / r₂ - 1 := sub_nonneg.mpr ((one_le_div hr₂_pos).mpr hr₁₂)
      have hpt : ∀ v : ℝ, 0 < v →
          (ENNReal.ofReal v) ^ (r₁ / r₂ - 1) * f_star v ^ r₁ ≤
            I ^ (r₁ / r₂ - 1) * f_star v ^ r₂ := by
        intro v hv
        have hvp : ENNReal.ofReal v ≠ 0 ∧ ENNReal.ofReal v ≠ ∞ :=
          ⟨(ENNReal.ofReal_pos.mpr hv).ne', ENNReal.ofReal_ne_top⟩
        have hw0 : ENNReal.ofReal v * f_star v ^ r₂ ≤ I := by
          rw [hI_eq]
          dsimp only [W_in]
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr₂_pos).ne'
            ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr₂_pos.le,
            one_div, ENNReal.rpow_inv_rpow hr₂_pos.ne']
          exact mul_decreasingRearrangement_rpow_le hf.aestronglyMeasurable.eNorm hr₂_pos hv.le
        have hw1 : f_star v ^ r₂ ≤ (ENNReal.ofReal v) ^ (-1 : ℝ) * I := by
          have hmul := mul_le_mul_right hw0 ((ENNReal.ofReal v) ^ (-1 : ℝ))
          rw [ENNReal.rpow_neg_one, ← mul_assoc,
            ENNReal.inv_mul_cancel hvp.1 hvp.2, one_mul] at hmul
          rw [ENNReal.rpow_neg_one]
          exact hmul
        have hw_pow := ENNReal.rpow_le_rpow hw1 hdiff_nonneg
        rw [ENNReal.mul_rpow_of_nonneg _ _ hdiff_nonneg,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hw_pow
        have hsplit_r₁ : f_star v ^ r₁ = f_star v ^ (r₂ * (r₁ / r₂ - 1)) * f_star v ^ r₂ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr₂_pos.le hdiff_nonneg) hr₂_pos.le]
          congr 1
          field_simp [hr₂_pos.ne']
          ring
        calc (ENNReal.ofReal v) ^ (r₁ / r₂ - 1) * f_star v ^ r₁
            ≤ (ENNReal.ofReal v) ^ (r₁ / r₂ - 1) *
                (((ENNReal.ofReal v) ^ (-1 * (r₁ / r₂ - 1)) * I ^ (r₁ / r₂ - 1)) *
                  f_star v ^ r₂) := by
              rw [hsplit_r₁]
              gcongr
          _ = ((ENNReal.ofReal v) ^ (r₁ / r₂ - 1) * (ENNReal.ofReal v) ^ (-1 * (r₁ / r₂ - 1))) *
                (I ^ (r₁ / r₂ - 1) * f_star v ^ r₂) := by ring
          _ = I ^ (r₁ / r₂ - 1) * f_star v ^ r₂ := by
              rw [← ENNReal.rpow_add _ _ hvp.1 hvp.2,
                show (r₁ / r₂ - 1) + -1 * (r₁ / r₂ - 1) = 0 by ring, ENNReal.rpow_zero, one_mul]
      refine (setLIntegral_mono' measurableSet_Ioi hpt).trans_eq ?_
      rw [lintegral_const_mul _ (by fun_prop)]
      change I ^ (r₁ / r₂ - 1) * I = I ^ (r₁ / r₂)
      conv_lhs => rhs; rw [← ENNReal.rpow_one I]
      rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff_nonneg zero_le_one,
        sub_add_cancel]
    have htail_int : ∫⁻ v in Ioi (0 : ℝ),
        (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
          (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2) ≤
        C_dyad * I ^ (r₁ / r₂) := by
      have hhalf_pos : 0 < r₁ / 2 := by positivity
      have hhalf_le : r₁ / 2 ≤ 1 := by linarith
      have hdyad_pt : ∀ v : ℝ, 0 < v →
          (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2) ≤
            ∑' k : ℕ, (ENNReal.ofReal (2 ^ k * v)) ^ (r₁ / 2) * f_star (2 ^ k * v) ^ r₁ := by
        intro v hv
        have hcov : Ioi v ⊆ ⋃ k : ℕ, Ioc ((2 : ℝ) ^ k * v) ((2 : ℝ) ^ (k + 1) * v) := by
          intro s hs
          simp only [mem_Ioi] at hs
          have hex : ∃ m : ℕ, s ≤ (2 : ℝ) ^ (m + 1) * v := by
            by_cases hsv : 1 ≤ s / v
            · obtain ⟨k, hk⟩ := exists_nat_pow_near hsv one_lt_two
              refine ⟨k, ?_⟩
              have h1 : s < (2 : ℝ) ^ (k + 1) * v := (div_lt_iff₀ hv).mp hk.2
              exact h1.le
            · push Not at hsv
              refine ⟨0, ?_⟩
              have h1 : s < v := (div_lt_one hv).mp hsv
              norm_num; linarith
          have hm_le : s ≤ (2 : ℝ) ^ (Nat.find hex + 1) * v := Nat.find_spec hex
          have hm_gt : (2 : ℝ) ^ (Nat.find hex) * v < s := by
            rcases hfind : Nat.find hex with _ | m'
            · simpa using hs
            · exact lt_of_not_ge (Nat.find_min hex (by omega))
          exact mem_iUnion.mpr ⟨Nat.find hex, ⟨hm_gt, hm_le⟩⟩
        have hsum_le : ∫⁻ s in Ioi v, f_star s ^ (2 : ℝ) ≤
            ∑' k : ℕ, ENNReal.ofReal (2 ^ k * v) * f_star (2 ^ k * v) ^ (2 : ℝ) := by
          calc ∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)
              ≤ ∫⁻ s in ⋃ k : ℕ, Ioc ((2 : ℝ) ^ k * v) ((2 : ℝ) ^ (k + 1) * v),
                  f_star s ^ (2 : ℝ) := lintegral_mono_set hcov
            _ ≤ ∑' k : ℕ, ∫⁻ s in Ioc ((2 : ℝ) ^ k * v) ((2 : ℝ) ^ (k + 1) * v),
                  f_star s ^ (2 : ℝ) := lintegral_iUnion_le _ _
            _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 ^ k * v) * f_star (2 ^ k * v) ^ (2 : ℝ) := by
                refine tsum_le_tsum fun k ↦ ?_
                calc ∫⁻ s in Ioc ((2 : ℝ) ^ k * v) ((2 : ℝ) ^ (k + 1) * v), f_star s ^ (2 : ℝ)
                    ≤ ∫⁻ _ in Ioc ((2 : ℝ) ^ k * v) ((2 : ℝ) ^ (k + 1) * v),
                        f_star ((2 : ℝ) ^ k * v) ^ (2 : ℝ) :=
                      setLIntegral_mono (by fun_prop) fun s hs ↦
                        ENNReal.rpow_le_rpow (hf_anti hs.1.le) zero_le_two
                  _ = ENNReal.ofReal (2 ^ k * v) * f_star (2 ^ k * v) ^ (2 : ℝ) := by
                      rw [setLIntegral_const, Real.volume_Ioc,
                        show (2 : ℝ) ^ (k + 1) * v - (2 : ℝ) ^ k * v = 2 ^ k * v by
                          rw [_root_.pow_succ]; ring, mul_comm]
        have hrpow_sum :
            ∀ (a : ℕ → ℝ≥0∞), (∑' k : ℕ, a k) ^ (r₁ / 2) ≤ ∑' k : ℕ, a k ^ (r₁ / 2) := by
          intro a
          rw [tsum_eq_iSup_sum]
          have hsup : (⨆ s : Finset ℕ, ∑ k ∈ s, a k) ^ (r₁ / 2) =
              ⨆ s : Finset ℕ, (∑ k ∈ s, a k) ^ (r₁ / 2) :=
            (ENNReal.orderIsoRpow (r₁ / 2) hhalf_pos).map_iSup _
          rw [hsup]
          refine iSup_le fun s ↦ ?_
          have hfin : (∑ k ∈ s, a k) ^ (r₁ / 2) ≤ ∑ k ∈ s, a k ^ (r₁ / 2) := by
            classical
            induction s using Finset.induction_on with
            | empty => simp [ENNReal.zero_rpow_of_pos hhalf_pos]
            | insert i s hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi]
              exact (ENNReal.rpow_add_le_add_rpow _ _ hhalf_pos.le hhalf_le).trans
                (add_le_add le_rfl ih)
          exact hfin.trans (sum_le_tsum s)
        refine (ENNReal.rpow_le_rpow hsum_le hhalf_pos.le).trans ((hrpow_sum _).trans ?_)
        refine tsum_le_tsum fun k ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf_pos.le, ← ENNReal.rpow_mul,
          show (2 : ℝ) * (r₁ / 2) = r₁ by ring]
      calc ∫⁻ v in Ioi (0 : ℝ),
            (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
              (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2)
          ≤ ∫⁻ v in Ioi (0 : ℝ), ∑' k : ℕ,
              (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
                ((ENNReal.ofReal (2 ^ k * v)) ^ (r₁ / 2) * f_star (2 ^ k * v) ^ r₁) := by
            refine setLIntegral_mono' measurableSet_Ioi fun v hv ↦ ?_
            exact (mul_le_mul_right (hdyad_pt v hv) _).trans_eq ENNReal.tsum_mul_left.symm
        _ = ∑' k : ℕ, ∫⁻ v in Ioi (0 : ℝ),
              (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
                ((ENNReal.ofReal (2 ^ k * v)) ^ (r₁ / 2) * f_star (2 ^ k * v) ^ r₁) :=
            lintegral_tsum fun _ ↦ by fun_prop
        _ ≤ ∑' k : ℕ, ρ ^ k * I ^ (r₁ / r₂) := by
            refine tsum_le_tsum fun k ↦ ?_
            have ha : 0 < (2 : ℝ) ^ k := pow_pos zero_lt_two k
            have hchg := lintegral_mul_Ioi ha
              (fun u : ℝ ↦ (ENNReal.ofReal u) ^ (r₁ / r₂ - 1) * f_star u ^ r₁)
            have hrewrite : ∫⁻ v in Ioi (0 : ℝ),
                (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
                  ((ENNReal.ofReal (2 ^ k * v)) ^ (r₁ / 2) * f_star (2 ^ k * v) ^ r₁) =
                ρ ^ k * ∫⁻ u in Ioi (0 : ℝ),
                  (ENNReal.ofReal u) ^ (r₁ / r₂ - 1) * f_star u ^ r₁ := by
              have hpull : ρ ^ k * ∫⁻ u in Ioi (0 : ℝ),
                  (ENNReal.ofReal u) ^ (r₁ / r₂ - 1) * f_star u ^ r₁ =
                (ρ ^ k * ENNReal.ofReal (2 ^ k)) * ∫⁻ v in Ioi (0 : ℝ),
                  (ENNReal.ofReal (2 ^ k * v)) ^ (r₁ / r₂ - 1) * f_star (2 ^ k * v) ^ r₁ := by
                calc ρ ^ k * ∫⁻ u in Ioi (0 : ℝ),
                      (ENNReal.ofReal u) ^ (r₁ / r₂ - 1) * f_star u ^ r₁
                    = (ρ ^ k * (ENNReal.ofReal (2 ^ k) * (ENNReal.ofReal (2 ^ k))⁻¹)) *
                        ∫⁻ u in Ioi (0 : ℝ),
                          (ENNReal.ofReal u) ^ (r₁ / r₂ - 1) * f_star u ^ r₁ := by
                      rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne'
                        ENNReal.ofReal_ne_top, mul_one]
                  _ = (ρ ^ k * ENNReal.ofReal (2 ^ k)) *
                        ((ENNReal.ofReal (2 ^ k))⁻¹ *
                          ∫⁻ u in Ioi (0 : ℝ),
                            (ENNReal.ofReal u) ^ (r₁ / r₂ - 1) * f_star u ^ r₁) := by
                      simp only [mul_assoc]
                  _ = _ := by rw [hchg]
              rw [hpull, ← lintegral_const_mul' _ _
                (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
                  ENNReal.ofReal_ne_top)]
              refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
              have hv_pos : 0 < v := hv
              have hvp : ENNReal.ofReal v ≠ 0 ∧ ENNReal.ofReal v ≠ ∞ :=
                ⟨(ENNReal.ofReal_pos.mpr hv_pos).ne', ENNReal.ofReal_ne_top⟩
              have hdiff_nn : 0 ≤ r₁ / r₂ - 1 :=
                sub_nonneg.mpr ((one_le_div hr₂_pos).mpr hr₁₂)
              have hrho_pow : ρ ^ k * ENNReal.ofReal (2 ^ k) =
                  ENNReal.ofReal ((2 : ℝ) ^ (-(r₁ / r₂ - r₁ / 2) * (k : ℝ) + (k : ℝ))) := by
                dsimp only [ρ]
                rw [← ENNReal.ofReal_pow (by positivity),
                  ← Real.rpow_natCast (2 ^ (-(r₁ / r₂ - r₁ / 2))) k,
                  ← Real.rpow_mul zero_le_two,
                  ← Real.rpow_natCast (2 : ℝ) k,
                  ← ENNReal.ofReal_mul (by positivity),
                  ← Real.rpow_add zero_lt_two]
              have h2_half : (ENNReal.ofReal (2 ^ k)) ^ (r₁ / 2) =
                  ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (r₁ / 2))) := by
                rw [ENNReal.ofReal_rpow_of_pos ha, ← Real.rpow_natCast (2 : ℝ) k,
                  ← Real.rpow_mul zero_le_two]
              have h2_diff : (ENNReal.ofReal (2 ^ k)) ^ (r₁ / r₂ - 1) =
                  ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (r₁ / r₂ - 1))) := by
                rw [ENNReal.ofReal_rpow_of_pos ha, ← Real.rpow_natCast (2 : ℝ) k,
                  ← Real.rpow_mul zero_le_two]
              have h2_comb : ENNReal.ofReal ((2 : ℝ) ^ (-(r₁ / r₂ - r₁ / 2) * (k : ℝ) + (k : ℝ))) *
                  ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (r₁ / r₂ - 1))) =
                  ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (r₁ / 2))) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add zero_lt_two]
                congr 2; ring
              rw [ENNReal.ofReal_mul ha.le, ENNReal.mul_rpow_of_nonneg _ _ hhalf_pos.le,
                ENNReal.mul_rpow_of_nonneg _ _ hdiff_nn,
                hrho_pow, h2_half, h2_diff]
              calc (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
                    ((ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (r₁ / 2))) *
                      (ENNReal.ofReal v) ^ (r₁ / 2)) * f_star (2 ^ k * v) ^ r₁)
                  = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (r₁ / 2))) *
                      (((ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
                        (ENNReal.ofReal v) ^ (r₁ / 2)) * f_star (2 ^ k * v) ^ r₁) := by ring
                _ = (ENNReal.ofReal ((2 : ℝ) ^ (-(r₁ / r₂ - r₁ / 2) * (k : ℝ) + (k : ℝ))) *
                      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (r₁ / r₂ - 1)))) *
                      ((ENNReal.ofReal v) ^ (r₁ / r₂ - 1) * f_star (2 ^ k * v) ^ r₁) := by
                    rw [h2_comb, ← ENNReal.rpow_add _ _ hvp.1 hvp.2,
                      show r₁ / r₂ - r₁ / 2 - 1 + r₁ / 2 = r₁ / r₂ - 1 by ring]
                _ = _ := by ring
            rw [hrewrite]
            exact mul_le_mul_right hweak_int _
        _ = (∑' k : ℕ, ρ ^ k) * I ^ (r₁ / r₂) := ENNReal.tsum_mul_right
        _ = C_dyad * I ^ (r₁ / r₂) := by rw [ENNReal.tsum_geometric]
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
    have hbrad_f := hbrad_all hf_meas hI_fin
    have hbrad_f' : ∫⁻ v in Ioi (0 : ℝ),
        (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ ≤
        C_brad * I ^ (r₁ / r₂) := by
      simpa [I] using hbrad_f
    have hmid_le : ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t) ^ (-r₁ * s₁ / d) *
        volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t ^ r₁ ≤
        ENNReal.ofReal (2 ^ r₁) * (C_brad + ENNReal.ofReal (2 ^ (r₁ / 2)) * C_tail0) *
          I ^ (r₁ / r₂) := by
      have hchg := lintegral_Ioi_zero_inv_comp
        (fun t : ℝ ↦ (ENNReal.ofReal t) ^ (-r₁ * s₁ / d) *
          volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) t ^ r₁)
      rw [← hchg]
      have hhalf_pos : 0 < r₁ / 2 := by positivity
      have hhalf_le : r₁ / 2 ≤ 1 := by linarith
      have hpt_inv : ∀ v : ℝ, 0 < v →
          (ENNReal.ofReal v⁻¹) ^ (-r₁ * s₁ / d) *
            volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) v⁻¹ ^ r₁ *
            ENNReal.ofReal (v⁻¹ ^ 2) ≤
          ENNReal.ofReal (2 ^ r₁) *
            ((ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ +
              ENNReal.ofReal (2 ^ (r₁ / 2)) *
                ((ENNReal.ofReal v) ^ (r₁ / r₂ - 1) * f_star v ^ r₁ +
                 (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
                   (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2))) := by
        intro v hv_pos
        have hfinv := decreasingRearrangement_fourier_le hf one_lt_two le_rfl (inv_pos.mpr hv_pos)
        rw [inv_inv] at hfinv
        have hpow1 := ENNReal.rpow_le_rpow hfinv hr₁_pos.le
        have hadd := ENNReal.rpow_add_le_mul_rpow_add_rpow
          (eHardyOp f_star v)
          ((ENNReal.ofReal (2 / v⁻¹)) ^ (1 - 1 / (2 : ℝ)) *
            (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))
          (hr₂_gt.trans_le hr₁₂).le
        have htwo : (2 : ℝ≥0∞) ^ (r₁ - 1) ≤ ENNReal.ofReal (2 ^ r₁) := by
          rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
        have hsplit_v : (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ (2 : ℝ)) ^ (r₁ / 2) ≤
            (ENNReal.ofReal v) ^ (r₁ / 2) * f_star v ^ r₁ +
              (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2) := by
          rw [← Ioc_union_Ioi_eq_Ioi hv_pos.le,
            lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
          have h1 : ∫⁻ s in Ioc 0 v, min (f_star s) (f_star v) ^ (2 : ℝ) ≤
              ENNReal.ofReal v * f_star v ^ (2 : ℝ) := by
            calc ∫⁻ s in Ioc 0 v, min (f_star s) (f_star v) ^ (2 : ℝ)
                ≤ ∫⁻ _ in Ioc 0 v, f_star v ^ (2 : ℝ) :=
                  setLIntegral_mono (by fun_prop) fun _ _ ↦
                    ENNReal.rpow_le_rpow (min_le_right _ _) zero_le_two
              _ = ENNReal.ofReal v * f_star v ^ (2 : ℝ) := by
                  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
          have h2 : ∫⁻ s in Ioi v, min (f_star s) (f_star v) ^ (2 : ℝ) ≤
              ∫⁻ s in Ioi v, f_star s ^ (2 : ℝ) :=
            setLIntegral_mono (by fun_prop) fun _ _ ↦
              ENNReal.rpow_le_rpow (min_le_left _ _) zero_le_two
          calc (_ + _) ^ (r₁ / 2)
              ≤ (ENNReal.ofReal v * f_star v ^ (2 : ℝ) +
                  ∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2) :=
                ENNReal.rpow_le_rpow (add_le_add h1 h2) hhalf_pos.le
            _ ≤ (ENNReal.ofReal v * f_star v ^ (2 : ℝ)) ^ (r₁ / 2) +
                  (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2) :=
                ENNReal.rpow_add_le_add_rpow _ _ hhalf_pos.le hhalf_le
            _ = (ENNReal.ofReal v) ^ (r₁ / 2) * f_star v ^ r₁ +
                  (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf_pos.le, ← ENNReal.rpow_mul,
                  show (2 : ℝ) * (r₁ / 2) = r₁ by ring]
        have hv_exp : (ENNReal.ofReal v⁻¹) ^ (-r₁ * s₁ / d) * ENNReal.ofReal (v⁻¹ ^ 2) =
            (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) := by
          rw [ENNReal.ofReal_inv_of_pos hv_pos, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
            inv_pow, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hv_pos),
            ← Real.rpow_natCast v 2, Nat.cast_ofNat,
            ← ENNReal.ofReal_rpow_of_pos (p := 2) hv_pos,
            ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hv_pos).ne' ENNReal.ofReal_ne_top]
          congr 1; norm_num; ring
        have hexp_v : (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * (ENNReal.ofReal v) ^ (r₁ / 2) =
            (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) := by
          rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hv_pos).ne' ENNReal.ofReal_ne_top]
          congr 1
          rw [hscale]
          field_simp [hd_pos.ne', hr₂_pos.ne']
          ring
        have hexp_v2 : (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) * (ENNReal.ofReal v) ^ (r₁ / 2) =
            (ENNReal.ofReal v) ^ (r₁ / r₂ - 1) := by
          rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hv_pos).ne' ENNReal.ofReal_ne_top]
          congr 1; ring
        have hterm2 : ((ENNReal.ofReal (2 / v⁻¹)) ^ (1 - 1 / (2 : ℝ)) *
            (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ r₁ =
            ENNReal.ofReal (2 ^ (r₁ / 2)) * (ENNReal.ofReal v) ^ (r₁ / 2) *
              (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ (2 : ℝ)) ^ (r₁ / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            div_inv_eq_mul, ENNReal.ofReal_mul zero_le_two,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_pos zero_lt_two,
            show (1 - 1 / (2 : ℝ)) * r₁ = r₁ / 2 by ring,
            show 1 / (2 : ℝ) * r₁ = r₁ / 2 by ring]
        calc (ENNReal.ofReal v⁻¹) ^ (-r₁ * s₁ / d) *
              volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) v⁻¹ ^ r₁ *
              ENNReal.ofReal (v⁻¹ ^ 2)
            = ((ENNReal.ofReal v⁻¹) ^ (-r₁ * s₁ / d) * ENNReal.ofReal (v⁻¹ ^ 2)) *
                volume.decreasingRearrangement (fun ξ ↦ ‖𝓕 f ξ‖ₑ) v⁻¹ ^ r₁ := by ring
          _ ≤ (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) *
                (ENNReal.ofReal (2 ^ r₁) *
                  (eHardyOp f_star v ^ r₁ +
                    ENNReal.ofReal (2 ^ (r₁ / 2)) * (ENNReal.ofReal v) ^ (r₁ / 2) *
                      (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ (2 : ℝ)) ^ (r₁ / 2))) := by
              rw [hv_exp]
              gcongr
              exact hpow1.trans (hadd.trans ((mul_le_mul_left htwo _).trans_eq (by rw [hterm2])))
          _ ≤ ENNReal.ofReal (2 ^ r₁) *
                ((ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ +
                  ENNReal.ofReal (2 ^ (r₁ / 2)) *
                    (((ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * (ENNReal.ofReal v) ^ (r₁ / 2)) *
                      ((ENNReal.ofReal v) ^ (r₁ / 2) * f_star v ^ r₁ +
                        (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2)))) := by
              have hrearr_alg : (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) *
                  (ENNReal.ofReal (2 ^ r₁) *
                    (eHardyOp f_star v ^ r₁ +
                      ENNReal.ofReal (2 ^ (r₁ / 2)) * (ENNReal.ofReal v) ^ (r₁ / 2) *
                        (∫⁻ s in Ioi (0 : ℝ), min (f_star s) (f_star v) ^ (2 : ℝ)) ^ (r₁ / 2))) =
                  ENNReal.ofReal (2 ^ r₁) *
                    ((ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ +
                      ENNReal.ofReal (2 ^ (r₁ / 2)) *
                        (((ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * (ENNReal.ofReal v) ^ (r₁ / 2)) *
                          (∫⁻ s in Ioi (0 : ℝ),
                            min (f_star s) (f_star v) ^ (2 : ℝ)) ^ (r₁ / 2))) := by
                ring
              rw [hrearr_alg]
              gcongr
          _ = _ := by
              rw [hexp_v]
              calc ENNReal.ofReal (2 ^ r₁) *
                    (ENNReal.ofReal v ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ +
                      ENNReal.ofReal (2 ^ (r₁ / 2)) *
                        (ENNReal.ofReal v ^ (r₁ / r₂ - r₁ / 2 - 1) *
                          (ENNReal.ofReal v ^ (r₁ / 2) * f_star v ^ r₁ +
                            (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2))))
                  = ENNReal.ofReal (2 ^ r₁) *
                      (ENNReal.ofReal v ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁ +
                        ENNReal.ofReal (2 ^ (r₁ / 2)) *
                          ((ENNReal.ofReal v ^ (r₁ / r₂ - r₁ / 2 - 1) *
                            ENNReal.ofReal v ^ (r₁ / 2)) * f_star v ^ r₁ +
                            ENNReal.ofReal v ^ (r₁ / r₂ - r₁ / 2 - 1) *
                              (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2))) := by ring
                _ = _ := by rw [hexp_v2]
      refine (setLIntegral_mono' measurableSet_Ioi hpt_inv).trans ?_
      have hmeas_a : Measurable (fun v : ℝ ↦
          (ENNReal.ofReal v) ^ (r₁ / r₂ - 1) * f_star v ^ r₁) := by
        fun_prop
      have hmeas_b : Measurable (fun v : ℝ ↦
          (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
            (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2)) :=
        (by fun_prop : Measurable fun v : ℝ ↦ (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1)).mul
          (Antitone.measurable fun _ _ h ↦
            ENNReal.rpow_le_rpow (lintegral_mono_set (Ioi_subset_Ioi h)) hhalf_pos.le)
      have hmeas_h : Measurable (fun v : ℝ ↦
          (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁) :=
        (by fun_prop : Measurable fun v : ℝ ↦ (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2)).mul
          ((Monotone.measurable fun _ _ h ↦ by
            rw [eHardyOp_def, eHardyOp_def]
            exact lintegral_mono_set (Ioo_subset_Ioo_right h)).pow_const r₁)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left hmeas_h,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left hmeas_a]
      calc ENNReal.ofReal (2 ^ r₁) *
            ((∫⁻ v in Ioi (0 : ℝ),
                (ENNReal.ofReal v) ^ (r₁ * s₁ / d - 2) * eHardyOp f_star v ^ r₁) +
              ENNReal.ofReal (2 ^ (r₁ / 2)) *
                ((∫⁻ v in Ioi (0 : ℝ), (ENNReal.ofReal v) ^ (r₁ / r₂ - 1) * f_star v ^ r₁) +
                  (∫⁻ v in Ioi (0 : ℝ), (ENNReal.ofReal v) ^ (r₁ / r₂ - r₁ / 2 - 1) *
                    (∫⁻ s in Ioi v, f_star s ^ (2 : ℝ)) ^ (r₁ / 2))))
          ≤ ENNReal.ofReal (2 ^ r₁) *
              (C_brad * I ^ (r₁ / r₂) +
                ENNReal.ofReal (2 ^ (r₁ / 2)) * (1 * I ^ (r₁ / r₂) + C_dyad * I ^ (r₁ / r₂))) := by
            gcongr
            simpa using hweak_int
        _ = ENNReal.ofReal (2 ^ r₁) * (C_brad + ENNReal.ofReal (2 ^ (r₁ / 2)) * C_tail0) *
              I ^ (r₁ / r₂) := by
            dsimp only [C_tail0]
            ring
    have htot_rpow : eLpNorm (fun ξ ↦ ‖ξ‖ ^ (-s₁) • 𝓕 f ξ) (ENNReal.ofReal r₁) volume ^ r₁ ≤
        K_tot * W_in ^ r₁ := by
      calc eLpNorm (fun ξ ↦ ‖ξ‖ ^ (-s₁) • 𝓕 f ξ) (ENNReal.ofReal r₁) volume ^ r₁
          ≤ 2 * ENNReal.ofReal (ω₀ ^ (r₁ * s₁ / d)) *
              (ENNReal.ofReal (2 ^ r₁) * (C_brad + ENNReal.ofReal (2 ^ (r₁ / 2)) * C_tail0) *
                I ^ (r₁ / r₂)) :=
            hLHS_le.trans (mul_le_mul_right hmid_le _)
        _ = K_tot * W_in ^ r₁ := by
            dsimp only [K_tot]
            rw [hI_eq, ← ENNReal.rpow_mul, show r₂ * (r₁ / r₂) = r₁ by field_simp [hr₂_pos.ne']]
            ring
    have hroot := ENNReal.rpow_le_rpow htot_rpow (one_div_nonneg.mpr hr₁_pos.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr₁_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr₁_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hr₁_pos.ne', ENNReal.rpow_one] at hroot
    have hK_eq : K_tot ^ (1 / r₁) = ENNReal.ofReal c_raw :=
      (ENNReal.ofReal_toReal
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr₁_pos.le) hK_top)).symm
    exact hroot.trans
      (mul_le_mul_left (hK_eq.le.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _)

/-- **General Pitt's weighted Fourier inequality on Schwartz space (`1 < r₂ ≤ r₁ < ∞`)**:
for `1 ≤ d = Module.finrank ℝ E`, `1 < r₂ ≤ r₁ < ∞`, and `s₁, s₂ ≥ 0` satisfying `r₁ * s₁ < d`,
`(r₂ / (r₂ - 1)) * s₂ < d`, and `s₁ = s₂ + d * (1 / r₁ + 1 / r₂ - 1)`, there exists `c > 0`
such that `‖‖ξ‖ ^ (-s₁) • 𝓕 f ξ‖_{L^{r₁}(E)} ≤ c * ‖‖x‖ ^ s₂ • f x‖_{L^{r₂}(E)}` for all
`f : 𝓢(E, ℂ)`. -/
theorem exists_pitt_inequality_schwartz (hd : 1 ≤ Module.finrank ℝ E)
    {r₁ r₂ s₁ s₂ : ℝ} (hr₂_gt : 1 < r₂) (hr₁₂ : r₂ ≤ r₁)
    (hs₁_nonneg : 0 ≤ s₁) (hs₂_nonneg : 0 ≤ s₂)
    (hs₁_sub : r₁ * s₁ < (Module.finrank ℝ E : ℝ))
    (hs₂_sub : r₂ / (r₂ - 1) * s₂ < (Module.finrank ℝ E : ℝ))
    (hscale : s₁ = s₂ + (Module.finrank ℝ E : ℝ) * (1 / r₁ + 1 / r₂ - 1)) :
    ∃ c > 0, ∀ f : 𝓢(E, ℂ),
      eLpNorm (fun ξ ↦ ‖ξ‖ ^ (-s₁) • 𝓕 (f : E → ℂ) ξ) (ENNReal.ofReal r₁) volume ≤
        ENNReal.ofReal c *
          eLpNorm (fun x ↦ ‖x‖ ^ s₂ • (f : E → ℂ) x) (ENNReal.ofReal r₂) volume := by
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂_gt
  have hr₁_gt : 1 < r₁ := hr₂_gt.trans_le hr₁₂
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  by_cases hdirect : r₂ ≤ 2 ∧ (s₁ = 0 ∧ s₂ = 0 ∨ 0 < s₂)
  · obtain ⟨c, hc, hbound⟩ := exists_pitt_inequality_const_of_le_two hd hr₂_gt hdirect.1 hr₁₂
      hs₁_nonneg hdirect.2 hs₁_sub hs₂_sub hscale
    exact ⟨c, hc, fun f ↦ hbound f f.integrable⟩
  · by_cases hdual_ok : 2 ≤ r₁
    · set q₂ : ℝ := r₁ / (r₁ - 1)
      set q₁ : ℝ := r₂ / (r₂ - 1)
      have hq₂_gt : 1 < q₂ := by rw [one_lt_div (sub_pos.mpr hr₁_gt)]; linarith
      have hq₂_le : q₂ ≤ 2 := by rw [div_le_iff₀ (sub_pos.mpr hr₁_gt)]; linarith
      have hq₁₂ : q₂ ≤ q₁ := by
        rw [div_le_div_iff₀ (sub_pos.mpr hr₁_gt) (sub_pos.mpr hr₂_gt)]
        nlinarith
      have hq₁_sub : q₁ * s₂ < d := hs₂_sub
      have hq₂_sub : q₂ / (q₂ - 1) * s₁ < d := by
        have : q₂ / (q₂ - 1) = r₁ := by dsimp only [q₂]; field_simp [(sub_pos.mpr hr₁_gt).ne']; ring
        rwa [this]
      have hq_scale : s₂ = s₁ + d * (1 / q₁ + 1 / q₂ - 1) := by
        have h1 : 1 / q₁ + 1 / q₂ - 1 = -(1 / r₁ + 1 / r₂ - 1) := by
          dsimp only [q₁, q₂]; field_simp [(sub_pos.mpr hr₁_gt).ne', (sub_pos.mpr hr₂_gt).ne']; ring
        have h2 : d * (1 / q₁ + 1 / q₂ - 1) = -(d * (1 / r₁ + 1 / r₂ - 1)) := by
          rw [h1, mul_neg]
        linarith
      obtain ⟨c, hc, hdual⟩ :
          ∃ c > 0, ∀ g : E → ℂ, Integrable g volume →
            eLpNorm (fun x ↦ ‖x‖ ^ (-s₂) • 𝓕 g x) (ENNReal.ofReal q₁) volume ≤
              ENNReal.ofReal c * eLpNorm (fun ξ ↦ ‖ξ‖ ^ s₁ • g ξ) (ENNReal.ofReal q₂) volume := by
        rcases eq_or_lt_of_le hs₁_nonneg with hs1_0 | hs1_pos
        · have hr₂_gt2 : 2 < r₂ := by
            by_contra hle2
            push Not at hle2
            rcases eq_or_lt_of_le hs₂_nonneg with hs2 | hs2
            · exact hdirect ⟨hle2, Or.inl ⟨hs1_0.symm, hs2.symm⟩⟩
            · exact hdirect ⟨hle2, Or.inr hs2⟩
          have hq₁_lt : q₁ < 2 := by
            rw [div_lt_iff₀ (sub_pos.mpr hr₂_gt)]
            linarith
          have hs2_pos : 0 < s₂ := by
            have h1 : 1 / r₁ < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two (by linarith)
            have h2 : 1 / r₂ < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hr₂_gt2
            have hneg : d * (1 / r₁ + 1 / r₂ - 1) < 0 :=
              mul_neg_of_pos_of_neg hd_pos (by linarith)
            linarith
          obtain ⟨c, hc, h0⟩ := exists_pitt_inequality_zero_s₂_lt_two hd hq₂_gt hq₁₂ hq₁_lt
            hs2_pos hq₁_sub (by linarith [hq_scale, hs1_0])
          refine ⟨c, hc, fun g hg ↦ (h0 g hg).trans ?_⟩
          gcongr
          refine le_of_eq (eLpNorm_congr_ae (ae_of_all _ fun ξ ↦ ?_))
          simp [← hs1_0]
        · exact exists_pitt_inequality_const_of_le_two hd hq₂_gt hq₂_le hq₁₂
            hs₂_nonneg (Or.inr hs1_pos) hq₁_sub hq₂_sub hq_scale
      have hrc : r₂.HolderConjugate q₁ :=
        (Real.holderConjugate_iff (p := r₂) (q := q₁)).mpr ⟨hr₂_gt, by
          dsimp only [q₁]; field_simp [(sub_pos.mpr hr₂_gt).ne']; ring⟩
      refine ⟨c, hc, fun f ↦ ?_⟩
      set hF : 𝓢(E, ℂ) := 𝓕 f
      have hF_coe : 𝓕 (f : E → ℂ) = (hF : E → ℂ) :=
        funext fun ξ ↦ congrFun (SchwartzMap.fourier_coe f) ξ
      set g : E → ℂ := fun ξ ↦ ‖ξ‖ ^ (-s₁) • 𝓕 (f : E → ℂ) ξ
      have hg_meas : Measurable g :=
        (measurable_norm.pow_const (-s₁)).smul (by rw [hF_coe]; exact hF.continuous.measurable)
      have hg_mem : MemLp g (ENNReal.ofReal r₁) volume := by
        rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hr₁_pos),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr₁_pos).ne'
          ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hr₁_pos.le]
        refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr₁_pos.le) ?_
        have hsplit_int : ∫⁻ ξ : E, ‖g ξ‖ₑ ^ r₁ =
            (∫⁻ ξ in Metric.ball (0 : E) 1, ‖g ξ‖ₑ ^ r₁) +
              (∫⁻ ξ in (Metric.ball (0 : E) 1)ᶜ, ‖g ξ‖ₑ ^ r₁) :=
          (lintegral_add_compl _ measurableSet_ball).symm
        rw [hsplit_int]
        refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
        · obtain ⟨C₀, hC₀_pos, hC₀_bd⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ξ : E, ‖(hF : E → ℂ) ξ‖ ≤ C₀ :=
            ⟨SchwartzMap.seminorm ℝ 0 0 hF + 1, by positivity, fun ξ ↦ by
              have h := SchwartzMap.le_seminorm ℝ 0 0 hF ξ
              rw [norm_iteratedFDeriv_zero] at h
              linarith⟩
          have hball_int : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-r₁ * s₁))
              (Metric.ball (0 : E) 1) volume :=
            TauCeti.integrableOn_norm_rpow_ball (by linarith)
          have hball_ne_top :
              ∫⁻ ξ in Metric.ball (0 : E) 1, ENNReal.ofReal (‖ξ‖ ^ (-r₁ * s₁)) ≠ ∞ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hball_int
              (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (norm_nonneg ξ) _)]
            exact ENNReal.ofReal_ne_top
          refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hr₁_pos.le (ENNReal.ofReal_ne_top (r := C₀)))
            hball_ne_top) ?_
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine setLIntegral_mono_ae' measurableSet_ball
            ((ae_ne_zero_of_one_le_finrank hd).mono fun ξ hξ _ ↦ ?_)
          have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          have h1 : ‖𝓕 (f : E → ℂ) ξ‖ₑ ^ r₁ ≤ ENNReal.ofReal (C₀ ^ r₁) := by
            rw [← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (𝓕 (f : E → ℂ) ξ)) hr₁_pos.le]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (norm_nonneg _) (hF_coe ▸ hC₀_bd ξ) hr₁_pos.le)
          rw [eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hξpos.le _),
            ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hξpos.le (-s₁)) hr₁_pos.le]
          refine (mul_le_mul_right h1 _).trans ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hξpos.le (-s₁)) r₁),
            ENNReal.ofReal_rpow_of_nonneg hC₀_pos.le hr₁_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hC₀_pos.le r₁)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.rpow_mul hξpos.le,
            show (-s₁) * r₁ = -r₁ * s₁ by ring, mul_comm]
        · have hF_lp : MemLp (hF : E → ℂ) (ENNReal.ofReal r₁) volume :=
            hF.memLp (ENNReal.ofReal r₁) (ENNReal.ofReal_pos.mpr hr₁_pos).ne' volume
          have hF_fin : ∫⁻ ξ : E, ‖(hF : E → ℂ) ξ‖ₑ ^ r₁ < ⊤ := by
            have := hF_lp.eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr₁_pos).ne'
              ENNReal.ofReal_ne_top hF_lp.aestronglyMeasurable,
              ENNReal.toReal_ofReal hr₁_pos.le] at this
            exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hr₁_pos)).mp this
          refine ne_top_of_le_ne_top hF_fin.ne ?_
          refine (setLIntegral_mono_ae' measurableSet_ball.compl (ae_of_all _ fun ξ hξ ↦ ?_)).trans
            (setLIntegral_le_lintegral _ _)
          have hξ1 : 1 ≤ ‖ξ‖ := not_lt.mp (by simpa [Metric.mem_ball] using hξ)
          have hle1 : ‖ξ‖ ^ (-s₁) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hξ1 (neg_nonpos.mpr hs₁_nonneg)
          dsimp only [g]
          rw [hF_coe, eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
          refine ENNReal.rpow_le_rpow ?_ hr₁_pos.le
          calc ENNReal.ofReal (‖ξ‖ ^ (-s₁)) * ‖(hF : E → ℂ) ξ‖ₑ
              ≤ 1 * ‖(hF : E → ℂ) ξ‖ₑ := mul_le_mul_left (ENNReal.ofReal_le_one.mpr hle1) _
            _ = ‖(hF : E → ℂ) ξ‖ₑ := one_mul _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr₁_pos).ne'
        ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hr₁_pos.le]
      set N : ℝ≥0∞ := ∫⁻ ξ : E, ‖g ξ‖ₑ ^ r₁
      have hN_top : N ≠ ∞ := by
        have := hg_mem.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr₁_pos).ne'
          ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable,
          ENNReal.toReal_ofReal hr₁_pos.le] at this
        exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hr₁_pos)).mp this).ne
      rcases eq_or_ne N 0 with hN0 | hN_pos
      · rw [hN0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr₁_pos)]
        exact bot_le
      · set h₀ : E → ℂ := fun ξ ↦
          ((‖g ξ‖ ^ (r₁ - 1) : ℝ) : ℂ) * (starRingEnd ℂ (g ξ) / (‖g ξ‖ : ℂ))
        set φ₀ : E → ℂ := fun ξ ↦ ‖ξ‖ ^ (-s₁) • h₀ ξ
        have hh₀_norm : ∀ ξ : E, ‖h₀ ξ‖ ≤ ‖g ξ‖ ^ (r₁ - 1) := fun ξ ↦ by
          dsimp only [h₀]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          by_cases hg0 : g ξ = 0
          · simp [hg0, Real.zero_rpow (sub_pos.mpr hr₁_gt).ne']
          · have hunit : ‖starRingEnd ℂ (g ξ) / (‖g ξ‖ : ℂ)‖ = 1 := by
              rw [norm_div, RCLike.norm_conj, Complex.norm_real,
                Real.norm_of_nonneg (norm_nonneg _),
                div_self (norm_ne_zero_iff.mpr hg0)]
            rw [hunit, mul_one]
        have hgh₀_eq : ∀ ξ : E, g ξ * h₀ ξ = ((‖g ξ‖ ^ r₁ : ℝ) : ℂ) := fun ξ ↦ by
          dsimp only [h₀]
          by_cases hg0 : g ξ = 0
          · simp [hg0, Real.zero_rpow hr₁_pos.ne']
          · have hmul_conj : g ξ * starRingEnd ℂ (g ξ) = ((‖g ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Real.rpow_two, Complex.ofReal_pow]
            calc g ξ * (((‖g ξ‖ ^ (r₁ - 1) : ℝ) : ℂ) * (starRingEnd ℂ (g ξ) / (‖g ξ‖ : ℂ)))
                = ((‖g ξ‖ ^ (r₁ - 1) : ℝ) : ℂ) * ((g ξ * starRingEnd ℂ (g ξ)) / (‖g ξ‖ : ℂ)) := by
                  ring
              _ = ((‖g ξ‖ ^ (r₁ - 1) * (‖g ξ‖ ^ (2 : ℝ) / ‖g ξ‖) : ℝ) : ℂ) := by
                  rw [hmul_conj]; push_cast; ring
              _ = ((‖g ξ‖ ^ r₁ : ℝ) : ℂ) := by
                  congr 1
                  have hpos : 0 < ‖g ξ‖ := norm_pos_iff.mpr hg0
                  rw [Real.rpow_two, sq, mul_div_cancel_right₀ _ hpos.ne',
                    ← Real.rpow_add_one hpos.ne', sub_add_cancel]
        have hφ₀_meas : Measurable φ₀ :=
          (measurable_norm.pow_const (-s₁)).smul
            ((Complex.measurable_ofReal.comp (hg_meas.norm.pow_const (r₁ - 1))).mul
              ((Complex.continuous_conj.measurable.comp hg_meas).div
                (Complex.measurable_ofReal.comp hg_meas.norm)))
        have hφ₀_int : Integrable φ₀ volume := by
          rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : E) 1)]
          refine IntegrableOn.union ?_ ?_
          · obtain ⟨C₀, hC₀_pos, hC₀_bd⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ξ : E, ‖(hF : E → ℂ) ξ‖ ≤ C₀ :=
              ⟨SchwartzMap.seminorm ℝ 0 0 hF + 1, by positivity, fun ξ ↦ by
                have h := SchwartzMap.le_seminorm ℝ 0 0 hF ξ
                rw [norm_iteratedFDeriv_zero] at h
                linarith⟩
            have hball_int : IntegrableOn (fun ξ : E ↦ C₀ ^ (r₁ - 1) * ‖ξ‖ ^ (-r₁ * s₁))
                (Metric.ball (0 : E) 1) volume :=
              (TauCeti.integrableOn_norm_rpow_ball (by linarith)).const_mul _
            refine hball_int.mono' hφ₀_meas.aestronglyMeasurable
              ((ae_restrict_iff' measurableSet_ball).mpr
                ((ae_ne_zero_of_one_le_finrank hd).mono fun ξ hξ _ ↦ ?_))
            have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
            have hg_le : ‖g ξ‖ ≤ C₀ * ‖ξ‖ ^ (-s₁) := by
              dsimp only [g]
              rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hξpos.le _), hF_coe, mul_comm]
              exact mul_le_mul_of_nonneg_right (hC₀_bd ξ) (Real.rpow_nonneg hξpos.le _)
            calc ‖φ₀ ξ‖
                = ‖ξ‖ ^ (-s₁) * ‖h₀ ξ‖ := by
                  dsimp only [φ₀]
                  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hξpos.le _)]
              _ ≤ ‖ξ‖ ^ (-s₁) * ‖g ξ‖ ^ (r₁ - 1) :=
                  mul_le_mul_of_nonneg_left (hh₀_norm ξ) (Real.rpow_nonneg hξpos.le _)
              _ ≤ ‖ξ‖ ^ (-s₁) * (C₀ * ‖ξ‖ ^ (-s₁)) ^ (r₁ - 1) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (norm_nonneg _) hg_le (sub_pos.mpr hr₁_gt).le)
                    (Real.rpow_nonneg hξpos.le _)
              _ = (‖ξ‖ ^ (-s₁) * ‖ξ‖ ^ s₁) * (C₀ ^ (r₁ - 1) * ‖ξ‖ ^ (-r₁ * s₁)) := by
                  rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hξpos.le _),
                    ← Real.rpow_mul hξpos.le,
                    show (-s₁) * (r₁ - 1) = s₁ + -r₁ * s₁ by ring,
                    Real.rpow_add hξpos]
                  ring
              _ = C₀ ^ (r₁ - 1) * ‖ξ‖ ^ (-r₁ * s₁) := by
                  rw [← Real.rpow_add hξpos, neg_add_cancel, Real.rpow_zero, one_mul]
          · have hF_lp : MemLp (hF : E → ℂ) (ENNReal.ofReal (r₁ - 1)) volume :=
              hF.memLp (ENNReal.ofReal (r₁ - 1))
                (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr₁_gt)).ne' volume
            have hF_rpow_int : Integrable (fun ξ : E ↦ ‖(hF : E → ℂ) ξ‖ ^ (r₁ - 1)) volume := by
              have hlt := hF_lp.eLpNorm_lt_top
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
                (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr₁_gt)).ne'
                ENNReal.ofReal_ne_top hF_lp.aestronglyMeasurable,
                ENNReal.toReal_ofReal (sub_pos.mpr hr₁_gt).le] at hlt
              have hfin := (ENNReal.rpow_lt_top_iff_of_pos
                (one_div_pos.mpr (sub_pos.mpr hr₁_gt))).mp hlt
              refine ⟨(hF.continuous.measurable.norm.pow_const (r₁ - 1)).aestronglyMeasurable, ?_⟩
              refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hfin
              rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← ofReal_norm,
                ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_pos.mpr hr₁_gt).le]
            refine hF_rpow_int.integrableOn.mono' hφ₀_meas.aestronglyMeasurable
              ((ae_restrict_iff' measurableSet_ball.compl).mpr (ae_of_all _ fun ξ hξ ↦ ?_))
            have hξ1 : 1 ≤ ‖ξ‖ := not_lt.mp (by simpa [Metric.mem_ball] using hξ)
            have hle1 : ‖ξ‖ ^ (-s₁) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hξ1 (neg_nonpos.mpr hs₁_nonneg)
            have hg_le : ‖g ξ‖ ≤ ‖(hF : E → ℂ) ξ‖ := by
              dsimp only [g]
              rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), hF_coe]
              exact mul_le_of_le_one_left (norm_nonneg _) hle1
            calc ‖φ₀ ξ‖
                = ‖ξ‖ ^ (-s₁) * ‖h₀ ξ‖ := by
                  dsimp only [φ₀]
                  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
              _ ≤ 1 * ‖g ξ‖ ^ (r₁ - 1) :=
                  mul_le_mul hle1 (hh₀_norm ξ) (norm_nonneg _) zero_le_one
              _ ≤ ‖(hF : E → ℂ) ξ‖ ^ (r₁ - 1) := by
                  rw [one_mul]
                  exact Real.rpow_le_rpow (norm_nonneg _) hg_le (sub_pos.mpr hr₁_gt).le
        have hparseval : ∫ ξ : E, 𝓕 (f : E → ℂ) ξ * φ₀ ξ = ∫ x : E, (f : E → ℂ) x * 𝓕 φ₀ x := by
          have hflip : (innerₗ E).flip = innerₗ E := by
            ext x y
            exact real_inner_comm x y
          have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
            Real.continuous_fourierChar continuous_inner (f.integrable (μ := volume)) hφ₀_int
          rw [hflip] at hswap
          simp only [Real.fourier_eq]
          simp only [VectorFourier.fourierIntegral, smul_eq_mul] at hswap ⊢
          exact hswap
        have hleft_eq : ∫ ξ : E, 𝓕 (f : E → ℂ) ξ * φ₀ ξ = ((N.toReal : ℝ) : ℂ) := by
          have hcongr : ∀ ξ : E, 𝓕 (f : E → ℂ) ξ * φ₀ ξ = ((‖g ξ‖ ^ r₁ : ℝ) : ℂ) := fun ξ ↦ by
            have h1 : 𝓕 (f : E → ℂ) ξ * φ₀ ξ = g ξ * h₀ ξ := by
              dsimp only [φ₀, g]
              rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            rw [h1, hgh₀_eq]
          simp_rw [hcongr]
          have hofR : ∫ ξ : E, ((‖g ξ‖ ^ r₁ : ℝ) : ℂ) = ((∫ ξ : E, ‖g ξ‖ ^ r₁ : ℝ) : ℂ) :=
            integral_ofReal
          rw [hofR]
          congr 1
          have hg_rpow_int : Integrable (fun ξ : E ↦ ‖g ξ‖ ^ r₁) volume := by
            refine ⟨(hg_meas.norm.pow_const r₁).aestronglyMeasurable, ?_⟩
            refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) (lt_top_iff_ne_top.mpr hN_top)
            rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← ofReal_norm,
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr₁_pos.le]
          have hofReal := ofReal_integral_eq_lintegral_ofReal hg_rpow_int
            (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          have heq_N : ∫⁻ ξ : E, ENNReal.ofReal (‖g ξ‖ ^ r₁) = N := by
            refine lintegral_congr fun ξ ↦ ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr₁_pos.le]
          rw [heq_N] at hofReal
          rw [← hofReal, ENNReal.toReal_ofReal
            (integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        have hN_le_holder : N ≤
            eLpNorm (fun x ↦ ‖x‖ ^ s₂ • (f : E → ℂ) x) (ENNReal.ofReal r₂) volume *
              eLpNorm (fun x ↦ ‖x‖ ^ (-s₂) • 𝓕 φ₀ x) (ENNReal.ofReal q₁) volume := by
          have hint_prod : Integrable (fun x : E ↦ (f : E → ℂ) x * 𝓕 φ₀ x) volume := by
            refine (f.integrable.bdd_mul hφ₀_int.continuous_fourier.aestronglyMeasurable
              (ae_of_all _ fun x ↦ Real.norm_fourier_le_integral_norm φ₀ x)).congr
              (ae_of_all _ fun x ↦ mul_comm _ _)
          have h1 : N.toReal ≤ ∫ x : E, ‖(f : E → ℂ) x * 𝓕 φ₀ x‖ := by
            have hre := congrArg Complex.re hparseval
            rw [hleft_eq, Complex.ofReal_re] at hre
            calc N.toReal
                ≤ ‖∫ x : E, (f : E → ℂ) x * 𝓕 φ₀ x‖ := by
                  have hre_le := Complex.re_le_norm (∫ x : E, (f : E → ℂ) x * 𝓕 φ₀ x)
                  linarith
              _ ≤ ∫ x : E, ‖(f : E → ℂ) x * 𝓕 φ₀ x‖ := norm_integral_le_integral_norm _
          have h2 := ENNReal.ofReal_le_ofReal h1
          rw [ENNReal.ofReal_toReal hN_top,
            ofReal_integral_norm_eq_lintegral_eNorm hint_prod] at h2
          have hae_eq : (fun x : E ↦ ‖(f : E → ℂ) x * 𝓕 φ₀ x‖ₑ) =ᵐ[volume]
              fun x : E ↦ ‖‖x‖ ^ s₂ • (f : E → ℂ) x‖ₑ * ‖‖x‖ ^ (-s₂) • 𝓕 φ₀ x‖ₑ := by
            filter_upwards [ae_ne_zero_of_one_le_finrank hd] with x hx
            have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
            rw [eNorm_mul, eNorm_smul, eNorm_smul,
              Real.eNorm_of_nonneg (Real.rpow_nonneg hxpos.le _),
              Real.eNorm_of_nonneg (Real.rpow_nonneg hxpos.le _),
              mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hxpos.le _),
              ← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          rw [lintegral_congr_ae hae_eq] at h2
          have hm1 : AEMeasurable (fun x : E ↦ ‖‖x‖ ^ s₂ • (f : E → ℂ) x‖ₑ) volume :=
            ((measurable_norm.pow_const s₂).smul f.continuous.measurable).aemeasurable.eNorm
          have hm2 : AEMeasurable (fun x : E ↦ ‖‖x‖ ^ (-s₂) • 𝓕 φ₀ x‖ₑ) volume :=
            ((measurable_norm.pow_const (-s₂)).smul
              hφ₀_int.continuous_fourier.measurable).aemeasurable.eNorm
          have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrc hm1 hm2
          simp only [Pi.mul_apply] at hhol
          have hq₁_pos : 0 < q₁ := div_pos hr₂_pos (sub_pos.mpr hr₂_gt)
          have hm1' : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ s₂ • (f : E → ℂ) x) volume :=
            ((measurable_norm.pow_const s₂).smul f.continuous.measurable).aestronglyMeasurable
          have hm2' : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ (-s₂) • 𝓕 φ₀ x) volume :=
            ((measurable_norm.pow_const (-s₂)).smul
              hφ₀_int.continuous_fourier.measurable).aestronglyMeasurable
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr₂_pos).ne'
            ENNReal.ofReal_ne_top hm1', ENNReal.toReal_ofReal hr₂_pos.le,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq₁_pos).ne'
            ENNReal.ofReal_ne_top hm2', ENNReal.toReal_ofReal hq₁_pos.le]
          exact h2.trans hhol
        have hdual_bound := hdual φ₀ hφ₀_int
        have hq₂_pos : 0 < q₂ := zero_lt_one.trans hq₂_gt
        have hq₂_inv : 1 / q₂ = 1 - 1 / r₁ := by
          dsimp only [q₂]; field_simp [(sub_pos.mpr hr₁_gt).ne']
        have hφ₀_weighted_le :
            eLpNorm (fun ξ : E ↦ ‖ξ‖ ^ s₁ • φ₀ ξ) (ENNReal.ofReal q₂) volume ≤
              N ^ (1 - 1 / r₁) := by
          have hm_w : AEStronglyMeasurable (fun ξ : E ↦ ‖ξ‖ ^ s₁ • φ₀ ξ) volume :=
            ((measurable_norm.pow_const s₁).smul hφ₀_meas).aestronglyMeasurable
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq₂_pos).ne'
            ENNReal.ofReal_ne_top hm_w, ENNReal.toReal_ofReal hq₂_pos.le, hq₂_inv]
          refine ENNReal.rpow_le_rpow ?_
            (by linarith [one_div_le_one_div_of_le zero_lt_two hdual_ok])
          refine lintegral_mono_ae ((ae_ne_zero_of_one_le_finrank hd).mono fun ξ hξ ↦ ?_)
          have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          have hcancel : ‖ξ‖ ^ s₁ • φ₀ ξ = h₀ ξ := by
            dsimp only [φ₀]
            rw [smul_smul, ← Real.rpow_add hξpos, add_neg_cancel, Real.rpow_zero, one_smul]
          rw [hcancel]
          have hh₀_enorm : ‖h₀ ξ‖ₑ ≤ ‖g ξ‖ₑ ^ (r₁ - 1) := by
            rw [← ofReal_norm, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_pos.mpr hr₁_gt).le]
            exact ENNReal.ofReal_le_ofReal (hh₀_norm ξ)
          calc ‖h₀ ξ‖ₑ ^ q₂
              ≤ (‖g ξ‖ₑ ^ (r₁ - 1)) ^ q₂ := ENNReal.rpow_le_rpow hh₀_enorm hq₂_pos.le
            _ = ‖g ξ‖ₑ ^ ((r₁ - 1) * q₂) := (ENNReal.rpow_mul _ _ _).symm
            _ = ‖g ξ‖ₑ ^ r₁ := by
                congr 1
                dsimp only [q₂]
                field_simp [(sub_pos.mpr hr₁_gt).ne']
        have hcomb_N : N ^ (1 / r₁) * N ^ (1 - 1 / r₁) ≤
            (ENNReal.ofReal c *
              eLpNorm (fun x ↦ ‖x‖ ^ s₂ • (f : E → ℂ) x) (ENNReal.ofReal r₂) volume) *
              N ^ (1 - 1 / r₁) := by
          have hN_split : N ^ (1 / r₁) * N ^ (1 - 1 / r₁) = N := by
            rw [← ENNReal.rpow_add _ _ hN_pos hN_top, add_sub_cancel, ENNReal.rpow_one]
          rw [hN_split]
          calc N
              ≤ eLpNorm (fun x ↦ ‖x‖ ^ s₂ • (f : E → ℂ) x) (ENNReal.ofReal r₂) volume *
                  eLpNorm (fun x ↦ ‖x‖ ^ (-s₂) • 𝓕 φ₀ x) (ENNReal.ofReal q₁) volume := hN_le_holder
            _ ≤ eLpNorm (fun x ↦ ‖x‖ ^ s₂ • (f : E → ℂ) x) (ENNReal.ofReal r₂) volume *
                  (ENNReal.ofReal c *
                    eLpNorm (fun ξ : E ↦ ‖ξ‖ ^ s₁ • φ₀ ξ) (ENNReal.ofReal q₂) volume) :=
                mul_le_mul_right hdual_bound _
            _ ≤ eLpNorm (fun x ↦ ‖x‖ ^ s₂ • (f : E → ℂ) x) (ENNReal.ofReal r₂) volume *
                  (ENNReal.ofReal c * N ^ (1 - 1 / r₁)) :=
                mul_le_mul_right (mul_le_mul_right hφ₀_weighted_le _) _
            _ = _ := by ring
        have hpow_pos : 0 < 1 - 1 / r₁ := by
          have : 1 / r₁ ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hdual_ok
          linarith
        have hN_pow_ne0 : N ^ (1 - 1 / r₁) ≠ 0 :=
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hN_pos) hN_top).ne'
        have hN_pow_top : N ^ (1 - 1 / r₁) ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg hpow_pos.le hN_top
        exact (ENNReal.mul_le_mul_iff_left hN_pow_ne0 hN_pow_top).mp hcomb_N
    · -- Remaining case: `s₂ = 0 < s₁` and `1 < r₂ ≤ r₁ < 2`.
      have hr₁_lt : r₁ < 2 := lt_of_not_ge hdual_ok
      have hr₂_le : r₂ ≤ 2 := hr₁₂.trans hr₁_lt.le
      have hs₂_zero : s₂ = 0 := by
        by_contra hne
        have hs₂_pos : 0 < s₂ := lt_of_le_of_ne hs₂_nonneg (Ne.symm hne)
        exact hdirect ⟨hr₂_le, Or.inr hs₂_pos⟩
      subst hs₂_zero
      have hs₁_pos : 0 < s₁ := by
        by_contra hle0
        have hs₁_zero : s₁ = 0 := le_antisymm (not_lt.mp hle0) hs₁_nonneg
        exact hdirect ⟨hr₂_le, Or.inl ⟨hs₁_zero, rfl⟩⟩
      obtain ⟨c, hc, hbound⟩ := exists_pitt_inequality_zero_s₂_lt_two hd hr₂_gt hr₁₂ hr₁_lt
        hs₁_pos hs₁_sub (by simpa using hscale)
      refine ⟨c, hc, fun f ↦ ?_⟩
      have hsimp : (fun x : E ↦ ‖x‖ ^ (0 : ℝ) • (f : E → ℂ) x) = (f : E → ℂ) := by ext x; simp
      rw [hsimp]
      exact hbound f f.integrable

end SchwartzPitt

end MeasureTheory

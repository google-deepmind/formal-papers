/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.TimeSeries.MixingBernstein
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Billingsley's Stationary $\alpha$-Mixing Central Limit Theorem

This module proves Billingsley's stationary $\alpha$-mixing Central Limit Theorem for centered
strictly stationary discrete-time processes with $L^{12}$ marginals and polynomial mixing rate
$\alpha_X(n) = O(n^{-5})$, via Bernstein's big-block/small-block decomposition,
characteristic-function coupling (`PaperLib.Statistics.TimeSeries.MixingBernstein`), and
Lyapunov's Central Limit Theorem, accompanied by positive and sharpness witnesses on `[Nontrivial]`
probability spaces.

## Main declarations

- `ProbabilityTheory.IsStationaryProcess.tendstoInDistribution_sum_range_div_of_alphaMixing`,
  `ProbabilityTheory.IsStationaryProcess.tendstoInDistribution_sum_Icc_div_of_alphaMixing`:
  Billingsley's stationary $\alpha$-mixing Central Limit Theorem (`range N` and `Icc 1 N` forms).
- `ProbabilityTheory.exists_nontrivial_alphaMixing_clt_witness`,
  `ProbabilityTheory.exists_nontrivial_stationary_not_alphaMixing_clt`: positive and
  hypothesis-sharpness witnesses on `[Nontrivial]` probability spaces.

## References

* Heiko Gimperlein, Michael Oberguggenberger, *A pedestrian's approach to Bayesian methods for
  inverse problems*, arXiv:2610.18468 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib.ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section MixingCLT

section MainTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma tendstoInMeasure_zero_of_tendsto_integral_sq {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (Y n) μ)
    (hint : ∀ n, Integrable (fun ω ↦ Y n ω ^ 2) μ)
    (htend : Tendsto (fun n ↦ ∫ ω, Y n ω ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ Y atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by simp) ?_
  have heq : ∀ n, eLpNorm (Y n - 0) 2 μ = ENNReal.ofReal (Real.sqrt (∫ ω, Y n ω ^ 2 ∂μ)) := by
    intro n
    have hint_nn : 0 ≤ ∫ ω, Y n ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [sub_zero, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) (hmeas n),
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hint_nn (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hint_eq : ∫⁻ x, ‖Y n x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ ω, Y n ω ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint n) (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
        Real.eNorm_eq_ofReal_abs, sq, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self, ← sq]
    congr 1
  simp_rw [heq]
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((Real.continuous_sqrt.tendsto 0).comp htend)).trans (by simp)

private noncomputable def bernsteinP (N : ℕ) : ℕ := Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ))

private noncomputable def bernsteinQ (N : ℕ) : ℕ := Nat.floor ((N : ℝ) ^ (1 / 4 : ℝ))

private noncomputable def bernsteinK (N : ℕ) : ℕ := N / (bernsteinP N + bernsteinQ N)

private lemma bernstein_params_asymptotics :
    Tendsto bernsteinP atTop atTop ∧
      Tendsto bernsteinQ atTop atTop ∧
      (∀ᶠ N in atTop, 1 ≤ bernsteinP N ∧ 1 ≤ bernsteinQ N ∧ 1 ≤ bernsteinK N ∧
        bernsteinK N * (bernsteinP N + bernsteinQ N) ≤ N) ∧
      Tendsto (fun N : ℕ ↦ ((bernsteinK N : ℝ) * (bernsteinP N : ℝ)) / (N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun N : ℕ ↦ ((bernsteinK N : ℝ) * (bernsteinQ N : ℝ)) / (N : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦
        ((N - bernsteinK N * (bernsteinP N + bernsteinQ N) : ℕ) : ℝ) / Real.sqrt N)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ ((bernsteinK N : ℝ) * ((bernsteinP N : ℝ) ^ 2)) / (N : ℝ) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (bernsteinK N : ℝ) * ((bernsteinQ N : ℝ) ^ (-5 : ℝ)))
        atTop (𝓝 0) := by
  have hfloor_atTop : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    Nat.floor_mono.tendsto_atTop_atTop fun b ↦ ⟨b, by rw [Nat.floor_natCast]⟩
  have h_floor_div : ∀ {a : ℝ}, 0 < a →
      Tendsto (fun N : ℕ ↦ (Nat.floor ((N : ℝ) ^ a) : ℝ) / (N : ℝ) ^ a) atTop (𝓝 1) := by
    intro a ha
    have hlo : Tendsto (fun N : ℕ ↦ (1 : ℝ) - ((N : ℝ) ^ a)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
      ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
    · have hNpos : (0 : ℝ) < (N : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
      rw [le_div_iff₀ hNpos, sub_mul, one_mul, inv_mul_cancel₀ hNpos.ne']
      exact (Nat.sub_one_lt_floor _).le
    · exact (div_le_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)).mpr
        (Nat.floor_le (by positivity))
  have hrpow_neg_zero : ∀ {a : ℝ}, 0 < a →
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-a)) atTop (𝓝 0) := fun ha ↦
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hp_atTop : Tendsto bernsteinP atTop atTop :=
    hfloor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  have hq_atTop : Tendsto bernsteinQ atTop atTop :=
    hfloor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  have hp_div : Tendsto (fun N : ℕ ↦ (bernsteinP N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 1) :=
    h_floor_div (by norm_num)
  have hq_div : Tendsto (fun N : ℕ ↦ (bernsteinQ N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 1) :=
    h_floor_div (by norm_num)
  have hqp_zero : Tendsto (fun N : ℕ ↦ (bernsteinQ N : ℝ) / (bernsteinP N : ℝ)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun N : ℕ ↦
        ((N : ℝ) ^ (-(1 / 12 : ℝ))) / ((bernsteinP N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)))
        atTop (𝓝 (0 / 1)) :=
      (hrpow_neg_zero (by norm_num : (0 : ℝ) < 1 / 12)).div hp_div one_ne_zero
    rw [zero_div] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ by positivity)
      (((hp_atTop.eventually_ge_atTop 1).and (eventually_gt_atTop 0)).mono fun N ⟨hp1, hN⟩ ↦ ?_)
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hp0 : (0 : ℝ) < bernsteinP N := Nat.cast_pos.mpr hp1
    have hN13 : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
    calc (bernsteinQ N : ℝ) / (bernsteinP N : ℝ)
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) / (bernsteinP N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hp0.le
      _ = ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) /
            ((bernsteinP N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) := by field_simp [hp0.ne', hN13.ne']
      _ = ((N : ℝ) ^ (-(1 / 12 : ℝ))) / ((bernsteinP N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) := by
            congr 1; rw [← Real.rpow_sub hN0]; congr 1; norm_num
  have hpq_div : Tendsto
      (fun N : ℕ ↦ ((bernsteinP N + bernsteinQ N : ℕ) : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((bernsteinP N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) *
        (1 + (bernsteinQ N : ℝ) / (bernsteinP N : ℝ))) atTop (𝓝 (1 * (1 + 0))) :=
      hp_div.mul (tendsto_const_nhds.add hqp_zero)
    rw [add_zero, mul_one] at h1
    refine h1.congr' ((hp_atTop.eventually_ge_atTop 1).mono fun N hp1 ↦ ?_)
    have hp0 : (bernsteinP N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; push_cast; field_simp [hp0]
  have hpq_over_N :
      Tendsto (fun N : ℕ ↦ ((bernsteinP N + bernsteinQ N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦
        (((bernsteinP N + bernsteinQ N : ℕ) : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) *
          (N : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 (1 * 0)) :=
      hpq_div.mul (hrpow_neg_zero (by norm_num : (0 : ℝ) < 2 / 3))
    rw [mul_zero] at h1
    refine h1.congr' ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    dsimp only; rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_div, ← hNsplit]
  have hk_pq_N : Tendsto (fun N : ℕ ↦
      ((bernsteinK N : ℝ) * ((bernsteinP N + bernsteinQ N : ℕ) : ℝ)) / (N : ℝ)) atTop (𝓝 1) := by
    have hlo : Tendsto (fun N : ℕ ↦
        (1 : ℝ) - ((bernsteinP N + bernsteinQ N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpq_over_N
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (((hp_atTop.eventually_ge_atTop 1).and (eventually_gt_atTop 0)).mono fun N ⟨hp1, hN⟩ ↦ ?_)
      ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
    · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hdiv_mod := Nat.div_add_mod N (bernsteinP N + bernsteinQ N)
      have hmod_lt : N % (bernsteinP N + bernsteinQ N) < bernsteinP N + bernsteinQ N :=
        Nat.mod_lt N (by omega)
      have hcast : (N : ℝ) - ((bernsteinP N + bernsteinQ N : ℕ) : ℝ) ≤
          (bernsteinK N : ℝ) * ((bernsteinP N + bernsteinQ N : ℕ) : ℝ) := by
        have : N ≤ (bernsteinP N + bernsteinQ N) * bernsteinK N +
            (bernsteinP N + bernsteinQ N) := by dsimp [bernsteinK]; omega
        have h2 : (N : ℝ) ≤ ((bernsteinP N + bernsteinQ N : ℕ) : ℝ) * (bernsteinK N : ℝ) +
            ((bernsteinP N + bernsteinQ N : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [le_div_iff₀ hN0, sub_mul, one_mul, div_mul_cancel₀ _ hN0.ne']; exact hcast
    · exact (div_le_one (Nat.cast_pos.mpr hN)).mpr
        (by exact_mod_cast Nat.div_mul_le_self N (bernsteinP N + bernsteinQ N))
  have hkp_N : Tendsto (fun N : ℕ ↦ ((bernsteinK N : ℝ) * (bernsteinP N : ℝ)) / (N : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦
        (((bernsteinK N : ℝ) * ((bernsteinP N + bernsteinQ N : ℕ) : ℝ)) / (N : ℝ)) /
          (1 + (bernsteinQ N : ℝ) / (bernsteinP N : ℝ))) atTop (𝓝 (1 / (1 + 0))) :=
      hk_pq_N.div (tendsto_const_nhds.add hqp_zero) (by norm_num)
    rw [add_zero, div_one] at h1
    refine h1.congr' ((hp_atTop.eventually_ge_atTop 1).mono fun N hp1 ↦ ?_)
    have hp0 : (bernsteinP N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpq0 : (1 : ℝ) + (bernsteinQ N : ℝ) / (bernsteinP N : ℝ) ≠ 0 := by positivity
    dsimp only; push_cast; field_simp [hp0, hpq0]
  have hkq_N : Tendsto (fun N : ℕ ↦ ((bernsteinK N : ℝ) * (bernsteinQ N : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (((bernsteinK N : ℝ) * (bernsteinP N : ℝ)) / (N : ℝ)) *
        ((bernsteinQ N : ℝ) / (bernsteinP N : ℝ))) atTop (𝓝 (1 * 0)) := hkp_N.mul hqp_zero
    rw [mul_zero] at h1
    refine h1.congr' ((hp_atTop.eventually_ge_atTop 1).mono fun N hp1 ↦ ?_)
    have hp0 : (bernsteinP N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; field_simp [hp0]
  have hk_div : Tendsto (fun N : ℕ ↦ (bernsteinK N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦
        (((bernsteinK N : ℝ) * ((bernsteinP N + bernsteinQ N : ℕ) : ℝ)) / (N : ℝ)) /
          (((bernsteinP N + bernsteinQ N : ℕ) : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)))
        atTop (𝓝 (1 / 1)) := hk_pq_N.div hpq_div one_ne_zero
    rw [div_one] at h1
    refine h1.congr' (((hp_atTop.eventually_ge_atTop 1).and
      (eventually_gt_atTop 0)).mono fun N ⟨hp1, hN⟩ ↦ ?_)
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hpq0 : ((bernsteinP N + bernsteinQ N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN23 : (0 : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have hN13 : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    dsimp only
    rw [div_div_div_comm, mul_div_cancel_right₀ _ hpq0]
    have hpow_eq : (N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
      calc (N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)
          = (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) := by
              rw [← hNsplit]
        _ = (N : ℝ) ^ (2 / 3 : ℝ) := mul_div_cancel_right₀ _ hN13.ne'
    rw [hpow_eq]
  have hk_atTop : Tendsto bernsteinK atTop atTop := by
    have h1 : Tendsto (fun N : ℕ ↦ ((bernsteinK N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) *
        (N : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one hk_div
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop)
    exact tendsto_natCast_atTop_iff.mp <| h1.congr' ((eventually_gt_atTop 0).mono fun N hN ↦ by
      dsimp only
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne')
  have hrem_div : Tendsto (fun N : ℕ ↦
      ((N - bernsteinK N * (bernsteinP N + bernsteinQ N) : ℕ) : ℝ) / Real.sqrt N)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun N : ℕ ↦
        (((bernsteinP N + bernsteinQ N : ℕ) : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) *
          (N : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 (1 * 0)) :=
      hpq_div.mul (hrpow_neg_zero (by norm_num : (0 : ℝ) < 1 / 6))
    rw [mul_zero] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ by positivity)
      (((hp_atTop.eventually_ge_atTop 1).and (eventually_gt_atTop 0)).mono fun N ⟨hp1, hN⟩ ↦ ?_)
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrem_le : N - bernsteinK N * (bernsteinP N + bernsteinQ N) ≤
        bernsteinP N + bernsteinQ N := by
      have hdiv_mod := Nat.div_add_mod N (bernsteinP N + bernsteinQ N)
      have hmod_lt : N % (bernsteinP N + bernsteinQ N) < bernsteinP N + bernsteinQ N :=
        Nat.mod_lt N (by omega)
      have hmul_comm : (bernsteinP N + bernsteinQ N) * bernsteinK N =
          bernsteinK N * (bernsteinP N + bernsteinQ N) := Nat.mul_comm _ _
      dsimp [bernsteinK] at hmul_comm ⊢; omega
    calc ((N - bernsteinK N * (bernsteinP N + bernsteinQ N) : ℕ) : ℝ) / Real.sqrt N
        ≤ ((bernsteinP N + bernsteinQ N : ℕ) : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hrem_le) (by positivity)
      _ = (((bernsteinP N + bernsteinQ N : ℕ) : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) *
            (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
          have hhalf : (N : ℝ) ^ (1 / 2 : ℝ) =
              (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_add hN0]; congr 1; norm_num
          rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_div, ← hhalf]
  have hlyap_div : Tendsto (fun N : ℕ ↦
      ((bernsteinK N : ℝ) * ((bernsteinP N : ℝ) ^ 2)) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hdom : Tendsto (fun N : ℕ ↦ ((bernsteinK N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) *
        (N : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 (1 * 0)) :=
      hk_div.mul (hrpow_neg_zero (by norm_num : (0 : ℝ) < 2 / 3))
    rw [mul_zero] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ by positivity)
      ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hp_sq : (bernsteinP N : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
      calc (bernsteinP N : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℝ) := by
            rw [Real.rpow_two]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
        _ = (N : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_mul hN0.le]; norm_num
    have hN23 : (0 : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
    calc ((bernsteinK N : ℝ) * ((bernsteinP N : ℝ) ^ 2)) / (N : ℝ) ^ 2
        ≤ ((bernsteinK N : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp_sq (Nat.cast_nonneg _)) (by positivity)
      _ = ((bernsteinK N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
          have hpow : (N : ℝ) ^ 2 =
              (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_two]; congr 1; norm_num
          rw [Real.rpow_neg hN0.le, hpow]; field_simp [hN23.ne']
  have hmix_div : Tendsto (fun N : ℕ ↦ (bernsteinK N : ℝ) * ((bernsteinQ N : ℝ) ^ (-5 : ℝ)))
      atTop (𝓝 0) := by
    have hq5 : Tendsto (fun N : ℕ ↦ ((bernsteinQ N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) ^ (-5 : ℝ))
        atTop (𝓝 ((1 : ℝ) ^ (-5 : ℝ))) :=
      hq_div.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hq5
    have h1 : Tendsto (fun N : ℕ ↦ ((bernsteinK N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) *
        (((bernsteinQ N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) ^ (-5 : ℝ)) *
          (N : ℝ) ^ (-(7 / 12 : ℝ))) atTop (𝓝 (1 * 1 * 0)) :=
      (hk_div.mul hq5).mul (hrpow_neg_zero (by norm_num : (0 : ℝ) < 7 / 12))
    rw [mul_zero] at h1
    refine h1.congr' (((hq_atTop.eventually_ge_atTop 1).and
      (eventually_gt_atTop 0)).mono fun N ⟨hq1, hN⟩ ↦ ?_)
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hq0 : (0 : ℝ) < bernsteinQ N := Nat.cast_pos.mpr hq1
    have hN14 : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN0 _
    dsimp only
    rw [Real.div_rpow hq0.le hN14.le, ← Real.rpow_mul hN0.le,
      show (1 / 4 : ℝ) * (-5) = -(5 / 4) by ring,
      div_eq_mul_inv (bernsteinK N : ℝ), div_eq_mul_inv ((bernsteinQ N : ℝ) ^ (-5 : ℝ)),
      ← Real.rpow_neg hN0.le, ← Real.rpow_neg hN0.le, neg_neg]
    calc (bernsteinK N : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) *
            ((bernsteinQ N : ℝ) ^ (-5 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ)) *
              (N : ℝ) ^ (-(7 / 12 : ℝ))
        = (bernsteinK N : ℝ) * (bernsteinQ N : ℝ) ^ (-5 : ℝ) *
            ((N : ℝ) ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (5 / 4 : ℝ) *
              (N : ℝ) ^ (-(7 / 12 : ℝ))) := by ring
      _ = (bernsteinK N : ℝ) * (bernsteinQ N : ℝ) ^ (-5 : ℝ) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0,
            show -(2 / 3 : ℝ) + 5 / 4 + -(7 / 12) = 0 by ring, Real.rpow_zero, mul_one]
  refine ⟨hp_atTop, hq_atTop, ?_, hkp_N, hkq_N, hrem_div, hlyap_div, hmix_div⟩
  filter_upwards [hp_atTop.eventually_ge_atTop 1, hq_atTop.eventually_ge_atTop 1,
    hk_atTop.eventually_ge_atTop 1] with N hp1 hq1 hk1
  exact ⟨hp1, hq1, hk1, Nat.div_mul_le_self N (bernsteinP N + bernsteinQ N)⟩

private lemma finset_sum_range_bernstein_split (f : ℕ → ℝ) {N p q k : ℕ}
    (hkpq : k * (p + q) ≤ N) :
    ∑ i ∈ Finset.range N, f i =
      (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range p, f (j * (p + q) + i)) +
      (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range q, f (j * (p + q) + p + i)) +
      (∑ i ∈ Finset.range (N - k * (p + q)), f (k * (p + q) + i)) := by
  have h1 : ∑ i ∈ Finset.range N, f i =
      (∑ i ∈ Finset.range (k * (p + q)), f i) +
        ∑ i ∈ Finset.range (N - k * (p + q)), f (k * (p + q) + i) := by
    conv_lhs => rw [show N = k * (p + q) + (N - k * (p + q)) by omega]
    exact Finset.sum_range_add f (k * (p + q)) (N - k * (p + q))
  have h2 : ∀ m : ℕ, ∑ i ∈ Finset.range (m * (p + q)), f i =
      (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range p, f (j * (p + q) + i)) +
        ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range q, f (j * (p + q) + p + i) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_add,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [add_assoc]; ring
  rw [h1, h2 k, add_assoc]

/-- **Billingsley's stationary $\alpha$-mixing Central Limit Theorem (`range N` form)**:
for a centered strictly stationary real process `X` with measurable coordinates, `X 0 ∈ L^{12}(μ)`,
`α_X(n) = O(n^{-5})`, and strictly positive long-run standard deviation `γ > 0` satisfying
`γ^2 = Var[X 0; μ] + 2 * ∑'_{k : ℕ} cov[X 0, X (k + 1); μ]`, the standardized partial sums
`(∑_{i < N} X_i) / (γ * √N)` converge in distribution to the standard Gaussian law
`gaussianReal 0 1`. -/
theorem IsStationaryProcess.tendstoInDistribution_sum_range_div_of_alphaMixing
    {X : ℕ → Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Z : Ω' → ℝ} {γ : ℝ}
    (hX : IsStationaryProcess X μ) (hmeas : ∀ n, Measurable (X n))
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hLp12 : MemLp (X 0) 12 μ)
    (hα : (natProcessAlphaMixing X μ) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ))
    (hγ_pos : 0 < γ)
    (hγ_sq : γ ^ 2 = Var[X 0; μ] + 2 * ∑' k : ℕ, cov[X 0, X (k + 1); μ])
    (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun N ω ↦ (∑ i ∈ Finset.range N, X i ω) / (γ * Real.sqrt N)) atTop Z
      (fun _ ↦ μ) μ' := by
  have hLp12' : MemLp (X 0) (ENNReal.ofReal 12) μ :=
    (by norm_num : (12 : ℝ≥0∞) = ENNReal.ofReal 12) ▸ hLp12
  have hX2 : MemLp (X 0) 2 μ := hLp12'.mono_exponent
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hX4 : MemLp (X 0) 4 μ := hLp12'.mono_exponent (by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hXn2 : ∀ n, MemLp (X n) 2 μ := fun n ↦ (hX.memLp_iff n 2).mpr hX2
  have hXn4 : ∀ n, MemLp (X n) 4 μ := fun n ↦ (hX.memLp_iff n 4).mpr hX4
  have hXn_mean : ∀ n, ∫ ω, X n ω ∂μ = 0 := fun n ↦ (hX.integral_eq n).trans hmean
  obtain ⟨Cα, hCα_nn, hCα⟩ := exists_natProcessAlphaMixing_rpow_bound hmeas hα
  obtain ⟨C₄, hC₄_nn, hC₄⟩ := hX.integral_sum_range_pow_four_le_of_alphaMixing hmeas hmean hLp12 hα
  have hα_sum12 := summable_natProcessAlphaMixing_rpow hmeas hα (by norm_num : (5 / 2 : ℝ) < 12)
  have hvar_lim : Tendsto (fun m : ℕ ↦ Var[fun ω ↦ ∑ i ∈ Finset.range m, X i ω; μ] / (m : ℝ))
      atTop (𝓝 (γ ^ 2)) := by
    rw [hγ_sq]
    exact IsStationaryProcess.tendsto_variance_sum_range_div_of_alphaMixing hX hmeas
      (by norm_num) hLp12' hα_sum12
  have hcov_sum : Summable fun k : ℕ ↦ |cov[X 0, X k; μ]| :=
    IsStationaryProcess.summable_abs_covariance_of_alphaMixing hX hmeas
      (by norm_num) hLp12' hα_sum12
  set Scov : ℝ := ∑' k : ℕ, |cov[X 0, X k; μ]|
  have hScov_nn : 0 ≤ Scov := tsum_nonneg fun _ ↦ abs_nonneg _
  have hmean0_sq_eq_var : ∀ {S : Ω → ℝ}, MemLp S 2 μ → ∫ ω, S ω ∂μ = 0 →
      ∫ ω, S ω ^ 2 ∂μ = Var[S; μ] := fun hS hS0 ↦ by
    rw [variance_eq_integral hS.aemeasurable, hS0]; simp
  have hblock_sq_le : ∀ s m : ℕ,
      ∫ ω, (∑ i ∈ Finset.range m, X (s + i) ω) ^ 2 ∂μ ≤ 3 * Scov * (m : ℝ) := by
    intro s m
    have hid := IsStationaryProcess.identDistrib_sum_add_range hX s m
    have hvar_eq := hmean0_sq_eq_var (memLp_finsetSum (Finset.range m) fun i _ ↦ hXn2 i)
      (by rw [integral_finsetSum _ fun i _ ↦ (hXn2 i).integrable one_le_two]
          exact Finset.sum_eq_zero fun i _ ↦ hXn_mean i)
    rw [hid.sq.integral_eq, hvar_eq, IsStationaryProcess.variance_sum_range_eq hX hX2 m]
    have hv0 : Var[X 0; μ] ≤ Scov := by
      rw [← covariance_self hX2.aemeasurable]
      exact (le_abs_self _).trans (hcov_sum.le_tsum 0 fun _ _ ↦ abs_nonneg _)
    have hsum_le : ∑ k ∈ Finset.range m, ((m - (k + 1) : ℕ) : ℝ) * cov[X 0, X (k + 1); μ] ≤
        (m : ℝ) * Scov := by
      have hterm : ∑ k ∈ Finset.range m, ((m - (k + 1) : ℕ) : ℝ) * cov[X 0, X (k + 1); μ] ≤
          ∑ k ∈ Finset.range m, (m : ℝ) * |cov[X 0, X (k + 1); μ]| := by
        refine Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (abs_nonneg _)
      refine hterm.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
      have h1 := ((summable_nat_add_iff 1).mpr hcov_sum).sum_le_tsum (Finset.range m)
        fun _ _ ↦ abs_nonneg _
      have h2 := hcov_sum.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one] at h2
      dsimp only [Scov]; linarith [abs_nonneg cov[X 0, X 0; μ]]
    linarith [mul_le_mul_of_nonneg_left hv0 (Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨hp_atTop, hq_atTop, hev_pos, hkp_N, hkq_N, hrem_div, hlyap_div, hmix_div⟩ :=
    bernstein_params_asymptotics
  let Tseq : ℕ → Ω → ℝ := fun N ω ↦ (∑ i ∈ Finset.range N, X i ω) / (γ * Real.sqrt N)
  let Useq : ℕ → Ω → ℝ := fun N ω ↦
    (∑ j ∈ Finset.range (bernsteinK N),
      ∑ i ∈ Finset.range (bernsteinP N),
        X (j * (bernsteinP N + bernsteinQ N) + i) ω) / (γ * Real.sqrt N)
  have hmemLp_div : ∀ {f : Ω → ℝ} {p₀ : ℝ≥0∞} (c : ℝ), MemLp f p₀ μ →
      MemLp (fun ω ↦ f ω / c) p₀ μ := fun c hf ↦ by
    simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹
  have hU_clt : TendstoInDistribution Useq atTop Z (fun _ ↦ μ) μ' := by
    let P_row : ℕ → Measure (ℕ → Ω) := fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ μ
    let W_arr : ℕ → ℕ → (ℕ → Ω) → ℝ := fun N j ωseq ↦
      (∑ i ∈ Finset.range (bernsteinP N),
        X (j * (bernsteinP N + bernsteinQ N) + i) (ωseq j)) / (γ * Real.sqrt N)
    have hW_meas : ∀ N j, Measurable (W_arr N j) := fun N j ↦
      (Finset.measurable_sum _ fun i _ ↦ (hmeas _).comp (measurable_pi_apply j)).div_const _
    have hW_indep : ∀ N,
        iIndepFun ((Finset.range (bernsteinK N)).restrict (W_arr N)) (P_row N) := fun N ↦
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ)
        (X := fun j ω ↦ (∑ i ∈ Finset.range (bernsteinP N),
          X (j * (bernsteinP N + bernsteinQ N) + i) ω) / (γ * Real.sqrt N))
        (fun j ↦ (Finset.measurable_sum _ fun i _ ↦ hmeas _).div_const _)).precomp
        (g := (Subtype.val : Finset.range (bernsteinK N) → ℕ)) Subtype.val_injective
    have hW_ident : ∀ N j, IdentDistrib (W_arr N j)
        (fun ω ↦ (∑ i ∈ Finset.range (bernsteinP N), X i ω) / (γ * Real.sqrt N)) (P_row N) μ := by
      intro N j
      have heval : Measure.map (fun ωseq : ℕ → Ω ↦ ωseq j) (P_row N) = μ :=
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) j
      have hid1 : IdentDistrib (W_arr N j)
          (fun ω ↦ (∑ i ∈ Finset.range (bernsteinP N),
            X (j * (bernsteinP N + bernsteinQ N) + i) ω) / (γ * Real.sqrt N))
          (P_row N) μ :=
        { aemeasurable_fst := (hW_meas N j).aemeasurable
          aemeasurable_snd :=
            ((Finset.measurable_sum _ fun i _ ↦ hmeas _).div_const _).aemeasurable
          map_eq := by
            rw [show W_arr N j = (fun ω ↦ (∑ i ∈ Finset.range (bernsteinP N),
                  X (j * (bernsteinP N + bernsteinQ N) + i) ω) / (γ * Real.sqrt N)) ∘
                  (fun ωseq : ℕ → Ω ↦ ωseq j) from rfl,
              ← Measure.map_map ((Finset.measurable_sum _ fun i _ ↦ hmeas _).div_const _)
                (measurable_pi_apply j), heval] }
      exact hid1.trans ((IsStationaryProcess.identDistrib_sum_add_range hX
        (j * (bernsteinP N + bernsteinQ N)) (bernsteinP N)).comp
          (measurable_id.div_const (γ * Real.sqrt N)))
    have hW_int4 : ∀ N, ∀ j < bernsteinK N,
        Integrable (fun ωseq ↦ |W_arr N j ωseq| ^ (2 + (2 : ℝ))) (P_row N) := by
      intro N j _
      have hbase4 : Integrable (fun ω ↦
          ‖(∑ i ∈ Finset.range (bernsteinP N), X i ω) / (γ * Real.sqrt N)‖ ^ 4) μ :=
        (hmemLp_div (γ * Real.sqrt N)
          (memLp_finsetSum (Finset.range (bernsteinP N)) fun i _ ↦ hXn4 i)).integrable_norm_pow
            (by norm_num)
      refine (((hW_ident N j).norm.pow (n := 4)).integrable_iff.mpr hbase4).congr
        (.of_forall fun ωseq ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, show (2 + (2 : ℝ)) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have hW_lyap : Tendsto (fun N ↦ ∑ j ∈ Finset.range (bernsteinK N),
        ∫ ωseq, |W_arr N j ωseq| ^ (2 + (2 : ℝ)) ∂P_row N) atTop (𝓝 0) := by
      have hdom : Tendsto (fun N : ℕ ↦ (C₄ / γ ^ 4) *
          (((bernsteinK N : ℝ) * ((bernsteinP N : ℝ) ^ 2)) / (N : ℝ) ^ 2)) atTop (𝓝 0) := by
        simpa using hlyap_div.const_mul (C₄ / γ ^ 4)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hterm_eq : ∀ j, ∫ ωseq, |W_arr N j ωseq| ^ (2 + (2 : ℝ)) ∂P_row N =
          (∫ ω, (∑ i ∈ Finset.range (bernsteinP N), X i ω) ^ 4 ∂μ) /
            (γ ^ 4 * (N : ℝ) ^ 2) := by
        intro j
        rw [show (fun ωseq ↦ |W_arr N j ωseq| ^ (2 + (2 : ℝ))) =
            fun ωseq ↦ W_arr N j ωseq ^ 4 by
              ext ωseq; rw [show (2 + (2 : ℝ)) = (4 : ℕ) by norm_num, Real.rpow_natCast,
                Even.pow_abs (by decide : Even 4)],
          ((hW_ident N j).pow (n := 4)).integral_eq]
        have hpull : (fun ω ↦
            ((∑ i ∈ Finset.range (bernsteinP N), X i ω) / (γ * Real.sqrt N)) ^ 4) =
            fun ω ↦ (∑ i ∈ Finset.range (bernsteinP N), X i ω) ^ 4 /
              (γ ^ 4 * (N : ℝ) ^ 2) := by
          ext ω; rw [div_pow, mul_pow]; congr 2
          calc (Real.sqrt N) ^ 4 = ((Real.sqrt N) ^ 2) ^ 2 := by ring
            _ = (N : ℝ) ^ 2 := by rw [Real.sq_sqrt hN0.le]
        rw [hpull, integral_div]
      simp_rw [hterm_eq]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (bernsteinK N : ℝ) * ((∫ ω, (∑ i ∈ Finset.range (bernsteinP N), X i ω) ^ 4 ∂μ) /
              (γ ^ 4 * (N : ℝ) ^ 2))
          ≤ (bernsteinK N : ℝ) * ((C₄ * (bernsteinP N : ℝ) ^ 2) / (γ ^ 4 * (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hC₄ (bernsteinP N)) (by positivity))
              (Nat.cast_nonneg _)
        _ = (C₄ / γ ^ 4) * (((bernsteinK N : ℝ) * ((bernsteinP N : ℝ) ^ 2)) / (N : ℝ) ^ 2) := by
            field_simp [hγ_pos.ne', hN0.ne']
    have hW_mean : ∀ N, ∀ j < bernsteinK N, ∫ ωseq, W_arr N j ωseq ∂P_row N = 0 := by
      intro N j _
      rw [(hW_ident N j).integral_eq, integral_div,
        integral_finsetSum _ fun i _ ↦ (hXn2 i).integrable one_le_two,
        Finset.sum_eq_zero fun i _ ↦ hXn_mean i, zero_div]
    have hW_var : Tendsto (fun N ↦ ∑ j ∈ Finset.range (bernsteinK N),
        ∫ ωseq, W_arr N j ωseq ^ 2 ∂P_row N) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
      have hp_var : Tendsto (fun N : ℕ ↦
          Var[fun ω ↦ ∑ i ∈ Finset.range (bernsteinP N), X i ω; μ] / (bernsteinP N : ℝ))
          atTop (𝓝 (γ ^ 2)) := hvar_lim.comp hp_atTop
      have hprod_lim : Tendsto (fun N : ℕ ↦
          (((bernsteinK N : ℝ) * (bernsteinP N : ℝ)) / (N : ℝ)) *
            ((Var[fun ω ↦ ∑ i ∈ Finset.range (bernsteinP N), X i ω; μ] /
              (bernsteinP N : ℝ)) / γ ^ 2))
          atTop (𝓝 (1 * (γ ^ 2 / γ ^ 2))) :=
        hkp_N.mul (hp_var.div_const (γ ^ 2))
      rw [div_self (pow_ne_zero 2 hγ_pos.ne'), mul_one] at hprod_lim
      refine hprod_lim.congr' ((hev_pos.and (eventually_gt_atTop 0)).mono
        fun N ⟨⟨hp1, _, _, _⟩, hN⟩ ↦ ?_)
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hp0 : (bernsteinP N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsq_p := hmean0_sq_eq_var
        (memLp_finsetSum (Finset.range (bernsteinP N)) fun i _ ↦ hXn2 i)
        (by rw [integral_finsetSum _ fun i _ ↦ (hXn2 i).integrable one_le_two]
            exact Finset.sum_eq_zero fun i _ ↦ hXn_mean i)
      have hterm2 : ∀ j, ∫ ωseq, W_arr N j ωseq ^ 2 ∂P_row N =
          Var[fun ω ↦ ∑ i ∈ Finset.range (bernsteinP N), X i ω; μ] / (γ ^ 2 * (N : ℝ)) := by
        intro j
        rw [(hW_ident N j).sq.integral_eq]
        have hpull : (fun ω ↦
            ((∑ i ∈ Finset.range (bernsteinP N), X i ω) / (γ * Real.sqrt N)) ^ 2) =
            fun ω ↦ (∑ i ∈ Finset.range (bernsteinP N), X i ω) ^ 2 / (γ ^ 2 * (N : ℝ)) := by
          ext ω; rw [div_pow, mul_pow, Real.sq_sqrt hN0.le]
        rw [hpull, integral_div, hsq_p]
      dsimp only; simp_rw [hterm2]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hp0, hN0.ne', hγ_pos.ne']
    have hW_clt : TendstoInDistribution
        (fun N ωseq ↦ ∑ j ∈ Finset.range (bernsteinK N), W_arr N j ωseq) atTop Z P_row μ' :=
      tendstoInDistribution_sum_of_lyapunov (v := 1) (δ := 2) (by norm_num)
        (fun N j _ ↦ (hW_meas N j).aestronglyMeasurable) hW_int4 hW_lyap hW_indep hW_mean hW_var hZ
    refine TendstoInDistribution.of_tendsto_charFun
      (fun N ↦ ((Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
        hmeas _).div_const _).aemeasurable)
      hZ.aemeasurable fun t ↦ ?_
    have hW_char := hW_clt.tendsto_charFun t
    have hdiff_char : Tendsto (fun N ↦
        charFun (μ.map (Useq N)) t -
          charFun ((P_row N).map
            (fun ωseq ↦ ∑ j ∈ Finset.range (bernsteinK N), W_arr N j ωseq)) t)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto
          (fun N : ℕ ↦ (16 * Cα) * ((bernsteinK N : ℝ) * (bernsteinQ N : ℝ) ^ (-5 : ℝ)))
          atTop (𝓝 0) := by simpa using hmix_div.const_mul (16 * Cα)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (.of_forall fun _ ↦ norm_nonneg _) (hev_pos.mono fun N ⟨_, hq1, _, _⟩ ↦ ?_)
      have hprod_W : charFun ((P_row N).map
            (fun ωseq ↦ ∑ j ∈ Finset.range (bernsteinK N), W_arr N j ωseq)) t =
          ∏ j ∈ Finset.range (bernsteinK N),
            charFun (μ.map (fun ω ↦ (∑ i ∈ Finset.range (bernsteinP N),
              X (j * (bernsteinP N + bernsteinQ N) + i) ω) / (γ * Real.sqrt N))) t := by
        have h1 : charFun ((P_row N).map
              (fun ωseq ↦ ∑ j ∈ Finset.range (bernsteinK N), W_arr N j ωseq)) t =
            ∏ j ∈ Finset.range (bernsteinK N), charFun ((P_row N).map (W_arr N j)) t := by
          simpa [Finset.prod_apply] using congr_fun
            ((hW_indep N).charFun_map_fun_finsetSum_eq_prod
              fun j _ ↦ (hW_meas N j).aemeasurable) t
        rw [h1]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have heval : Measure.map (fun ωseq : ℕ → Ω ↦ ωseq j) (P_row N) = μ :=
          Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) j
        rw [show W_arr N j = (fun ω ↦ (∑ i ∈ Finset.range (bernsteinP N),
              X (j * (bernsteinP N + bernsteinQ N) + i) ω) / (γ * Real.sqrt N)) ∘
              (fun ωseq : ℕ → Ω ↦ ωseq j) from rfl,
          ← Measure.map_map ((Finset.measurable_sum _ fun i _ ↦ hmeas _).div_const _)
            (measurable_pi_apply j), heval]
      let scale : ℝ := t / (γ * Real.sqrt N)
      have hscale_map : ∀ g : Ω → ℝ, Measurable g →
          charFun (μ.map (fun ω ↦ g ω / (γ * Real.sqrt N))) t = charFun (μ.map g) scale := by
        intro g hg
        rw [charFun_apply_real, charFun_apply_real,
          integral_map (hg.div_const _).aemeasurable (by fun_prop),
          integral_map hg.aemeasurable (by fun_prop)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only [scale]; push_cast; ring_nf
      rw [hprod_W,
        hscale_map (fun ω ↦ ∑ j ∈ Finset.range (bernsteinK N),
          ∑ i ∈ Finset.range (bernsteinP N), X (j * (bernsteinP N + bernsteinQ N) + i) ω)
          (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦ hmeas _),
        Finset.prod_congr rfl fun j _ ↦ hscale_map
          (fun ω ↦ ∑ i ∈ Finset.range (bernsteinP N),
            X (j * (bernsteinP N + bernsteinQ N) + i) ω)
          (Finset.measurable_sum _ fun i _ ↦ hmeas _)]
      exact (norm_charFun_sum_blocks_sub_prod_le (μ := μ) hmeas
        (bernsteinP N) (bernsteinQ N) scale (bernsteinK N)).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.sub_le (bernsteinK N) 1)) (by norm_num))
          (hCα (bernsteinQ N) hq1) (natProcessAlphaMixing_nonneg X μ _)
          (by positivity)).trans_eq (by ring))
    simpa using hdiff_char.add hW_char
  have hdiff_inMeasure : TendstoInMeasure μ (Tseq - Useq) atTop 0 := by
    let Vseq : ℕ → Ω → ℝ := fun N ω ↦
      (∑ j ∈ Finset.range (bernsteinK N), ∑ i ∈ Finset.range (bernsteinQ N),
        X (j * (bernsteinP N + bernsteinQ N) + bernsteinP N + i) ω) / (γ * Real.sqrt N)
    let RemSeq : ℕ → Ω → ℝ := fun N ω ↦
      (∑ i ∈ Finset.range (N - bernsteinK N * (bernsteinP N + bernsteinQ N)),
        X (bernsteinK N * (bernsteinP N + bernsteinQ N) + i) ω) / (γ * Real.sqrt N)
    have hV_sq_int : ∀ N, Integrable (fun ω ↦ Vseq N ω ^ 2) μ := fun N ↦
      (hmemLp_div (γ * Real.sqrt N)
        (memLp_finsetSum (Finset.range (bernsteinK N)) fun j _ ↦
          memLp_finsetSum (Finset.range (bernsteinQ N)) fun i _ ↦ hXn2 _)).integrable_sq
    have hRem_sq_int : ∀ N, Integrable (fun ω ↦ RemSeq N ω ^ 2) μ := fun N ↦
      (hmemLp_div (γ * Real.sqrt N) (memLp_finsetSum _ fun i _ ↦ hXn2 _)).integrable_sq
    have hTR_int : ∀ N, Integrable (fun ω ↦ (Tseq N ω - Useq N ω) ^ 2) μ := fun N ↦
      ((hmemLp_div (γ * Real.sqrt N) (memLp_finsetSum _ fun i _ ↦ hXn2 _)).sub
        (hmemLp_div (γ * Real.sqrt N)
          (memLp_finsetSum _ fun j _ ↦ memLp_finsetSum _ fun i _ ↦ hXn2 _))).integrable_sq
    have hα_sum4 := summable_natProcessAlphaMixing_rpow hmeas hα (by norm_num : (5 / 2 : ℝ) < 4)
    set Sα_half : ℝ := ∑' m : ℕ, (natProcessAlphaMixing X μ m) ^ (1 - 2 / (4 : ℝ))
    have hV_l2 : Tendsto (fun N ↦ ∫ ω, Vseq N ω ^ 2 ∂μ) atTop (𝓝 0) := by
      set C_small : ℝ := (3 * Scov + 20 * C₄ ^ (1 / 2 : ℝ) * Sα_half) / γ ^ 2
      have hdom : Tendsto (fun N : ℕ ↦
          C_small * (((bernsteinK N : ℝ) * (bernsteinQ N : ℝ)) / (N : ℝ))) atTop (𝓝 0) := by
        simpa using hkq_N.const_mul C_small
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ((hev_pos.and (eventually_gt_atTop 0)).mono fun N ⟨⟨hp1, _, _, _⟩, hN⟩ ↦ ?_)
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      let SB : ℕ → Ω → ℝ := fun j ω ↦
        ∑ i ∈ Finset.range (bernsteinQ N),
          X (j * (bernsteinP N + bernsteinQ N) + bernsteinP N + i) ω
      have hSB_mem2 : ∀ j, MemLp (SB j) 2 μ := fun _ ↦ memLp_finsetSum _ fun _ _ ↦ hXn2 _
      have hSB_mem4 : ∀ j, MemLp (SB j) (ENNReal.ofReal 4) μ := fun _ ↦ by
        rw [show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num]
        exact memLp_finsetSum _ fun _ _ ↦ hXn4 _
      have hSB_mean : ∀ j, ∫ ω, SB j ω ∂μ = 0 := fun _ ↦ by
        dsimp only [SB]
        rw [integral_finsetSum _ fun _ _ ↦ (hXn2 _).integrable one_le_two]
        exact Finset.sum_eq_zero fun _ _ ↦ hXn_mean _
      have hSB_norm4 : ∀ j, (eLpNorm (SB j) (ENNReal.ofReal 4) μ).toReal ≤
          C₄ ^ (1 / 4 : ℝ) * (bernsteinQ N : ℝ) ^ (1 / 2 : ℝ) := by
        intro j
        have hid := IsStationaryProcess.identDistrib_sum_add_range hX
          (j * (bernsteinP N + bernsteinQ N) + bernsteinP N) (bernsteinQ N)
        rw [show SB j = fun ω ↦ ∑ i ∈ Finset.range (bernsteinQ N),
            X ((j * (bernsteinP N + bernsteinQ N) + bernsteinP N) + i) ω by
              ext ω; simp [SB, add_assoc],
          congrArg ENNReal.toReal (hid.eLpNorm_eq (ENNReal.ofReal 4))]
        have hbase4 :
            MemLp (fun ω ↦ ∑ i ∈ Finset.range (bernsteinQ N), X i ω) (ENNReal.ofReal 4) μ := by
          rw [show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num]
          exact memLp_finsetSum _ fun _ _ ↦ hXn4 _
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
            hbase4.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4),
          ← ENNReal.toReal_rpow]
        have hint_eq :
            (∫⁻ ω, ‖∑ i ∈ Finset.range (bernsteinQ N), X i ω‖ₑ ^ (4 : ℝ) ∂μ).toReal =
            ∫ ω, (∑ i ∈ Finset.range (bernsteinQ N), X i ω) ^ 4 ∂μ := by
          have hint4 : Integrable (fun ω ↦ (∑ i ∈ Finset.range (bernsteinQ N), X i ω) ^ 4) μ :=
            ((memLp_finsetSum (Finset.range (bernsteinQ N)) fun _ _ ↦ hXn4 _).integrable_norm_pow
              (by norm_num)).congr (.of_forall fun ω ↦ by
                dsimp only; rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)])
          rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
            ofReal_integral_eq_lintegral_ofReal hint4 (.of_forall fun _ ↦ by positivity)]
          congr 1; refine lintegral_congr fun ω ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = (4 : ℕ) by norm_num,
            ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
            Even.pow_abs (by decide : Even 4)]
        rw [hint_eq]
        calc (∫ ω, (∑ i ∈ Finset.range (bernsteinQ N), X i ω) ^ 4 ∂μ) ^ (1 / 4 : ℝ)
            ≤ (C₄ * (bernsteinQ N : ℝ) ^ 2) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
                (hC₄ (bernsteinQ N)) (by positivity)
          _ = C₄ ^ (1 / 4 : ℝ) * (bernsteinQ N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.mul_rpow hC₄_nn (sq_nonneg _), ← Real.rpow_natCast,
                ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hSB_cov_le : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ →
          |cov[SB j₁, SB j₂; μ]| ≤
            10 * C₄ ^ (1 / 2 : ℝ) * (bernsteinQ N : ℝ) *
              (natProcessAlphaMixing X μ (j₂ - j₁)) ^ (1 - 2 / (4 : ℝ)) := by
        intro j₁ j₂ hjlt
        rcases eq_or_ne (bernsteinQ N) 0 with hq0 | hq_ne0
        · simp [SB, hq0]
        have hq_pos : 1 ≤ bernsteinQ N := Nat.pos_of_ne_zero hq_ne0
        set t₁ : ℕ := j₁ * (bernsteinP N + bernsteinQ N) + bernsteinP N + (bernsteinQ N - 1)
        set lag : ℕ := j₂ * (bernsteinP N + bernsteinQ N) + bernsteinP N - t₁
        have hlag_ge : j₂ - j₁ ≤ lag := by
          dsimp only [lag, t₁]
          have hd_pos : 1 ≤ j₂ - j₁ := by omega
          have h1 : (j₂ - j₁ - 1 + 1) * (bernsteinP N + bernsteinQ N) =
              (j₂ - j₁) * (bernsteinP N + bernsteinQ N) := by rw [Nat.sub_add_cancel hd_pos]
          have h2 : (j₂ - j₁ - 1) * 1 ≤ (j₂ - j₁ - 1) * (bernsteinP N + bernsteinQ N) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.add_mul, one_mul] at h1
          have hsplit : j₂ * (bernsteinP N + bernsteinQ N) =
              j₁ * (bernsteinP N + bernsteinQ N) +
                (j₂ - j₁) * (bernsteinP N + bernsteinQ N) := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hjlt.le]
          omega
        have hSB1_meas : StronglyMeasurable[natPastSigma X t₁] (SB j₁) := by
          refine (Finset.measurable_sum (Finset.range (bernsteinQ N)) fun i hi ↦
            ?_).stronglyMeasurable
          have hi' : i ≤ bernsteinQ N - 1 := by have := Finset.mem_range.mp hi; omega
          exact measurable_natPastSigma_of_le X (by dsimp [t₁]; omega)
        have hSB2_meas : StronglyMeasurable[natFutureSigma X (t₁ + lag)] (SB j₂) := by
          refine (Finset.measurable_sum (Finset.range (bernsteinQ N)) fun i _ ↦
            ?_).stronglyMeasurable
          have ht1_le : t₁ ≤ j₂ * (bernsteinP N + bernsteinQ N) + bernsteinP N := by
            dsimp [t₁]
            have : (j₁ + 1) * (bernsteinP N + bernsteinQ N) ≤
                j₂ * (bernsteinP N + bernsteinQ N) := Nat.mul_le_mul_right _ hjlt
            linarith [Nat.sub_add_cancel hq_pos]
          exact measurable_natFutureSigma_of_le X (by dsimp [lag]; omega)
        have hdav := abs_covariance_le_ten_mul_alphaMixing_rpow_self
          (natPastSigma_le hmeas t₁) (natFutureSigma_le hmeas (t₁ + lag))
          (by norm_num : (2 : ℝ) < 4) hSB1_meas hSB2_meas (hSB_mem4 j₁) (hSB_mem4 j₂)
        have hα_mono : (alphaMixing (natPastSigma X t₁) (natFutureSigma X (t₁ + lag)) μ) ^
              (1 - 2 / (4 : ℝ)) ≤
            (natProcessAlphaMixing X μ (j₂ - j₁)) ^ (1 - 2 / (4 : ℝ)) :=
          Real.rpow_le_rpow (alphaMixing_nonneg _ _ μ)
            ((alphaMixing_natPastSigma_natFutureSigma_le X μ t₁ lag).trans
              (natProcessAlphaMixing_anti X μ hlag_ge)) (by norm_num)
        have hprod_norm : (eLpNorm (SB j₁) (ENNReal.ofReal 4) μ).toReal *
              (eLpNorm (SB j₂) (ENNReal.ofReal 4) μ).toReal ≤
            C₄ ^ (1 / 2 : ℝ) * (bernsteinQ N : ℝ) := by
          refine (mul_le_mul (hSB_norm4 j₁) (hSB_norm4 j₂) ENNReal.toReal_nonneg
            (mul_nonneg (Real.rpow_nonneg hC₄_nn _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_eq ?_
          have hC4_sq : C₄ ^ (1 / 4 : ℝ) * C₄ ^ (1 / 4 : ℝ) = C₄ ^ (1 / 2 : ℝ) := by
            rcases eq_or_lt_of_le hC₄_nn with rfl | hpos
            · simp [Real.zero_rpow]
            · rw [← Real.rpow_add hpos]; norm_num
          have hq_sq : (bernsteinQ N : ℝ) ^ (1 / 2 : ℝ) *
              (bernsteinQ N : ℝ) ^ (1 / 2 : ℝ) = (bernsteinQ N : ℝ) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hq_pos)]; norm_num
          calc (C₄ ^ (1 / 4 : ℝ) * (bernsteinQ N : ℝ) ^ (1 / 2 : ℝ)) *
                (C₄ ^ (1 / 4 : ℝ) * (bernsteinQ N : ℝ) ^ (1 / 2 : ℝ))
              = (C₄ ^ (1 / 4 : ℝ) * C₄ ^ (1 / 4 : ℝ)) *
                  ((bernsteinQ N : ℝ) ^ (1 / 2 : ℝ) *
                    (bernsteinQ N : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = C₄ ^ (1 / 2 : ℝ) * (bernsteinQ N : ℝ) := by rw [hC4_sq, hq_sq]
        rw [mul_assoc (10 * _)] at hdav
        exact hdav.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hα_mono (by norm_num))
          hprod_norm (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (mul_nonneg (by norm_num)
            (Real.rpow_nonneg (natProcessAlphaMixing_nonneg X μ _) _))).trans_eq (by ring))
      have hsum_SB_var : ∫ ω, (∑ j ∈ Finset.range (bernsteinK N), SB j ω) ^ 2 ∂μ ≤
          (3 * Scov + 20 * C₄ ^ (1 / 2 : ℝ) * Sα_half) *
            ((bernsteinK N : ℝ) * (bernsteinQ N : ℝ)) := by
        have hvar_eq : ∫ ω, (∑ j ∈ Finset.range (bernsteinK N), SB j ω) ^ 2 ∂μ =
            ∑ j₁ ∈ Finset.range (bernsteinK N),
              ∑ j₂ ∈ Finset.range (bernsteinK N), cov[SB j₁, SB j₂; μ] := by
          rw [hmean0_sq_eq_var (memLp_finsetSum (Finset.range (bernsteinK N)) fun j _ ↦ hSB_mem2 j)
              (by rw [integral_finsetSum _ fun j _ ↦ (hSB_mem2 j).integrable one_le_two]
                  exact Finset.sum_eq_zero fun j _ ↦ hSB_mean j),
            show (fun ω ↦ ∑ j ∈ Finset.range (bernsteinK N), SB j ω) =
              ∑ j ∈ Finset.range (bernsteinK N), SB j by ext ω; simp,
            variance_sum' fun j _ ↦ hSB_mem2 j]
        rw [hvar_eq]
        have hpair_bound : ∀ j₁ ∈ Finset.range (bernsteinK N),
            ∑ j₂ ∈ Finset.range (bernsteinK N), cov[SB j₁, SB j₂; μ] ≤
              (3 * Scov + 20 * C₄ ^ (1 / 2 : ℝ) * Sα_half) * (bernsteinQ N : ℝ) := by
          intro j₁ hj₁
          let gα : ℕ → ℝ := fun m ↦ (natProcessAlphaMixing X μ m) ^ (1 - 2 / (4 : ℝ))
          have htri : ∀ j₂, cov[SB j₁, SB j₂; μ] ≤
              if j₁ = j₂ then 3 * Scov * (bernsteinQ N : ℝ)
              else 10 * C₄ ^ (1 / 2 : ℝ) * (bernsteinQ N : ℝ) *
                gα (max (j₂ - j₁) (j₁ - j₂)) := by
            intro j₂; split_ifs with heq
            · subst heq
              rw [covariance_self (hSB_mem2 j₁).aemeasurable,
                ← hmean0_sq_eq_var (hSB_mem2 j₁) (hSB_mean j₁)]
              simpa [SB, add_assoc] using
                hblock_sq_le (j₁ * (bernsteinP N + bernsteinQ N) + bernsteinP N) (bernsteinQ N)
            · rcases lt_trichotomy j₁ j₂ with hlt | hEq | hgt
              · rw [max_eq_left (by omega)]; exact (le_abs_self _).trans (hSB_cov_le hlt)
              · exact absurd hEq heq
              · rw [covariance_comm, max_eq_right (by omega)]
                exact (le_abs_self _).trans (hSB_cov_le hgt)
          refine (Finset.sum_le_sum fun j₂ _ ↦ htri j₂).trans ?_
          have hoff : ∑ j₂ ∈ Finset.range (bernsteinK N),
              (if j₁ = j₂ then 0 else gα (max (j₂ - j₁) (j₁ - j₂))) ≤ 2 * Sα_half := by
            have hle_two : ∀ j₂, (if j₁ = j₂ then (0 : ℝ) else gα (max (j₂ - j₁) (j₁ - j₂))) ≤
                (if j₂ < j₁ then gα (j₁ - j₂) else 0) +
                (if j₁ < j₂ then gα (j₂ - j₁) else 0) := fun j₂ ↦ by
              rcases lt_trichotomy j₂ j₁ with hlt | rfl | hgt
              · simp [hlt, show ¬ j₁ = j₂ by omega, show ¬ j₁ < j₂ by omega,
                  max_eq_right (by omega : j₂ - j₁ ≤ j₁ - j₂)]
              · simp
              · simp [hgt, show ¬ j₁ = j₂ by omega, show ¬ j₂ < j₁ by omega,
                  max_eq_left (by omega : j₁ - j₂ ≤ j₂ - j₁)]
            refine (Finset.sum_le_sum fun j₂ _ ↦ hle_two j₂).trans ?_
            rw [Finset.sum_add_distrib]
            have hleft : ∑ j₂ ∈ Finset.range (bernsteinK N),
                (if j₂ < j₁ then gα (j₁ - j₂) else 0) ≤ Sα_half := by
              rw [← Finset.sum_filter,
                ← Finset.sum_image (f := gα) (g := fun j₂ ↦ j₁ - j₂) fun a ha b hb hab ↦ by
                  have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
                  dsimp at hab; omega]
              exact hα_sum4.sum_le_tsum _ fun _ _ ↦
                Real.rpow_nonneg (natProcessAlphaMixing_nonneg X μ _) _
            have hright : ∑ j₂ ∈ Finset.range (bernsteinK N),
                (if j₁ < j₂ then gα (j₂ - j₁) else 0) ≤ Sα_half := by
              rw [← Finset.sum_filter,
                ← Finset.sum_image (f := gα) (g := fun j₂ ↦ j₂ - j₁) fun a ha b hb hab ↦ by
                  have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
                  dsimp at hab; omega]
              exact hα_sum4.sum_le_tsum _ fun _ _ ↦
                Real.rpow_nonneg (natProcessAlphaMixing_nonneg X μ _) _
            linarith
          have hpoint : ∀ j₂,
              (if j₁ = j₂ then 3 * Scov * (bernsteinQ N : ℝ)
                else 10 * C₄ ^ (1 / 2 : ℝ) * (bernsteinQ N : ℝ) *
                  gα (max (j₂ - j₁) (j₁ - j₂))) =
              (if j₁ = j₂ then 3 * Scov * (bernsteinQ N : ℝ) else 0) +
                10 * C₄ ^ (1 / 2 : ℝ) * (bernsteinQ N : ℝ) *
                  (if j₁ = j₂ then 0 else gα (max (j₂ - j₁) (j₁ - j₂))) := by
            intro j₂; split_ifs <;> ring
          simp_rw [hpoint]
          rw [Finset.sum_add_distrib, show ∑ j₂ ∈ Finset.range (bernsteinK N),
              (if j₁ = j₂ then 3 * Scov * (bernsteinQ N : ℝ) else 0) =
              3 * Scov * (bernsteinQ N : ℝ) by simp [hj₁], ← Finset.mul_sum]
          have hmul_off :
              10 * C₄ ^ (1 / 2 : ℝ) * (bernsteinQ N : ℝ) *
                  (∑ j₂ ∈ Finset.range (bernsteinK N),
                    if j₁ = j₂ then 0 else gα (max (j₂ - j₁) (j₁ - j₂))) ≤
                10 * C₄ ^ (1 / 2 : ℝ) * (bernsteinQ N : ℝ) * (2 * Sα_half) :=
            mul_le_mul_of_nonneg_left hoff (by positivity)
          linarith
        refine (Finset.sum_le_sum hpair_bound).trans_eq ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [show (fun ω ↦ Vseq N ω ^ 2) =
          fun ω ↦ (∑ j ∈ Finset.range (bernsteinK N), SB j ω) ^ 2 / (γ ^ 2 * (N : ℝ)) by
            ext ω; dsimp only [Vseq, SB]; rw [div_pow, mul_pow, Real.sq_sqrt hN0.le],
        integral_div]
      exact (div_le_div_of_nonneg_right hsum_SB_var (by positivity)).trans_eq
        (by dsimp only [C_small]; field_simp [hγ_pos.ne', hN0.ne'])
    have hRem_l2 : Tendsto (fun N ↦ ∫ ω, RemSeq N ω ^ 2 ∂μ) atTop (𝓝 0) := by
      have hdom : Tendsto (fun N : ℕ ↦ ((3 * Scov) / γ ^ 2) *
          ((((N - bernsteinK N * (bernsteinP N + bernsteinQ N) : ℕ) : ℝ) / Real.sqrt N) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ))))) atTop (𝓝 (0 : ℝ)) := by
        have h0 : Tendsto (fun N : ℕ ↦
            (((N - bernsteinK N * (bernsteinP N + bernsteinQ N) : ℕ) : ℝ) / Real.sqrt N) *
              ((N : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 (0 * 0)) :=
          hrem_div.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            tendsto_natCast_atTop_atTop)
        rw [mul_zero] at h0; simpa using h0.const_mul ((3 * Scov) / γ ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [show (fun ω ↦ RemSeq N ω ^ 2) = fun ω ↦
          (∑ i ∈ Finset.range (N - bernsteinK N * (bernsteinP N + bernsteinQ N)),
            X (bernsteinK N * (bernsteinP N + bernsteinQ N) + i) ω) ^ 2 /
              (γ ^ 2 * (N : ℝ)) by
            ext ω; dsimp only [RemSeq]; rw [div_pow, mul_pow, Real.sq_sqrt hN0.le],
        integral_div]
      refine (div_le_div_of_nonneg_right
        (hblock_sq_le (bernsteinK N * (bernsteinP N + bernsteinQ N))
          (N - bernsteinK N * (bernsteinP N + bernsteinQ N))) (by positivity)).trans_eq ?_
      have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
      rw [show (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hN0.le]]
      have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN0.le
      field_simp [hγ_pos.ne', hN0.ne', hsqrt_ne]; rw [sq, hsq]
    have hTR_l2 : Tendsto (fun N ↦ ∫ ω, (Tseq N ω - Useq N ω) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hdom : Tendsto (fun N ↦ 2 * ∫ ω, Vseq N ω ^ 2 ∂μ + 2 * ∫ ω, RemSeq N ω ^ 2 ∂μ)
          atTop (𝓝 0) := by simpa using (hV_l2.const_mul 2).add (hRem_l2.const_mul 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (hev_pos.mono fun N ⟨_, _, _, hkpq⟩ ↦ ?_)
      have hpt : ∀ ω, (Tseq N ω - Useq N ω) ^ 2 ≤ 2 * Vseq N ω ^ 2 + 2 * RemSeq N ω ^ 2 := by
        intro ω
        have heq_sub : Tseq N ω - Useq N ω = Vseq N ω + RemSeq N ω := by
          dsimp only [Tseq, Useq, Vseq, RemSeq]
          rw [finset_sum_range_bernstein_split (fun i ↦ X i ω) hkpq, add_div, add_div]; ring
        rw [heq_sub]; nlinarith [sq_nonneg (Vseq N ω - RemSeq N ω)]
      exact (integral_mono (hTR_int N)
        (((hV_sq_int N).const_mul 2).add ((hRem_sq_int N).const_mul 2)) hpt).trans_eq
        (by dsimp only [Pi.add_apply]
            rw [integral_add ((hV_sq_int N).const_mul 2) ((hRem_sq_int N).const_mul 2),
              integral_const_mul, integral_const_mul])
    exact tendstoInMeasure_zero_of_tendsto_integral_sq
      (fun N ↦ (((Finset.measurable_sum _ fun i _ ↦ hmeas _).div_const _).sub
        ((Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
          hmeas _).div_const _)).aestronglyMeasurable)
      (fun N ↦ by simpa [Pi.sub_apply] using hTR_int N)
      (by simpa [Pi.sub_apply] using hTR_l2)
  exact tendstoInDistribution_of_tendstoInMeasure_sub Tseq Z hU_clt hdiff_inMeasure
    (fun N ↦ ((Finset.measurable_sum _ fun i _ ↦ hmeas _).div_const _).aemeasurable)

/-- **Billingsley's stationary $\alpha$-mixing Central Limit Theorem (`Icc 1 N` form)**:
1-indexed counterpart of `IsStationaryProcess.tendstoInDistribution_sum_range_div_of_alphaMixing`
for partial sums `S_N = X_1 + ... + X_N`. -/
theorem IsStationaryProcess.tendstoInDistribution_sum_Icc_div_of_alphaMixing
    {X : ℕ → Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Z : Ω' → ℝ} {γ : ℝ}
    (hX : IsStationaryProcess X μ) (hmeas : ∀ n, Measurable (X n))
    (hmean : ∫ ω, X 1 ω ∂μ = 0) (hLp12 : MemLp (X 1) 12 μ)
    (hα : (natProcessAlphaMixing X μ) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ))
    (hγ_pos : 0 < γ)
    (hγ_sq : γ ^ 2 = Var[X 1; μ] + 2 * ∑' k : ℕ, cov[X 1, X (1 + (k + 1)); μ])
    (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun N ω ↦ (∑ i ∈ Finset.Icc 1 N, X i ω) / (γ * Real.sqrt N)) atTop Z
      (fun _ ↦ μ) μ' := by
  have hmean0 : ∫ ω, X 0 ω ∂μ = 0 := (hX.integral_eq 1).symm.trans hmean
  have hLp12_0 : MemLp (X 0) 12 μ := (hX.memLp_iff 1 12).mp hLp12
  have hX2 : MemLp (X 0) 2 μ := hLp12_0.mono_exponent (by norm_num)
  have hX1_2 : MemLp (X 1) 2 μ := (hX.memLp_iff 1 2).mpr hX2
  have hγ_sq0 : γ ^ 2 = Var[X 0; μ] + 2 * ∑' k : ℕ, cov[X 0, X (k + 1); μ] := by
    rw [hγ_sq, show Var[X 1; μ] = Var[X 0; μ] by
        simpa [covariance_self hX1_2.aemeasurable, covariance_self hX2.aemeasurable] using
          stationary_cov_add_eq hX hX2 1 0,
      tsum_congr fun k ↦ stationary_cov_add_eq hX hX2 1 (k + 1)]
  have hbase := hX.tendstoInDistribution_sum_range_div_of_alphaMixing hmeas hmean0 hLp12_0 hα
    hγ_pos hγ_sq0 hZ
  refine TendstoInDistribution.of_tendsto_charFun
    (fun N ↦ ((Finset.measurable_sum _ fun i _ ↦ hmeas _).div_const _).aemeasurable)
    hZ.aemeasurable fun t ↦ (hbase.tendsto_charFun t).congr fun N ↦ ?_
  have hIcc : (fun ω ↦ (∑ i ∈ Finset.Icc 1 N, X i ω) / (γ * Real.sqrt N)) =
      fun ω ↦ (∑ i ∈ Finset.range N, X (1 + i) ω) / (γ * Real.sqrt N) := by
    ext ω; congr 1
    rw [show Finset.Icc 1 N = Finset.Ico 1 (1 + N) by ext x; simp; omega,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hid := (IsStationaryProcess.identDistrib_sum_add_range hX 1 N).comp
    (measurable_id.div_const (γ * Real.sqrt N))
  have hmap : Measure.map (fun ω ↦ (∑ i ∈ Finset.range N, X (1 + i) ω) / (γ * Real.sqrt N)) μ =
      Measure.map (fun ω ↦ (∑ i ∈ Finset.range N, X i ω) / (γ * Real.sqrt N)) μ := hid.map_eq
  rw [hIcc, hmap]

end MainTheorem

/-! ### 3. Nontrivial Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

open TauCeti.Probability

/-- **Positive `[Nontrivial]` witness for Billingsley's stationary $\alpha$-mixing CLT**:
on the nontrivial trajectory space `ℕ → ℝ` equipped with the infinite product of Rademacher
laws, the coordinate process `X n ω = ω n` is strictly stationary, centered, in `L^{12}`, has
`α_X(n) = 0 = O(n^{-5})` for `n ≥ 1`, positive long-run variance `γ^2 = 1`, and satisfies
convergence in distribution of `(∑_{i < N} X_i) / √N` to `gaussianReal 0 1`. -/
theorem exists_nontrivial_alphaMixing_clt_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℕ → Ω → ℝ),
      IsStationaryProcess X μ ∧
      (∀ n, Measurable (X n)) ∧
      ∫ ω, X 0 ω ∂μ = 0 ∧
      MemLp (X 0) 12 μ ∧
      ((natProcessAlphaMixing X μ) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) ∧
      Var[X 0; μ] + 2 * ∑' k : ℕ, cov[X 0, X (k + 1); μ] = 1 ∧
      TendstoInDistribution
        (fun N ω ↦ (∑ i ∈ Finset.range N, X i ω) / Real.sqrt N) atTop id
        (fun _ ↦ μ) (gaussianReal 0 1) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hX_indep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ rademacherMeasure) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hX_law : ∀ n, Measure.map (X n) P = rademacherMeasure :=
    fun n ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeasure) n
  have hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P := fun n ↦
    { aemeasurable_fst := (hX_meas n).aemeasurable
      aemeasurable_snd := (hX_meas 0).aemeasurable
      map_eq := (hX_law n).trans (hX_law 0).symm }
  have hstat : IsStationaryProcess X P :=
    (isErgodicProcess_of_iIndepFun_identDistrib hX_indep hX_ident).isStationaryProcess
  have hid0 : IdentDistrib (X 0) id P rademacherMeasure :=
    { aemeasurable_fst := (hX_meas 0).aemeasurable
      aemeasurable_snd := measurable_id.aemeasurable
      map_eq := (hX_law 0).trans Measure.map_id.symm }
  have hmean0 : ∫ ω, X 0 ω ∂P = 0 := by
    simpa using hid0.integral_eq.trans integral_id_rademacherMeasure
  have hLp12 : MemLp (X 0) 12 P :=
    hid0.symm.memLp_snd <| MemLp.of_bound aestronglyMeasurable_id 1
      ((ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono fun x hx ↦ by
        rcases hx with rfl | rfl <;> simp)
  have hα_bigO : (natProcessAlphaMixing X P) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [natProcessAlphaMixing_eq_zero_of_iIndepFun hX_meas hX_indep hn]; simp
  have hvar0 : Var[X 0; P] = 1 := hid0.variance_eq.trans variance_id_rademacherMeasure
  have hX2 : MemLp (X 0) 2 P := hLp12.mono_exponent (by norm_num)
  have hcov_zero : ∀ k : ℕ, cov[X 0, X (k + 1); P] = 0 := fun k ↦
    (hX_indep.indepFun (by omega : 0 ≠ k + 1)).covariance_eq_zero hX2
      ((hstat.memLp_iff (k + 1) 2).mpr hX2)
  have hγ_eq : Var[X 0; P] + 2 * ∑' k : ℕ, cov[X 0, X (k + 1); P] = 1 := by
    simp [hvar0, hcov_zero]
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := hstat.tendstoInDistribution_sum_range_div_of_alphaMixing hX_meas hmean0 hLp12
    hα_bigO zero_lt_one (by rw [one_pow, hγ_eq]) hZ
  refine ⟨ℕ → ℝ, inferInstance, inferInstance, P, inferInstance, X,
    hstat, hX_meas, hmean0, hLp12, hα_bigO, hγ_eq, ?_⟩
  simpa only [one_mul] using hclt

/-- **Sharpness `[Nontrivial]` witness refuting the CLT without mixing decay**:
on `ℝ` equipped with `rademacherMeasure`, the time-invariant Rademacher process `X n ω = ω` is
strictly stationary, centered, and in `L^{12}` with `Var[X 0] = 1 > 0`, yet `α_X(n) = 1 / 4`
for all `n` and `(∑_{i < N} X_i) / (c * √N)` fails to converge in distribution to
`gaussianReal 0 1` for every `c > 0`. -/
theorem exists_nontrivial_stationary_not_alphaMixing_clt :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℕ → Ω → ℝ),
      IsStationaryProcess X μ ∧
      (∀ n, Measurable (X n)) ∧
      ∫ ω, X 0 ω ∂μ = 0 ∧
      MemLp (X 0) 12 μ ∧
      Var[X 0; μ] = 1 ∧
      (∀ c : ℝ, 0 < c →
        ¬ TendstoInDistribution
            (fun N ω ↦ (∑ i ∈ Finset.range N, X i ω) / (c * Real.sqrt N)) atTop id
            (fun _ ↦ μ) (gaussianReal 0 1)) := by
  let X : ℕ → ℝ → ℝ := fun _ x ↦ x
  have hstat : IsStationaryProcess X rademacherMeasure := by
    simpa [X] using isStationaryProcess_orbit (MeasurePreserving.id rademacherMeasure) measurable_id
  have hLp12 : MemLp (X 0) 12 rademacherMeasure :=
    MemLp.of_bound aestronglyMeasurable_id 1
      ((ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono fun x hx ↦ by
        rcases hx with rfl | rfl <;> simp [X])
  refine ⟨ℝ, inferInstance, inferInstance, rademacherMeasure, inferInstance, X,
    hstat, fun _ ↦ measurable_id, integral_id_rademacherMeasure, hLp12,
    variance_id_rademacherMeasure, fun c hc hclt ↦ ?_⟩
  have hcos_at : ∀ m : ℝ, Tendsto (fun N : ℕ ↦ Real.cos (m * Real.sqrt N)) atTop
      (𝓝 (Real.exp (-(m * c) ^ 2 / 2))) := by
    intro m
    have hchar := hclt.tendsto_charFun (m * c)
    have hlhs : ∀ᶠ N : ℕ in atTop,
        charFun (rademacherMeasure.map
          (fun ω : ℝ ↦ (∑ i ∈ Finset.range N, X i ω) / (c * Real.sqrt N))) (m * c) =
        (Real.cos (m * Real.sqrt N) : ℂ) := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
      have hfn : (fun ω : ℝ ↦ (∑ i ∈ Finset.range N, X i ω) / (c * Real.sqrt N)) =
          fun ω : ℝ ↦ (Real.sqrt N / c) * ω := by
        ext ω; dsimp only [X]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN0.le
        field_simp [hc.ne', hsqrt_ne]
        rw [← sq] at hsq; rw [hsq]; ring
      have hmeas_mul : Measurable (fun ω : ℝ ↦ (Real.sqrt N / c) * ω) :=
        measurable_const.mul measurable_id
      have hexp_aesm : AEStronglyMeasurable
          (fun x : ℝ ↦ Complex.exp ((((m * c : ℝ) : ℂ) * (x : ℂ)) * Complex.I))
          (rademacherMeasure.map (fun ω : ℝ ↦ (Real.sqrt N / c) * ω)) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).aestronglyMeasurable
      rw [hfn, charFun_apply_real, integral_map hmeas_mul.aemeasurable hexp_aesm]
      have hexp : (fun x : ℝ ↦
            Complex.exp ((((m * c : ℝ) : ℂ) * (((Real.sqrt N / c) * x : ℝ) : ℂ)) * Complex.I)) =
          fun x : ℝ ↦ Complex.exp ((((m * Real.sqrt N : ℝ) : ℂ) * (x : ℂ)) * Complex.I) := by
        ext x; congr 2; push_cast; field_simp [hc.ne']
      rw [hexp, ← charFun_apply_real, charFun_rademacherMeasure]
    have hrhs : charFun ((gaussianReal 0 1).map id) (m * c) =
        Complex.exp (-((m * c : ℝ) : ℂ) ^ 2 / 2) := by
      rw [Measure.map_id, charFun_gaussianReal]; simp [neg_div]
    rw [hrhs] at hchar
    have hclim : Tendsto (fun N : ℕ ↦ (Real.cos (m * Real.sqrt N) : ℂ)) atTop
        (𝓝 (Complex.exp (-((m * c : ℝ) : ℂ) ^ 2 / 2))) :=
      hchar.congr' (hlhs.mono fun _ hN ↦ hN)
    have hre := (Complex.continuous_re.tendsto _).comp hclim
    have hexp_re : (Complex.exp (-((m * c : ℝ) : ℂ) ^ 2 / 2)).re =
        Real.exp (-(m * c) ^ 2 / 2) := by
      rw [show (-((m * c : ℝ) : ℂ) ^ 2 / 2) = ((-(m * c) ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    exact hre.congr' (.of_forall fun N ↦ Complex.ofReal_re _) |>.trans (by rw [hexp_re])
  have hre1 : Tendsto (fun N : ℕ ↦ Real.cos (Real.sqrt N)) atTop
      (𝓝 (Real.exp (-c ^ 2 / 2))) := by
    simpa [one_mul] using hcos_at 1
  have hre2 : Tendsto (fun N : ℕ ↦ Real.cos (2 * Real.sqrt N)) atTop
      (𝓝 (Real.exp (-2 * c ^ 2))) := by
    simpa [show -(2 * c) ^ 2 / 2 = -2 * c ^ 2 by ring] using hcos_at 2
  have hdouble : Tendsto (fun N : ℕ ↦ Real.cos (2 * Real.sqrt N)) atTop
      (𝓝 (2 * (Real.exp (-c ^ 2 / 2)) ^ 2 - 1)) :=
    (((hre1.pow 2).const_mul 2).sub tendsto_const_nhds).congr fun N ↦
      (Real.cos_two_mul (Real.sqrt N)).symm
  have heq_lim := tendsto_nhds_unique hre2 hdouble
  have hexp_sq : (Real.exp (-c ^ 2 / 2)) ^ 2 = Real.exp (-c ^ 2) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hexp_2sq : Real.exp (-2 * c ^ 2) = (Real.exp (-c ^ 2)) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [hexp_sq, hexp_2sq] at heq_lim
  have hlt1 : Real.exp (-c ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [pow_pos hc 2])
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hlt1.ne)]

end Witnesses

end MixingCLT

end ProbabilityTheory

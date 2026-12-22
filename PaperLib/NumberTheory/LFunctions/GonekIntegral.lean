module

public import PaperLib.NumberTheory.LFunctions.GonekKernel

import PaperLib.NumberTheory.LFunctions.GonekSaddle
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gonek's Oscillatory Functional-Factor Integral

This module establishes the uniform stationary-phase asymptotic evaluation and boundary sharpness
for Gonek's oscillatory vertical integral `RiemannZeta.gonekIntegral` (defined and decomposed in
`PaperLib.NumberTheory.LFunctions.GonekKernel`, with near-saddle Fresnel bounds proved in
`PaperLib.NumberTheory.LFunctions.GonekSaddle`):

1. **Extended uniform asymptotic (`RiemannZeta.exists_norm_gonekIntegral_sub_le_extended`)**:
   uniformly for `1 / 100 ≤ c ≤ 2`, `1 ≤ T`, and `0 < r`,
   `‖gonekIntegral r c T - (if r ≤ T / (2 * π) then exp (-2 * π * I * r) else 0)‖ ≤
     C * r ^ (-c) * (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * π * r| + √T) + 1)`.
2. **Homogeneous asymptotic (`RiemannZeta.exists_norm_gonekIntegral_sub_le`)**:
   on `1 / 2 ≤ c ≤ 2`, `1 ≤ T ^ (c - 1 / 2)` absorbs the `+ 1` term, yielding the classical
   homogeneous bound without `+ 1`.
3. **Sharpness below `c = 1 / 2`**:
   for every fixed `c ∈ [1 / 100, 1 / 2)`, Cauchy's rectangle theorem together with dominated
   convergence as `r = exp k → ∞` rules out any homogeneous bound without `+ 1`
   (`RiemannZeta.not_exists_norm_gonekIntegral_sub_le_of_lt_half` and
   `RiemannZeta.not_exists_norm_gonekIntegral_sub_le_one_div_hundred`).

## Main declarations

* `RiemannZeta.gonekIntegral`, `RiemannZeta.gonekIntegral_def`, `RiemannZeta.gonekIntegral_one`:
  re-exported from `PaperLib.NumberTheory.LFunctions.GonekKernel`.
* `RiemannZeta.exists_norm_gonekIntegral_sub_le`:
  uniform stationary-phase asymptotic on `1 / 2 ≤ c ≤ 2`, `1 ≤ T`, `0 < r`.
* `RiemannZeta.exists_norm_gonekIntegral_sub_le_extended`:
  extended uniform stationary-phase asymptotic with `+ 1` on `1 / 100 ≤ c ≤ 2`, `1 ≤ T`, `0 < r`.
* `RiemannZeta.not_exists_norm_gonekIntegral_sub_le_of_lt_half`,
  `RiemannZeta.not_exists_norm_gonekIntegral_sub_le_one_div_hundred`:
  failure of the homogeneous bound without `+ 1` on `[1 / 100, 1 / 2)` and at `c = 1 / 100`.

## References

* William Banks, *The Generalized Riemann Hypothesis from zeros of the zeta function*,
  arXiv:2303.09510 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped Interval

namespace RiemannZeta

/-! ### 1. Main stationary-phase asymptotic theorems -/

private lemma exists_norm_gonekIntegrand_sub_le_non_saddle :
    ∃ C_ns > 0, ∀ c ∈ Set.Icc (1 / 100 : ℝ) 2, ∀ T r : ℝ, 1 ≤ T → 0 < r →
      (T ≤ 32 ∨ 2 * Real.pi * r ≤ 16 ∨ T ≤ (2 * Real.pi * r) / 2) →
      let t₀ : ℝ := 2 * Real.pi * r
      ‖(∫ t in (1 : ℝ)..T, gonekIntegrand c t₀ t) -
          (if t₀ ≤ T then
            Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
          else 0)‖ ≤
        C_ns * (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T) + 1) := by
  obtain ⟨C_comp, hC_comp, hcomp⟩ := norm_integral_compact_le 32 (by norm_num)
  obtain ⟨C_away, hC_away, haway⟩ := norm_integral_away_from_saddle_le
  set C_ns : ℝ := C_comp + 65 + C_away
  refine ⟨C_ns, by positivity, fun c hc T r hT hr hns ↦ ?_⟩
  intro t₀
  have ht₀_pos : 0 < t₀ := by positivity
  have hT_pos : 0 < T := by linarith
  set RHS : ℝ := T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T) + 1
  have hRHS_ge1 : 1 ≤ RHS := by
    have h1 : 0 ≤ T ^ (c - 1 / 2) := Real.rpow_nonneg hT_pos.le _
    have h2 : 0 ≤ T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T) := by positivity
    dsimp [RHS]; linarith
  have hTp1_le : T ^ (c - 1 / 2) + 1 ≤ RHS := by
    have h2 : 0 ≤ T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T) := by positivity
    dsimp [RHS]; linarith
  have hind_bd : ∀ B : ℝ, 1 ≤ B → t₀ ≤ B →
      ‖if t₀ ≤ T then
        Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
      else 0‖ ≤ (B / 4) ^ 2 + 1 := fun B hB ht₀B ↦ by
    split_ifs
    · rw [norm_mul, norm_mul,
        show I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        show -I * (t₀ : ℂ) = ((-t₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
      rcases le_total r 1 with hr1 | hr1
      · have : r ^ c ≤ 1 := Real.rpow_le_one hr.le hr1 (by linarith [hc.1])
        nlinarith
      · have hrB : r ≤ B / 4 := by
          have : 4 * r ≤ 2 * Real.pi * r := by nlinarith [Real.two_le_pi]
          linarith
        calc r ^ c ≤ r ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hc.2
          _ = r ^ 2 := Real.rpow_two r
          _ ≤ (B / 4) ^ 2 := pow_le_pow_left₀ hr.le hrB 2
          _ ≤ (B / 4) ^ 2 + 1 := by linarith
    · rw [norm_zero]; positivity
  rcases le_or_gt T 32 with hT32 | hT32
  · have hi := hcomp c hc t₀ 1 T ht₀_pos le_rfl hT hT32
    have h_ind : ‖if t₀ ≤ T then
        Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
        else 0‖ ≤ 65 := by
      rcases le_or_gt t₀ T with ht₀T | ht₀T
      · exact (hind_bd 32 (by norm_num) (ht₀T.trans hT32)).trans (by norm_num)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₀T)), norm_zero]; norm_num
    refine (norm_sub_le _ _).trans ?_
    calc ‖∫ t in (1 : ℝ)..T, gonekIntegrand c t₀ t‖ + ‖if t₀ ≤ T then _ else 0‖
        ≤ C_comp + 65 := add_le_add hi h_ind
      _ ≤ C_ns * 1 := by dsimp [C_ns]; linarith
      _ ≤ C_ns * RHS := mul_le_mul_of_nonneg_left hRHS_ge1 (by positivity)
  · rcases hns with hT32' | ht₀16 | hT_left
    · linarith
    · have hsplit : ∫ t in (1 : ℝ)..T, gonekIntegrand c t₀ t =
          (∫ t in (1 : ℝ)..32, gonekIntegrand c t₀ t) +
            (∫ t in (32 : ℝ)..T, gonekIntegrand c t₀ t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_gonekIntegrand ht₀_pos one_pos (by norm_num))
          (intervalIntegrable_gonekIntegrand ht₀_pos (by norm_num) hT32.le)).symm
      have hi1 := hcomp c hc t₀ 1 32 ht₀_pos le_rfl (by norm_num) le_rfl
      have hi2 := haway c hc t₀ T 32 T ht₀_pos (by norm_num) hT32.le le_rfl (Or.inr (by linarith))
      have h_ind : ‖if t₀ ≤ T then
          Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
          else 0‖ ≤ 65 := (hind_bd 16 (by norm_num) ht₀16).trans (by norm_num)
      rw [hsplit]
      set ind_term : ℂ := if t₀ ≤ T then
        Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
        else 0
      calc ‖(∫ t in (1 : ℝ)..32, gonekIntegrand c t₀ t) +
              (∫ t in (32 : ℝ)..T, gonekIntegrand c t₀ t) - ind_term‖
          ≤ ‖∫ t in (1 : ℝ)..32, gonekIntegrand c t₀ t‖ +
              ‖∫ t in (32 : ℝ)..T, gonekIntegrand c t₀ t‖ + ‖ind_term‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (C_comp + 65) + C_away * (T ^ (c - 1 / 2) + 1) := by linarith [hi1, hi2, h_ind]
        _ ≤ (C_comp + 65) * RHS + C_away * RHS :=
            add_le_add (le_mul_of_one_le_right (by positivity) hRHS_ge1)
              (mul_le_mul_of_nonneg_left hTp1_le hC_away.le)
        _ = C_ns * RHS := by dsimp [C_ns]; ring
    · have hnot : ¬ (t₀ ≤ T) := by linarith
      have hsplit : ∫ t in (1 : ℝ)..T, gonekIntegrand c t₀ t =
          (∫ t in (1 : ℝ)..4, gonekIntegrand c t₀ t) +
            (∫ t in (4 : ℝ)..T, gonekIntegrand c t₀ t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_gonekIntegrand ht₀_pos one_pos (by norm_num))
          (intervalIntegrable_gonekIntegrand ht₀_pos (by norm_num) (by linarith))).symm
      have hi1 := hcomp c hc t₀ 1 4 ht₀_pos le_rfl (by norm_num) (by norm_num)
      have hi2 := haway c hc t₀ T 4 T ht₀_pos le_rfl (by linarith) le_rfl (Or.inl hT_left)
      rw [hsplit, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), sub_zero]
      calc ‖(∫ t in (1 : ℝ)..4, _) + (∫ t in (4 : ℝ)..T, _)‖
          ≤ ‖∫ t in (1 : ℝ)..4, _‖ + ‖∫ t in (4 : ℝ)..T, _‖ := norm_add_le _ _
        _ ≤ C_comp + C_away * (T ^ (c - 1 / 2) + 1) := add_le_add hi1 hi2
        _ ≤ C_comp * RHS + C_away * RHS :=
            add_le_add (le_mul_of_one_le_right hC_comp.le hRHS_ge1)
              (mul_le_mul_of_nonneg_left hTp1_le hC_away.le)
        _ ≤ C_ns * RHS := by
            have : C_comp + C_away ≤ C_ns := by dsimp [C_ns]; linarith
            nlinarith

private lemma exists_norm_integral_gonekErr_near_saddle_le :
    ∃ C_err > 0, ∀ c ∈ Set.Icc (1 / 100 : ℝ) 2, ∀ t₀ β : ℝ,
      16 < t₀ → t₀ / 2 ≤ β → β ≤ 3 * t₀ / 2 →
      ‖∫ t in (t₀ / 2)..β,
          (gonekAmp c t : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ)) * gonekErr c t‖ ≤
        C_err * t₀ ^ (c - 1 / 2) := by
  obtain ⟨C₀, hC₀, hE₀⟩ := exists_norm_gonekErr_le
  refine ⟨8 * C₀, by positivity, fun c hc t₀ β ht₀16 hβ_lo hβ_hi ↦ ?_⟩
  have ht₀_pos : 0 < t₀ := by linarith
  have herr_pt : ∀ t ∈ Set.Icc (t₀ / 2) β,
      ‖(gonekAmp c t : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ)) * gonekErr c t‖ ≤
        8 * C₀ * t₀ ^ (c - 1 / 2) / t₀ := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hamp_t : gonekAmp c t ≤ 4 * t₀ ^ (c - 1 / 2) := by
      refine (gonekAmp_le_rpow hc.1 ht_pos).trans ?_
      rcases le_or_gt (1 / 2) c with hch | hch
      · calc t ^ (c - 1 / 2) ≤ (2 * t₀) ^ (c - 1 / 2) :=
              Real.rpow_le_rpow ht_pos.le (by linarith [ht.2]) (by linarith)
          _ = (2 : ℝ) ^ (c - 1 / 2) * t₀ ^ (c - 1 / 2) :=
              Real.mul_rpow zero_le_two ht₀_pos.le
          _ ≤ 4 * t₀ ^ (c - 1 / 2) := by
              have h2p : (2 : ℝ) ^ (c - 1 / 2) ≤ 4 := by
                calc (2 : ℝ) ^ (c - 1 / 2) ≤ 2 ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hc.2])
                  _ = 4 := by norm_num
              exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg ht₀_pos.le _)
      · calc t ^ (c - 1 / 2) ≤ (t₀ / 2) ^ (c - 1 / 2) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by linarith)
          _ = (1 / 2 : ℝ) ^ (c - 1 / 2) * t₀ ^ (c - 1 / 2) := by
              rw [show t₀ / 2 = (1 / 2) * t₀ by ring, Real.mul_rpow (by norm_num) ht₀_pos.le]
          _ ≤ 2 * t₀ ^ (c - 1 / 2) := by
              have hhalf : (1 / 2 : ℝ) ^ (c - 1 / 2) ≤ 2 := by
                calc (1 / 2 : ℝ) ^ (c - 1 / 2) ≤ (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
                      (by linarith [hc.1])
                  _ ≤ 2 := by
                    rw [(show (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = Real.sqrt 2 by
                      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow zero_le_two,
                        ← Real.rpow_neg zero_le_two]; norm_num)]
                    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
              exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg ht₀_pos.le _)
          _ ≤ 4 * t₀ ^ (c - 1 / 2) := by linarith [Real.rpow_nonneg ht₀_pos.le (c - 1 / 2)]
    have hE_t : ‖gonekErr c t‖ ≤ 2 * C₀ / t₀ := by
      calc ‖gonekErr c t‖ ≤ C₀ / t := hE₀ c hc t (by linarith [ht.1])
        _ ≤ C₀ / (t₀ / 2) := div_le_div_of_nonneg_left hC₀.le (by linarith) ht.1
        _ = 2 * C₀ / t₀ := by ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gonekAmp_nonneg ht_pos.le),
      show I * (gonekPhase t₀ t : ℂ) = ((gonekPhase t₀ t : ℝ) : ℂ) * I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    calc gonekAmp c t * ‖gonekErr c t‖
        ≤ (4 * t₀ ^ (c - 1 / 2)) * (2 * C₀ / t₀) :=
          mul_le_mul hamp_t hE_t (norm_nonneg _) (by positivity)
      _ = 8 * C₀ * t₀ ^ (c - 1 / 2) / t₀ := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 8 * C₀ * t₀ ^ (c - 1 / 2) / t₀) fun t ht ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le hβ_lo] at ht
    exact herr_pt t ⟨ht.1.le, ht.2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hβ_lo)]
    have hlen : β - t₀ / 2 ≤ t₀ := by linarith
    calc (8 * C₀ * t₀ ^ (c - 1 / 2) / t₀) * (β - t₀ / 2)
        ≤ (8 * C₀ * t₀ ^ (c - 1 / 2) / t₀) * t₀ :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 8 * C₀ * t₀ ^ (c - 1 / 2) := by field_simp [ht₀_pos.ne']

private lemma exists_norm_integral_gonekIntegrand_sub_const_amp_le :
    ∃ C_rem > 0, ∀ c ∈ Set.Icc (1 / 100 : ℝ) 2, ∀ T t₀ : ℝ,
      16 < t₀ → t₀ / 2 < T →
      let β : ℝ := min T (3 * t₀ / 2)
      ‖(∫ t in (t₀ / 2)..β, gonekIntegrand c t₀ t) -
          (gonekAmp c t₀ : ℂ) *
            (∫ t in (t₀ / 2)..β, Complex.exp (I * (gonekPhase t₀ t : ℂ)))‖ ≤
        C_rem * (T ^ (c - 1 / 2) + 1) := by
  obtain ⟨C_err, hC_err, herr⟩ := exists_norm_integral_gonekErr_near_saddle_le
  refine ⟨4 * (30 + C_err), by positivity, fun c hc T t₀ ht₀16 hT_sad ↦ ?_⟩
  intro β
  have ht₀_pos : 0 < t₀ := by linarith
  have hT_pos : 0 < T := by linarith
  have hβ_lo : t₀ / 2 ≤ β := le_min hT_sad.le (by linarith)
  have hβ_hi : β ≤ 3 * t₀ / 2 := min_le_right _ _
  have ht₀_pow_le : t₀ ^ (c - 1 / 2) ≤ 4 * (T ^ (c - 1 / 2) + 1) := by
    rcases le_or_gt (1 / 2) c with hch | hch
    · have h1 : t₀ ^ (c - 1 / 2) ≤ (2 * T) ^ (c - 1 / 2) :=
        Real.rpow_le_rpow ht₀_pos.le (by linarith) (by linarith)
      have h2 : (2 * T) ^ (c - 1 / 2) = (2 : ℝ) ^ (c - 1 / 2) * T ^ (c - 1 / 2) :=
        Real.mul_rpow zero_le_two hT_pos.le
      have h3 : (2 : ℝ) ^ (c - 1 / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hc.2])
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      nlinarith [Real.rpow_nonneg hT_pos.le (c - 1 / 2)]
    · have h1 : t₀ ^ (c - 1 / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      nlinarith [Real.rpow_nonneg hT_pos.le (c - 1 / 2)]
  have hsplit_sad : (∫ t in (t₀ / 2)..β, gonekIntegrand c t₀ t) -
        (gonekAmp c t₀ : ℂ) * (∫ t in (t₀ / 2)..β, Complex.exp (I * (gonekPhase t₀ t : ℂ))) =
      (∫ t in (t₀ / 2)..β,
        ((gonekAmp c t - gonekAmp c t₀ : ℝ) : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ))) +
      (∫ t in (t₀ / 2)..β,
        (gonekAmp c t : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ)) * gonekErr c t) := by
    have hc1 := (intervalIntegrable_exp_I_gonekPhase ht₀_pos (by linarith) hβ_lo).const_mul
      (gonekAmp c t₀ : ℂ)
    have hamp_on : ContinuousOn (gonekAmp c) (Set.Icc (t₀ / 2) β) := fun _ ht ↦
      (hasDerivAt_gonekAmp (lt_of_lt_of_le (by positivity) ht.1)).continuousAt.continuousWithinAt
    have hexp_on : ContinuousOn (fun t : ℝ ↦ Complex.exp (I * (gonekPhase t₀ t : ℂ)))
        (Set.Icc (t₀ / 2) β) := fun _ ht ↦
      (hasDerivAt_exp_I_gonekPhase ht₀_pos
        (lt_of_lt_of_le (by positivity) ht.1)).continuousAt.continuousWithinAt
    have hc2 : IntervalIntegrable (fun t : ℝ ↦
        ((gonekAmp c t - gonekAmp c t₀ : ℝ) : ℂ) *
          Complex.exp (I * (gonekPhase t₀ t : ℂ))) volume (t₀ / 2) β :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (hamp_on.sub continuousOn_const) (mapsTo_univ _ _)).mul hexp_on).intervalIntegrable_of_Icc
        hβ_lo
    have hc3 : IntervalIntegrable (fun t : ℝ ↦
        (gonekAmp c t : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ)) * gonekErr c t)
        volume (t₀ / 2) β :=
      (((Complex.continuous_ofReal.continuousOn.comp hamp_on (mapsTo_univ _ _)).mul hexp_on).mul
        ((continuousOn_gonekErr c).mono
          fun _ ht ↦ lt_of_lt_of_le (by positivity) ht.1)).intervalIntegrable_of_Icc hβ_lo
    rw [sub_eq_iff_eq_add', ← add_assoc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hc1 hc2, ← intervalIntegral.integral_add (hc1.add hc2) hc3]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [gonekIntegrand_def]
    push_cast; ring
  rw [hsplit_sad]
  calc ‖(∫ t in (t₀ / 2)..β,
            ((gonekAmp c t - gonekAmp c t₀ : ℝ) : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ))) +
          (∫ t in (t₀ / 2)..β,
            (gonekAmp c t : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ)) * gonekErr c t)‖
      ≤ 30 * t₀ ^ (c - 1 / 2) + C_err * t₀ ^ (c - 1 / 2) :=
        (norm_add_le _ _).trans (add_le_add
          (norm_integral_amp_sub_exp_phase_le hc ht₀16 hβ_lo hβ_hi)
          (herr c hc t₀ β ht₀16 hβ_lo hβ_hi))
    _ = (30 + C_err) * t₀ ^ (c - 1 / 2) := by ring
    _ ≤ (30 + C_err) * (4 * (T ^ (c - 1 / 2) + 1)) :=
        mul_le_mul_of_nonneg_left ht₀_pow_le (by positivity)
    _ = 4 * (30 + C_err) * (T ^ (c - 1 / 2) + 1) := by ring

/-- **Extended stationary-phase asymptotic for `RiemannZeta.gonekIntegral`**: uniformly for
`1 / 100 ≤ c ≤ 2`, `1 ≤ T`, and `0 < r`,
`‖gonekIntegral r c T - (if r ≤ T / (2 * π) then exp (-2 * π * I * r) else 0)‖ ≤
  C * r ^ (-c) * (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * π * r| + √T) + 1)`. -/
theorem exists_norm_gonekIntegral_sub_le_extended :
    ∃ C : ℝ, 0 < C ∧ ∀ (c T r : ℝ), (1 / 100 : ℝ) ≤ c → c ≤ 2 → 1 ≤ T → 0 < r →
      ‖gonekIntegral r c T -
          (if r ≤ T / (2 * Real.pi) then Complex.exp (-2 * Real.pi * I * (r : ℂ)) else 0)‖ ≤
        C * r ^ (-c) *
          (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T) + 1) := by
  obtain ⟨C_ns, hC_ns, hns_bd⟩ := exists_norm_gonekIntegrand_sub_le_non_saddle
  obtain ⟨C_comp, hC_comp, hcomp⟩ := norm_integral_compact_le 32 (by norm_num)
  obtain ⟨C_away, hC_away, haway⟩ := norm_integral_away_from_saddle_le
  obtain ⟨C_rem, hC_rem, hrem⟩ := exists_norm_integral_gonekIntegrand_sub_const_amp_le
  obtain ⟨C_sad, hC_sad, hsad⟩ := norm_saddle_piece_le
  set C : ℝ := C_ns + C_comp + 2 * C_away + C_rem + C_sad
  refine ⟨C, by positivity, fun c T r hc1 hc2 hT hr ↦ ?_⟩
  have hc : c ∈ Set.Icc (1 / 100 : ℝ) 2 := ⟨hc1, hc2⟩
  set t₀ : ℝ := 2 * Real.pi * r
  have ht₀_pos : 0 < t₀ := by positivity
  have hT_pos : 0 < T := by linarith
  set RHS : ℝ := T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T) + 1
  have hRHS_ge1 : 1 ≤ RHS := by
    have h1 : 0 ≤ T ^ (c - 1 / 2) := Real.rpow_nonneg hT_pos.le _
    have h2 : 0 ≤ T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T) := by positivity
    dsimp [RHS]; linarith
  have hTp1_le : T ^ (c - 1 / 2) + 1 ≤ RHS := by
    have h2 : 0 ≤ T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T) := by positivity
    dsimp [RHS]; linarith
  rw [norm_gonekIntegral_sub_eq hr hT]
  change r ^ (-c) * ‖(∫ t in (1 : ℝ)..T, gonekIntegrand c t₀ t) -
      (if t₀ ≤ T then
        Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
      else 0)‖ ≤ C * r ^ (-c) * RHS
  rw [show C * r ^ (-c) * RHS = r ^ (-c) * (C * RHS) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
  by_cases hns : T ≤ 32 ∨ t₀ ≤ 16 ∨ T ≤ t₀ / 2
  · refine (hns_bd c hc T r hT hr hns).trans ?_
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by linarith)
  · have hT32 : 32 < T := lt_of_not_ge fun h ↦ hns (Or.inl h)
    have ht₀16 : 16 < t₀ := lt_of_not_ge fun h ↦ hns (Or.inr (Or.inl h))
    have hT_sad : t₀ / 2 < T := lt_of_not_ge fun h ↦ hns (Or.inr (Or.inr h))
    set β : ℝ := min T (3 * t₀ / 2)
    have h4_le : 4 ≤ t₀ / 2 := by linarith
    have hβ_lo : t₀ / 2 ≤ β := le_min hT_sad.le (by linarith)
    have hβ_le_T : β ≤ T := min_le_left _ _
    have hsplit1 : ∫ t in (1 : ℝ)..T, gonekIntegrand c t₀ t =
        (∫ t in (1 : ℝ)..4, gonekIntegrand c t₀ t) +
          (∫ t in (4 : ℝ)..(t₀ / 2), gonekIntegrand c t₀ t) +
          (∫ t in (t₀ / 2)..β, gonekIntegrand c t₀ t) +
          (∫ t in β..T, gonekIntegrand c t₀ t) := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_gonekIntegrand (c := c) ht₀_pos one_pos (by norm_num))
        (intervalIntegrable_gonekIntegrand (c := c) ht₀_pos (by norm_num) h4_le)
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_gonekIntegrand (c := c) ht₀_pos one_pos (by linarith : 1 ≤ t₀ / 2))
        (intervalIntegrable_gonekIntegrand (c := c) ht₀_pos (by linarith) hβ_lo)
      have ha3 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_gonekIntegrand (c := c) ht₀_pos one_pos (by linarith : 1 ≤ β))
        (intervalIntegrable_gonekIntegrand (c := c) ht₀_pos (by linarith) hβ_le_T)
      rw [← ha3, ← ha2, ← ha1]
    have hi1 := hcomp c hc t₀ 1 4 ht₀_pos le_rfl (by norm_num) (by norm_num)
    have hi2 := haway c hc t₀ T 4 (t₀ / 2) ht₀_pos le_rfl h4_le (by linarith) (Or.inl le_rfl)
    have hi4 : ‖∫ t in β..T, gonekIntegrand c t₀ t‖ ≤ C_away * (T ^ (c - 1 / 2) + 1) := by
      rcases le_or_gt T (3 * t₀ / 2) with hTβ | hTβ
      · have hβ_eq : β = T := min_eq_left hTβ
        rw [hβ_eq, intervalIntegral.integral_same, norm_zero]
        exact mul_nonneg hC_away.le (by positivity)
      · have hβ_eq : β = 3 * t₀ / 2 := min_eq_right hTβ.le
        rw [hβ_eq]
        exact haway c hc t₀ T (3 * t₀ / 2) T ht₀_pos (by linarith) hTβ.le le_rfl (Or.inr le_rfl)
    have hi_rem := hrem c hc T t₀ ht₀16 hT_sad
    dsimp only at hi_rem
    have hi_sad_main := hsad c hc T r hr ht₀16 hT_sad
    dsimp only at hi_sad_main
    rw [hsplit1]
    set A₀ : ℂ :=
      (gonekAmp c t₀ : ℂ) * (∫ t in (t₀ / 2)..β, Complex.exp (I * (gonekPhase t₀ t : ℂ)))
    set M_tgt : ℂ := if t₀ ≤ T then
      Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
      else 0
    rw [show ∀ I₁ I₂ I₃ I₄ : ℂ, I₁ + I₂ + I₃ + I₄ - M_tgt =
        I₁ + I₂ + I₄ + (I₃ - A₀) + (A₀ - M_tgt) from fun _ _ _ _ ↦ by ring]
    have htri : ∀ x₁ x₂ x₃ x₄ x₅ : ℂ,
        ‖x₁ + x₂ + x₃ + x₄ + x₅‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ := fun x₁ x₂ x₃ x₄ x₅ ↦
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    calc ‖_ + _ + _ + _ + _‖
        ≤ C_comp + C_away * (T ^ (c - 1 / 2) + 1) + C_away * (T ^ (c - 1 / 2) + 1) +
            C_rem * (T ^ (c - 1 / 2) + 1) + C_sad * RHS :=
          (htri _ _ _ _ _).trans (by gcongr)
      _ ≤ C_comp * RHS + 2 * C_away * RHS + C_rem * RHS + C_sad * RHS := by nlinarith
      _ ≤ C * RHS := by
          have : C_comp + 2 * C_away + C_rem + C_sad ≤ C := by dsimp [C]; linarith
          nlinarith

/-- **Uniform stationary-phase asymptotic for `RiemannZeta.gonekIntegral` on `1 / 2 ≤ c ≤ 2`**:
there exists `C > 0` such that for all `1 / 2 ≤ c ≤ 2`, `1 ≤ T`, and `0 < r`,
`‖gonekIntegral r c T - (if r ≤ T / (2 * π) then exp (-2 * π * I * r) else 0)‖ ≤
  C * r ^ (-c) * (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * π * r| + √T))`. -/
theorem exists_norm_gonekIntegral_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (c T r : ℝ), (1 / 2 : ℝ) ≤ c → c ≤ 2 → 1 ≤ T → 0 < r →
      ‖gonekIntegral r c T -
          (if r ≤ T / (2 * Real.pi) then Complex.exp (-2 * Real.pi * I * (r : ℂ)) else 0)‖ ≤
        C * r ^ (-c) *
          (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_gonekIntegral_sub_le_extended
  refine ⟨2 * C, by positivity, fun c T r hc1 hc2 hT hr ↦ ?_⟩
  have h1 := h c T r (by linarith) hc2 hT hr
  have hpow1 : 1 ≤ T ^ (c - 1 / 2) := Real.one_le_rpow hT (by linarith)
  have hden_nn : 0 ≤ T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T) := by positivity
  have hle : T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T) + 1 ≤
      2 * (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by
    linarith
  calc _ ≤ C * r ^ (-c) *
          (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T) + 1) := h1
    _ ≤ C * r ^ (-c) *
          (2 * (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T))) := by
        gcongr
    _ = (2 * C) * r ^ (-c) *
          (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by ring

/-! ### 2. Boundary sharpness below `c = 1 / 2` -/

private lemma integral_horizontal_functionalFactor_eq {c c₂ r T : ℝ}
    (hc1 : (1 / 100 : ℝ) ≤ c) (hcc₂ : c ≤ c₂) (hr : 0 < r) :
    ∫ σ in c..c₂, (r : ℂ) ^ (-((σ : ℂ) + I)) * functionalFactor (1 - ((σ : ℂ) + I)) =
      (∫ σ in c..c₂,
          (r : ℂ) ^ (-((σ : ℂ) + (T : ℂ) * I)) *
            functionalFactor (1 - ((σ : ℂ) + (T : ℂ) * I))) -
        (2 * (Real.pi : ℂ) * I) * (gonekIntegral r c₂ T - gonekIntegral r c T) := by
  set f : ℂ → ℂ := fun s ↦ (r : ℂ) ^ (-s) * functionalFactor (1 - s)
  have hf_diff : DifferentiableOn ℂ f
      ([[((c : ℂ) + I).re, ((c₂ : ℂ) + (T : ℂ) * I).re]] ×ℂ
        [[((c : ℂ) + I).im, ((c₂ : ℂ) + (T : ℂ) * I).im]]) := fun s hs ↦ by
    have hre_sim : ((c : ℂ) + I).re = c ∧ ((c₂ : ℂ) + (T : ℂ) * I).re = c₂ := by simp
    have hsre : s.re ∈ Set.Icc c c₂ := by
      have h1 := hs.1
      rw [hre_sim.1, hre_sim.2, Set.uIcc_of_le hcc₂] at h1
      exact h1
    have hs1 : (1 - s).re < 1 := by simp only [sub_re, one_re]; linarith [hsre.1]
    have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (r : ℂ) ^ (-z)) s :=
      differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
    have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    have hff : DifferentiableAt ℂ (fun z : ℂ ↦ functionalFactor (1 - z)) s :=
      (differentiableOn_functionalFactor_re_lt_one.differentiableAt
        (hopen.mem_nhds hs1)).comp s ((differentiableAt_const 1).sub differentiableAt_id)
    exact (hpow.mul hff).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((c : ℂ) + I) ((c₂ : ℂ) + (T : ℂ) * I) hf_diff
  have hz_re : ((c : ℂ) + I).re = c := by simp
  have hz_im : ((c : ℂ) + I).im = 1 := by simp
  have hw_re : ((c₂ : ℂ) + (T : ℂ) * I).re = c₂ := by simp
  have hw_im : ((c₂ : ℂ) + (T : ℂ) * I).im = T := by simp
  rw [hz_re, hz_im, hw_re, hw_im] at hrect
  have h1_eq : (∫ σ in c..c₂, f ((σ : ℂ) + (1 : ℝ) * I)) = ∫ σ in c..c₂, f ((σ : ℂ) + I) :=
    intervalIntegral.integral_congr fun σ _ ↦ by simp
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hv1 : I • (∫ t in (1 : ℝ)..T, f ((c₂ : ℂ) + (t : ℂ) * I)) =
      (2 * (Real.pi : ℂ) * I) * gonekIntegral r c₂ T := by
    rw [smul_eq_mul, gonekIntegral_def]
    dsimp [f]; push_cast
    rw [← mul_assoc, mul_comm (2 * (Real.pi : ℂ)) I, mul_assoc I (2 * (Real.pi : ℂ)),
      mul_inv_cancel₀ hpi_ne, mul_one]
  have hv2 : I • (∫ t in (1 : ℝ)..T, f ((c : ℂ) + (t : ℂ) * I)) =
      (2 * (Real.pi : ℂ) * I) * gonekIntegral r c T := by
    rw [smul_eq_mul, gonekIntegral_def]
    dsimp [f]; push_cast
    rw [← mul_assoc, mul_comm (2 * (Real.pi : ℂ)) I, mul_assoc I (2 * (Real.pi : ℂ)),
      mul_inv_cancel₀ hpi_ne, mul_one]
  rw [h1_eq, hv1, hv2] at hrect
  linear_combination hrect

private lemma norm_integral_horizontal_functionalFactor_le {c c₂ C C₂ : ℝ}
    (hc1 : (1 / 100 : ℝ) ≤ c) (hcc₂ : c < c₂) (hc₂_lt : c₂ < 1 / 2)
    (hC : 0 < C) (hC₂ : 0 < C₂)
    (hbd : ∀ (T r : ℝ), 1 ≤ T → 0 < r →
      ‖gonekIntegral r c T -
          (if r ≤ T / (2 * Real.pi) then Complex.exp (-2 * Real.pi * I * (r : ℂ)) else 0)‖ ≤
        C * r ^ (-c) *
          (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)))
    (hbd₂ : ∀ (T r : ℝ), 1 ≤ T → 0 < r →
      ‖gonekIntegral r c₂ T -
          (if r ≤ T / (2 * Real.pi) then Complex.exp (-2 * Real.pi * I * (r : ℂ)) else 0)‖ ≤
        C₂ * r ^ (-c₂) *
          (T ^ (c₂ - 1 / 2) + T ^ (c₂ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T) + 1))
    {r : ℝ} (hr : 0 < r) :
    ‖∫ σ in c..c₂,
        (r : ℂ) ^ (-((σ : ℂ) + I)) * functionalFactor (1 - ((σ : ℂ) + I))‖ ≤
      2 * Real.pi * C₂ * r ^ (-c₂) := by
  obtain ⟨C_X, hC_X, hX_le⟩ := exists_norm_functionalFactor_one_sub_le (1 / 100) 2
  set f : ℂ → ℂ := fun s ↦ (r : ℂ) ^ (-s) * functionalFactor (1 - s)
  set M_r : ℝ := max (r ^ (-c)) (r ^ (-c₂))
  have hM_r_nn : 0 ≤ M_r := le_trans (Real.rpow_nonneg hr.le _) (le_max_left _ _)
  have htop_bd : ∀ T : ℝ, 1 ≤ T →
      ‖∫ σ in c..c₂, f ((σ : ℂ) + (T : ℂ) * I)‖ ≤
        (c₂ - c) * M_r * C_X * T ^ (c₂ - 1 / 2) := fun T hT ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M_r * C_X * T ^ (c₂ - 1 / 2)) fun σ hσ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hcc₂.le] at hσ
      have hσ_mem : σ ∈ Set.Icc (1 / 100 : ℝ) 2 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have hrc_norm : ‖(r : ℂ) ^ (-((σ : ℂ) + (T : ℂ) * I))‖ ≤ M_r := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
        have hre : -(σ + ((T : ℂ) * I).re) = -σ := by simp
        dsimp [M_r]
        rw [hre, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr]
        rcases le_total 0 (Real.log r) with hlr | hlr
        · exact le_trans (Real.exp_le_exp.mpr (by nlinarith [hσ.1])) (le_max_left _ _)
        · exact le_trans (Real.exp_le_exp.mpr (by nlinarith [hσ.2])) (le_max_right _ _)
      have hX_bd : ‖functionalFactor (1 - ((σ : ℂ) + (T : ℂ) * I))‖ ≤
          C_X * T ^ (c₂ - 1 / 2) := by
        have hT_abs : 1 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT
        have h1 := hX_le σ hσ_mem T hT_abs
        rw [abs_of_pos (by linarith)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hT (by linarith [hσ.2])) hC_X.le)
      dsimp [f]
      rw [norm_mul]
      calc ‖(r : ℂ) ^ (-((σ : ℂ) + (T : ℂ) * I))‖ *
            ‖functionalFactor (1 - ((σ : ℂ) + (T : ℂ) * I))‖
          ≤ M_r * (C_X * T ^ (c₂ - 1 / 2)) := mul_le_mul hrc_norm hX_bd (norm_nonneg _) hM_r_nn
        _ = M_r * C_X * T ^ (c₂ - 1 / 2) := by ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hcc₂.le)]
      ring_nf; exact le_rfl
  set B : ℝ → ℝ := fun T ↦
    (c₂ - c) * M_r * C_X * T ^ (c₂ - 1 / 2) +
      2 * Real.pi * (C * r ^ (-c) * (3 * T ^ (c - 1 / 2)) +
        C₂ * r ^ (-c₂) * (3 * T ^ (c₂ - 1 / 2) + 1))
  have hbd_T : ∀ T : ℝ, max 1 (4 * Real.pi * r) ≤ T →
      ‖∫ σ in c..c₂, f ((σ : ℂ) + I)‖ ≤ B T := fun T hT ↦ by
    have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
    have hT4 : 4 * Real.pi * r ≤ T := (le_max_right _ _).trans hT
    have hT_pos : 0 < T := by linarith
    have hr_le : r ≤ T / (2 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hden_ge : T / 2 ≤ |T - 2 * Real.pi * r| + Real.sqrt T := by
      linarith [le_abs_self (T - 2 * Real.pi * r), Real.sqrt_nonneg T]
    have hdiv_pow : ∀ σ : ℝ,
        T ^ (σ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T) ≤ 2 * T ^ (σ - 1 / 2) :=
      fun σ ↦ by
        calc T ^ (σ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)
            ≤ T ^ (σ + 1 / 2) / (T / 2) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hT_pos.le _) (by positivity) hden_ge
          _ = 2 * (T ^ (σ + 1 / 2) / T) := by ring
          _ = 2 * T ^ (σ - 1 / 2) := by
              nth_rewrite 2 [← Real.rpow_one T]
              rw [← Real.rpow_sub hT_pos]
              congr 2; ring
    have he1 := hbd T r hT1 hr
    have he2 := hbd₂ T r hT1 hr
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr_le h)] at he1 he2
    have he1' : ‖gonekIntegral r c T - Complex.exp (-2 * Real.pi * I * (r : ℂ))‖ ≤
        C * r ^ (-c) * (3 * T ^ (c - 1 / 2)) :=
      he1.trans (mul_le_mul_of_nonneg_left (by linarith [hdiv_pow c]) (by positivity))
    have he2' : ‖gonekIntegral r c₂ T - Complex.exp (-2 * Real.pi * I * (r : ℂ))‖ ≤
        C₂ * r ^ (-c₂) * (3 * T ^ (c₂ - 1 / 2) + 1) :=
      he2.trans (mul_le_mul_of_nonneg_left (by linarith [hdiv_pow c₂]) (by positivity))
    have hdiff_g : ‖gonekIntegral r c₂ T - gonekIntegral r c T‖ ≤
        C * r ^ (-c) * (3 * T ^ (c - 1 / 2)) + C₂ * r ^ (-c₂) * (3 * T ^ (c₂ - 1 / 2) + 1) := by
      rw [show gonekIntegral r c₂ T - gonekIntegral r c T =
          (gonekIntegral r c₂ T - Complex.exp (-2 * Real.pi * I * (r : ℂ))) -
            (gonekIntegral r c T - Complex.exp (-2 * Real.pi * I * (r : ℂ))) by ring]
      exact (norm_sub_le _ _).trans ((add_le_add he2' he1').trans_eq (add_comm _ _))
    have h2piI : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [integral_horizontal_functionalFactor_eq hc1 hcc₂.le hr (T := T)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, h2piI]
    exact add_le_add (htop_bd T hT1) (mul_le_mul_of_nonneg_left hdiff_g (by positivity))
  have hB_lim : Tendsto B atTop (𝓝 (2 * Real.pi * C₂ * r ^ (-c₂))) := by
    have ht1 : Tendsto (fun T : ℝ ↦ T ^ (c₂ - 1 / 2)) atTop (𝓝 0) := by
      simpa [show -(1 / 2 - c₂) = c₂ - 1 / 2 by ring] using
        tendsto_rpow_neg_atTop (show 0 < 1 / 2 - c₂ by linarith)
    have ht2 : Tendsto (fun T : ℝ ↦ T ^ (c - 1 / 2)) atTop (𝓝 0) := by
      simpa [show -(1 / 2 - c) = c - 1 / 2 by ring] using
        tendsto_rpow_neg_atTop (show 0 < 1 / 2 - c by linarith)
    have hlim : Tendsto B atTop (𝓝 ((c₂ - c) * M_r * C_X * 0 +
        2 * Real.pi * (C * r ^ (-c) * (3 * 0) + C₂ * r ^ (-c₂) * (3 * 0 + 1)))) :=
      (tendsto_const_nhds.mul ht1).add
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (tendsto_const_nhds.mul ht2)).add
          (tendsto_const_nhds.mul ((tendsto_const_nhds.mul ht1).add tendsto_const_nhds))))
    rwa [show (c₂ - c) * M_r * C_X * 0 +
        2 * Real.pi * (C * r ^ (-c) * (3 * 0) + C₂ * r ^ (-c₂) * (3 * 0 + 1)) =
        2 * Real.pi * C₂ * r ^ (-c₂) by ring] at hlim
  exact ge_of_tendsto hB_lim (eventually_ge_atTop _ |>.mono hbd_T)

private lemma norm_integral_rescaled_laplace_le {c c₂ C₂ : ℝ} (hcc₂ : c < c₂)
    (hbot_le : ∀ r : ℝ, 0 < r →
      ‖∫ σ in c..c₂,
          (r : ℂ) ^ (-((σ : ℂ) + I)) * functionalFactor (1 - ((σ : ℂ) + I))‖ ≤
        2 * Real.pi * C₂ * r ^ (-c₂))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖∫ u : ℝ, Set.indicator (Set.Ioc 0 ((k : ℝ) * (c₂ - c))) (fun x : ℝ ↦
        ((Real.exp (-x) : ℝ) : ℂ) *
          functionalFactor (1 - (((c + x / (k : ℝ) : ℝ) : ℂ) + I))) u‖ ≤
      2 * Real.pi * C₂ * (k : ℝ) * Real.exp (-(k : ℝ) * (c₂ - c)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set r : ℝ := Real.exp (k : ℝ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hbot := hbot_le r hr_pos
  have hrc_eq : ∀ σ : ℝ,
      (r : ℂ) ^ (-((σ : ℂ) + I)) =
        Complex.exp (-I * (k : ℂ)) * ((Real.exp (-(k : ℝ) * σ) : ℝ) : ℂ) := fun σ ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      ← Complex.ofReal_log hr_pos.le]
    dsimp [r]
    rw [Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hpull : (∫ σ in c..c₂,
        (r : ℂ) ^ (-((σ : ℂ) + I)) * functionalFactor (1 - ((σ : ℂ) + I))) =
      Complex.exp (-I * (k : ℂ)) *
        ∫ σ in c..c₂, ((Real.exp (-(k : ℝ) * σ) : ℝ) : ℂ) *
          functionalFactor (1 - ((σ : ℂ) + I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [hrc_eq σ]; ring
  have hexp_norm : ‖Complex.exp (-I * (k : ℂ))‖ = 1 := by
    rw [show -I * (k : ℂ) = ((-(k : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hscaled : ‖(k : ℝ) • ∫ σ in c..c₂,
        ((Real.exp (-(k : ℝ) * (σ - c)) : ℝ) : ℂ) * functionalFactor (1 - ((σ : ℂ) + I))‖ ≤
      2 * Real.pi * C₂ * (k : ℝ) * Real.exp (-(k : ℝ) * (c₂ - c)) := by
    have hkc : ∫ σ in c..c₂, ((Real.exp (-(k : ℝ) * (σ - c)) : ℝ) : ℂ) *
          functionalFactor (1 - ((σ : ℂ) + I)) =
        ((Real.exp ((k : ℝ) * c) : ℝ) : ℂ) *
          ∫ σ in c..c₂, ((Real.exp (-(k : ℝ) * σ) : ℝ) : ℂ) *
            functionalFactor (1 - ((σ : ℂ) + I)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      calc ((Real.exp (-(k : ℝ) * (σ - c)) : ℝ) : ℂ) * functionalFactor (1 - ((σ : ℂ) + I))
          = (((Real.exp ((k : ℝ) * c) * Real.exp (-(k : ℝ) * σ) : ℝ) : ℂ)) *
              functionalFactor (1 - ((σ : ℂ) + I)) := by
            rw [← Real.exp_add]; congr 3; ring
        _ = ((Real.exp ((k : ℝ) * c) : ℝ) : ℂ) *
              (((Real.exp (-(k : ℝ) * σ) : ℝ) : ℂ) *
                functionalFactor (1 - ((σ : ℂ) + I))) := by push_cast; ring
    rw [hkc, norm_smul, Real.norm_of_nonneg hk_pos.le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hpull, norm_mul, hexp_norm, one_mul] at hbot
    have hrc₂ : r ^ (-c₂) = Real.exp (-(k : ℝ) * c₂) := by
      dsimp [r]; rw [Real.rpow_def_of_pos hr_pos, Real.log_exp]; congr 1; ring
    calc (k : ℝ) * (Real.exp ((k : ℝ) * c) * ‖∫ σ in c..c₂, _‖)
        ≤ (k : ℝ) * (Real.exp ((k : ℝ) * c) * (2 * Real.pi * C₂ * Real.exp (-(k : ℝ) * c₂))) := by
          gcongr; rwa [← hrc₂]
      _ = 2 * Real.pi * C₂ * (k : ℝ) *
            (Real.exp ((k : ℝ) * c) * Real.exp (-(k : ℝ) * c₂)) := by ring
      _ = _ := by
          rw [← Real.exp_add, show (k : ℝ) * c + -(k : ℝ) * c₂ = -(k : ℝ) * (c₂ - c) by ring]
  have hcov : (k : ℝ) • ∫ σ in c..c₂,
        ((Real.exp (-(k : ℝ) * (σ - c)) : ℝ) : ℂ) * functionalFactor (1 - ((σ : ℂ) + I)) =
      ∫ u : ℝ, Set.indicator (Set.Ioc 0 ((k : ℝ) * (c₂ - c))) (fun x : ℝ ↦
        ((Real.exp (-x) : ℝ) : ℂ) *
          functionalFactor (1 - (((c + x / (k : ℝ) : ℝ) : ℂ) + I))) u := by
    have hcomp := intervalIntegral.smul_integral_comp_add_mul
      (f := fun σ : ℝ ↦ ((Real.exp (-(k : ℝ) * (σ - c)) : ℝ) : ℂ) *
        functionalFactor (1 - ((σ : ℂ) + I)))
      (k : ℝ)⁻¹ c (a := (0 : ℝ)) (b := (k : ℝ) * (c₂ - c))
    rw [mul_zero, add_zero, show c + (k : ℝ)⁻¹ * ((k : ℝ) * (c₂ - c)) = c₂ by
      field_simp [hk_pos.ne']; ring] at hcomp
    have hleft : (k : ℝ) • ((k : ℝ)⁻¹ • ∫ x in (0 : ℝ)..((k : ℝ) * (c₂ - c)),
          ((Real.exp (-(k : ℝ) * (c + (k : ℝ)⁻¹ * x - c)) : ℝ) : ℂ) *
            functionalFactor (1 - (((c + (k : ℝ)⁻¹ * x : ℝ) : ℂ) + I))) =
        ∫ x in (0 : ℝ)..((k : ℝ) * (c₂ - c)),
          ((Real.exp (-x) : ℝ) : ℂ) *
            functionalFactor (1 - (((c + x / (k : ℝ) : ℝ) : ℂ) + I)) := by
      rw [smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show (k : ℝ)⁻¹ * x = x / (k : ℝ) by ring,
        show -(k : ℝ) * (c + x / (k : ℝ) - c) = -x by field_simp [hk_pos.ne']; ring]
    rw [← hcomp, hleft,
      intervalIntegral.integral_of_le (mul_nonneg hk_pos.le (sub_nonneg.mpr hcc₂.le)),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
  rwa [← hcov]

/-- **Sharpness below `c = 1 / 2`**: for any fixed abscissa `c ∈ [1 / 100, 1 / 2)`, the
homogeneous stationary-phase bound without the `+ 1` boundary term fails. -/
theorem not_exists_norm_gonekIntegral_sub_le_of_lt_half :
    ∀ {c : ℝ}, (1 / 100 : ℝ) ≤ c → c < 1 / 2 →
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ (T r : ℝ), 1 ≤ T → 0 < r →
        ‖gonekIntegral r c T -
            (if r ≤ T / (2 * Real.pi) then Complex.exp (-2 * Real.pi * I * (r : ℂ)) else 0)‖ ≤
          C * r ^ (-c) *
            (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by
  intro c hc1 hc2 ⟨C, hC, hbd⟩
  set c₂ : ℝ := (c + 1 / 2) / 2
  have hcc₂ : c < c₂ := by dsimp [c₂]; linarith
  have hc₂_lt : c₂ < 1 / 2 := by dsimp [c₂]; linarith
  have hc₂_ge : (1 / 100 : ℝ) ≤ c₂ := by dsimp [c₂]; linarith
  have hc₂_le : c₂ ≤ 2 := by dsimp [c₂]; linarith
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_norm_gonekIntegral_sub_le_extended
  have hbot_le : ∀ r : ℝ, 0 < r →
      ‖∫ σ in c..c₂,
          (r : ℂ) ^ (-((σ : ℂ) + I)) * functionalFactor (1 - ((σ : ℂ) + I))‖ ≤
        2 * Real.pi * C₂ * r ^ (-c₂) := fun r hr ↦
    norm_integral_horizontal_functionalFactor_le hc1 hcc₂ hc₂_lt hC hC₂ hbd
      (fun T r hT hr' ↦ hbd₂ c₂ T r hc₂_ge hc₂_le hT hr') hr
  set F : ℕ → ℝ → ℂ := fun k u ↦
    Set.indicator (Set.Ioc 0 ((k : ℝ) * (c₂ - c))) (fun x : ℝ ↦
      ((Real.exp (-x) : ℝ) : ℂ) * functionalFactor (1 - (((c + x / (k : ℝ) : ℝ) : ℂ) + I))) u
  set fLim : ℝ → ℂ := Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦
    ((Real.exp (-x) : ℝ) : ℂ) * functionalFactor (1 - ((c : ℂ) + I)))
  have hk_bd : ∀ k : ℕ, 1 ≤ k →
      ‖∫ u : ℝ, F k u‖ ≤ 2 * Real.pi * C₂ * (k : ℝ) * Real.exp (-(k : ℝ) * (c₂ - c)) :=
    fun _ hk ↦ norm_integral_rescaled_laplace_le hcc₂ hbot_le hk
  have hX_cont : Continuous (fun σ : ℝ ↦ functionalFactor (1 - ((σ : ℂ) + I))) := by
    refine continuous_iff_continuousAt.mpr fun σ ↦ ?_
    have hana : AnalyticAt ℂ functionalFactor (1 - ((σ : ℂ) + I)) := by
      refine analyticAt_functionalFactor_iff.mpr fun n hn ↦ ?_
      have him := congrArg Complex.im hn
      simp at him
    have harg_cont : Continuous (fun x : ℝ ↦ 1 - ((x : ℂ) + I)) :=
      continuous_const.sub (Complex.continuous_ofReal.add continuous_const)
    exact ContinuousAt.comp (g := functionalFactor) (f := fun x : ℝ ↦ 1 - ((x : ℂ) + I))
      hana.continuousAt harg_cont.continuousAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hX_cont.continuousOn (s := Set.Icc c c₂))
  set M_X : ℝ := max M₀ 0
  set bound : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) (fun u ↦ M_X * Real.exp (-u))
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k ↦ by
    have hcont : Continuous (fun x : ℝ ↦
        ((Real.exp (-x) : ℝ) : ℂ) *
          functionalFactor (1 - (((c + x / (k : ℝ) : ℝ) : ℂ) + I))) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).mul
        (hX_cont.comp (continuous_const.add (continuous_id.div_const _)))
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ioc
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_neg_Ioi 0).const_mul M_X
  have hF_bd : ∀ k : ℕ, ∀ᵐ u ∂volume, ‖F k u‖ ≤ bound u := fun k ↦
    Eventually.of_forall fun u ↦ by
      dsimp [F, bound]
      by_cases hu : u ∈ Set.Ioc 0 ((k : ℝ) * (c₂ - c))
      · have hk_pos : (0 : ℝ) < k := by
          by_contra hk0
          have hk_eq : (k : ℝ) ≤ 0 := le_of_not_gt hk0
          have : (k : ℝ) * (c₂ - c) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hk_eq (sub_nonneg.mpr hcc₂.le)
          linarith [hu.1, hu.2]
        have hu_pos : u ∈ Set.Ioi (0 : ℝ) := hu.1
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu_pos, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        have hσ_mem : c + u / (k : ℝ) ∈ Set.Icc c c₂ :=
          ⟨by linarith [div_nonneg hu.1.le hk_pos.le],
           by rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hk_pos]; linarith [hu.2]⟩
        exact mul_le_mul_of_nonneg_right ((hM₀ _ hσ_mem).trans (le_max_left _ _))
          (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hu, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) _
  have hF_lim : ∀ᵐ u ∂volume, Tendsto (fun k : ℕ ↦ F k u) atTop (𝓝 (fLim u)) :=
    Eventually.of_forall fun u ↦ by
      dsimp [F, fLim]
      rcases le_or_gt u 0 with hu0 | hu0
      · have hu1 : ∀ k : ℕ, u ∉ Set.Ioc 0 ((k : ℝ) * (c₂ - c)) := fun k h ↦ by linarith [h.1]
        have hu2 : u ∉ Set.Ioi (0 : ℝ) := by simp [hu0]
        simp only [Set.indicator_of_notMem (hu1 _), Set.indicator_of_notMem hu2, tendsto_const_nhds]
      · have hgrow : Tendsto (fun k : ℕ ↦ (k : ℝ) * (c₂ - c)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hcc₂)
        have hev : ∀ᶠ k : ℕ in atTop, u ∈ Set.Ioc 0 ((k : ℝ) * (c₂ - c)) := by
          filter_upwards [hgrow.eventually_ge_atTop u] with k hk
          exact ⟨hu0, hk⟩
        rw [Set.indicator_of_mem hu0]
        have harg : Tendsto (fun k : ℕ ↦ c + u / (k : ℝ)) atTop (𝓝 c) := by
          have hdiv := tendsto_const_nhds (x := u) |>.div_atTop tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.add hdiv
        have hlim : Tendsto (fun k : ℕ ↦
            ((Real.exp (-u) : ℝ) : ℂ) *
              functionalFactor (1 - (((c + u / (k : ℝ) : ℝ) : ℂ) + I))) atTop
            (𝓝 (((Real.exp (-u) : ℝ) : ℂ) * functionalFactor (1 - ((c : ℂ) + I)))) :=
          tendsto_const_nhds.mul (hX_cont.continuousAt.tendsto.comp harg)
        refine hlim.congr' ?_
        filter_upwards [hev] with k hk
        rw [Set.indicator_of_mem hk]
  have h_dct := MeasureTheory.tendsto_integral_of_dominated_convergence bound
    (fun k ↦ (hF_meas k)) hbound_int hF_bd hF_lim
  have hlim_eval : ∫ u : ℝ, fLim u = functionalFactor (1 - ((c : ℂ) + I)) := by
    have hid_int : (∫ a : ℝ in Set.Ioi 0, ((Real.exp (-a) : ℝ) : ℂ)) =
        ((∫ a : ℝ in Set.Ioi 0, Real.exp (-a) : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_neg_Ioi 0)
    dsimp [fLim]
    rw [MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.integral_mul_const, hid_int, integral_exp_neg_Ioi_zero,
      Complex.ofReal_one, one_mul]
  have hrhs_lim : Tendsto (fun k : ℕ ↦
      2 * Real.pi * C₂ * (k : ℝ) * Real.exp (-(k : ℝ) * (c₂ - c))) atTop (𝓝 0) := by
    have ht0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hcc₂))
    have hscaled : Tendsto (fun k : ℕ ↦
        (2 * Real.pi * C₂ / (c₂ - c)) * (((k : ℝ) * (c₂ - c)) ^ 1 *
          Real.exp (-((k : ℝ) * (c₂ - c))))) atTop (𝓝 ((2 * Real.pi * C₂ / (c₂ - c)) * 0)) :=
      tendsto_const_nhds.mul ht0
    rw [mul_zero] at hscaled
    refine hscaled.congr fun k ↦ ?_
    rw [pow_one]
    have hne : c₂ - c ≠ 0 := (sub_pos.mpr hcc₂).ne'
    field_simp [hne]
  have hnorm_zero : ‖functionalFactor (1 - ((c : ℂ) + I))‖ ≤ 0 := by
    rw [← hlim_eval]
    exact le_of_tendsto_of_tendsto h_dct.norm hrhs_lim
      (eventually_ge_atTop 1 |>.mono fun k hk ↦ hk_bd k hk)
  have hX_zero : functionalFactor (1 - ((c : ℂ) + I)) = 0 :=
    norm_le_zero_iff.mp hnorm_zero
  have hX_ne : functionalFactor (1 - ((c : ℂ) + I)) ≠ 0 := by
    rw [functionalFactor_ne_zero_iff]
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩ <;>
      · have him := congrArg Complex.im hn
        simp at him
  exact hX_ne hX_zero

/-- Explicit sharpness witness at `c = 1 / 100`: the homogeneous bound without the `+ 1` term
fails for `c = 1 / 100`. -/
theorem not_exists_norm_gonekIntegral_sub_le_one_div_hundred :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (T r : ℝ), 1 ≤ T → 0 < r →
      ‖gonekIntegral r (1 / 100) T -
          (if r ≤ T / (2 * Real.pi) then Complex.exp (-2 * Real.pi * I * (r : ℂ)) else 0)‖ ≤
        C * r ^ (-(1 / 100 : ℝ)) *
          (T ^ ((1 / 100 : ℝ) - 1 / 2) +
            T ^ ((1 / 100 : ℝ) + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) :=
  not_exists_norm_gonekIntegral_sub_le_of_lt_half (c := 1 / 100) le_rfl (by norm_num)

end RiemannZeta

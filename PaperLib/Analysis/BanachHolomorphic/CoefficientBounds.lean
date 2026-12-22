/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Coefficient Bounds for Bounded Holomorphic Functions on the Unit Disc

Develops finite Toeplitz adjoint Parseval bounds and sharp Taylor coefficient inequalities for
holomorphic maps from the open unit disc `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`.

## Main declarations

- `Complex.sum_norm_sq_toeplitzAdjoint_le`: finite Toeplitz adjoint Parseval inequality
  `∑ r, ‖∑ c ∈ Finset.Ici r, starRingEnd ℂ (a (c - r)) * w c‖^2 ≤ ∑ c, ‖w c‖^2` for bounded
  holomorphic functions on `Metric.ball (0 : ℂ) 1`.
- `Complex.norm_taylorCoeff_odd_add_sum_sq_le_one`,
  `Complex.norm_taylorCoeff_even_add_sum_sq_le_one`: Ponnusamy–Vijayakumar–Wirths (`[PVW]`)
  odd and even Taylor coefficient inequalities.
- `Complex.norm_taylorCoeff_le_one_sub_sq`: Wiener's sharp coefficient inequality
  `‖a_n‖ ≤ 1 - ‖f 0‖^2` (`1 ≤ n`).
- `Complex.summable_norm_taylorCoeff_mul_pow`, `Complex.summable_norm_taylorCoeff_sq_mul_pow`,
  `Complex.tsum_norm_taylorCoeff_mul_pow_add_le`: Liu–Liu–Ponnusamy (`[LLP2021]`) weighted tail
  inequality and series summability on `0 ≤ r < 1`.
- `Complex.tsum_norm_taylorCoeff_moebius_eq`: concrete sharpness witness attaining equality at
  `N = 1` for the Möbius automorphism `z ↦ (b + z) / (1 + b * z)` (`0 ≤ b < 1`).

## References

- S. Ponnusamy, R. Vijayakumar, and K.-J. Wirths, *New inequalities for the coefficients of
  unimodular bounded functions*, Results Math. **75** (2020), Article 107.
- G. Liu, Z. Liu, and S. Ponnusamy, *Refined Bohr inequality for bounded analytic functions*,
  Bull. Sci. Math. **173** (2021), 103054.
* Nabadwip Sarkar, Pradip Das, *Improved Bohr inequalities involving Fréchet derivatives
  associated with Holomorphic mappings in Banach spaces*, arXiv:2607.25269 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Complex

/-! ### Finite Toeplitz Adjoint Parseval Bound -/

section ToeplitzAdjoint

private lemma integral_exp_int_mul_I_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), exp ((k : ℂ) * I * (θ : ℂ)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [intervalIntegral.integral_const]
  · rw [ite_eq_right hk]
    have hne : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero
    rw [integral_exp_mul_complex hne]
    have h2pi : exp ((k : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show (k : ℂ) * I * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * ↑π * I) by push_cast; ring]
      exact exp_int_mul_two_pi_mul_I k
    rw [h2pi]
    simp

private lemma integral_conj_circleMap_pow_mul (ρ : ℝ) (m j : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        starRingEnd ℂ (circleMap 0 ρ θ ^ m) * circleMap 0 ρ θ ^ j =
      if m = j then (2 * π : ℂ) * (ρ : ℂ) ^ (2 * m) else 0 := by
  have hfn : (fun θ : ℝ ↦ starRingEnd ℂ (circleMap 0 ρ θ ^ m) * circleMap 0 ρ θ ^ j) =
      fun θ : ℝ ↦ (ρ : ℂ) ^ (m + j) * exp ((((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * I * (θ : ℂ)) := by
    ext θ
    simp only [circleMap, zero_add, map_pow, map_mul, conj_ofReal, ← exp_conj,
      conj_I, mul_neg, mul_pow, ← exp_natCast_mul, map_natCast]
    rw [show (ρ : ℂ) ^ m * exp (-((m : ℂ) * ((θ : ℂ) * I))) *
        ((ρ : ℂ) ^ j * exp ((j : ℂ) * ((θ : ℂ) * I))) =
        ((ρ : ℂ) ^ m * (ρ : ℂ) ^ j) *
          (exp (-((m : ℂ) * ((θ : ℂ) * I))) * exp ((j : ℂ) * ((θ : ℂ) * I))) by ring,
      ← pow_add, ← exp_add]
    congr 2
    push_cast
    ring
  rw [hfn, intervalIntegral.integral_const_mul, integral_exp_int_mul_I_mul]
  by_cases hmj : m = j
  · subst hmj
    simp [two_mul]
    ring
  · have hne : (j : ℤ) - (m : ℤ) ≠ 0 := by omega
    simp [hmj, hne]

private lemma integral_norm_sq_circleMap_poly {ρ : ℝ} {n : ℕ} (c : Fin (n + 1) → ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        ‖∑ m : Fin (n + 1), c m * circleMap 0 ρ θ ^ (m : ℕ)‖ ^ 2 =
      2 * π * ∑ m : Fin (n + 1), ‖c m‖ ^ 2 * ρ ^ (2 * (m : ℕ)) := by
  have hint : ∀ m j : Fin (n + 1), IntervalIntegrable (fun θ : ℝ ↦
      starRingEnd ℂ (c m) * c j *
        (starRingEnd ℂ (circleMap 0 ρ θ ^ (m : ℕ)) * circleMap 0 ρ θ ^ (j : ℕ)))
      volume 0 (2 * π) := fun m j ↦
    (continuous_const.mul
      (((continuous_conj.comp ((continuous_circleMap 0 ρ).pow (m : ℕ))).mul
        ((continuous_circleMap 0 ρ).pow (j : ℕ))))).intervalIntegrable 0 (2 * π)
  have hC : ((∫ θ in (0 : ℝ)..(2 * π),
        ‖∑ m : Fin (n + 1), c m * circleMap 0 ρ θ ^ (m : ℕ)‖ ^ 2 : ℝ) : ℂ) =
      ((2 * π * ∑ m : Fin (n + 1), ‖c m‖ ^ 2 * ρ ^ (2 * (m : ℕ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hsplit : (fun θ : ℝ ↦
        ((‖∑ m : Fin (n + 1), c m * circleMap 0 ρ θ ^ (m : ℕ)‖ ^ 2 : ℝ) : ℂ)) =
        fun θ : ℝ ↦ ∑ m : Fin (n + 1), ∑ j : Fin (n + 1),
          starRingEnd ℂ (c m) * c j *
            (starRingEnd ℂ (circleMap 0 ρ θ ^ (m : ℕ)) * circleMap 0 ρ θ ^ (j : ℕ)) := by
      ext θ
      set S : ℂ := ∑ m : Fin (n + 1), c m * circleMap 0 ρ θ ^ (m : ℕ)
      rw [show ((‖S‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ S * S by rw [conj_mul', ofReal_pow]]
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      ring
    rw [hsplit, intervalIntegral.integral_finsetSum (f := fun m θ ↦ ∑ j : Fin (n + 1),
      starRingEnd ℂ (c m) * c j *
        (starRingEnd ℂ (circleMap 0 ρ θ ^ (m : ℕ)) * circleMap 0 ρ θ ^ (j : ℕ)))
      fun m _ ↦ (continuous_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun j _ ↦
        continuous_const.mul ((continuous_conj.comp ((continuous_circleMap 0 ρ).pow (m : ℕ))).mul
          ((continuous_circleMap 0 ρ).pow (j : ℕ)))).intervalIntegrable 0 (2 * π)]
    have hinner : ∀ m : Fin (n + 1), (∫ θ in (0 : ℝ)..(2 * π), ∑ j : Fin (n + 1),
        starRingEnd ℂ (c m) * c j *
          (starRingEnd ℂ (circleMap 0 ρ θ ^ (m : ℕ)) * circleMap 0 ρ θ ^ (j : ℕ))) =
        (2 * π : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) * (ρ : ℂ) ^ (2 * (m : ℕ)) := fun m ↦ by
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint m j]
      have hterm : ∀ j : Fin (n + 1), (∫ θ in (0 : ℝ)..(2 * π),
          starRingEnd ℂ (c m) * c j *
            (starRingEnd ℂ (circleMap 0 ρ θ ^ (m : ℕ)) * circleMap 0 ρ θ ^ (j : ℕ))) =
          if m = j then (2 * π : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) * (ρ : ℂ) ^ (2 * (m : ℕ))
          else 0 := fun j ↦ by
        rw [intervalIntegral.integral_const_mul, integral_conj_circleMap_pow_mul ρ (m : ℕ) (j : ℕ)]
        by_cases hmj : m = j
        · subst hmj
          simp [conj_mul', ofReal_pow]
          ring
        · have hne : (m : ℕ) ≠ (j : ℕ) := fun h ↦ hmj (Fin.ext h)
          simp [hmj, hne]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq]
      simp
    simp_rw [hinner]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  exact ofReal_injective hC

private lemma integral_conj_circleMap_pow_mul_holo {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        starRingEnd ℂ (circleMap 0 ρ θ ^ m) * g (circleMap 0 ρ θ) =
      (2 * π : ℂ) * (ρ : ℂ) ^ (2 * m) * (iteratedDeriv m g 0 / (m.factorial : ℂ)) := by
  have hdiff_cl : DifferentiableOn ℂ g (closedBall 0 ρ) := hg.mono (closedBall_subset_ball hρ1)
  have hci := hdiff_cl.circleIntegral_one_div_sub_center_pow_smul hρ0 m
  have hmul := congrArg (fun z : ℂ ↦ (ρ : ℂ) ^ (2 * m) * z) hci
  have hlhs : (ρ : ℂ) ^ (2 * m) * ∮ z in C(0, ρ), (1 / (z - 0) ^ (m + 1)) • g z =
      I * ∫ θ in (0 : ℝ)..(2 * π),
        starRingEnd ℂ (circleMap 0 ρ θ ^ m) * g (circleMap 0 ρ θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set z : ℂ := circleMap 0 ρ θ
    have hz0 : z ≠ 0 := circleMap_ne_center hρ0.ne'
    have hzz : z * starRingEnd ℂ z = (ρ : ℂ) ^ 2 := by
      rw [mul_conj', norm_circleMap_zero, abs_of_pos hρ0]
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul]
    have hpow : (ρ : ℂ) ^ (2 * m) = z ^ m * (starRingEnd ℂ z) ^ m := by
      rw [pow_mul, ← hzz, mul_pow]
    calc (ρ : ℂ) ^ (2 * m) * ((z * I) * (1 / z ^ (m + 1) * g z))
        = (z ^ m * (starRingEnd ℂ z) ^ m) * ((z * I) * (1 / z ^ (m + 1) * g z)) := by rw [hpow]
      _ = (z ^ (m + 1) / z ^ (m + 1)) * (I * (starRingEnd ℂ (z ^ m) * g z)) := by
          rw [map_pow, pow_succ]
          ring
      _ = I * (starRingEnd ℂ (z ^ m) * g z) := by
          rw [div_self (pow_ne_zero (m + 1) hz0), one_mul]
  have hrhs : (ρ : ℂ) ^ (2 * m) * ((2 * π * I / (m.factorial : ℂ)) • iteratedDeriv m g 0) =
      I * ((2 * π : ℂ) * (ρ : ℂ) ^ (2 * m) * (iteratedDeriv m g 0 / (m.factorial : ℂ))) := by
    rw [smul_eq_mul]
    ring
  rw [hlhs, hrhs] at hmul
  exact mul_left_cancel₀ I_ne_zero hmul

private lemma bessel_circle_holo_le {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    2 * π * ∑ m : Fin (n + 1),
        ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2 * ρ ^ (2 * (m : ℕ)) ≤
      ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap 0 ρ θ)‖ ^ 2 := by
  let b : Fin (n + 1) → ℂ := fun m ↦ iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)
  let P : ℂ → ℂ := fun z ↦ ∑ m : Fin (n + 1), b m * z ^ (m : ℕ)
  have hg_cont : ContinuousOn g (closedBall 0 ρ) :=
    (hg.mono (closedBall_subset_ball hρ1)).continuousOn
  have hg_circ : Continuous fun θ : ℝ ↦ g (circleMap 0 ρ θ) :=
    hg_cont.comp_continuous (continuous_circleMap 0 ρ) fun θ ↦
      mem_closedBall_zero_iff.mpr (by rw [norm_circleMap_zero, abs_of_pos hρ0])
  have hP_circ : Continuous fun θ : ℝ ↦ P (circleMap 0 ρ θ) :=
    continuous_finsetSum Finset.univ fun m _ ↦
      continuous_const.mul ((continuous_circleMap 0 ρ).pow (m : ℕ))
  have hint_cross : ∀ m : Fin (n + 1), IntervalIntegrable (fun θ : ℝ ↦
      starRingEnd ℂ (b m) * (starRingEnd ℂ (circleMap 0 ρ θ ^ (m : ℕ)) * g (circleMap 0 ρ θ)))
      volume 0 (2 * π) := fun m ↦
    (continuous_const.mul
      ((continuous_conj.comp ((continuous_circleMap 0 ρ).pow (m : ℕ))).mul
        hg_circ)).intervalIntegrable 0 (2 * π)
  have hcross_int : (∫ θ in (0 : ℝ)..(2 * π),
      starRingEnd ℂ (P (circleMap 0 ρ θ)) * g (circleMap 0 ρ θ)) =
      ((2 * π * ∑ m : Fin (n + 1), ‖b m‖ ^ 2 * ρ ^ (2 * (m : ℕ)) : ℝ) : ℂ) := by
    have hfun : (fun θ : ℝ ↦ starRingEnd ℂ (P (circleMap 0 ρ θ)) * g (circleMap 0 ρ θ)) =
        fun θ : ℝ ↦ ∑ m : Fin (n + 1),
          starRingEnd ℂ (b m) * (starRingEnd ℂ (circleMap 0 ρ θ ^ (m : ℕ)) *
            g (circleMap 0 ρ θ)) := by
      ext θ
      simp only [P, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun m _ ↦ hint_cross m]
    have hterm : ∀ m : Fin (n + 1), (∫ θ in (0 : ℝ)..(2 * π),
        starRingEnd ℂ (b m) * (starRingEnd ℂ (circleMap 0 ρ θ ^ (m : ℕ)) *
          g (circleMap 0 ρ θ))) =
        (2 * π : ℂ) * ((‖b m‖ ^ 2 : ℝ) : ℂ) * (ρ : ℂ) ^ (2 * (m : ℕ)) := fun m ↦ by
      rw [intervalIntegral.integral_const_mul,
        integral_conj_circleMap_pow_mul_holo hg hρ0 hρ1 (m : ℕ)]
      rw [show starRingEnd ℂ (b m) * ((2 * π : ℂ) * (ρ : ℂ) ^ (2 * (m : ℕ)) * b m) =
        (2 * π : ℂ) * (starRingEnd ℂ (b m) * b m) * (ρ : ℂ) ^ (2 * (m : ℕ)) by ring,
        conj_mul', ofReal_pow]
    simp_rw [hterm]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hcross_conj_int : (∫ θ in (0 : ℝ)..(2 * π),
      starRingEnd ℂ (g (circleMap 0 ρ θ)) * P (circleMap 0 ρ θ)) =
      ((2 * π * ∑ m : Fin (n + 1), ‖b m‖ ^ 2 * ρ ^ (2 * (m : ℕ)) : ℝ) : ℂ) := by
    let conjCLM : ℂ →L[ℝ] ℂ := conjCLE.toContinuousLinearMap
    have hfn : (fun θ : ℝ ↦ starRingEnd ℂ (g (circleMap 0 ρ θ)) * P (circleMap 0 ρ θ)) =
        fun θ : ℝ ↦ conjCLM (starRingEnd ℂ (P (circleMap 0 ρ θ)) * g (circleMap 0 ρ θ)) := by
      ext θ
      simp [conjCLM, mul_comm]
    have hint_fn : IntervalIntegrable
        (fun θ : ℝ ↦ starRingEnd ℂ (P (circleMap 0 ρ θ)) * g (circleMap 0 ρ θ))
        volume 0 (2 * π) :=
      ((continuous_conj.comp hP_circ).mul hg_circ : Continuous fun θ ↦
        starRingEnd ℂ (P (circleMap 0 ρ θ)) * g (circleMap 0 ρ θ)).intervalIntegrable 0 (2 * π)
    rw [hfn, conjCLM.intervalIntegral_comp_comm hint_fn]
    change starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * π),
      starRingEnd ℂ (P (circleMap 0 ρ θ)) * g (circleMap 0 ρ θ)) = _
    rw [hcross_int, conj_ofReal]
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π),
      ‖g (circleMap 0 ρ θ) - P (circleMap 0 ρ θ)‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hid : ((∫ θ in (0 : ℝ)..(2 * π),
      ‖g (circleMap 0 ρ θ) - P (circleMap 0 ρ θ)‖ ^ 2 : ℝ) : ℂ) =
      (((∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap 0 ρ θ)‖ ^ 2) -
        2 * π * ∑ m : Fin (n + 1), ‖b m‖ ^ 2 * ρ ^ (2 * (m : ℕ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : (fun θ : ℝ ↦ ((‖g (circleMap 0 ρ θ) - P (circleMap 0 ρ θ)‖ ^ 2 : ℝ) : ℂ)) =
        fun θ : ℝ ↦ ((‖g (circleMap 0 ρ θ)‖ ^ 2 : ℝ) : ℂ) +
          ((‖P (circleMap 0 ρ θ)‖ ^ 2 : ℝ) : ℂ) -
          starRingEnd ℂ (P (circleMap 0 ρ θ)) * g (circleMap 0 ρ θ) -
          starRingEnd ℂ (g (circleMap 0 ρ θ)) * P (circleMap 0 ρ θ) := by
      ext θ
      set z : ℂ := g (circleMap 0 ρ θ)
      set w : ℂ := P (circleMap 0 ρ θ)
      rw [show ((‖z - w‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (z - w) * (z - w) by
        rw [conj_mul', ofReal_pow],
        show ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z by rw [conj_mul', ofReal_pow],
        show ((‖w‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ w * w by rw [conj_mul', ofReal_pow],
        map_sub]
      ring
    have hint_gC : IntervalIntegrable
        (fun θ : ℝ ↦ ((‖g (circleMap 0 ρ θ)‖ ^ 2 : ℝ) : ℂ)) volume 0 (2 * π) :=
      (continuous_ofReal.comp (hg_circ.norm.pow 2)).intervalIntegrable 0 (2 * π)
    have hint_PC : IntervalIntegrable
        (fun θ : ℝ ↦ ((‖P (circleMap 0 ρ θ)‖ ^ 2 : ℝ) : ℂ)) volume 0 (2 * π) :=
      (continuous_ofReal.comp (hP_circ.norm.pow 2)).intervalIntegrable 0 (2 * π)
    have hint_c1 : IntervalIntegrable
        (fun θ : ℝ ↦ starRingEnd ℂ (P (circleMap 0 ρ θ)) * g (circleMap 0 ρ θ)) volume 0 (2 * π) :=
      (hP_circ.star.mul hg_circ).intervalIntegrable 0 (2 * π)
    have hint_c2 : IntervalIntegrable
        (fun θ : ℝ ↦ starRingEnd ℂ (g (circleMap 0 ρ θ)) * P (circleMap 0 ρ θ)) volume 0 (2 * π) :=
      (hg_circ.star.mul hP_circ).intervalIntegrable 0 (2 * π)
    rw [hpt, intervalIntegral.integral_sub ((hint_gC.add hint_PC).sub hint_c1) hint_c2,
      intervalIntegral.integral_sub (hint_gC.add hint_PC) hint_c1,
      intervalIntegral.integral_add hint_gC hint_PC,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_norm_sq_circleMap_poly b, hcross_int, hcross_conj_int]
    push_cast
    ring
  have hidR := ofReal_injective hid
  linarith

private lemma iteratedDeriv_poly_zero {n : ℕ} (c : Fin (n + 1) → ℂ) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (fun z : ℂ ↦ ∑ i : Fin (n + 1), c i * z ^ (i : ℕ)) 0 =
      (k.factorial : ℂ) * c ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      ContDiffAt ℂ k (fun z : ℂ ↦ c i * z ^ (i : ℕ)) 0 := fun i _ ↦ by fun_prop
  rw [iteratedDeriv_fun_sum hcd]
  have hterm : ∀ i : Fin (n + 1),
      iteratedDeriv k (fun z : ℂ ↦ c i * z ^ (i : ℕ)) 0 =
        if i = ⟨k, Nat.lt_succ_of_le hk⟩ then (k.factorial : ℂ) * c i else 0 := fun i ↦ by
    rw [iteratedDeriv_const_mul_field (c i) (fun z : ℂ ↦ z ^ (i : ℕ)),
      iteratedDeriv_fun_pow_zero]
    by_cases hik : i = ⟨k, Nat.lt_succ_of_le hk⟩
    · subst hik
      simp [mul_comm]
    · have hne : k ≠ (i : ℕ) := fun h ↦ hik (Fin.ext h.symm)
      simp [hik, hne]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma taylorCoeff_mul_poly_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {n : ℕ} (w : Fin (n + 1) → ℂ)
    (r : Fin (n + 1)) :
    let V : ℂ → ℂ := fun z ↦ ∑ k : Fin (n + 1), starRingEnd ℂ (w (Fin.rev k)) * z ^ (k : ℕ)
    starRingEnd ℂ (iteratedDeriv (Fin.rev r : ℕ) (f * V) 0 /
        (((Fin.rev r : ℕ).factorial) : ℂ)) =
      ∑ c ∈ Finset.Ici r,
        starRingEnd ℂ (iteratedDeriv ((c : ℕ) - (r : ℕ)) f 0 /
          (((c : ℕ) - (r : ℕ)).factorial : ℂ)) * w c := by
  intro V
  let m : ℕ := (Fin.rev r : ℕ)
  have hr_lt : (r : ℕ) < n + 1 := r.isLt
  have hm_eq : m = n - (r : ℕ) := by dsimp [m]; omega
  have hm_le : m ≤ n := by omega
  have hf_cd : ContDiffAt ℂ m f 0 :=
    ((hf.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).of_le
      le_top
  have hV_cd : ContDiffAt ℂ m V 0 := ContDiffAt.sum fun k _ ↦ by fun_prop
  change starRingEnd ℂ (iteratedDeriv m (f * V) 0 / (m.factorial : ℂ)) = _
  rw [iteratedDeriv_mul hf_cd hV_cd]
  let g_term : ℕ → ℂ := fun j ↦
    if hj : j ≤ m then
      (iteratedDeriv j f 0 / (j.factorial : ℂ)) * starRingEnd ℂ (w ⟨(r : ℕ) + j, by omega⟩)
    else 0
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ((m.choose j : ℂ) * iteratedDeriv j f 0 * iteratedDeriv (m - j) V 0) / (m.factorial : ℂ) =
        g_term j := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmj_le : m - j ≤ n := (Nat.sub_le m j).trans hm_le
    rw [iteratedDeriv_poly_zero (fun k ↦ starRingEnd ℂ (w (Fin.rev k))) hmj_le]
    have hrev_idx : Fin.rev ⟨m - j, Nat.lt_succ_of_le hmj_le⟩ =
        ⟨(r : ℕ) + j, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [hrev_idx]
    have hnat : m.choose j * (m - j).factorial * j.factorial = m.factorial := by
      calc m.choose j * (m - j).factorial * j.factorial
          = m.choose j * j.factorial * (m - j).factorial := by ring
        _ = m.factorial := Nat.choose_mul_factorial_mul_factorial hjm
    have hfact : (m.choose j : ℂ) * ((m - j).factorial : ℂ) * (j.factorial : ℂ) =
        (m.factorial : ℂ) := by exact_mod_cast hnat
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hg_eq : g_term j = (iteratedDeriv j f 0 / (j.factorial : ℂ)) *
        starRingEnd ℂ (w ⟨(r : ℕ) + j, by omega⟩) := by
      dsimp only [g_term]; split_ifs; rfl
    rw [hg_eq, div_eq_iff hm_ne]
    calc ((m.choose j : ℂ) * iteratedDeriv j f 0 *
            (((m - j).factorial : ℂ) * starRingEnd ℂ (w ⟨(r : ℕ) + j, by omega⟩)))
        = (iteratedDeriv j f 0 / (j.factorial : ℂ)) *
            starRingEnd ℂ (w ⟨(r : ℕ) + j, by omega⟩) *
            ((m.choose j : ℂ) * ((m - j).factorial : ℂ) * (j.factorial : ℂ)) := by
          field_simp [hj_ne]
      _ = (iteratedDeriv j f 0 / (j.factorial : ℂ)) *
            starRingEnd ℂ (w ⟨(r : ℕ) + j, by omega⟩) * (m.factorial : ℂ) := by rw [hfact]
  rw [Finset.sum_div, Finset.sum_congr rfl hterm, map_sum]
  refine Finset.sum_bij (fun j hj ↦ ⟨(r : ℕ) + j, by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega⟩)
    (fun j _ ↦ Finset.mem_Ici.mpr (by simp [Fin.le_def]))
    (fun j₁ _ j₂ _ heq ↦ by simpa using congrArg Fin.val heq)
    (fun c hc ↦ ⟨(c : ℕ) - (r : ℕ), Finset.mem_range.mpr (by
      have hrc : (r : ℕ) ≤ (c : ℕ) := Fin.le_def.mp (Finset.mem_Ici.mp hc)
      have hcn : (c : ℕ) < n + 1 := c.isLt
      omega), by
      ext; simp [Nat.add_sub_of_le (Fin.le_def.mp (Finset.mem_Ici.mp hc))]⟩)
    (fun j hj ↦ by
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [g_term]
      split_ifs
      simp [map_mul])

/-- **Finite Toeplitz adjoint Parseval bound for bounded holomorphic functions.**
If `f : ℂ → ℂ` is complex differentiable on `Metric.ball 0 1` and maps `Metric.ball 0 1` into
`Metric.closedBall 0 1`, then for every `n : ℕ` and vector `w : Fin (n + 1) → ℂ`, the truncated
adjoint Toeplitz operator satisfies
`∑ r, ‖∑ c ∈ Finset.Ici r, conj (a (c - r)) * w c‖^2 ≤ ∑ c, ‖w c‖^2`,
where `a k = iteratedDeriv k f 0 / k!`. -/
theorem sum_norm_sq_toeplitzAdjoint_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    (n : ℕ) (w : Fin (n + 1) → ℂ) :
    ∑ r : Fin (n + 1),
        ‖∑ c ∈ Finset.Ici r,
          starRingEnd ℂ (iteratedDeriv ((c : ℕ) - (r : ℕ)) f 0 /
            (((c : ℕ) - (r : ℕ)).factorial : ℂ)) * w c‖ ^ 2 ≤
      ∑ c : Fin (n + 1), ‖w c‖ ^ 2 := by
  let V : ℂ → ℂ := fun z ↦ ∑ k : Fin (n + 1), starRingEnd ℂ (w (Fin.rev k)) * z ^ (k : ℕ)
  let g : ℂ → ℂ := f * V
  have hV_diff : Differentiable ℂ V :=
    Differentiable.fun_sum fun k _ ↦
      (differentiable_const _).mul (differentiable_pow (k : ℕ))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hf.mul hV_diff.differentiableOn
  have hV_cont : ∀ ρ : ℝ, Continuous fun θ : ℝ ↦ V (circleMap 0 ρ θ) := fun ρ ↦
    hV_diff.continuous.comp (continuous_circleMap 0 ρ)
  have hρ_le : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∑ m : Fin (n + 1),
          ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2 * ρ ^ (2 * (m : ℕ)) ≤
        ∑ c : Fin (n + 1), ‖w c‖ ^ 2 := fun ρ hρ0 hρ1 ↦ by
    have hbes := bessel_circle_holo_le hg_diff hρ0 hρ1 n
    have hV_norm_le : ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap 0 ρ θ)‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..(2 * π), ‖V (circleMap 0 ρ θ)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun θ _ ↦ ?_
      · have hg_circ : Continuous fun θ : ℝ ↦ g (circleMap 0 ρ θ) :=
          (hg_diff.mono (closedBall_subset_ball hρ1)).continuousOn.comp_continuous
            (continuous_circleMap 0 ρ) fun θ ↦
              mem_closedBall_zero_iff.mpr (by rw [norm_circleMap_zero, abs_of_pos hρ0])
        exact (hg_circ.norm.pow 2).intervalIntegrable 0 (2 * π)
      · exact ((hV_cont ρ).norm.pow 2).intervalIntegrable 0 (2 * π)
      · have hmem : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]
          exact hρ1
        have hf1 : ‖f (circleMap 0 ρ θ)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps hmem)
        change ‖f (circleMap 0 ρ θ) * V (circleMap 0 ρ θ)‖ ^ 2 ≤ ‖V (circleMap 0 ρ θ)‖ ^ 2
        rw [norm_mul, mul_pow]
        calc ‖f (circleMap 0 ρ θ)‖ ^ 2 * ‖V (circleMap 0 ρ θ)‖ ^ 2
            ≤ 1 ^ 2 * ‖V (circleMap 0 ρ θ)‖ ^ 2 := by gcongr
          _ = ‖V (circleMap 0 ρ θ)‖ ^ 2 := by ring
    have hV_int : ∫ θ in (0 : ℝ)..(2 * π), ‖V (circleMap 0 ρ θ)‖ ^ 2 =
        2 * π * ∑ k : Fin (n + 1), ‖starRingEnd ℂ (w (Fin.rev k))‖ ^ 2 * ρ ^ (2 * (k : ℕ)) :=
      integral_norm_sq_circleMap_poly fun k ↦ starRingEnd ℂ (w (Fin.rev k))
    have hV_sum_le : ∑ k : Fin (n + 1),
        ‖starRingEnd ℂ (w (Fin.rev k))‖ ^ 2 * ρ ^ (2 * (k : ℕ)) ≤
        ∑ c : Fin (n + 1), ‖w c‖ ^ 2 := by
      calc ∑ k : Fin (n + 1), ‖starRingEnd ℂ (w (Fin.rev k))‖ ^ 2 * ρ ^ (2 * (k : ℕ))
          ≤ ∑ k : Fin (n + 1), ‖w (Fin.rev k)‖ ^ 2 * 1 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Complex.norm_conj]
            exact mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0.le hρ1.le) (sq_nonneg _)
        _ = ∑ c : Fin (n + 1), ‖w c‖ ^ 2 := by
            simp only [mul_one]
            exact Equiv.sum_comp Fin.revPerm fun c ↦ ‖w c‖ ^ 2
    have h2pi_le : 2 * π * ∑ m : Fin (n + 1),
        ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2 * ρ ^ (2 * (m : ℕ)) ≤
        2 * π * ∑ c : Fin (n + 1), ‖w c‖ ^ 2 := by
      calc 2 * π * ∑ m : Fin (n + 1),
            ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2 * ρ ^ (2 * (m : ℕ))
          ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap 0 ρ θ)‖ ^ 2 := hbes
        _ ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖V (circleMap 0 ρ θ)‖ ^ 2 := hV_norm_le
        _ = 2 * π * ∑ k : Fin (n + 1),
            ‖starRingEnd ℂ (w (Fin.rev k))‖ ^ 2 * ρ ^ (2 * (k : ℕ)) := hV_int
        _ ≤ 2 * π * ∑ c : Fin (n + 1), ‖w c‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hV_sum_le Real.two_pi_pos.le
    exact le_of_mul_le_mul_left h2pi_le Real.two_pi_pos
  have htend : Tendsto (fun ρ : ℝ ↦ ∑ m : Fin (n + 1),
      ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2 * ρ ^ (2 * (m : ℕ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑ m : Fin (n + 1),
        ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2)) := by
    have hcont : Continuous fun ρ : ℝ ↦ ∑ m : Fin (n + 1),
        ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2 * ρ ^ (2 * (m : ℕ)) :=
      continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul (continuous_pow _)
    simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_le : ∑ m : Fin (n + 1),
      ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2 ≤ ∑ c : Fin (n + 1), ‖w c‖ ^ 2 := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact hρ_le ρ hρ.1 hρ.2
  have hrev_eq : ∑ r : Fin (n + 1),
      ‖∑ c ∈ Finset.Ici r,
        starRingEnd ℂ (iteratedDeriv ((c : ℕ) - (r : ℕ)) f 0 /
          (((c : ℕ) - (r : ℕ)).factorial : ℂ)) * w c‖ ^ 2 =
      ∑ m : Fin (n + 1), ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2 := by
    have hr_term : ∀ r : Fin (n + 1),
        ‖∑ c ∈ Finset.Ici r,
          starRingEnd ℂ (iteratedDeriv ((c : ℕ) - (r : ℕ)) f 0 /
            (((c : ℕ) - (r : ℕ)).factorial : ℂ)) * w c‖ ^ 2 =
        ‖iteratedDeriv (Fin.rev r : ℕ) g 0 / (((Fin.rev r : ℕ).factorial) : ℂ)‖ ^ 2 := by
      intro r
      rw [← taylorCoeff_mul_poly_zero hf w r, Complex.norm_conj]
    simp_rw [hr_term]
    exact Equiv.sum_comp Fin.revPerm fun m : Fin (n + 1) ↦
      ‖iteratedDeriv (m : ℕ) g 0 / ((m : ℕ).factorial : ℂ)‖ ^ 2
  rw [hrev_eq]
  exact hlim_le

end ToeplitzAdjoint

/-! ### Ponnusamy–Vijayakumar–Wirths (`[PVW]`) and Wiener Coefficient Inequalities -/

section PVWAndWiener

private noncomputable def unitAlign (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

private lemma norm_unitAlign (z : ℂ) : ‖unitAlign z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitAlign, hz]
  · simp [unitAlign, hz, Complex.norm_real]

private lemma norm_unitAlign_smul_add (S : ℝ) (hS : 0 ≤ S) (z : ℂ) :
    ‖unitAlign z * (S : ℂ) + z‖ = S + ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    simp [unitAlign, Complex.norm_real, Real.norm_of_nonneg hS]
  · have hz_norm : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hfac : unitAlign z * (S : ℂ) + z = (((S + ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ)) * z := by
      simp only [unitAlign, hz, ite_false]
      field_simp [hz_norm]
      push_cast
      ring
    rw [hfac, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg hS (norm_nonneg z)),
      Real.norm_of_nonneg (norm_nonneg z),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

private lemma iteratedDeriv_zero_of_mapsTo_norm_zero_eq_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    (hf0 : ‖f 0‖ = 1) {k : ℕ} (hk : 1 ≤ k) : iteratedDeriv k f 0 = 0 := by
  have hmax : IsMaxOn (norm ∘ f) (ball (0 : ℂ) 1) 0 := fun z hz ↦ by
    change ‖f z‖ ≤ ‖f 0‖
    rw [hf0]
    exact mem_closedBall_zero_iff.mp (hmaps hz)
  have hconst : EqOn f (Function.const ℂ (f 0)) (ball 0 1) :=
    eq_const_of_exists_max hf (mem_ball_self one_pos) hmax
  have hev : f =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ f 0 :=
    eventually_of_mem (ball_mem_nhds 0 one_pos) hconst
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
  simp [Nat.one_le_iff_ne_zero.mp hk]

private lemma sum_fin_filter_lt_eq {M : ℕ} {α : Type*} [AddCommMonoid α] (g : ℕ → α)
    {j : ℕ} (hj : j ≤ M) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1) ↦ (c : ℕ) < j), g (c : ℕ) =
      ∑ k ∈ Finset.range j, g k :=
  Finset.sum_bij (fun c _ ↦ (c : ℕ))
    (fun c hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_fin_filter_ge_rev_eq {M : ℕ} {α : Type*} [AddCommMonoid α] (g : ℕ → α)
    {k : ℕ} (hk : k ≤ M + 1) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (M + 1) ↦ k ≤ (r : ℕ)), g (M - (r : ℕ)) =
      ∑ i ∈ Finset.range (M + 1 - k), g i :=
  Finset.sum_bij (fun r _ ↦ M - (r : ℕ))
    (fun r hr ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_filter.mp hr).2; have := r.isLt; omega))
    (fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have := r₁.isLt; have := r₂.isLt; exact Fin.ext (by omega))
    (fun i hi ↦ by
      have hi_lt : i < M + 1 - k := Finset.mem_range.mp hi
      have hi_le : i ≤ M := by omega
      have h_ge : k ≤ M - i := by omega
      exact ⟨⟨M - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_ge⟩,
        by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- **Ponnusamy–Vijayakumar–Wirths (`[PVW]`) odd-index coefficient inequality.**
If `f : ℂ → ℂ` is holomorphic on `Metric.ball 0 1` and maps `Metric.ball 0 1` into
`Metric.closedBall 0 1`, then for every `j : ℕ`,
`‖a_{2j+1}‖ + ∑_{k=0}^j ‖a_k‖^2 ≤ 1`, where `a_k = iteratedDeriv k f 0 / k!`. -/
theorem norm_taylorCoeff_odd_add_sum_sq_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    (j : ℕ) :
    ‖iteratedDeriv (2 * j + 1) f 0 / ((2 * j + 1).factorial : ℂ)‖ +
        ∑ k ∈ Finset.range (j + 1), ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 ≤
      1 := by
  classical
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ)
  let u : ℂ := unitAlign (starRingEnd ℂ (a (2 * j + 1)))
  let w : Fin (2 * j + 2) → ℂ := fun c ↦
    if (c : ℕ) < j + 1 then u * a c
    else if (c : ℕ) = 2 * j + 1 then 1
    else 0
  have hu : ‖u‖ = 1 := norm_unitAlign _
  have hpars := sum_norm_sq_toeplitzAdjoint_le hf hmaps (2 * j + 1) w
  let s₀ : Finset (Fin (2 * j + 2)) :=
    Finset.univ.filter fun c : Fin (2 * j + 2) ↦ (c : ℕ) < j + 1
  let c_last : Fin (2 * j + 2) := ⟨2 * j + 1, by omega⟩
  have hlast_not : c_last ∉ s₀ := by simp [s₀, c_last]; omega
  have hrhs : ∑ c : Fin (2 * j + 2), ‖w c‖ ^ 2 =
      (∑ k ∈ Finset.range (j + 1), ‖a k‖ ^ 2) + 1 := by
    rw [← Finset.sum_add_sum_compl s₀]
    have hs₀_val : ∑ c ∈ s₀, ‖w c‖ ^ 2 = ∑ k ∈ Finset.range (j + 1), ‖a k‖ ^ 2 := by
      have hterm : ∀ c ∈ s₀, ‖w c‖ ^ 2 = ‖a (c : ℕ)‖ ^ 2 := fun c hc ↦ by
        have hcle : (c : ℕ) < j + 1 := (Finset.mem_filter.mp hc).2
        simp only [w, hcle, ite_true, norm_mul, hu, one_mul]
      rw [Finset.sum_congr rfl hterm]
      exact sum_fin_filter_lt_eq (fun k ↦ ‖a k‖ ^ 2) (j := j + 1) (by omega)
    have hcomp_val : ∑ c ∈ s₀ᶜ, ‖w c‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single c_last]
      · have hnot : ¬ (c_last : ℕ) < j + 1 := by dsimp [c_last]; omega
        simp only [w, hnot, ite_false, c_last, ite_true, norm_one, one_pow]
      · intro c hc hne
        have hnot : ¬ (c : ℕ) < j + 1 := fun h ↦
          Finset.mem_compl.mp hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hcne : (c : ℕ) ≠ 2 * j + 1 := fun h ↦ hne (Fin.ext h)
        simp only [w, hnot, hcne, ite_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      · intro hnot
        exact absurd (Finset.mem_compl.mpr hlast_not) hnot
    rw [hs₀_val, hcomp_val]
  let s₁ : Finset (Fin (2 * j + 2)) :=
    Finset.univ.filter fun r : Fin (2 * j + 2) ↦ j + 1 ≤ (r : ℕ)
  have h0_not : (0 : Fin (2 * j + 2)) ∉ s₁ := by simp [s₁]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun r : Fin (2 * j + 2) ↦
      ‖∑ c ∈ Finset.Ici r, starRingEnd ℂ (a ((c : ℕ) - (r : ℕ))) * w c‖ ^ 2)
    (Finset.subset_univ (insert 0 s₁)) fun _ _ _ ↦ sq_nonneg _
  rw [Finset.sum_insert h0_not] at hle
  have h0_eq : ∑ c ∈ Finset.Ici (0 : Fin (2 * j + 2)),
      starRingEnd ℂ (a ((c : ℕ) - ((0 : Fin (2 * j + 2)) : ℕ))) * w c =
      u * ((∑ k ∈ Finset.range (j + 1), ‖a k‖ ^ 2 : ℝ) : ℂ) +
        starRingEnd ℂ (a (2 * j + 1)) := by
    have hIci : Finset.Ici (0 : Fin (2 * j + 2)) = Finset.univ := by ext c; simp
    rw [hIci, ← Finset.sum_add_sum_compl s₀]
    have h1 : ∑ c ∈ s₀, starRingEnd ℂ (a ((c : ℕ) - 0)) * w c =
        u * ((∑ k ∈ Finset.range (j + 1), ‖a k‖ ^ 2 : ℝ) : ℂ) := by
      have ht : ∀ c ∈ s₀, starRingEnd ℂ (a ((c : ℕ) - 0)) * w c =
          u * ((‖a (c : ℕ)‖ ^ 2 : ℝ) : ℂ) := fun c hc ↦ by
        have hcle : (c : ℕ) < j + 1 := (Finset.mem_filter.mp hc).2
        simp only [Nat.sub_zero, w, hcle, ite_true]
        rw [show starRingEnd ℂ (a (c : ℕ)) * (u * a (c : ℕ)) =
          u * (starRingEnd ℂ (a (c : ℕ)) * a (c : ℕ)) by ring, conj_mul', ofReal_pow]
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum,
        sum_fin_filter_lt_eq (M := 2 * j + 1) (fun k ↦ ((‖a k‖ ^ 2 : ℝ) : ℂ)) (j := j + 1)
          (by omega),
        ← ofReal_sum]
    have h2 : ∑ c ∈ s₀ᶜ, starRingEnd ℂ (a ((c : ℕ) - 0)) * w c =
        starRingEnd ℂ (a (2 * j + 1)) := by
      rw [Finset.sum_eq_single c_last]
      · have hnot : ¬ (c_last : ℕ) < j + 1 := by dsimp [c_last]; omega
        simp only [w, hnot, ite_false, c_last, ite_true, Nat.sub_zero, mul_one]
      · intro c hc hne
        have hnot : ¬ (c : ℕ) < j + 1 := fun h ↦
          Finset.mem_compl.mp hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hcne : (c : ℕ) ≠ 2 * j + 1 := fun h ↦ hne (Fin.ext h)
        simp only [w, hnot, hcne, ite_false, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_compl.mpr hlast_not) hnot
    simp only [Fin.val_zero]
    rw [h1, h2]
  have hs₁_eq : ∑ r ∈ s₁,
      ‖∑ c ∈ Finset.Ici r, starRingEnd ℂ (a ((c : ℕ) - (r : ℕ))) * w c‖ ^ 2 =
      ∑ k ∈ Finset.range (j + 1), ‖a k‖ ^ 2 := by
    have hterm : ∀ r ∈ s₁,
        ‖∑ c ∈ Finset.Ici r, starRingEnd ℂ (a ((c : ℕ) - (r : ℕ))) * w c‖ ^ 2 =
        ‖a (2 * j + 1 - (r : ℕ))‖ ^ 2 := fun r hr ↦ by
      have hrge : j + 1 ≤ (r : ℕ) := (Finset.mem_filter.mp hr).2
      rw [Finset.sum_eq_single c_last]
      · have hnot : ¬ (c_last : ℕ) < j + 1 := by dsimp [c_last]; omega
        simp only [w, hnot, ite_false, c_last, ite_true, mul_one, Complex.norm_conj]
      · intro c hc hne
        have hrc : (r : ℕ) ≤ (c : ℕ) := Fin.le_def.mp (Finset.mem_Ici.mp hc)
        have hgt : ¬ (c : ℕ) < j + 1 := by omega
        have hcne : (c : ℕ) ≠ 2 * j + 1 := fun h ↦ hne (Fin.ext h)
        simp only [w, hgt, hcne, ite_false, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Ici.mpr (by simp [Fin.le_def, c_last]; omega)) hnot
    rw [Finset.sum_congr rfl hterm]
    exact (sum_fin_filter_ge_rev_eq (M := 2 * j + 1) (fun k ↦ ‖a k‖ ^ 2) (k := j + 1)
      (by omega)).trans (by rw [show 2 * j + 1 + 1 - (j + 1) = j + 1 by omega])
  rw [h0_eq, hs₁_eq] at hle
  have hsq_le : ‖u * ((∑ k ∈ Finset.range (j + 1), ‖a k‖ ^ 2 : ℝ) : ℂ) +
      starRingEnd ℂ (a (2 * j + 1))‖ ^ 2 ≤ 1 := by
    change ∑ r : Fin (2 * j + 2),
        ‖∑ c ∈ Finset.Ici r, starRingEnd ℂ (a ((c : ℕ) - (r : ℕ))) * w c‖ ^ 2 ≤
      ∑ c : Fin (2 * j + 2), ‖w c‖ ^ 2 at hpars
    linarith
  have hS_nn : 0 ≤ ∑ k ∈ Finset.range (j + 1), ‖a k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [norm_unitAlign_smul_add _ hS_nn, Complex.norm_conj] at hsq_le
  nlinarith [norm_nonneg (a (2 * j + 1))]

private noncomputable def evenPVWVec (a : ℕ → ℂ) (u : ℂ) (j : ℕ) : Fin (2 * j + 1) → ℂ :=
  fun c ↦
    if (c : ℕ) < j then u * a c
    else if (c : ℕ) = j then
      (starRingEnd ℂ (a j) * a 0 + u * a j) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ)
    else if (c : ℕ) = 2 * j then 1
    else 0

private lemma sum_norm_sq_evenPVWVec (a : ℕ → ℂ) {u : ℂ} (hu : ‖u‖ = 1) {j : ℕ} (hj : 1 ≤ j) :
    ∑ c : Fin (2 * j + 1), ‖evenPVWVec a u j c‖ ^ 2 =
      (∑ k ∈ Finset.range j, ‖a k‖ ^ 2) + ‖evenPVWVec a u j ⟨j, by omega⟩‖ ^ 2 + 1 := by
  classical
  let s_lt : Finset (Fin (2 * j + 1)) := Finset.univ.filter fun c ↦ (c : ℕ) < j
  let c_j : Fin (2 * j + 1) := ⟨j, by omega⟩
  let c_2j : Fin (2 * j + 1) := ⟨2 * j, by omega⟩
  have hne : c_2j ≠ c_j := by
    intro h; have := congrArg Fin.val h; dsimp [c_2j, c_j] at this; omega
  have hlt : ∑ c ∈ s_lt, ‖evenPVWVec a u j c‖ ^ 2 = ∑ k ∈ Finset.range j, ‖a k‖ ^ 2 := by
    have ht : ∀ c ∈ s_lt, ‖evenPVWVec a u j c‖ ^ 2 = ‖a (c : ℕ)‖ ^ 2 := fun c hc ↦ by
      have hcle : (c : ℕ) < j := (Finset.mem_filter.mp hc).2
      simp only [evenPVWVec, hcle, ite_true, norm_mul, hu, one_mul]
    rw [Finset.sum_congr rfl ht]
    exact sum_fin_filter_lt_eq (fun k ↦ ‖a k‖ ^ 2) (j := j) (by omega)
  rw [← Finset.sum_add_sum_compl s_lt, hlt]
  have hpair : insert c_2j {c_j} ⊆ s_ltᶜ := fun c hc ↦ by
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · simp [s_lt, c_2j]; omega
    · rw [Finset.mem_singleton.mp hc']; simp [s_lt, c_j]
  have hcomp : ∑ c ∈ s_ltᶜ, ‖evenPVWVec a u j c‖ ^ 2 = ‖evenPVWVec a u j c_j‖ ^ 2 + 1 := by
    rw [← Finset.sum_sdiff hpair]
    have hzero : ∑ c ∈ s_ltᶜ \ insert c_2j {c_j}, ‖evenPVWVec a u j c‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hmem := Finset.mem_sdiff.mp hc
        have hnot_lt : ¬ (c : ℕ) < j := by simpa [s_lt] using Finset.mem_compl.mp hmem.1
        have hne2j : (c : ℕ) ≠ 2 * j := fun h ↦
          hmem.2 (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
        have hnej : (c : ℕ) ≠ j := fun h ↦
          hmem.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
        simp only [evenPVWVec, hnot_lt, hnej, hne2j, ite_false, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hzero, zero_add, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
    have hw2j : evenPVWVec a u j c_2j = 1 := by
      simp [evenPVWVec, c_2j, show ¬ (2 * j < j) by omega, show ¬ (2 * j = j) by omega]
    rw [hw2j, norm_one, one_pow, add_comm]
  rw [hcomp]
  ring

private lemma sum_gt_evenPVWVec (a : ℕ → ℂ) (u : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * j + 1) ↦ j + 1 ≤ (r : ℕ)),
        ‖∑ c ∈ Finset.Ici r,
          starRingEnd ℂ (a ((c : ℕ) - (r : ℕ))) * evenPVWVec a u j c‖ ^ 2 =
      ∑ k ∈ Finset.range j, ‖a k‖ ^ 2 := by
  let c_2j : Fin (2 * j + 1) := ⟨2 * j, by omega⟩
  have ht : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * j + 1) ↦ j + 1 ≤ (r : ℕ)),
      ‖∑ c ∈ Finset.Ici r, starRingEnd ℂ (a ((c : ℕ) - (r : ℕ))) * evenPVWVec a u j c‖ ^ 2 =
      ‖a (2 * j - (r : ℕ))‖ ^ 2 := fun r hr ↦ by
    have hrge : j + 1 ≤ (r : ℕ) := (Finset.mem_filter.mp hr).2
    rw [Finset.sum_eq_single c_2j]
    · simp [evenPVWVec, c_2j, show ¬ (2 * j < j) by omega, show ¬ (2 * j = j) by omega]
    · intro c hc hne
      have hrc : (r : ℕ) ≤ (c : ℕ) := Fin.le_def.mp (Finset.mem_Ici.mp hc)
      have h1 : ¬ (c : ℕ) < j := by omega
      have h2 : (c : ℕ) ≠ j := by omega
      have h3 : (c : ℕ) ≠ 2 * j := fun h ↦ hne (Fin.ext h)
      simp only [evenPVWVec, h1, h2, h3, ite_false, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Ici.mpr (by simp [Fin.le_def, c_2j]; omega)) hnot
  rw [Finset.sum_congr rfl ht]
  exact (sum_fin_filter_ge_rev_eq (M := 2 * j) (fun k ↦ ‖a k‖ ^ 2) (k := j + 1)
    (by omega)).trans (by rw [show 2 * j + 1 - (j + 1) = j by omega])

private lemma norm_sq_ici_cj_evenPVWVec (a : ℕ → ℂ) {u : ℂ} (hu : ‖u‖ = 1)
    (hden : ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ) ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ‖∑ c ∈ Finset.Ici (⟨j, by omega⟩ : Fin (2 * j + 1)),
        starRingEnd ℂ (a ((c : ℕ) - ((⟨j, by omega⟩ : Fin (2 * j + 1)) : ℕ))) *
          evenPVWVec a u j c‖ ^ 2 =
      ‖evenPVWVec a u j ⟨j, by omega⟩‖ ^ 2 := by
  let c_j : Fin (2 * j + 1) := ⟨j, by omega⟩
  let c_2j : Fin (2 * j + 1) := ⟨2 * j, by omega⟩
  have hne : c_2j ≠ c_j := by
    intro h; have := congrArg Fin.val h; dsimp [c_2j, c_j] at this; omega
  have hpair : insert c_2j {c_j} ⊆ Finset.Ici c_j := fun c hc ↦ by
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Finset.mem_Ici.mpr (by simp [Fin.le_def, c_j, c_2j]; omega)
    · rw [Finset.mem_singleton.mp hc']; exact Finset.mem_Ici.mpr le_rfl
  have hcj_eq : ∑ c ∈ Finset.Ici c_j,
      starRingEnd ℂ (a ((c : ℕ) - (c_j : ℕ))) * evenPVWVec a u j c =
      (starRingEnd ℂ (a j) + starRingEnd ℂ (a 0) * u * a j) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_sdiff hpair]
    have hzero : ∑ c ∈ Finset.Ici c_j \ insert c_2j {c_j},
        starRingEnd ℂ (a ((c : ℕ) - (c_j : ℕ))) * evenPVWVec a u j c = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hmem := Finset.mem_sdiff.mp hc
        have hge : j ≤ (c : ℕ) := by simpa [Fin.le_def, c_j] using Finset.mem_Ici.mp hmem.1
        have hne2j : (c : ℕ) ≠ 2 * j := fun h ↦
          hmem.2 (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
        have hnej : (c : ℕ) ≠ j := fun h ↦
          hmem.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
        simp only [evenPVWVec, show ¬ (c : ℕ) < j by omega, hnej, hne2j, ite_false, mul_zero]
    have hw_j : evenPVWVec a u j c_j =
        (starRingEnd ℂ (a j) * a 0 + u * a j) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ) := by
      simp [evenPVWVec, c_j]
    have hw_2j : evenPVWVec a u j c_2j = 1 := by
      simp [evenPVWVec, c_2j, show ¬ (2 * j < j) by omega, show ¬ (2 * j = j) by omega]
    rw [hzero, zero_add, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
      hw_j, hw_2j, show (c_2j : ℕ) - (c_j : ℕ) = j by dsimp [c_2j, c_j]; omega,
      Nat.sub_self, mul_one]
    have hconj0 : starRingEnd ℂ (a 0) * a 0 = ((‖a 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [conj_mul', ofReal_pow]
    field_simp [hden]
    rw [ofReal_sub, ofReal_one, ofReal_pow]
    calc starRingEnd ℂ (a j) * (1 - (‖a 0‖ : ℂ) ^ 2) +
          starRingEnd ℂ (a 0) * (starRingEnd ℂ (a j) * a 0 + u * a j)
        = starRingEnd ℂ (a j) - starRingEnd ℂ (a j) * ((‖a 0‖ ^ 2 : ℝ) : ℂ) +
            starRingEnd ℂ (a j) * (starRingEnd ℂ (a 0) * a 0) +
            starRingEnd ℂ (a 0) * u * a j := by push_cast; ring
      _ = starRingEnd ℂ (a j) + starRingEnd ℂ (a 0) * u * a j := by rw [hconj0]; ring
  rw [hcj_eq]
  have hw_j : evenPVWVec a u j c_j =
      (starRingEnd ℂ (a j) * a 0 + u * a j) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ) := by
    simp [evenPVWVec, c_j]
  set x : ℂ := starRingEnd ℂ (a j) + starRingEnd ℂ (a 0) * u * a j
  set y : ℂ := starRingEnd ℂ (a j) * a 0 + u * a j
  have hu_conj : starRingEnd ℂ u * u = 1 := by rw [conj_mul', hu, ofReal_one, one_pow]
  have hxyC : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((‖x‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ x * x by rw [conj_mul', ofReal_pow],
      show ((‖y‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ y * y by rw [conj_mul', ofReal_pow]]
    have hexp : starRingEnd ℂ x * x - starRingEnd ℂ y * y =
        (1 - starRingEnd ℂ u * u) *
          (starRingEnd ℂ (a j) * a j * (1 - starRingEnd ℂ (a 0) * a 0)) := by
      dsimp only [x, y]; simp only [map_add, map_mul, starRingEnd_self_apply]; ring
    exact sub_eq_zero.mp (by rw [hexp, hu_conj, sub_self, zero_mul])
  change _ = ‖evenPVWVec a u j c_j‖ ^ 2
  simp only [hw_j, norm_div, div_pow, ofReal_injective hxyC]

private lemma ici_zero_evenPVWVec (a : ℕ → ℂ) (u : ℂ)
    (hden : ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ) ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∑ c ∈ Finset.Ici (0 : Fin (2 * j + 1)),
        starRingEnd ℂ (a ((c : ℕ) - ((0 : Fin (2 * j + 1)) : ℕ))) * evenPVWVec a u j c =
      u * (((∑ k ∈ Finset.range j, ‖a k‖ ^ 2) + ‖a j‖ ^ 2 / (1 - ‖a 0‖ ^ 2) : ℝ) : ℂ) +
        starRingEnd ℂ (a (2 * j) + a j ^ 2 * starRingEnd ℂ (a 0) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ)) := by
  classical
  let s_lt : Finset (Fin (2 * j + 1)) := Finset.univ.filter fun c ↦ (c : ℕ) < j
  let c_j : Fin (2 * j + 1) := ⟨j, by omega⟩
  let c_2j : Fin (2 * j + 1) := ⟨2 * j, by omega⟩
  have hne : c_2j ≠ c_j := by
    intro h; have := congrArg Fin.val h; dsimp [c_2j, c_j] at this; omega
  have hIci : Finset.Ici (0 : Fin (2 * j + 1)) = Finset.univ := by ext c; simp
  rw [hIci, ← Finset.sum_add_sum_compl s_lt]
  have h_lt_lhs : ∑ c ∈ s_lt, starRingEnd ℂ (a ((c : ℕ) - 0)) * evenPVWVec a u j c =
      u * ((∑ k ∈ Finset.range j, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    have ht : ∀ c ∈ s_lt, starRingEnd ℂ (a ((c : ℕ) - 0)) * evenPVWVec a u j c =
        u * ((‖a (c : ℕ)‖ ^ 2 : ℝ) : ℂ) := fun c hc ↦ by
      have hlt : (c : ℕ) < j := (Finset.mem_filter.mp hc).2
      simp only [Nat.sub_zero, evenPVWVec, hlt, ite_true]
      rw [show starRingEnd ℂ (a (c : ℕ)) * (u * a (c : ℕ)) =
        u * (starRingEnd ℂ (a (c : ℕ)) * a (c : ℕ)) by ring, conj_mul', ofReal_pow]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum,
      sum_fin_filter_lt_eq (M := 2 * j) (fun k ↦ ((‖a k‖ ^ 2 : ℝ) : ℂ)) (j := j) (by omega),
      ← ofReal_sum]
  have hpair : insert c_2j {c_j} ⊆ s_ltᶜ := fun c hc ↦ by
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · simp [s_lt, c_2j]; omega
    · rw [Finset.mem_singleton.mp hc']; simp [s_lt, c_j]
  have h_comp_lhs : ∑ c ∈ s_ltᶜ, starRingEnd ℂ (a ((c : ℕ) - 0)) * evenPVWVec a u j c =
      starRingEnd ℂ (a j) * evenPVWVec a u j c_j + starRingEnd ℂ (a (2 * j)) := by
    rw [← Finset.sum_sdiff hpair]
    have hzero : ∑ c ∈ s_ltᶜ \ insert c_2j {c_j},
        starRingEnd ℂ (a ((c : ℕ) - 0)) * evenPVWVec a u j c = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hmem := Finset.mem_sdiff.mp hc
        have hnot_lt : ¬ (c : ℕ) < j := by simpa [s_lt] using Finset.mem_compl.mp hmem.1
        have hne2j : (c : ℕ) ≠ 2 * j := fun h ↦
          hmem.2 (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
        have hnej : (c : ℕ) ≠ j := fun h ↦
          hmem.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
        simp only [evenPVWVec, hnot_lt, hnej, hne2j, ite_false, mul_zero]
    have hw2j : evenPVWVec a u j c_2j = 1 := by
      simp [evenPVWVec, c_2j, show ¬ (2 * j < j) by omega, show ¬ (2 * j = j) by omega]
    rw [hzero, zero_add, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
      hw2j, mul_one, add_comm]
    rfl
  simp only [Fin.val_zero]
  rw [h_lt_lhs, h_comp_lhs]
  have hw_j : evenPVWVec a u j c_j =
      (starRingEnd ℂ (a j) * a 0 + u * a j) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ) := by
    simp [evenPVWVec, c_j]
  rw [hw_j]
  have hconj_j : starRingEnd ℂ (a j) * a j = ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul', ofReal_pow]
  have hmul_j : starRingEnd ℂ (a j) *
      ((starRingEnd ℂ (a j) * a 0 + u * a j) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ)) =
      u * (((‖a j‖ ^ 2 : ℝ) : ℂ) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ)) +
        starRingEnd ℂ (a j) ^ 2 * a 0 / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ) := by
    field_simp [hden]
    calc starRingEnd ℂ (a j) * (starRingEnd ℂ (a j) * a 0 + u * a j)
        = u * (starRingEnd ℂ (a j) * a j) + starRingEnd ℂ (a j) ^ 2 * a 0 := by ring
      _ = u * ((‖a j‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ (a j) ^ 2 * a 0 := by rw [hconj_j]
  rw [hmul_j]
  simp only [map_add, map_div₀, map_mul, map_pow, starRingEnd_self_apply, conj_ofReal]
  push_cast
  ring

/-- **Ponnusamy–Vijayakumar–Wirths (`[PVW]`) even-index coefficient inequality.**
If `f : ℂ → ℂ` is holomorphic on `Metric.ball 0 1` and maps `Metric.ball 0 1` into
`Metric.closedBall 0 1`, then for every `1 ≤ j`,
`‖a_{2j}‖ + ∑_{k=0}^{j-1} ‖a_k‖^2 + ‖a_j‖^2 / (1 + ‖f 0‖) ≤ 1`,
where `a_k = iteratedDeriv k f 0 / k!`. -/
theorem norm_taylorCoeff_even_add_sum_sq_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    {j : ℕ} (hj : 1 ≤ j) :
    ‖iteratedDeriv (2 * j) f 0 / ((2 * j).factorial : ℂ)‖ +
        ∑ k ∈ Finset.range j, ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 +
        ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ^ 2 / (1 + ‖f 0‖) ≤
      1 := by
  classical
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ)
  have ha0_eq : a 0 = f 0 := by simp [a]
  have hf0_le : ‖f 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  rcases hf0_le.eq_or_lt with hf0_eq | hf0_lt
  · have hzero : ∀ {k : ℕ}, 1 ≤ k → a k = 0 := fun {k} hk ↦ by
      simp [a, iteratedDeriv_zero_of_mapsTo_norm_zero_eq_one hf hmaps hf0_eq hk]
    have hsum : ∑ k ∈ Finset.range j, ‖a k‖ ^ 2 = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj)]
      have hrest : ∑ k ∈ (Finset.range j).erase 0, ‖a k‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [hzero (Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hk).1)]
      rw [hrest, add_zero, ha0_eq, hf0_eq, one_pow]
    change ‖a (2 * j)‖ + ∑ k ∈ Finset.range j, ‖a k‖ ^ 2 + ‖a j‖ ^ 2 / (1 + ‖f 0‖) ≤ 1
    rw [hzero (by omega), hzero hj, hsum]
    norm_num
  have hden_pos : 0 < 1 - ‖a 0‖ ^ 2 := by rw [ha0_eq]; nlinarith [norm_nonneg (f 0)]
  have hdenC : ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hden_pos.ne'
  let Z : ℂ := a (2 * j) + a j ^ 2 * starRingEnd ℂ (a 0) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ)
  let u : ℂ := unitAlign (starRingEnd ℂ Z)
  have hu : ‖u‖ = 1 := norm_unitAlign _
  let w : Fin (2 * j + 1) → ℂ := evenPVWVec a u j
  have hpars := sum_norm_sq_toeplitzAdjoint_le hf hmaps (2 * j) w
  let c_j : Fin (2 * j + 1) := ⟨j, by omega⟩
  let s_gt : Finset (Fin (2 * j + 1)) := Finset.univ.filter fun r ↦ j + 1 ≤ (r : ℕ)
  have hsub : insert (0 : Fin (2 * j + 1)) (insert c_j s_gt) ⊆ Finset.univ := Finset.subset_univ _
  have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun r : Fin (2 * j + 1) ↦
      ‖∑ c ∈ Finset.Ici r, starRingEnd ℂ (a ((c : ℕ) - (r : ℕ))) * w c‖ ^ 2)
    hsub fun _ _ _ ↦ sq_nonneg _
  rw [Finset.sum_insert (fun h ↦ by
      rcases Finset.mem_insert.mp h with h0 | h0
      · have := congrArg Fin.val h0; dsimp [c_j] at this; omega
      · simp [s_gt] at h0),
    Finset.sum_insert (by simp [s_gt, c_j]),
    ici_zero_evenPVWVec a u hdenC hj, norm_sq_ici_cj_evenPVWVec a hu hdenC hj,
    sum_gt_evenPVWVec a u hj] at hle_sum
  have hsq_le : ‖u * (((∑ k ∈ Finset.range j, ‖a k‖ ^ 2) + ‖a j‖ ^ 2 / (1 - ‖a 0‖ ^ 2) : ℝ) : ℂ) +
      starRingEnd ℂ Z‖ ^ 2 ≤ 1 := by
    change ∑ r : Fin (2 * j + 1),
        ‖∑ c ∈ Finset.Ici r, starRingEnd ℂ (a ((c : ℕ) - (r : ℕ))) * w c‖ ^ 2 ≤
      ∑ c : Fin (2 * j + 1), ‖w c‖ ^ 2 at hpars
    linarith [sum_norm_sq_evenPVWVec a hu hj]
  have hS_nn : 0 ≤ (∑ k ∈ Finset.range j, ‖a k‖ ^ 2) + ‖a j‖ ^ 2 / (1 - ‖a 0‖ ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (div_nonneg (sq_nonneg _) hden_pos.le)
  rw [norm_unitAlign_smul_add _ hS_nn, Complex.norm_conj] at hsq_le
  have hlin_le : (∑ k ∈ Finset.range j, ‖a k‖ ^ 2) + ‖a j‖ ^ 2 / (1 - ‖a 0‖ ^ 2) + ‖Z‖ ≤ 1 := by
    nlinarith [norm_nonneg Z]
  have hrev_tri : ‖a (2 * j)‖ - ‖a j‖ ^ 2 * ‖a 0‖ / (1 - ‖a 0‖ ^ 2) ≤ ‖Z‖ := by
    have hnorm_sub : ‖a (2 * j)‖ - ‖a j ^ 2 * starRingEnd ℂ (a 0) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ)‖ ≤
        ‖Z‖ := by
      simpa only [Z, sub_neg_eq_add, norm_neg] using
        norm_sub_norm_le (a (2 * j))
          (-(a j ^ 2 * starRingEnd ℂ (a 0) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ)))
    have hterm_norm : ‖a j ^ 2 * starRingEnd ℂ (a 0) / ((1 - ‖a 0‖ ^ 2 : ℝ) : ℂ)‖ =
        ‖a j‖ ^ 2 * ‖a 0‖ / (1 - ‖a 0‖ ^ 2) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hden_pos.le]
    linarith
  have hfrac : ‖a j‖ ^ 2 / (1 - ‖a 0‖ ^ 2) - ‖a j‖ ^ 2 * ‖a 0‖ / (1 - ‖a 0‖ ^ 2) =
      ‖a j‖ ^ 2 / (1 + ‖f 0‖) := by
    rw [ha0_eq]
    have h1 : 1 - ‖f 0‖ ≠ 0 := by linarith
    have h2 : 1 + ‖f 0‖ ≠ 0 := by linarith [norm_nonneg (f 0)]
    rw [show 1 - ‖f 0‖ ^ 2 = (1 - ‖f 0‖) * (1 + ‖f 0‖) by ring]
    field_simp [h1, h2]
  change ‖a (2 * j)‖ + ∑ k ∈ Finset.range j, ‖a k‖ ^ 2 + ‖a j‖ ^ 2 / (1 + ‖f 0‖) ≤ 1
  linarith

/-- **Wiener's sharp coefficient inequality.**
If `f : ℂ → ℂ` is complex differentiable on `Metric.ball 0 1` and maps `Metric.ball 0 1` into
`Metric.closedBall 0 1`, then for every `1 ≤ n`,
`‖iteratedDeriv n f 0 / n!‖ ≤ 1 - ‖f 0‖^2`. -/
theorem norm_taylorCoeff_le_one_sub_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have hj : 1 ≤ j := by omega
    have h := norm_taylorCoeff_even_add_sum_sq_le_one hf hmaps hj
    have h0_mem : 0 ∈ Finset.range j := Finset.mem_range.mpr hj
    have h0_le : ‖f 0‖ ^ 2 ≤
        ∑ k ∈ Finset.range j, ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 := by
      simpa using Finset.single_le_sum (f := fun k ↦ ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) h0_mem
    have hdiv_nn : 0 ≤ ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ^ 2 / (1 + ‖f 0‖) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  · have h := norm_taylorCoeff_odd_add_sum_sq_le_one hf hmaps j
    have h0_mem : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
    have h0_le : ‖f 0‖ ^ 2 ≤
        ∑ k ∈ Finset.range (j + 1), ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 := by
      simpa using Finset.single_le_sum (f := fun k ↦ ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) h0_mem
    linarith

end PVWAndWiener

/-! ### Liu–Liu–Ponnusamy (`[LLP2021]`) Weighted Tail Inequality and Sharpness Witness -/

section LLP2021

private lemma norm_taylorCoeff_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    (n : ℕ) : ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  · exact (norm_taylorCoeff_le_one_sub_sq hf hmaps hn).trans (by nlinarith [sq_nonneg ‖f 0‖])

/-- For `f : ℂ → ℂ` holomorphic on `Metric.ball 0 1` with values in `Metric.closedBall 0 1` and
`0 ≤ r < 1`, the majorant series `∑' n, ‖iteratedDeriv n f 0 / n!‖ * r^n` is summable. -/
theorem summable_norm_taylorCoeff_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * r ^ n :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))
    (fun n ↦ mul_le_of_le_one_left (pow_nonneg hr0 n) (norm_taylorCoeff_le_one hf hmaps n))
    (summable_geometric_of_lt_one hr0 hr1)

/-- For `f : ℂ → ℂ` holomorphic on `Metric.ball 0 1` with values in `Metric.closedBall 0 1` and
`0 ≤ r < 1`, the weighted `ℓ^2` series `∑' n, ‖iteratedDeriv n f 0 / n!‖^2 * r^(2n)` is
summable. -/
theorem summable_norm_taylorCoeff_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n) := by
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))
    (fun n ↦ ?_)
    (summable_geometric_of_lt_one hr2_nn hr2_lt)
  rw [pow_mul]
  exact mul_le_of_le_one_left (pow_nonneg hr2_nn n)
    (pow_le_one₀ (norm_nonneg _) (norm_taylorCoeff_le_one hf hmaps n))

private noncomputable def llpWeight (c : ℝ) (m s : ℕ) : ℝ :=
  if m = 2 * s then 1 / (1 + c) else if 2 * s + 1 ≤ m then 1 else 0

private lemma llpWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (m s : ℕ) : 0 ≤ llpWeight c m s := by
  dsimp [llpWeight]
  split_ifs <;> positivity

private lemma llpWeight_eq_zero_of_lt {c : ℝ} (m s : ℕ) (h : m < 2 * s) :
    llpWeight c m s = 0 := by
  dsimp [llpWeight]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma sum_Icc_split_Icc {α : Type*} [AddCommMonoid α] (g : ℕ → α) {t k : ℕ} (htk : t ≤ k) :
    (∑ s ∈ Finset.Icc 1 t, g s) + ∑ s ∈ Finset.Icc (t + 1) k, g s = ∑ s ∈ Finset.Icc 1 k, g s := by
  have hdisj : Disjoint (Finset.Icc 1 t) (Finset.Icc (t + 1) k) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have := (Finset.mem_Icc.mp hs1).2
    have := (Finset.mem_Icc.mp hs2).1
    omega
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

private lemma zero_add_sum_Icc_eq_sum_range {α : Type*} [AddCommMonoid α] (g : ℕ → α) (k : ℕ) :
    g 0 + ∑ s ∈ Finset.Icc 1 k, g s = ∑ s ∈ Finset.range (k + 1), g s := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos k))]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
  omega

private lemma sum_range_llpWeight_eq_Icc (c : ℝ) {m t u : ℕ} (ht : t ≤ u) (hm : 2 * u + 1 ≤ m)
    (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (u - t), llpWeight c m (k + t + 1) * g (k + t + 1) =
      ∑ s ∈ Finset.Icc (t + 1) u, g s :=
  Finset.sum_bij (fun k _ ↦ k + t + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun _ _ _ _ heq ↦ by omega)
    (fun s hs ↦ ⟨s - t - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega),
      by have := Finset.mem_Icc.mp hs; omega⟩)
    (fun k hk ↦ by
      have hkt : k < u - t := Finset.mem_range.mp hk
      have hne : m ≠ 2 * (k + t + 1) := by omega
      have hge : 2 * (k + t + 1) + 1 ≤ m := by omega
      simp [llpWeight, hne, hge])

private lemma pointwise_llp_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    {N m : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) :
    let t : ℕ := (N - 1) / 2
    let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
    ‖a m‖ + (∑ s ∈ Finset.Icc 1 t, ‖a s‖ ^ 2) +
        (∑' k : ℕ, llpWeight ‖f 0‖ m (k + t + 1) * ‖a (k + t + 1)‖ ^ 2) ≤
      1 - ‖f 0‖ ^ 2 := by
  intro t a
  have ha0 : ‖a 0‖ ^ 2 = ‖f 0‖ ^ 2 := by simp [a]
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hj : 1 ≤ j := by omega
    have htj : t ≤ j - 1 := by dsimp [t]; omega
    have hfin : ∑' k : ℕ, llpWeight ‖f 0‖ (2 * j) (k + t + 1) * ‖a (k + t + 1)‖ ^ 2 =
        (∑ s ∈ Finset.Icc (t + 1) (j - 1), ‖a s‖ ^ 2) + ‖a j‖ ^ 2 / (1 + ‖f 0‖) := by
      have hsupp : ∀ k : ℕ, k ∉ Finset.range (j - t) →
          llpWeight ‖f 0‖ (2 * j) (k + t + 1) * ‖a (k + t + 1)‖ ^ 2 = 0 := fun k hk ↦ by
        have hkge : j - t ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hk)
        rw [llpWeight_eq_zero_of_lt (2 * j) (k + t + 1) (by omega), zero_mul]
      rw [tsum_eq_sum hsupp, show j - t = (j - 1 - t) + 1 by omega, Finset.sum_range_succ]
      have hlast : (j - 1 - t) + t + 1 = j := by omega
      have hlast_w : llpWeight ‖f 0‖ (2 * j) j = 1 / (1 + ‖f 0‖) := by simp [llpWeight]
      rw [hlast, hlast_w, one_div, mul_comm, div_eq_mul_inv, mul_comm (‖a j‖ ^ 2),
        sum_range_llpWeight_eq_Icc ‖f 0‖ htj (by omega) fun s ↦ ‖a s‖ ^ 2]
    have hIcc_split := sum_Icc_split_Icc (fun s ↦ ‖a s‖ ^ 2) htj
    have hrange := zero_add_sum_Icc_eq_sum_range (fun s ↦ ‖a s‖ ^ 2) (j - 1)
    rw [show j - 1 + 1 = j by omega] at hrange
    have hpvw := norm_taylorCoeff_even_add_sum_sq_le_one hf hmaps hj
    change ‖a (2 * j)‖ + ∑ s ∈ Finset.range j, ‖a s‖ ^ 2 + ‖a j‖ ^ 2 / (1 + ‖f 0‖) ≤ 1 at hpvw
    rw [hfin]
    linarith
  · have htj : t ≤ j := by dsimp [t]; omega
    have hfin : ∑' k : ℕ, llpWeight ‖f 0‖ (2 * j + 1) (k + t + 1) * ‖a (k + t + 1)‖ ^ 2 =
        ∑ s ∈ Finset.Icc (t + 1) j, ‖a s‖ ^ 2 := by
      have hsupp : ∀ k : ℕ, k ∉ Finset.range (j - t) →
          llpWeight ‖f 0‖ (2 * j + 1) (k + t + 1) * ‖a (k + t + 1)‖ ^ 2 = 0 := fun k hk ↦ by
        have hkge : j - t ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hk)
        rw [llpWeight_eq_zero_of_lt (2 * j + 1) (k + t + 1) (by omega), zero_mul]
      rw [tsum_eq_sum hsupp]
      exact sum_range_llpWeight_eq_Icc ‖f 0‖ htj (by omega) fun s ↦ ‖a s‖ ^ 2
    have hIcc_split := sum_Icc_split_Icc (fun s ↦ ‖a s‖ ^ 2) htj
    have hrange := zero_add_sum_Icc_eq_sum_range (fun s ↦ ‖a s‖ ^ 2) j
    have hpvw := norm_taylorCoeff_odd_add_sum_sq_le_one hf hmaps j
    change ‖a (2 * j + 1)‖ + ∑ s ∈ Finset.range (j + 1), ‖a s‖ ^ 2 ≤ 1 at hpvw
    rw [hfin]
    linarith

private lemma tsum_llpWeight_mul_pow {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {N s : ℕ} (hs : N ≤ 2 * s) :
    ∑' n : ℕ, llpWeight c (n + N) s * r ^ (n + N) =
      (1 / (1 + c) + r / (1 - r)) * r ^ (2 * s) := by
  let h : ℕ → ℝ := fun n ↦ llpWeight c (n + N) s * r ^ (n + N)
  let k₀ : ℕ := 2 * s + 1 - N
  have hsum_h : Summable h :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (llpWeight_nonneg hc (n + N) s) (pow_nonneg hr0 _))
      (fun n ↦ by
        have hw1 : llpWeight c (n + N) s ≤ 1 := by
          dsimp [llpWeight]
          split_ifs
          · exact div_le_one_of_le₀ (by linarith) (by linarith)
          · exact le_rfl
          · exact zero_le_one
        change llpWeight c (n + N) s * r ^ (n + N) ≤ r ^ (n + N)
        exact mul_le_of_le_one_left (pow_nonneg hr0 _) hw1)
      ((summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective N))
  rw [← hsum_h.sum_add_tsum_nat_add k₀]
  have hfin : ∑ n ∈ Finset.range k₀, h n = 1 / (1 + c) * r ^ (2 * s) := by
    have hmem : 2 * s - N ∈ Finset.range k₀ := Finset.mem_range.mpr (by dsimp [k₀]; omega)
    rw [Finset.sum_eq_single (2 * s - N)]
    · have hadd : 2 * s - N + N = 2 * s := Nat.sub_add_cancel hs
      simp [h, hadd, llpWeight]
    · intro n hn hne
      have hlt : n < 2 * s - N := by
        have := Finset.mem_range.mp hn
        dsimp [k₀] at this
        omega
      simp [h, llpWeight_eq_zero_of_lt (n + N) s (by omega)]
    · intro hnot
      exact absurd hmem hnot
  have htail : ∑' n : ℕ, h (n + k₀) = (r / (1 - r)) * r ^ (2 * s) := by
    have hfun : (fun n : ℕ ↦ h (n + k₀)) = fun n : ℕ ↦ (r ^ (2 * s) * r) * r ^ n := by
      ext n
      have hadd : n + k₀ + N = 2 * s + 1 + n := by dsimp [k₀]; omega
      have hge : 2 * s + 1 ≤ n + k₀ + N := by omega
      have hne : n + k₀ + N ≠ 2 * s := by omega
      dsimp only [h, llpWeight]
      rw [ite_eq_right hne, ite_eq_left hge, one_mul, hadd, pow_add, pow_add, pow_one]
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    ring
  rw [hfin, htail]
  ring

/-- **Liu–Liu–Ponnusamy (`[LLP2021]`) weighted tail inequality.**
For `f : ℂ → ℂ` holomorphic on `Metric.ball 0 1` with values in `Metric.closedBall 0 1`,
`1 ≤ N`, `0 ≤ r < 1`, and `t = (N - 1) / 2`,
`(∑' n, ‖a_{n+N}‖ * r^{n+N}) + (if t = 0 then 0 else 1) * (∑_{n=1}^t ‖a_n‖^2) * (r^N / (1 - r))`
`+ (1 / (1 + ‖f 0‖) + r / (1 - r)) * (∑' n, ‖a_{n+t+1}‖^2 * r^{2(n+t+1)})`
`≤ (1 - ‖f 0‖^2) * (r^N / (1 - r))`. -/
theorem tsum_norm_taylorCoeff_mul_pow_add_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (closedBall 0 1))
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ‖iteratedDeriv (n + N) f 0 / ((n + N).factorial : ℂ)‖ * r ^ (n + N)) +
        (if (N - 1) / 2 = 0 then (0 : ℝ) else 1) *
          (∑ n ∈ Finset.Icc 1 ((N - 1) / 2),
            ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2) *
          (r ^ N / (1 - r)) +
        (1 / (1 + ‖f 0‖) + r / (1 - r)) *
          (∑' n : ℕ,
            ‖iteratedDeriv (n + (N - 1) / 2 + 1) f 0 /
              ((n + (N - 1) / 2 + 1).factorial : ℂ)‖ ^ 2 *
              r ^ (2 * (n + (N - 1) / 2 + 1))) ≤
      (1 - ‖f 0‖ ^ 2) * (r ^ N / (1 - r)) := by
  let t : ℕ := (N - 1) / 2
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
  change (∑' n : ℕ, ‖a (n + N)‖ * r ^ (n + N)) +
      (if t = 0 then (0 : ℝ) else 1) * (∑ n ∈ Finset.Icc 1 t, ‖a n‖ ^ 2) * (r ^ N / (1 - r)) +
      (1 / (1 + ‖f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖a (n + t + 1)‖ ^ 2 * r ^ (2 * (n + t + 1))) ≤
    (1 - ‖f 0‖ ^ 2) * (r ^ N / (1 - r))
  let A : ℕ → ℝ := fun n ↦ ‖a (n + N)‖ * r ^ (n + N)
  let B : ℕ → ℝ := fun n ↦ (∑ s ∈ Finset.Icc 1 t, ‖a s‖ ^ 2) * r ^ (n + N)
  let g : ℕ → ℕ → ℝ := fun n k ↦
    llpWeight ‖f 0‖ (n + N) (k + t + 1) * ‖a (k + t + 1)‖ ^ 2 * r ^ (n + N)
  let C : ℕ → ℝ := fun n ↦ ∑' k : ℕ, g n k
  let D : ℕ → ℝ := fun n ↦ (1 - ‖f 0‖ ^ 2) * r ^ (n + N)
  have hg_nn : ∀ n k : ℕ, 0 ≤ g n k := fun n k ↦
    mul_nonneg (mul_nonneg (llpWeight_nonneg (norm_nonneg _) _ _) (sq_nonneg _))
      (pow_nonneg hr0 _)
  have hpt : ∀ n : ℕ, A n + B n + C n ≤ D n := fun n ↦ by
    have hpt0 := pointwise_llp_bound hf hmaps hN (Nat.le_add_left N n)
    have hC_eq : C n =
        (∑' k : ℕ, llpWeight ‖f 0‖ (n + N) (k + t + 1) * ‖a (k + t + 1)‖ ^ 2) * r ^ (n + N) := by
      dsimp [C, g]
      rw [← tsum_mul_right]
    rw [hC_eq]
    dsimp [A, B, D]
    have hmul := mul_le_mul_of_nonneg_right hpt0 (pow_nonneg hr0 (n + N))
    linarith
  have hgeom_N : Summable fun n : ℕ ↦ r ^ (n + N) := by
    have hfun : (fun n : ℕ ↦ r ^ (n + N)) = fun n : ℕ ↦ r ^ N * r ^ n := funext fun n ↦ by
      rw [pow_add, mul_comm]
    rw [hfun]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hgeom_tsum : ∑' n : ℕ, r ^ (n + N) = r ^ N / (1 - r) := by
    have hfun : (fun n : ℕ ↦ r ^ (n + N)) = fun n : ℕ ↦ r ^ N * r ^ n := funext fun n ↦ by
      rw [pow_add, mul_comm]
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hA_sum : Summable A :=
    (summable_norm_taylorCoeff_mul_pow hf hmaps hr0 hr1).comp_injective (add_left_injective N)
  have hB_sum : Summable B := hgeom_N.mul_left _
  have hD_sum : Summable D := hgeom_N.mul_left _
  have hC_sum : Summable C :=
    Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg (hg_nn n)) (fun n ↦ by
      have hA_nn : 0 ≤ A n := mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
      have hB_nn : 0 ≤ B n :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (pow_nonneg hr0 _)
      linarith [hpt n]) hD_sum
  have hsum_le : (∑' n : ℕ, A n) + (∑' n : ℕ, B n) + (∑' n : ℕ, C n) ≤ ∑' n : ℕ, D n := by
    rw [← hA_sum.tsum_add hB_sum, ← (hA_sum.add hB_sum).tsum_add hC_sum]
    exact Summable.tsum_le_tsum hpt ((hA_sum.add hB_sum).add hC_sum) hD_sum
  have hB_eq : ∑' n : ℕ, B n =
      (if t = 0 then (0 : ℝ) else 1) * (∑ n ∈ Finset.Icc 1 t, ‖a n‖ ^ 2) *
        (r ^ N / (1 - r)) := by
    dsimp [B]
    rw [tsum_mul_left, hgeom_tsum]
    by_cases ht0 : t = 0 <;> simp [ht0]
  have hD_eq : ∑' n : ℕ, D n = (1 - ‖f 0‖ ^ 2) * (r ^ N / (1 - r)) := by
    dsimp [D]
    rw [tsum_mul_left, hgeom_tsum]
  have hg_row : ∀ n : ℕ, Summable (g n) := fun n ↦
    summable_of_ne_finset_zero (s := Finset.range (n + N)) fun k hk ↦ by
      have hkge : n + N ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hk)
      dsimp [g]
      rw [llpWeight_eq_zero_of_lt (n + N) (k + t + 1) (by omega), zero_mul, zero_mul]
  have hg_prod : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg fun p ↦ hg_nn p.1 p.2).mpr ⟨hg_row, hC_sum⟩
  have hC_eq : ∑' n : ℕ, C n = (1 / (1 + ‖f 0‖) + r / (1 - r)) *
      ∑' k : ℕ, ‖a (k + t + 1)‖ ^ 2 * r ^ (2 * (k + t + 1)) := by
    dsimp [C]
    rw [← hg_prod.tsum_comm]
    have hcol : ∀ k : ℕ, ∑' n : ℕ, g n k =
        (1 / (1 + ‖f 0‖) + r / (1 - r)) *
          (‖a (k + t + 1)‖ ^ 2 * r ^ (2 * (k + t + 1))) := fun k ↦ by
      have hfun : (fun n : ℕ ↦ g n k) = fun n : ℕ ↦
          ‖a (k + t + 1)‖ ^ 2 * (llpWeight ‖f 0‖ (n + N) (k + t + 1) * r ^ (n + N)) := by
        ext n; dsimp [g]; ring
      rw [hfun, tsum_mul_left, tsum_llpWeight_mul_pow (norm_nonneg _) hr0 hr1 (by dsimp [t]; omega)]
      ring
    simp_rw [hcol, tsum_mul_left]
  rw [hB_eq, hC_eq, hD_eq] at hsum_le
  exact hsum_le

private lemma moebius_hasFPowerSeriesOnBall {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    let f : ℂ → ℂ := fun z ↦ ((b : ℂ) + z) / (1 + (b : ℂ) * z)
    let c : ℕ → ℂ := fun n ↦
      if n = 0 then (b : ℂ) else (1 - (b : ℂ) ^ 2) * (-(b : ℂ)) ^ (n - 1)
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 (1 : ℝ≥0) := by
  intro f c
  have hc_norm : ∀ n : ℕ, ‖c n‖ ≤ 1 := fun n ↦ by
    cases n with
    | zero =>
      simp only [c, ite_true, Complex.norm_real, Real.norm_of_nonneg hb0]
      exact hb1.le
    | succ k =>
      simp only [c, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, norm_mul, norm_pow,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg hb0]
      have h1b : ‖1 - (b : ℂ) ^ 2‖ = 1 - b ^ 2 := by
        rw [show (1 - (b : ℂ) ^ 2) = ((1 - b ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
      rw [h1b]
      calc (1 - b ^ 2) * b ^ k ≤ 1 * 1 :=
          mul_le_mul (by nlinarith [sq_nonneg b]) (pow_le_one₀ hb0 hb1.le)
            (pow_nonneg hb0 k) zero_le_one
        _ = 1 := one_mul 1
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_, by simp, fun {y} hy ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < 1 := by exact_mod_cast hr'
    refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one r'.val_nonneg hr'_lt)
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact mul_le_of_le_one_left (pow_nonneg r'.val_nonneg n) (hc_norm n)
  · rw [Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    have hby_lt : ‖-(b : ℂ) * y‖ < 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hb0]
      nlinarith [norm_nonneg y]
    have hden_ne : 1 + (b : ℂ) * y ≠ 0 := by
      rw [show 1 + (b : ℂ) * y = 1 - (-(b : ℂ) * y) by ring]
      exact (isUnit_one_sub_of_norm_lt_one hby_lt).ne_zero
    have hgeom := (hasSum_geometric_of_norm_lt_one hby_lt).mul_left ((1 - (b : ℂ) ^ 2) * y)
    have hsum_val : (1 - (b : ℂ) ^ 2) * y * (1 - (-(b : ℂ) * y))⁻¹ = f (0 + y) - (b : ℂ) := by
      dsimp only [f]
      rw [zero_add, show 1 - (-(b : ℂ) * y) = 1 + (b : ℂ) * y by ring]
      field_simp [hden_ne]
      ring
    rw [hsum_val] at hgeom
    refine (hasSum_nat_add_iff' 1).mp ?_
    have hfirst : ∑ i ∈ Finset.range 1, FormalMultilinearSeries.ofScalars ℂ c i (fun _ ↦ y) =
        (b : ℂ) := by
      simp [c]
    rw [hfirst]
    refine hgeom.congr_fun fun k ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    rw [mul_pow, pow_succ]
    ring

/-- **Sharpness witness for Liu–Liu–Ponnusamy (`[LLP2021]`):**
for `0 ≤ b < 1`, `N = 1`, and `0 ≤ r < 1`, the Möbius disc automorphism
`f z = (b + z) / (1 + b * z)` attains equality in `Complex.tsum_norm_taylorCoeff_mul_pow_add_le`. -/
theorem tsum_norm_taylorCoeff_moebius_eq {b r : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let f : ℂ → ℂ := fun z ↦ ((b : ℂ) + z) / (1 + (b : ℂ) * z)
    (∑' n : ℕ, ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1)) +
        (1 / (1 + ‖f 0‖) + r / (1 - r)) *
          (∑' n : ℕ,
            ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ ^ 2 * r ^ (2 * (n + 1))) =
      (1 - ‖f 0‖ ^ 2) * (r / (1 - r)) := by
  intro f
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then (b : ℂ) else (1 - (b : ℂ) ^ 2) * (-(b : ℂ)) ^ (n - 1)
  have hfps := moebius_hasFPowerSeriesOnBall hb0 hb1
  change HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 (1 : ℝ≥0) at hfps
  have hcoeff : ∀ n : ℕ, ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ =
      (1 - b ^ 2) * b ^ n := fun n ↦ by
    have hfac := hfps.factorial_smul (1 : ℂ) (n + 1)
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have heq : iteratedDeriv (n + 1) f 0 / (((n + 1).factorial : ℕ) : ℂ) = c (n + 1) := by
      rw [← hfac, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))]
    rw [heq]
    dsimp only [c]
    rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, norm_mul, norm_pow, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hb0,
      show (1 - (b : ℂ) ^ 2) = ((1 - b ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  have hf0 : ‖f 0‖ = b := by
    simp [f, Complex.norm_real, Real.norm_of_nonneg hb0]
  have hbr_nn : 0 ≤ b * r := mul_nonneg hb0 hr0
  have hbr_lt : b * r < 1 := by nlinarith
  have hsum1 : ∑' n : ℕ, ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1) =
      (1 - b ^ 2) * r / (1 - b * r) := by
    have hfun : (fun n : ℕ ↦ ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1)) =
        fun n : ℕ ↦ ((1 - b ^ 2) * r) * (b * r) ^ n := funext fun n ↦ by
      rw [hcoeff n, pow_succ, mul_pow]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hbr_nn hbr_lt, div_eq_mul_inv]
  have hsum2 : ∑' n : ℕ,
      ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ ^ 2 * r ^ (2 * (n + 1)) =
      (1 - b ^ 2) ^ 2 * r ^ 2 / (1 - b ^ 2 * r ^ 2) := by
    have hfun : (fun n : ℕ ↦
        ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ ^ 2 * r ^ (2 * (n + 1))) =
        fun n : ℕ ↦ ((1 - b ^ 2) ^ 2 * r ^ 2) * (b ^ 2 * r ^ 2) ^ n := funext fun n ↦ by
      rw [hcoeff n, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, mul_pow, mul_pow,
        ← pow_mul b 2 n, ← pow_mul r 2 n, mul_comm 2 n]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg (sq_nonneg b) (sq_nonneg r))
      (by nlinarith [sq_nonneg b, sq_nonneg r]), div_eq_mul_inv]
  rw [hsum1, hsum2, hf0]
  have h1r : 1 - r ≠ 0 := by linarith
  have h1b : 1 + b ≠ 0 := by linarith
  have h1br : 1 - b * r ≠ 0 := by linarith
  have h1b2r2 : 1 - b ^ 2 * r ^ 2 ≠ 0 := by nlinarith [sq_nonneg b, sq_nonneg r]
  field_simp [h1r, h1b, h1br, h1b2r2]
  ring

end LLP2021

end Complex

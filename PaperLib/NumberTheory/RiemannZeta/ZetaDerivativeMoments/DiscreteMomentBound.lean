/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.BivDirichletPoly
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.KirilaSteinhaus
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PrimeSquareCutoff
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.SteinhausMoments
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.WeakMomentBound
import PaperLib.NumberTheory.ZetaDerivativeMoments.ZeroMeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kirila's Sharp Upper Bound for Discrete Zeta Derivative Moments

Assuming the Riemann hypothesis, this module proves Kirila's sharp upper bound
`zetaDerivMoment k T ≤ C * (Real.log T) ^ (k * (k + 2))` for all `k > 0` by combining:
1. the conditional dyadic pointwise bound (`PrimeSquareCutoff.kirila_pointwise_deriv_bound`),
2. the exceptional-zero bound (`WeakMomentBound.exceptional_zero_moment_bound`),
3. Harper–Kirila multi-scale truncated exponential approximation (`KirilaBlocks`,
   `BivDirichletPoly`, `KirilaSteinhaus`), and
4. the conditional bivariate zero mean-value inequality
   (`ZeroMeanValue.sum_Ioc_norm_bivariateDirichletPoly_sq_le`).

## Main declarations

* `PaperLib.ZetaDerivativeMoments.kirila_zetaDerivMoment_upper_bound_proof`:
  proving Kirila's sharp conditional upper bound
  `zetaDerivMoment k T ≤ C * (Real.log T) ^ (k * (k + 2))` for all `k > 0`.

*:

 (`kirila_zetaDerivMoment_upper_bound_proof`).
* S. Kirila (2020), *An upper bound for discrete moments of the derivative of the Riemann
  zeta-function*, *Mathematika* 66(2), 475–497, Theorem 1.1 and Section 5.

## References

* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Real
open RiemannZeta.DerivativeMoments
open scoped ArithmeticFunction

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 3: Dyadic Moment Bound and Kirila's Main Theorem -/

private lemma exists_kirila_param_M {k C₁ : ℝ} (hk : 0 < k) :
    ∃ M : ℕ, 4 ≤ M ∧
      4 ≤ 8 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) ∧
      2 * (8 * k + 1) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 4 : ℝ) ≤ 1 / 20 ∧
      (1 / 4 : ℝ) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 2 : ℝ) ≤
        Real.exp (-(1600 * (k * C₁ + 1))) := by
  set B₁ : ℝ := 20 * (1 / (2 * k) + 1) ^ 2
  set B₂ : ℝ := 20 * (40 * (8 * k + 1)) ^ 4
  set B₃ : ℝ := 2 * Real.exp (3200 * (k * C₁ + 1))
  set B_M : ℝ := max (max B₁ B₂) B₃
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt B_M
  set M : ℕ := max 4 M₀
  have hM4 : 4 ≤ M := le_max_left 4 M₀
  have h10M_ge : B_M ≤ (10 : ℝ) ^ M := by
    have hpow : (M : ℝ) ≤ (10 : ℝ) ^ M := by
      calc (M : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.lt_two_pow_self).le
        _ = (2 : ℝ) ^ M := by push_cast; rfl
        _ ≤ (10 : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
    have hM0_le : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right 4 M₀)
    linarith
  have h10z_eq : (10 : ℝ) ^ (-(M : ℤ)) = ((10 : ℝ) ^ M)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hM_r : 4 ≤ 8 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by
    have hB1 : B₁ ≤ (10 : ℝ) ^ M :=
      ((le_max_left B₁ B₂).trans (le_max_left _ B₃)).trans h10M_ge
    set u : ℝ := 1 / (2 * k) + 1
    have hu1 : 1 ≤ u := by dsimp only [u]; linarith [show (0 : ℝ) < 1 / (2 * k) by positivity]
    have hinv_le : 20 * (10 : ℝ) ^ (-(M : ℤ)) ≤ (u ^ 2)⁻¹ := by
      rw [h10z_eq, le_inv_comm₀ (by positivity) (by positivity)]
      have : (20 * ((10 : ℝ) ^ M)⁻¹)⁻¹ = (10 : ℝ) ^ M / 20 := by field_simp
      rw [this, le_div_iff₀ (by norm_num)]; linarith [hB1]
    have hrpow : u ^ (3 / 2 : ℝ) ≤ (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by
      have h1 :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hinv_le (by norm_num : -(3 / 4 : ℝ) ≤ 0)
      have h2 : ((u ^ 2)⁻¹) ^ (-(3 / 4 : ℝ)) = u ^ (3 / 2 : ℝ) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
          ← Real.rpow_natCast u 2, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hu_le : 1 / (2 * k) ≤ u ^ (3 / 2 : ℝ) := by
      calc 1 / (2 * k) ≤ u := by dsimp only [u]; linarith
        _ = u ^ (1 : ℝ) := (Real.rpow_one u).symm
        _ ≤ u ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left (hu_le.trans hrpow) (by positivity : 0 ≤ 8 * k)
    have h4 : 8 * k * (1 / (2 * k)) = 4 := by field_simp [hk.ne']; ring
    linarith
  have hM_deg : 2 * (8 * k + 1) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 4 : ℝ) ≤ 1 / 20 := by
    have hB2 : B₂ ≤ (10 : ℝ) ^ M :=
      ((le_max_right B₁ B₂).trans (le_max_left _ B₃)).trans h10M_ge
    set v : ℝ := 40 * (8 * k + 1)
    have hv_pos : 0 < v := by positivity
    have hle : 20 * (10 : ℝ) ^ (-(M : ℤ)) ≤ (1 / v) ^ (4 : ℕ) := by
      rw [h10z_eq, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h1 : 20 * v ^ 4 ≤ (10 : ℝ) ^ M := hB2
      calc (20 : ℝ) = (20 * v ^ 4) * (v ^ 4)⁻¹ := by field_simp
        _ ≤ (10 : ℝ) ^ M * (v ^ 4)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (v ^ 4)⁻¹ * (10 : ℝ) ^ M := mul_comm _ _
    have hq : (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 4 : ℝ) ≤ 1 / v := by
      calc (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 4 : ℝ)
          ≤ ((1 / v) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = 1 / v := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * (8 * k + 1))
    have heq : 2 * (8 * k + 1) * (1 / v) = 1 / 20 := by
      dsimp only [v]; field_simp [(by positivity : 8 * k + 1 ≠ 0)]; ring
    linarith
  have hM_dec : (1 / 4 : ℝ) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 2 : ℝ) ≤
      Real.exp (-(1600 * (k * C₁ + 1))) := by
    have hB3 : B₃ ≤ (10 : ℝ) ^ M := (le_max_right _ B₃).trans h10M_ge
    have hle : 20 * (10 : ℝ) ^ (-(M : ℤ)) ≤ (4 * Real.exp (-(1600 * (k * C₁ + 1)))) ^ (2 : ℕ) := by
      have hsq : (4 * Real.exp (-(1600 * (k * C₁ + 1)))) ^ (2 : ℕ) =
          16 * Real.exp (-(3200 * (k * C₁ + 1))) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; norm_num; ring_nf
      rw [hsq, h10z_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h1 : 20 ≤ 16 * (Real.exp (-(3200 * (k * C₁ + 1))) *
          (2 * Real.exp (3200 * (k * C₁ + 1)))) := by
        rw [show Real.exp (-(3200 * (k * C₁ + 1))) * (2 * Real.exp (3200 * (k * C₁ + 1))) = 2 by
          rw [mul_comm (2 : ℝ), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            one_mul]]
        norm_num
      have h2 : 16 * (Real.exp (-(3200 * (k * C₁ + 1))) * (2 * Real.exp (3200 * (k * C₁ + 1)))) ≤
          16 * Real.exp (-(3200 * (k * C₁ + 1))) * (10 : ℝ) ^ M := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB3 (Real.exp_nonneg _)) (by norm_num)
      exact h1.trans h2
    have hq : (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 2 : ℝ) ≤
        4 * Real.exp (-(1600 * (k * C₁ + 1))) := by
      calc (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 2 : ℝ)
          ≤ ((4 * Real.exp (-(1600 * (k * C₁ + 1)))) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = 4 * Real.exp (-(1600 * (k * C₁ + 1))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  exact ⟨M, hM4, hM_r, hM_deg, hM_dec⟩

private lemma sum_Ico_sub_mul_exp_neg_inv_kirilaAlpha_le {M : ℕ} {T : ℝ}
    (hM1 : 1 ≤ M) (hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hT_exp1 : Real.exp 1 < T) :
    ∑ j ∈ Finset.Ico 1 (kirilaJ M T),
      ((kirilaJ M T - j : ℕ) : ℝ) * Real.exp (-(1 / kirilaAlpha j T)) ≤ 2 := by
  set J : ℕ := kirilaJ M T
  have h10z_eq : (10 : ℝ) ^ (-(M : ℤ)) = ((10 : ℝ) ^ M)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hterm : ∀ j ∈ Finset.Ico 1 J,
      ((J - j : ℕ) : ℝ) * Real.exp (-(1 / kirilaAlpha j T)) ≤ (1 / 2 : ℝ) ^ (J - j) := by
    intro j hj
    obtain ⟨hj1, hj_lt⟩ := Finset.mem_Ico.mp hj
    set d : ℕ := J - j
    have hd1 : 1 ≤ d := by omega
    have hαj_pos : 0 < kirilaAlpha j T := kirilaAlpha_pos hj1 hT_exp1
    have hα_rel : kirilaAlpha j T * (20 : ℝ) ^ (d - 1) = kirilaAlpha (J - 1) T := by
      rw [kirilaAlpha_of_pos hj1 T, kirilaAlpha_of_pos (by omega : 1 ≤ J - 1) T]
      have hpow : (20 : ℝ) ^ (J - 1 - 1) = (20 : ℝ) ^ (j - 1) * (20 : ℝ) ^ (d - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
    have hαJ1_le : kirilaAlpha (J - 1) T ≤ 1 / 10 := by
      have h1 := kirilaAlpha_le hT_M (by omega : J - 1 < J)
      have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 10 := by
        rw [h10z_eq, one_div]
        exact inv_anti₀ (by norm_num)
          (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM1))
      exact h1.trans h10
    have hαj_le : kirilaAlpha j T ≤ 1 / (2 * (d : ℝ)) := by
      have hd_pow : (d : ℝ) ≤ 5 * (20 : ℝ) ^ (d - 1) := by
        have hnat : d ≤ 2 ^ (d - 1) * 2 := by
          have := Nat.lt_two_pow_self (n := d - 1)
          omega
        calc (d : ℝ) ≤ ((2 ^ (d - 1) * 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          _ = 2 * (2 : ℝ) ^ (d - 1) := by push_cast; ring
          _ ≤ 5 * (20 : ℝ) ^ (d - 1) :=
              mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
                (by positivity) (by norm_num)
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * (d : ℝ) * kirilaAlpha j T ≤ 10 * ((20 : ℝ) ^ (d - 1) * kirilaAlpha j T) := by
        nlinarith [hd_pow, hαj_pos]
      rw [mul_comm ((20 : ℝ) ^ (d - 1))] at h1
      rw [hα_rel] at h1
      linarith
    have hinv_ge : 2 * (d : ℝ) ≤ 1 / kirilaAlpha j T := by
      rw [le_div_iff₀ hαj_pos]
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hαj_le
      linarith
    have hd_exp : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
    have hinv_e : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
    calc (d : ℝ) * Real.exp (-(1 / kirilaAlpha j T))
        ≤ Real.exp (d : ℝ) * Real.exp (-(2 * (d : ℝ))) :=
          mul_le_mul hd_exp (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
            (Real.exp_nonneg _)
      _ = Real.exp (-(d : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ = (Real.exp (-1 : ℝ)) ^ d := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_nonneg _) hinv_e d
  have hbij : ∑ j ∈ Finset.Ico 1 J, (1 / 2 : ℝ) ^ (J - j) =
      ∑ m ∈ Finset.range (J - 1), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    refine Finset.sum_bij (fun j _ ↦ J - j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj₁; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj₂; omega)
      (fun m hm ↦ ⟨J - m - 1, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hm; omega,
        by have := Finset.mem_range.mp hm; omega⟩, by have := Finset.mem_range.mp hm; omega⟩)
      (fun j hj ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj
        have hsub : J - j = (J - j - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ'])
  calc _ ≤ ∑ j ∈ Finset.Ico 1 J, (1 / 2 : ℝ) ^ (J - j) := Finset.sum_le_sum hterm
    _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.range (J - 1), (1 / 2 : ℝ) ^ m := by
        rw [hbij, Finset.mul_sum]
    _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ (J - 1) := by positivity
        linarith [show (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (J - 1) - 1) / (1 / 2 - 1)) =
          1 - (1 / 2 : ℝ) ^ (J - 1) by ring]

private lemma T_bounds_of_mert {T : ℝ}
    (hT_mert :
      Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T) :
    Real.exp (Real.exp 25) ≤ T ∧ Real.exp 25 ≤ T ∧ 1 < T ∧ Real.exp 1 < T ∧
      2 ≤ T ∧ 0 < T ∧ 25 ≤ Real.log T ∧ 0 < Real.log T := by
  have hT_25 : Real.exp (Real.exp 25) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ((by norm_num : (25 : ℝ) ≤ 600).trans
      (le_max_left _ _)))).trans hT_mert
  have hT_e25 : Real.exp 25 ≤ T :=
    (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (25 : ℝ)])).trans hT_25
  have hT_gt1 : 1 < T := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (25 : ℝ)]) hT_e25
  have hT_exp1 : Real.exp 1 < T :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 25)) hT_e25
  have hT_ge2 : 2 ≤ T := by linarith [Real.add_one_le_exp (25 : ℝ)]
  have hT_pos : 0 < T := by linarith
  have hlogT_ge : 25 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 25) hT_e25
  exact ⟨hT_25, hT_e25, hT_gt1, hT_exp1, hT_ge2, hT_pos, hlogT_ge, by linarith⟩

private lemma dyadic_tail_step_bound {k C₁ C₂ C_mv C_bl1 T : ℝ} {M j : ℕ}
    {S_diff : Finset ℂ} {r : ℕ → ℕ}
    (hk : 0 < k) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC_mv : 0 < C_mv) (hC_bl1 : 0 < C_bl1)
    (hM4 : 4 ≤ M) (hj1 : 1 ≤ j) (hj_lt : j < kirilaJ M T)
    (hT_mert : Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T)
    (hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hM_dec : (1 / 4 : ℝ) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 2 : ℝ) ≤
      Real.exp (-(1600 * (k * C₁ + 1))))
    (hbl1 : ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime) → ∀ {a b : ℕ → ℝ},
      (∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 1 / Real.sqrt p) →
      (∀ p ∈ P, 0 ≤ b p ∧ b p ≤ 1 / (2 * (p : ℝ))) →
      ∫ x : ℕ → Circle,
        Real.exp (2 * k * ∑ p ∈ P,
          (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
            b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))
        ∂TauCeti.haarProb (ℕ → Circle) ≤
      C_bl1 * Real.exp (((2 * k) ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2))
    (hmv : ∀ {U' V' : ℕ} (d : ℕ → ℕ → ℂ), 1 ≤ U' → 1 ≤ V' →
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖bivEval U' V' d ρ.im‖ ^ 2 ≤
        (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
            RiemannZeta.PairCorrelation.zeroCount T +
          C_mv * (T * Real.log (U' * V' + 2) + (U' : ℝ) ^ 2 * (V' : ℝ) ^ 2 * (Real.log T) ^ 2)) *
          ∫ x : ℕ → Circle, ‖bivSteinhaus U' V' d x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle))
    (hU_j : ((∏ l ∈ Finset.Icc 1 j, ⌊T ^ kirilaAlpha l T⌋₊ ^ r l : ℕ) : ℝ) ≤ T ^ (1 / 20 : ℝ))
    (hsub : S_diff ⊆ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
      RiemannZeta.PairCorrelation.zetaZerosIoc T)
    (hpt_S : ∀ ρ ∈ S_diff, ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
      C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ / kirilaAlpha j T) * Real.exp 4 *
        (∏ l ∈ Finset.Icc 1 j,
          truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ 2)
    (hlarge : ∀ ρ ∈ S_diff, ∃ q ∈ Finset.Icc (j + 1) (kirilaJ M T),
      kirilaAlpha (j + 1) T ^ (-(3 / 4 : ℝ)) <
        |kirilaDirichletSum (Real.log T) (j + 1) q T ρ.im|) :
    ∑ ρ ∈ S_diff,
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
      (C₂ ^ k * Real.exp 4 * (2 * Real.exp 1) * (12 + 2 * C_mv) *
        (C_bl1 * Real.exp (k ^ 2 * (|EulerProduct.meisselMertensConstant| + 2))) *
        T * (Real.log T) ^ (k ^ 2 + 2 * k + 1)) *
        (((kirilaJ M T - j : ℕ) : ℝ) * Real.exp (-(1 / kirilaAlpha j T))) := by
  set J : ℕ := kirilaJ M T
  set Z := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
    RiemannZeta.PairCorrelation.zetaZerosIoc T
  set C_mom : ℝ := C_bl1 * Real.exp (k ^ 2 * (|EulerProduct.meisselMertensConstant| + 2))
  have hM1 : 1 ≤ M := by omega
  have h10z_eq : (10 : ℝ) ^ (-(M : ℤ)) = ((10 : ℝ) ^ M)⁻¹ := by rw [zpow_neg, zpow_natCast]
  obtain ⟨_, hT_e25, hT_gt1, hT_exp1, _, hT_pos, _, hlogT_pos⟩ := T_bounds_of_mert hT_mert
  have hj_succ_le : j + 1 ≤ J := hj_lt
  have hαj_pos : 0 < kirilaAlpha j T := kirilaAlpha_pos hj1 hT_exp1
  have hαj1_pos : 0 < kirilaAlpha (j + 1) T := kirilaAlpha_pos (by omega) hT_exp1
  have hαj1_eq : kirilaAlpha (j + 1) T = 20 * kirilaAlpha j T := kirilaAlpha_succ hj1 T
  have hαj1_le : kirilaAlpha (j + 1) T ≤ 20 * (10 : ℝ) ^ (-(M : ℤ)) :=
    kirilaAlpha_le_twenty_mul hT_M hj_succ_le
  set s : ℕ := ⌊1 / (40 * kirilaAlpha (j + 1) T)⌋₊
  have hx_ge2 : 2 ≤ 1 / (40 * kirilaAlpha (j + 1) T) := by
    rw [le_div_iff₀ (by positivity)]
    have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 10000 := by
      rw [h10z_eq, one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM4))
    linarith
  have hs1 : 1 ≤ s := Nat.le_floor (by push_cast; linarith)
  have hs_le : (s : ℝ) ≤ 1 / (40 * kirilaAlpha (j + 1) T) := Nat.floor_le (by positivity)
  have hs_ge : 1 / (80 * kirilaAlpha (j + 1) T) ≤ (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (40 * kirilaAlpha (j + 1) T))
    have : 1 / (80 * kirilaAlpha (j + 1) T) = (1 / (40 * kirilaAlpha (j + 1) T)) / 2 := by ring
    linarith
  have hs_ge_j : 1 / (1600 * kirilaAlpha j T) ≤ (s : ℝ) := by
    rw [hαj1_eq] at hs_ge
    have : 80 * (20 * kirilaAlpha j T) = 1600 * kirilaAlpha j T := by ring
    rwa [this] at hs_ge
  let P_f : ℝ → ℝ := fun t ↦
    ∏ l ∈ Finset.Icc 1 j, truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T t)
  let P_F : (ℕ → Circle) → ℝ := fun x ↦
    ∏ l ∈ Finset.Icc 1 j, truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l j T x)
  have hpt_sdiff : ∀ ρ ∈ S_diff,
      (P_f ρ.im) ^ 2 ≤ ∑ q ∈ Finset.Icc (j + 1) J,
        (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
          (P_f ρ.im * (kirilaDirichletSum (Real.log T) (j + 1) q T ρ.im) ^ s) ^ 2 := by
    intro ρ hρ
    obtain ⟨q₀, hq₀, hG_gt⟩ := hlarge ρ hρ
    have hratio_ge1 : 1 ≤ kirilaAlpha (j + 1) T ^ (3 / 4 : ℝ) *
        |kirilaDirichletSum (Real.log T) (j + 1) q₀ T ρ.im| := by
      have h1 := mul_le_mul_of_nonneg_left hG_gt.le
        (by positivity : 0 ≤ kirilaAlpha (j + 1) T ^ (3 / 4 : ℝ))
      rw [← Real.rpow_add hαj1_pos, add_neg_cancel, Real.rpow_zero] at h1
      exact h1
    have hpow_ge1 : 1 ≤ (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
        ((kirilaDirichletSum (Real.log T) (j + 1) q₀ T ρ.im) ^ s) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (kirilaAlpha (j + 1) T ^ (3 / 4 : ℝ) *
          |kirilaDirichletSum (Real.log T) (j + 1) q₀ T ρ.im|) ^ (2 * s) :=
        one_le_pow₀ hratio_ge1
      rw [mul_pow] at h1
      have hα_pow : (kirilaAlpha (j + 1) T ^ (3 / 4 : ℝ)) ^ (2 * s) =
          (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s := by
        rw [pow_mul, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hαj1_pos.le]; norm_num
      have hG_pow : |kirilaDirichletSum (Real.log T) (j + 1) q₀ T ρ.im| ^ (2 * s) =
          ((kirilaDirichletSum (Real.log T) (j + 1) q₀ T ρ.im) ^ s) ^ 2 := by
        rw [mul_comm 2 s, pow_mul, ← abs_pow, sq_abs]
      rwa [hα_pow, hG_pow] at h1
    have hsingle : (P_f ρ.im) ^ 2 ≤
        (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
          (P_f ρ.im * (kirilaDirichletSum (Real.log T) (j + 1) q₀ T ρ.im) ^ s) ^ 2 := by
      calc (P_f ρ.im) ^ 2 = (P_f ρ.im) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (P_f ρ.im) ^ 2 * ((kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
              ((kirilaDirichletSum (Real.log T) (j + 1) q₀ T ρ.im) ^ s) ^ 2) :=
            mul_le_mul_of_nonneg_left hpow_ge1 (sq_nonneg _)
        _ = _ := by ring
    exact hsingle.trans (Finset.single_le_sum
      (f := fun q ↦ (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
        (P_f ρ.im * (kirilaDirichletSum (Real.log T) (j + 1) q T ρ.im) ^ s) ^ 2)
      (fun _ _ ↦ by positivity) hq₀)
  have hq_bd : ∀ q ∈ Finset.Icc (j + 1) J,
      (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
        ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          (P_f ρ.im * (kirilaDirichletSum (Real.log T) (j + 1) q T ρ.im) ^ s) ^ 2 ≤
        ((12 + 2 * C_mv) * T * Real.log T) * (C_mom * (Real.log T) ^ (k ^ 2)) *
          (2 * Real.exp 1 * Real.exp (-(1600 * (k * C₁ + 1) * (s : ℝ)))) := by
    intro q hq
    obtain ⟨hq1, hqJ⟩ := Finset.mem_Icc.mp hq
    set U_q : ℕ := (∏ l ∈ Finset.Icc 1 j, ⌊T ^ kirilaAlpha l T⌋₊ ^ r l) *
      ⌊T ^ kirilaAlpha (j + 1) T⌋₊ ^ s
    have hbiv_P : IsBivPoly (∏ l ∈ Finset.Icc 1 j, ⌊T ^ kirilaAlpha l T⌋₊ ^ r l)
        (∏ l ∈ Finset.Icc 1 j, ⌊T ^ kirilaAlpha l T⌋₊ ^ r l) P_f P_F :=
      IsBivPoly.finsetProd (Finset.Icc 1 j)
        (fun l ↦ ⌊T ^ kirilaAlpha l T⌋₊ ^ r l) (fun l ↦ ⌊T ^ kirilaAlpha l T⌋₊ ^ r l)
        (fun l t ↦ truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T t))
        (fun l x ↦ truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l j T x))
        fun l _ ↦ (IsBivPoly.kirilaDirichletSum (Real.log T) l j hT_gt1).truncExp (r l) k
    have hbiv_q : IsBivPoly U_q U_q
        (fun t ↦ P_f t * (kirilaDirichletSum (Real.log T) (j + 1) q T t) ^ s)
        (fun x ↦ P_F x * (kirilaSteinhausSum (Real.log T) (j + 1) q T x) ^ s) :=
      hbiv_P.mul ((IsBivPoly.kirilaDirichletSum (Real.log T) (j + 1) q hT_gt1).pow s)
    have hU_q : (U_q : ℝ) ≤ T ^ (3 / 40 : ℝ) := by
      have h2 : ((⌊T ^ kirilaAlpha (j + 1) T⌋₊ ^ s : ℕ) : ℝ) ≤ T ^ (1 / 40 : ℝ) := by
        have hexp : kirilaAlpha (j + 1) T * (s : ℝ) ≤ 1 / 40 := by
          have := mul_le_mul_of_nonneg_left hs_le hαj1_pos.le
          have heq : kirilaAlpha (j + 1) T * (1 / (40 * kirilaAlpha (j + 1) T)) = 1 / 40 := by
            field_simp [hαj1_pos.ne']
          linarith
        calc ((⌊T ^ kirilaAlpha (j + 1) T⌋₊ ^ s : ℕ) : ℝ)
            = (⌊T ^ kirilaAlpha (j + 1) T⌋₊ : ℝ) ^ s := by push_cast; rfl
          _ ≤ (T ^ kirilaAlpha (j + 1) T) ^ s :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) s
          _ = T ^ (kirilaAlpha (j + 1) T * (s : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
          _ ≤ T ^ (1 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le hexp
      calc (U_q : ℝ) = ((∏ l ∈ Finset.Icc 1 j, ⌊T ^ kirilaAlpha l T⌋₊ ^ r l : ℕ) : ℝ) *
            ((⌊T ^ kirilaAlpha (j + 1) T⌋₊ ^ s : ℕ) : ℝ) := by push_cast [U_q]; rfl
        _ ≤ T ^ (1 / 20 : ℝ) * T ^ (1 / 40 : ℝ) :=
            mul_le_mul hU_j h2 (by positivity) (by positivity)
        _ = T ^ (3 / 40 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
    have hmv_q := biv_mean_value_of_IsBivPoly hC_mv hT_e25 hmv hbiv_q hU_q
    have hint_q := integral_prod_truncExp_sq_mul_prime_pow_le hk hbl1 hC_bl1 hT_mert
      hM1 hT_M hj1 hj_lt hq1 hqJ hs1 r
    have hdec_s : (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
          (2 * Real.exp 1 * (s : ℝ) * ((s : ℝ) * 10 / Real.exp 1) ^ s) ≤
        2 * Real.exp 1 * Real.exp (-(1600 * (k * C₁ + 1) * (s : ℝ))) := by
      have hs_pow2 : (s : ℝ) ≤ (2 : ℝ) ^ s := by
        calc (s : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.lt_two_pow_self).le
          _ = (2 : ℝ) ^ s := by push_cast; rfl
      have hbase : 2 * (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) * ((s : ℝ) * 10 / Real.exp 1) ≤
          Real.exp (-(1600 * (k * C₁ + 1))) := by
        have h1 : (s : ℝ) * 10 / Real.exp 1 ≤ 1 / (8 * kirilaAlpha (j + 1) T) := by
          have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
          calc (s : ℝ) * 10 / Real.exp 1
              ≤ (1 / (40 * kirilaAlpha (j + 1) T)) * 10 / Real.exp 1 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs_le (by norm_num))
                  (Real.exp_nonneg 1)
            _ ≤ (1 / (40 * kirilaAlpha (j + 1) T)) * 10 / 2 :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) he2.le
            _ = 1 / (8 * kirilaAlpha (j + 1) T) := by field_simp [hαj1_pos.ne']; ring
        have h2 : kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ) * (1 / (8 * kirilaAlpha (j + 1) T)) =
            (1 / 8 : ℝ) * kirilaAlpha (j + 1) T ^ (1 / 2 : ℝ) := by
          have h32 : kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ) =
              kirilaAlpha (j + 1) T ^ (1 / 2 : ℝ) * kirilaAlpha (j + 1) T := by
            conv_rhs => arg 2; rw [← Real.rpow_one (kirilaAlpha (j + 1) T)]
            rw [← Real.rpow_add hαj1_pos]; norm_num
          rw [h32]; field_simp [hαj1_pos.ne']
        calc 2 * kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ) * ((s : ℝ) * 10 / Real.exp 1)
            ≤ 2 * (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ) * (1 / (8 * kirilaAlpha (j + 1) T))) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
          _ = (1 / 4 : ℝ) * kirilaAlpha (j + 1) T ^ (1 / 2 : ℝ) := by rw [h2]; ring
          _ ≤ (1 / 4 : ℝ) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hαj1_pos.le hαj1_le (by norm_num)) (by norm_num)
          _ ≤ Real.exp (-(1600 * (k * C₁ + 1))) := hM_dec
      calc (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
            (2 * Real.exp 1 * (s : ℝ) * ((s : ℝ) * 10 / Real.exp 1) ^ s)
          ≤ (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
            (2 * Real.exp 1 * (2 : ℝ) ^ s * ((s : ℝ) * 10 / Real.exp 1) ^ s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs_pow2 (by positivity)) (by positivity)) (by positivity)
        _ = 2 * Real.exp 1 *
              (2 * kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ) * ((s : ℝ) * 10 / Real.exp 1)) ^ s := by
            rw [mul_pow, mul_pow]; ring
        _ ≤ 2 * Real.exp 1 * (Real.exp (-(1600 * (k * C₁ + 1)))) ^ s :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hbase s) (by positivity)
        _ = 2 * Real.exp 1 * Real.exp (-(1600 * (k * C₁ + 1) * (s : ℝ))) := by
            rw [← Real.exp_natCast_mul]; congr 2; ring
    calc _ ≤ (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
              ((12 + 2 * C_mv) * T * Real.log T *
                ((C_mom * (Real.log T) ^ (k ^ 2)) *
                  (2 * Real.exp 1 * (s : ℝ) * ((s : ℝ) * 10 / Real.exp 1) ^ s))) :=
          mul_le_mul_of_nonneg_left
            (hmv_q.trans (mul_le_mul_of_nonneg_left hint_q (by positivity))) (by positivity)
      _ = ((12 + 2 * C_mv) * T * Real.log T) * (C_mom * (Real.log T) ^ (k ^ 2)) *
            ((kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
              (2 * Real.exp 1 * (s : ℝ) * ((s : ℝ) * 10 / Real.exp 1) ^ s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdec_s (by positivity)
  have hexp_cancel : Real.exp (k * C₁ / kirilaAlpha j T) *
      Real.exp (-(1600 * (k * C₁ + 1) * (s : ℝ))) ≤ Real.exp (-(1 / kirilaAlpha j T)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (k * C₁ + 1) / kirilaAlpha j T ≤ 1600 * (k * C₁ + 1) * (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hs_ge_j (by positivity : 0 ≤ 1600 * (k * C₁ + 1))
      have heq : 1600 * (k * C₁ + 1) * (1 / (1600 * kirilaAlpha j T)) =
          (k * C₁ + 1) / kirilaAlpha j T := by field_simp [hαj_pos.ne']
      linarith
    have hsplit : (k * C₁ + 1) / kirilaAlpha j T =
        k * C₁ / kirilaAlpha j T + 1 / kirilaAlpha j T := by ring
    linarith
  have hsum_sdiff : ∑ ρ ∈ S_diff,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * (P_f ρ.im) ^ 2 ≤
      ((J - j : ℕ) : ℝ) * (((12 + 2 * C_mv) * T * Real.log T) * (C_mom * (Real.log T) ^ (k ^ 2)) *
        (2 * Real.exp 1 * Real.exp (-(1600 * (k * C₁ + 1) * (s : ℝ))))) := by
    calc ∑ ρ ∈ S_diff,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * (P_f ρ.im) ^ 2
        ≤ ∑ ρ ∈ S_diff,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
              ∑ q ∈ Finset.Icc (j + 1) J,
                (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
                  (P_f ρ.im * (kirilaDirichletSum (Real.log T) (j + 1) q T ρ.im) ^ s) ^ 2 :=
          Finset.sum_le_sum fun ρ hρ ↦
            mul_le_mul_of_nonneg_left (hpt_sdiff ρ hρ) (Nat.cast_nonneg _)
      _ = ∑ q ∈ Finset.Icc (j + 1) J, (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
            ∑ ρ ∈ S_diff,
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
                (P_f ρ.im * (kirilaDirichletSum (Real.log T) (j + 1) q T ρ.im) ^ s) ^ 2 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          refine Finset.sum_congr rfl fun ρ _ ↦ by ring
      _ ≤ ∑ q ∈ Finset.Icc (j + 1) J, (kirilaAlpha (j + 1) T ^ (3 / 2 : ℝ)) ^ s *
            ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
              (P_f ρ.im * (kirilaDirichletSum (Real.log T) (j + 1) q T ρ.im) ^ s) ^ 2 :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
            (by positivity)
      _ ≤ ∑ _q ∈ Finset.Icc (j + 1) J,
            (((12 + 2 * C_mv) * T * Real.log T) * (C_mom * (Real.log T) ^ (k ^ 2)) *
              (2 * Real.exp 1 * Real.exp (-(1600 * (k * C₁ + 1) * (s : ℝ))))) :=
          Finset.sum_le_sum hq_bd
      _ = ((J - j : ℕ) : ℝ) * _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          congr 2; omega
  have hlog_comb : (Real.log T) ^ (2 * k) * Real.log T * (Real.log T) ^ (k ^ 2) =
      (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (Real.log T)]
    rw [← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos]; congr 1; ring
  calc ∑ ρ ∈ S_diff,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (2 * k)
      ≤ ∑ ρ ∈ S_diff,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            (C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ / kirilaAlpha j T) * Real.exp 4 *
              (P_f ρ.im) ^ 2) :=
        Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hpt_S ρ hρ) (Nat.cast_nonneg _)
    _ = C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ / kirilaAlpha j T) * Real.exp 4 *
          ∑ ρ ∈ S_diff,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * (P_f ρ.im) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ / kirilaAlpha j T) * Real.exp 4 *
          (((J - j : ℕ) : ℝ) * (((12 + 2 * C_mv) * T * Real.log T) *
            (C_mom * (Real.log T) ^ (k ^ 2)) *
            (2 * Real.exp 1 * Real.exp (-(1600 * (k * C₁ + 1) * (s : ℝ)))))) :=
        mul_le_mul_of_nonneg_left hsum_sdiff (by positivity)
    _ = (C₂ ^ k * Real.exp 4 * (2 * Real.exp 1) * (12 + 2 * C_mv) * C_mom *
          T * ((Real.log T) ^ (2 * k) * Real.log T * (Real.log T) ^ (k ^ 2))) *
          (((J - j : ℕ) : ℝ) * (Real.exp (k * C₁ / kirilaAlpha j T) *
            Real.exp (-(1600 * (k * C₁ + 1) * (s : ℝ))))) := by ring
    _ ≤ (C₂ ^ k * Real.exp 4 * (2 * Real.exp 1) * (12 + 2 * C_mv) * C_mom *
          T * (Real.log T) ^ (k ^ 2 + 2 * k + 1)) *
          (((J - j : ℕ) : ℝ) * Real.exp (-(1 / kirilaAlpha j T))) := by
        rw [hlog_comb]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_cancel (Nat.cast_nonneg _)) (by positivity)

private lemma dyadic_goodJ_bound {k C₁ C₂ C_mv C_bl1 T : ℝ} {M : ℕ}
    {S : Finset ℂ} {r : ℕ → ℕ}
    (hk : 0 < k) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC_mv : 0 < C_mv) (hC_bl1 : 0 < C_bl1)
    (hM1 : 1 ≤ M)
    (hT_mert : Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T)
    (hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hbl1 : ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime) → ∀ {a b : ℕ → ℝ},
      (∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 1 / Real.sqrt p) →
      (∀ p ∈ P, 0 ≤ b p ∧ b p ≤ 1 / (2 * (p : ℝ))) →
      ∫ x : ℕ → Circle,
        Real.exp (2 * k * ∑ p ∈ P,
          (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
            b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))
        ∂TauCeti.haarProb (ℕ → Circle) ≤
      C_bl1 * Real.exp (((2 * k) ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2))
    (hmv : ∀ {U' V' : ℕ} (d : ℕ → ℕ → ℂ), 1 ≤ U' → 1 ≤ V' →
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖bivEval U' V' d ρ.im‖ ^ 2 ≤
        (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
            RiemannZeta.PairCorrelation.zeroCount T +
          C_mv * (T * Real.log (U' * V' + 2) + (U' : ℝ) ^ 2 * (V' : ℝ) ^ 2 * (Real.log T) ^ 2)) *
          ∫ x : ℕ → Circle, ‖bivSteinhaus U' V' d x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle))
    (hU_J : ((∏ l ∈ Finset.Icc 1 (kirilaJ M T), ⌊T ^ kirilaAlpha l T⌋₊ ^ r l : ℕ) : ℝ) ≤
      T ^ (1 / 20 : ℝ))
    (hsub : S ⊆ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
      RiemannZeta.PairCorrelation.zetaZerosIoc T)
    (hpt_S : ∀ ρ ∈ S, ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
      C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ / kirilaAlpha (kirilaJ M T) T) *
        Real.exp 4 * (∏ l ∈ Finset.Icc 1 (kirilaJ M T),
          truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l (kirilaJ M T) T ρ.im)) ^ 2) :
    ∑ ρ ∈ S,
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
      (C₂ ^ k * Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) * (12 + 2 * C_mv) *
        (C_bl1 * Real.exp (k ^ 2 * (|EulerProduct.meisselMertensConstant| + 2)))) *
        T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
  set J : ℕ := kirilaJ M T
  set Z := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
    RiemannZeta.PairCorrelation.zetaZerosIoc T
  set C_mom : ℝ := C_bl1 * Real.exp (k ^ 2 * (|EulerProduct.meisselMertensConstant| + 2))
  have h10z_eq : (10 : ℝ) ^ (-(M : ℤ)) = ((10 : ℝ) ^ M)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hJ2 : 2 ≤ J := two_le_kirilaJ hT_M
  obtain ⟨_, hT_e25, hT_gt1, hT_exp1, _, _, _, hlogT_pos⟩ := T_bounds_of_mert hT_mert
  let P_f : ℝ → ℝ := fun t ↦
    ∏ l ∈ Finset.Icc 1 J, truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l J T t)
  let P_F : (ℕ → Circle) → ℝ := fun x ↦
    ∏ l ∈ Finset.Icc 1 J, truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l J T x)
  set U_J : ℕ := ∏ l ∈ Finset.Icc 1 J, ⌊T ^ kirilaAlpha l T⌋₊ ^ r l
  have hbiv_J : IsBivPoly U_J U_J P_f P_F :=
    IsBivPoly.finsetProd (Finset.Icc 1 J)
      (fun l ↦ ⌊T ^ kirilaAlpha l T⌋₊ ^ r l) (fun l ↦ ⌊T ^ kirilaAlpha l T⌋₊ ^ r l)
      (fun l t ↦ truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l J T t))
      (fun l x ↦ truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l J T x))
      fun l _ ↦ (IsBivPoly.kirilaDirichletSum (Real.log T) l J hT_gt1).truncExp (r l) k
  have hU_J' : (U_J : ℝ) ≤ T ^ (3 / 40 : ℝ) :=
    hU_J.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))
  have hαJ_gt : (10 : ℝ) ^ (-(M : ℤ)) < kirilaAlpha J T := lt_kirilaAlpha_kirilaJ hT_M
  have hdiv_αJ : k * C₁ / kirilaAlpha J T ≤ k * C₁ * (10 : ℝ) ^ M := by
    rw [div_le_iff₀ (kirilaAlpha_pos (by omega) hT_exp1)]
    have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ M * kirilaAlpha J T := by
      have hlt := mul_lt_mul_of_pos_left hαJ_gt (by positivity : (0 : ℝ) < (10 : ℝ) ^ M)
      rw [h10z_eq, mul_inv_cancel₀ (by positivity)] at hlt; exact hlt.le
    calc k * C₁ = (k * C₁) * 1 := (mul_one _).symm
      _ ≤ (k * C₁) * ((10 : ℝ) ^ M * kirilaAlpha J T) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k * C₁ * (10 : ℝ) ^ M * kirilaAlpha J T := by ring
  have hsum1 : ∑ ρ ∈ S, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
        ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
      C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) *
        ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * (P_f ρ.im) ^ 2 := by
    calc ∑ ρ ∈ S, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖deriv riemannZeta ρ‖ ^ (2 * k)
        ≤ ∑ ρ ∈ S, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            (C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) *
              (P_f ρ.im) ^ 2) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 := hpt_S ρ hρ
          have h2 : Real.exp (k * C₁ / kirilaAlpha J T) * Real.exp 4 ≤
              Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          calc _ ≤ C₂ ^ k * (Real.log T) ^ (2 * k) *
                (Real.exp (k * C₁ / kirilaAlpha J T) * Real.exp 4) * (P_f ρ.im) ^ 2 := by
                linarith
            _ ≤ C₂ ^ k * (Real.log T) ^ (2 * k) *
                Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) * (P_f ρ.im) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2 (by positivity)) (sq_nonneg _)
      _ = C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) *
            ∑ ρ ∈ S,
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * (P_f ρ.im) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) *
            ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * (P_f ρ.im) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
            (by positivity)
  have hmvJ := biv_mean_value_of_IsBivPoly hC_mv hT_e25 hmv hbiv_J hU_J'
  have hintJ := integral_prod_truncExp_sq_le hk hbl1 hC_bl1 hT_mert hM1 hT_M
    (by omega : 1 ≤ J) le_rfl r
  have hlog_comb : (Real.log T) ^ (2 * k) * Real.log T * (Real.log T) ^ (k ^ 2) =
      (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (Real.log T)]
    rw [← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos]; congr 1; ring
  calc _ ≤ C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) *
            ((12 + 2 * C_mv) * T * Real.log T * (C_mom * (Real.log T) ^ (k ^ 2))) :=
        hsum1.trans (mul_le_mul_of_nonneg_left
          (hmvJ.trans (mul_le_mul_of_nonneg_left hintJ (by positivity))) (by positivity))
    _ = (C₂ ^ k * Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) * (12 + 2 * C_mv) * C_mom) * T *
          ((Real.log T) ^ (2 * k) * Real.log T * (Real.log T) ^ (k ^ 2)) := by ring
    _ = _ := by rw [hlog_comb]

private lemma dyadic_zetaDerivMomentSum_bound (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ C > 0, ∃ T₁ ≥ (10 : ℝ), ∀ {T : ℝ}, T₁ ≤ T →
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
        C * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
  classical
  obtain ⟨C₁, hC₁, C₂, hC₂, hpt_all⟩ := kirila_pointwise_deriv_bound hRH
  obtain ⟨C_mv, hC_mv, hmv_all⟩ := sum_Ioc_norm_bivariateDirichletPoly_sq_le hRH
  obtain ⟨C_bl1, hC_bl1, hbl1⟩ :=
    exists_integral_exp_prime_and_sq_sum_le (u := 2 * k) (by positivity)
  obtain ⟨M, hM4, hM_r, hM_deg, hM_dec⟩ := exists_kirila_param_M (C₁ := C₁) hk
  have hM3 : 3 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  obtain ⟨T_pt, hT_pt_ge, hpt⟩ := hpt_all M hM1
  obtain ⟨T_exc, hT_exc_ge, hexc⟩ := exceptional_zero_moment_bound hRH hk M hM1
  set T_mert : ℝ := Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100)))
  set T₁ : ℝ := max (max T_pt T_exc) T_mert
  set C_mom : ℝ := C_bl1 * Real.exp (k ^ 2 * (|EulerProduct.meisselMertensConstant| + 2))
  set C_goodJ : ℝ := C₂ ^ k * Real.exp (k * C₁ * (10 : ℝ) ^ M + 4) * (12 + 2 * C_mv) * C_mom
  set C_tail : ℝ := C₂ ^ k * Real.exp 4 * (4 * Real.exp 1) * (12 + 2 * C_mv) * C_mom
  set C_tot : ℝ := 1 + C_goodJ + C_tail
  have hT₁_10 : (10 : ℝ) ≤ T₁ := by
    have h1 : (10 : ℝ) ≤ Real.exp (Real.exp 25) := by
      have := Real.add_one_le_exp (25 : ℝ)
      have := Real.add_one_le_exp (Real.exp 25)
      linarith
    have h2 : Real.exp (Real.exp 25) ≤ T_mert :=
      Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ((by norm_num : (25 : ℝ) ≤ 600).trans
        (le_max_left _ _)))
    exact (h1.trans h2).trans (le_max_right _ T_mert)
  refine ⟨C_tot, by positivity, T₁, hT₁_10, fun {T} hT ↦ ?_⟩
  have hT_pt : T_pt ≤ T := ((le_max_left T_pt T_exc).trans (le_max_left _ T_mert)).trans hT
  have hT_exc : T_exc ≤ T := ((le_max_right T_pt T_exc).trans (le_max_left _ T_mert)).trans hT
  have hT_mert : T_mert ≤ T := (le_max_right _ T_mert).trans hT
  have hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := hT_pt_ge.trans hT_pt
  obtain ⟨_, _, hT_gt1, hT_exp1, hT_ge2, hT_pos, hlogT_ge, hlogT_pos⟩ := T_bounds_of_mert hT_mert
  have hmv : ∀ {U' V' : ℕ} (d : ℕ → ℕ → ℂ), 1 ≤ U' → 1 ≤ V' →
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖bivEval U' V' d ρ.im‖ ^ 2 ≤
        (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
            RiemannZeta.PairCorrelation.zeroCount T +
          C_mv * (T * Real.log (U' * V' + 2) + (U' : ℝ) ^ 2 * (V' : ℝ) ^ 2 * (Real.log T) ^ 2)) *
          ∫ x : ℕ → Circle, ‖bivSteinhaus U' V' d x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle) :=
    fun d hU' hV' ↦ by
      simpa only [bivEval_def, bivSteinhaus_def] using hmv_all d hT_ge2 hU' hV'
  set J : ℕ := kirilaJ M T
  have hJ2 : 2 ≤ J := two_le_kirilaJ hT_M
  set Z := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
    RiemannZeta.PairCorrelation.zetaZerosIoc T
  set Z_exc := Z.filter (fun ρ ↦ ∃ l ∈ Finset.Icc (1 : ℕ) J,
    kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum (Real.log T) 1 l T ρ.im|)
  let Good : ℕ → Finset ℂ := fun j ↦
    (Z \ Z_exc).filter (fun ρ ↦ ∀ m ∈ Finset.Icc 2 j, ∀ q ∈ Finset.Icc m J,
      |kirilaDirichletSum (Real.log T) m q T ρ.im| ≤ kirilaAlpha m T ^ (-(3 / 4 : ℝ)))
  let r : ℕ → ℕ := fun l ↦ Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)))
  have hGood1 : Good 1 = Z \ Z_exc := by
    ext ρ
    simp only [Good, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m hm ↦ by omega⟩⟩
  have hGood_anti : ∀ j : ℕ, Good (j + 1) ⊆ Good j := fun j ρ hρ ↦ by
    simp only [Good, Finset.mem_filter] at hρ ⊢
    exact ⟨hρ.1, fun m hm q hq ↦
      hρ.2 m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
        (Finset.mem_Icc.mp hm).2.trans (Nat.le_succ j)⟩) q hq⟩
  -- Pointwise bound on `Good j` for any `1 ≤ j ≤ J`.
  have hpt_Good : ∀ {j : ℕ}, 1 ≤ j → j ≤ J → ∀ ρ ∈ Good j,
      ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
        C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ / kirilaAlpha j T) * Real.exp 4 *
          (∏ l ∈ Finset.Icc 1 j,
            truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ 2 := by
    intro j hj1 hjJ ρ hρ
    simp only [Good, Finset.mem_filter] at hρ
    obtain ⟨hmem_sdiff, hcond⟩ := hρ
    obtain ⟨hρZ, hρ_not_exc⟩ := Finset.mem_sdiff.mp hmem_sdiff
    have hpt0 := hpt hT_pt hj1 hjJ hρZ
    have hpow_k : ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
        (C₂ * (Real.log T) ^ 2 * Real.exp (C₁ / kirilaAlpha j T +
          2 * ∑ l ∈ Finset.Icc 1 j, kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ k := by
      have hLHS : ‖deriv riemannZeta ρ‖ ^ (2 * k) = (‖deriv riemannZeta ρ‖ ^ (2 : ℕ)) ^ k := by
        rw [← Real.rpow_natCast ‖deriv riemannZeta ρ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [hLHS]
      exact Real.rpow_le_rpow (sq_nonneg _) hpt0 hk.le
    have hRHS_eq : (C₂ * (Real.log T) ^ 2 * Real.exp (C₁ / kirilaAlpha j T +
          2 * ∑ l ∈ Finset.Icc 1 j, kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ k =
        C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ / kirilaAlpha j T) *
          ∏ l ∈ Finset.Icc 1 j,
            Real.exp (2 * (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) := by
      have hexp : Real.exp ((C₁ / kirilaAlpha j T +
          2 * ∑ l ∈ Finset.Icc 1 j, kirilaDirichletSum (Real.log T) l j T ρ.im) * k) =
        Real.exp (k * C₁ / kirilaAlpha j T) *
          ∏ l ∈ Finset.Icc 1 j,
            Real.exp (2 * (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) := by
        rw [← Real.exp_sum, ← Real.exp_add]; congr 1
        have hsum : ∑ l ∈ Finset.Icc 1 j,
            2 * (k * kirilaDirichletSum (Real.log T) l j T ρ.im) =
            2 * (∑ l ∈ Finset.Icc 1 j, kirilaDirichletSum (Real.log T) l j T ρ.im) * k := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; ring
      rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
        Real.mul_rpow hC₂.le (sq_nonneg _), ← Real.rpow_natCast (Real.log T) 2,
        ← Real.rpow_mul hlogT_pos.le, Nat.cast_ofNat, ← Real.exp_mul, hexp]
      ring
    have hprod_le : ∏ l ∈ Finset.Icc 1 j,
          Real.exp (2 * (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ≤
        Real.exp 4 * (∏ l ∈ Finset.Icc 1 j,
          truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ 2 := by
      have hfac : ∀ l ∈ Finset.Icc 1 j,
          Real.exp (2 * (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ≤
            (1 + 2 * Real.exp (-((r l : ℝ) / 2))) ^ 2 *
              (truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ 2 := by
        intro l hl
        obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl
        have hαl_pos : 0 < kirilaAlpha l T := kirilaAlpha_pos hl1 hT_exp1
        have hG_bd : |kirilaDirichletSum (Real.log T) l j T ρ.im| ≤
            kirilaAlpha l T ^ (-(3 / 4 : ℝ)) := by
          rcases eq_or_lt_of_le hl1 with rfl | hl2
          · by_contra hgt; push Not at hgt
            exact hρ_not_exc (Finset.mem_filter.mpr
              ⟨hρZ, j, Finset.mem_Icc.mpr ⟨hj1, hjJ⟩, hgt⟩)
          · exact hcond l (Finset.mem_Icc.mpr ⟨hl2, hlj⟩) j (Finset.mem_Icc.mpr ⟨hlj, hjJ⟩)
        have hkx : |k * kirilaDirichletSum (Real.log T) l j T ρ.im| ≤ (r l : ℝ) / 8 := by
          rw [abs_mul, abs_of_pos hk]
          have hceil := Nat.le_ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)))
          have h1 : k * |kirilaDirichletSum (Real.log T) l j T ρ.im| ≤
              k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hG_bd hk.le
          linarith
        have hr1 : 1 ≤ r l := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        have htr := exp_two_mul_le_truncExpReal_sq hr1 hkx
        simpa only [neg_div] using htr
      calc ∏ l ∈ Finset.Icc 1 j,
              Real.exp (2 * (k * kirilaDirichletSum (Real.log T) l j T ρ.im))
          ≤ ∏ l ∈ Finset.Icc 1 j,
              ((1 + 2 * Real.exp (-((r l : ℝ) / 2))) ^ 2 *
                (truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) hfac
        _ = (∏ l ∈ Finset.Icc 1 j, (1 + 2 * Real.exp (-((r l : ℝ) / 2))) ^ 2) *
              (∏ l ∈ Finset.Icc 1 j,
                truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ 2 := by
            rw [Finset.prod_mul_distrib]; congr 1; exact Finset.prod_pow _ _ _
        _ ≤ Real.exp 4 * (∏ l ∈ Finset.Icc 1 j,
              truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (prod_one_add_two_exp_neg_half_sq_le hk hT_M hT_exp1 hjJ hM_r) (sq_nonneg _)
    calc ‖deriv riemannZeta ρ‖ ^ (2 * k)
        ≤ C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ / kirilaAlpha j T) *
            ∏ l ∈ Finset.Icc 1 j,
              Real.exp (2 * (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) := by
          rw [← hRHS_eq]; exact hpow_k
      _ ≤ C₂ ^ k * (Real.log T) ^ (2 * k) * Real.exp (k * C₁ / kirilaAlpha j T) *
            (Real.exp 4 * (∏ l ∈ Finset.Icc 1 j,
              truncExpReal (r l) (k * kirilaDirichletSum (Real.log T) l j T ρ.im)) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = _ := by ring
  -- Degree bound helper for `∏ l ∈ Icc 1 j, ⌊T ^ α_l⌋₊ ^ (r l)`.
  have hU_prod_le : ∀ {j : ℕ}, j ≤ J →
      ((∏ l ∈ Finset.Icc 1 j, ⌊T ^ kirilaAlpha l T⌋₊ ^ r l : ℕ) : ℝ) ≤ T ^ (1 / 20 : ℝ) := by
    intro j hjJ
    calc ((∏ l ∈ Finset.Icc 1 j, ⌊T ^ kirilaAlpha l T⌋₊ ^ r l : ℕ) : ℝ)
        = ∏ l ∈ Finset.Icc 1 j, (⌊T ^ kirilaAlpha l T⌋₊ : ℝ) ^ r l := by push_cast; rfl
      _ ≤ ∏ l ∈ Finset.Icc 1 j, (T ^ kirilaAlpha l T) ^ r l :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l _ ↦
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = ∏ l ∈ Finset.Icc 1 j, T ^ (kirilaAlpha l T * (r l : ℝ)) := by
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
      _ = T ^ (∑ l ∈ Finset.Icc 1 j, kirilaAlpha l T * (r l : ℝ)) :=
          (Real.rpow_sum_of_pos hT_pos _ _).symm
      _ ≤ T ^ (1 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT_gt1.le
            (sum_kirilaAlpha_mul_ceil_r_le hk hM3 hT_M hT_exp1 hjJ hM_deg)
  -- (A) Contribution of `Z_exc`.
  have hZ_exc_bd : ∑ ρ ∈ Z_exc,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
        1 * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
    have h1 := hexc hT_exc
    have hlog_ge1 : 1 ≤ (Real.log T) ^ (k ^ 2 + 2 * k + 1) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc _ ≤ T := h1
      _ = 1 * T * 1 := by ring
      _ ≤ 1 * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) :=
          mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
  have hGood_sub : ∀ j, Good j ⊆ Z := fun j ρ hρ ↦ by
    simp only [Good, Finset.mem_filter, Finset.mem_sdiff] at hρ; exact hρ.1.1
  -- (B) Contribution of `Good J`.
  have hGoodJ_bd : ∑ ρ ∈ Good J,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
        C_goodJ * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) :=
    dyadic_goodJ_bound hk hC₁ hC₂ hC_mv hC_bl1 hM1 hT_mert hT_M hbl1 hmv (hU_prod_le le_rfl)
      (hGood_sub J) (fun ρ hρ ↦ hpt_Good (by omega : 1 ≤ J) le_rfl ρ hρ)
  -- (C) Contribution of `Good j \ Good (j + 1)` for `1 ≤ j < J`.
  have htail_each : ∀ j ∈ Finset.Ico 1 J,
      ∑ ρ ∈ Good j \ Good (j + 1),
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
        (C₂ ^ k * Real.exp 4 * (2 * Real.exp 1) * (12 + 2 * C_mv) * C_mom *
          T * (Real.log T) ^ (k ^ 2 + 2 * k + 1)) *
          (((J - j : ℕ) : ℝ) * Real.exp (-(1 / kirilaAlpha j T))) := by
    intro j hj
    obtain ⟨hj1, hj_lt⟩ := Finset.mem_Ico.mp hj
    refine dyadic_tail_step_bound hk hC₁ hC₂ hC_mv hC_bl1 hM4 hj1 hj_lt hT_mert hT_M hM_dec
      hbl1 hmv (hU_prod_le hj_lt.le)
      (fun ρ hρ ↦ hGood_sub j (Finset.mem_sdiff.mp hρ).1)
      (fun ρ hρ ↦ hpt_Good hj1 hj_lt.le ρ (Finset.mem_sdiff.mp hρ).1) fun ρ hρ ↦ ?_
    obtain ⟨hρj, hρ_not⟩ := Finset.mem_sdiff.mp hρ
    simp only [Good, Finset.mem_filter] at hρj
    obtain ⟨hmem_sdiff, hcond_j⟩ := hρj
    by_contra hall; push Not at hall
    apply hρ_not
    simp only [Good, Finset.mem_filter]
    refine ⟨hmem_sdiff, fun m hm q hq ↦ ?_⟩
    obtain ⟨hm2, hmj1⟩ := Finset.mem_Icc.mp hm
    rcases eq_or_lt_of_le hmj1 with rfl | hm_lt
    · exact hall q hq
    · exact hcond_j m (Finset.mem_Icc.mpr ⟨hm2, by omega⟩) q hq
  -- Sum the tail weights `((J - j) : ℝ) * exp(-1 / α_j) ≤ 2`.
  have htail_sum : ∑ j ∈ Finset.Ico 1 J,
        ((J - j : ℕ) : ℝ) * Real.exp (-(1 / kirilaAlpha j T)) ≤ 2 :=
    sum_Ico_sub_mul_exp_neg_inv_kirilaAlpha_le hM1 hT_M hT_exp1
  -- Assemble the exact partition `Z = Z_exc ∪ Good J ∪ ⋃_{j=1}^{J-1} (Good j \ Good (j + 1))`.
  let g : ℂ → ℝ := fun ρ ↦
    (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (2 * k)
  have hpart_Good : ∀ n : ℕ, 1 ≤ n →
      ∑ ρ ∈ Good 1, g ρ =
        ∑ ρ ∈ Good n, g ρ + ∑ j ∈ Finset.Ico 1 n, ∑ ρ ∈ Good j \ Good (j + 1), g ρ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsd := Finset.sum_sdiff (f := g) (hGood_anti m)
      rw [Finset.sum_Ico_succ_top hm]
      linarith
  have hpart_Z : ∑ ρ ∈ Z, g ρ =
      ∑ ρ ∈ Z_exc, g ρ + ∑ ρ ∈ Good J, g ρ +
        ∑ j ∈ Finset.Ico 1 J, ∑ ρ ∈ Good j \ Good (j + 1), g ρ := by
    have h1 : ∑ ρ ∈ Z \ Z_exc, g ρ + ∑ ρ ∈ Z_exc, g ρ = ∑ ρ ∈ Z, g ρ :=
      Finset.sum_sdiff (Finset.filter_subset _ Z)
    have h2 := hpart_Good J (by omega : 1 ≤ J)
    rw [hGood1] at h2
    linarith
  have htail_tot : ∑ j ∈ Finset.Ico 1 J, ∑ ρ ∈ Good j \ Good (j + 1), g ρ ≤
      C_tail * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
    calc ∑ j ∈ Finset.Ico 1 J, ∑ ρ ∈ Good j \ Good (j + 1), g ρ
        ≤ ∑ j ∈ Finset.Ico 1 J,
            (C₂ ^ k * Real.exp 4 * (2 * Real.exp 1) * (12 + 2 * C_mv) * C_mom *
              T * (Real.log T) ^ (k ^ 2 + 2 * k + 1)) *
              (((J - j : ℕ) : ℝ) * Real.exp (-(1 / kirilaAlpha j T))) :=
          Finset.sum_le_sum htail_each
      _ = (C₂ ^ k * Real.exp 4 * (2 * Real.exp 1) * (12 + 2 * C_mv) * C_mom *
            T * (Real.log T) ^ (k ^ 2 + 2 * k + 1)) *
            ∑ j ∈ Finset.Ico 1 J, ((J - j : ℕ) : ℝ) * Real.exp (-(1 / kirilaAlpha j T)) := by
          rw [← Finset.mul_sum]
      _ ≤ (C₂ ^ k * Real.exp 4 * (2 * Real.exp 1) * (12 + 2 * C_mv) * C_mom *
            T * (Real.log T) ^ (k ^ 2 + 2 * k + 1)) * 2 :=
          mul_le_mul_of_nonneg_left htail_sum (by positivity)
      _ = C_tail * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by dsimp only [C_tail]; ring
  calc ∑ ρ ∈ Z, g ρ
      = ∑ ρ ∈ Z_exc, g ρ + ∑ ρ ∈ Good J, g ρ +
          ∑ j ∈ Finset.Ico 1 J, ∑ ρ ∈ Good j \ Good (j + 1), g ρ := hpart_Z
    _ ≤ 1 * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) +
          C_goodJ * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) +
          C_tail * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) :=
        add_le_add (add_le_add hZ_exc_bd hGoodJ_bd) htail_tot
    _ = C_tot * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by dsimp only [C_tot]; ring

private lemma zeroCount_ge_quarter_div_pi {T : ℝ} (hT : Real.exp 25 ≤ T) :
    (1 / (4 * Real.pi)) * T * Real.log T ≤ RiemannZeta.PairCorrelation.zeroCount T := by
  have hlogT_ge : 25 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 25) hT
  have hT_ge10 : 10 ≤ T := by linarith [Real.add_one_le_exp (25 : ℝ)]
  have hT_ge200 : 200 ≤ T := by
    have h1 : (25 : ℝ) ^ 2 / 2 ≤ Real.exp 25 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 25) 3
      have hsingle : (25 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 3, (25 : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (25 : ℝ) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
      norm_num at hsingle; linarith
    linarith
  have habs := (abs_le.mp (RiemannZeta.PairCorrelation.abs_zeroCount_sub_main_le hT_ge10)).1
  have h2pie_lt : 2 * Real.pi * Real.exp 1 ≤ Real.exp 3 := by
    have he3 : (18 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have h2pie : 2 * Real.pi * Real.exp 1 ≤ 18 := by
      nlinarith [Real.pi_lt_d2, Real.exp_one_lt_d9, Real.pi_pos, Real.exp_pos 1]
    linarith
  have hlog_div : (3 / 4 : ℝ) * Real.log T ≤ Real.log (T / (2 * Real.pi * Real.exp 1)) := by
    rw [Real.log_div (by linarith) (by positivity)]
    have hlog_c : Real.log (2 * Real.pi * Real.exp 1) ≤ 3 := by
      simpa [Real.log_exp] using Real.log_le_log (by positivity) h2pie_lt
    linarith
  have hmain : (3 / (8 * Real.pi)) * T * Real.log T ≤
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) := by
    calc (3 / (8 * Real.pi)) * T * Real.log T
        = (T / (2 * Real.pi)) * ((3 / 4 : ℝ) * Real.log T) := by ring
      _ ≤ (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left hlog_div (by positivity)
  have herr : 4 * Real.log T + 22 ≤ (1 / (8 * Real.pi)) * T * Real.log T := by
    have h1 : 4 * Real.log T + 22 ≤ 5 * Real.log T := by linarith
    have h2 : 5 ≤ (1 / (8 * Real.pi)) * T := by
      rw [one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_d2, hT_ge200]
    nlinarith
  have hsub : (3 / (8 * Real.pi)) * T * Real.log T - (1 / (8 * Real.pi)) * T * Real.log T =
      (1 / (4 * Real.pi)) * T * Real.log T := by ring
  linarith

/-- **Kirila's sharp upper bound for discrete moments of `deriv riemannZeta`**: assuming the
Riemann hypothesis, for every real `k > 0`, the normalized `2k`-th discrete derivative moment
satisfies `zetaDerivMoment k T ≤ C * (Real.log T) ^ (k * (k + 2))` for all sufficiently large
`T` (Kirila, 2020, Theorem 1.1). -/
theorem kirila_zetaDerivMoment_upper_bound_proof (hRH : RiemannHypothesis)
    {k : ℝ} (hk : 0 < k) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      zetaDerivMoment k T ≤ C * (Real.log T) ^ (k * (k + 2)) := by
  obtain ⟨C_d, hC_d, T₁, _, hdyad⟩ := dyadic_zetaDerivMomentSum_bound hRH hk
  set T₂ : ℝ := max T₁ (Real.exp 25)
  have hT₂_e25 : Real.exp 25 ≤ T₂ := le_max_right T₁ (Real.exp 25)
  have hT₂_pos : 0 < T₂ := lt_of_lt_of_le (Real.exp_pos 25) hT₂_e25
  have hT₂_T₁ : T₁ ≤ T₂ := le_max_left T₁ (Real.exp 25)
  have hind : ∀ n : ℕ, ∀ T : ℝ, T₂ ≤ T → T ≤ (2 : ℝ) ^ n * T₂ →
      zetaDerivMomentSum k T ≤
        zetaDerivMomentSum k T₂ + 2 * C_d * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
    intro n
    induction n with
    | zero =>
      intro T hlo hhi
      have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by
        have := Real.add_one_le_exp (25 : ℝ); linarith)
      have hT_eq : T = T₂ := le_antisymm (by simpa using hhi) hlo
      rw [hT_eq]
      linarith [show 0 ≤ 2 * C_d * T₂ * (Real.log T₂) ^ (k ^ 2 + 2 * k + 1) by
        have hlog2 : 0 ≤ Real.log T₂ := Real.log_nonneg (by
          have := Real.add_one_le_exp (25 : ℝ); linarith)
        positivity]
    | succ m ih =>
      intro T hlo hhi
      have hlogT_ge1 : 1 ≤ Real.log T := by
        have h25 : 25 ≤ Real.log T := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 25) (hT₂_e25.trans hlo)
        linarith
      by_cases hle2 : T ≤ 2 * T₂
      · have hsub1 : RiemannZeta.PairCorrelation.zetaZerosIoc T₂ ⊆
            RiemannZeta.PairCorrelation.zetaZerosIoc T :=
          RiemannZeta.PairCorrelation.zetaZerosIoc_mono hlo
        have hsub2 : RiemannZeta.PairCorrelation.zetaZerosIoc T \
              RiemannZeta.PairCorrelation.zetaZerosIoc T₂ ⊆
            RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T₂) \
              RiemannZeta.PairCorrelation.zetaZerosIoc T₂ :=
          Finset.sdiff_subset_sdiff (RiemannZeta.PairCorrelation.zetaZerosIoc_mono hle2)
            Finset.Subset.rfl
        have hsplit : zetaDerivMomentSum k T = zetaDerivMomentSum k T₂ +
            ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T \
                RiemannZeta.PairCorrelation.zetaZerosIoc T₂,
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
                ‖deriv riemannZeta ρ‖ ^ (2 * k) := by
          simp only [zetaDerivMomentSum_def]
          rw [add_comm, Finset.sum_sdiff hsub1]
        have hlog2_le : Real.log T₂ ≤ Real.log T := Real.log_le_log hT₂_pos hlo
        have hlog2_pos : 0 < Real.log T₂ := by
          have : 25 ≤ Real.log T₂ := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 25) hT₂_e25
          linarith
        have hdy := hdyad hT₂_T₁
        have hdiff_le : ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T \
              RiemannZeta.PairCorrelation.zetaZerosIoc T₂,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
              ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
            C_d * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
          calc _ ≤ ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T₂) \
                    RiemannZeta.PairCorrelation.zetaZerosIoc T₂,
                  (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
                    ‖deriv riemannZeta ρ‖ ^ (2 * k) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ by positivity
            _ ≤ C_d * T₂ * (Real.log T₂) ^ (k ^ 2 + 2 * k + 1) := hdy
            _ ≤ C_d * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
                have hT_pos : 0 < T := lt_of_lt_of_le hT₂_pos hlo
                exact mul_le_mul (mul_le_mul_of_nonneg_left hlo hC_d.le)
                  (Real.rpow_le_rpow hlog2_pos.le hlog2_le (by positivity))
                  (by positivity) (by positivity)
        have hT_pos : 0 < T := lt_of_lt_of_le hT₂_pos hlo
        have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le hlog2_pos hlog2_le
        have hC_nn : 0 ≤ C_d * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by positivity
        linarith
      · push Not at hle2
        set T' : ℝ := T / 2
        have hT'_lo : T₂ ≤ T' := by dsimp only [T']; linarith
        have hT'_hi : T' ≤ (2 : ℝ) ^ m * T₂ := by
          rw [pow_succ'] at hhi; dsimp only [T']; linarith
        have h2T' : 2 * T' = T := by dsimp only [T']; ring
        have hsub1 : RiemannZeta.PairCorrelation.zetaZerosIoc T' ⊆
            RiemannZeta.PairCorrelation.zetaZerosIoc T :=
          RiemannZeta.PairCorrelation.zetaZerosIoc_mono (by dsimp only [T']; linarith)
        have hsplit : zetaDerivMomentSum k T = zetaDerivMomentSum k T' +
            ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T') \
                RiemannZeta.PairCorrelation.zetaZerosIoc T',
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
                ‖deriv riemannZeta ρ‖ ^ (2 * k) := by
          rw [h2T']; simp only [zetaDerivMomentSum_def]
          rw [add_comm, Finset.sum_sdiff hsub1]
        have hih := ih T' hT'_lo hT'_hi
        have hdy := hdyad (hT₂_T₁.trans hT'_lo)
        have hlog'_pos : 0 < Real.log T' := by
          have : 25 ≤ Real.log T' := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 25) (hT₂_e25.trans hT'_lo)
          linarith
        have hT_pos : 0 < T := lt_of_lt_of_le hT₂_pos hlo
        have hlogT_pos : 0 < Real.log T :=
          lt_of_lt_of_le hlog'_pos (Real.log_le_log (by linarith) (by dsimp only [T']; linarith))
        have hlog'_le : (Real.log T') ^ (k ^ 2 + 2 * k + 1) ≤
            (Real.log T) ^ (k ^ 2 + 2 * k + 1) :=
          Real.rpow_le_rpow hlog'_pos.le
            (Real.log_le_log (by linarith) (by dsimp only [T']; linarith)) (by positivity)
        have hcomb : 2 * C_d * T' * (Real.log T') ^ (k ^ 2 + 2 * k + 1) +
            C_d * T' * (Real.log T') ^ (k ^ 2 + 2 * k + 1) ≤
            2 * C_d * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
          calc _ = (3 / 2 : ℝ) * C_d * T * (Real.log T') ^ (k ^ 2 + 2 * k + 1) := by
                dsimp only [T']; ring
            _ ≤ (3 / 2 : ℝ) * C_d * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) :=
                mul_le_mul_of_nonneg_left hlog'_le (by positivity)
            _ ≤ 2 * C_d * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
                have hnn : 0 ≤ C_d * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by positivity
                linarith
        linarith
  set T₀ : ℝ := max T₂ (zetaDerivMomentSum k T₂ + 1)
  have hT₀_ge2 : (2 : ℝ) ≤ T₀ := by
    have h1 : (2 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
    exact (h1.trans hT₂_e25).trans (le_max_left _ _)
  refine ⟨4 * Real.pi * (1 + 2 * C_d), by positivity, T₀, hT₀_ge2, fun T hT ↦ ?_⟩
  have hT_T₂ : T₂ ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le hT₂_pos hT_T₂
  have hT_sum : zetaDerivMomentSum k T₂ + 1 ≤ T := (le_max_right _ _).trans hT
  have hT_e25 : Real.exp 25 ≤ T := hT₂_e25.trans hT_T₂
  have hlogT_ge : 25 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 25) hT_e25
  have hlogT_pos : 0 < Real.log T := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (T / T₂)
  have hT_le_pow : T ≤ (2 : ℝ) ^ n * T₂ := by
    have h1 : T / T₂ ≤ (2 : ℝ) ^ n := by
      have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.lt_two_pow_self).le
          _ = (2 : ℝ) ^ n := by push_cast; rfl
      linarith
    exact (div_le_iff₀ hT₂_pos).mp h1
  have hsum_le : zetaDerivMomentSum k T ≤
      (1 + 2 * C_d) * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
    have h1 := hind n T hT_T₂ hT_le_pow
    have hbase : zetaDerivMomentSum k T₂ ≤ T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by
      have hlog_ge1 : 1 ≤ (Real.log T) ^ (k ^ 2 + 2 * k + 1) :=
        Real.one_le_rpow (by linarith) (by positivity)
      calc zetaDerivMomentSum k T₂ ≤ T := by linarith
        _ = T * 1 := (mul_one T).symm
        _ ≤ T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) :=
            mul_le_mul_of_nonneg_left hlog_ge1 (by linarith)
    linarith
  have hzc_ge := zeroCount_ge_quarter_div_pi hT_e25
  have hzc_pos : 0 < RiemannZeta.PairCorrelation.zeroCount T :=
    lt_of_lt_of_le (by positivity) hzc_ge
  rw [zetaDerivMoment_def, div_le_iff₀ hzc_pos]
  have hexp : (Real.log T) ^ (k ^ 2 + 2 * k + 1) =
      (Real.log T) ^ (k * (k + 2)) * Real.log T := by
    conv_rhs => arg 2; rw [← Real.rpow_one (Real.log T)]
    rw [← Real.rpow_add hlogT_pos]; congr 1; ring
  calc zetaDerivMomentSum k T
      ≤ (1 + 2 * C_d) * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := hsum_le
    _ = (4 * Real.pi * (1 + 2 * C_d) * (Real.log T) ^ (k * (k + 2))) *
          ((1 / (4 * Real.pi)) * T * Real.log T) := by
        rw [hexp]; field_simp [Real.pi_ne_zero]
    _ ≤ (4 * Real.pi * (1 + 2 * C_d) * (Real.log T) ^ (k * (k + 2))) *
          RiemannZeta.PairCorrelation.zeroCount T :=
        mul_le_mul_of_nonneg_left hzc_ge (by positivity)

end PaperLib.ZetaDerivativeMoments

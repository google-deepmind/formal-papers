/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.ArrangementBeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.SimplexBeta.ArrangementBetaLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Varchenko's Arrangement Beta-Integral Determinant Formula

This module proves Varchenko's one-dimensional arrangement Beta-integral determinant formula for
all $n \ge 2$, strictly increasing real configurations $z_0 < z_1 < \dots < z_{n-1}$, arbitrary
complex exponents $\mathrm{Re}(\alpha_k) > -1$, and arbitrary ray branch constants
$c_-, c_+ : \mathrm{Fin}\,n \to \mathbb{C}$. Combining the real determinant evaluation for
$a_k > 2$ from `ArrangementBetaLimit` with coordinatewise holomorphic continuation of
`Complex.regArrangementBetaEntry` across the half-space $\mathrm{Re}(\alpha_k) > -1$ and the
branch-constant factorization from `ArrangementBeta`, it establishes both the standard
$(n - 1) \times (n - 1)$ determinant formula and its shifted-column minor corollary, together
with two hypothesis-sharpness counterexamples.

## Main declarations

* `Complex.det_regArrangementBetaEntry_not_eq_of_not_strictMono`,
  `Complex.not_intervalIntegrable_arrangementBeta_neg_half`: hypothesis-sharpness counterexamples
  for chamber monotonicity and endpoint integrability.
* `Complex.varchenko_arrangement_beta_determinant`: evaluation of the
  $(n - 1) \times (n - 1)$ regularized arrangement Beta determinant on
  $\mathrm{Re}(\alpha_k) > -1$.
* `Complex.varchenko_arrangement_beta_determinant_succ`: shifted-column minor on columns
  $r = 1, \dots, n - 1$ carrying the $(-1)^{n - 1}$ sign factor.

## References

* Alexander Varchenko, *Determinant of $\mathbb F_p$-hypergeometric solutions under ample
  reduction*, arXiv:2010.11275 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Set

namespace Complex

/-! ### 1. Hypothesis-Sharpness Counterexamples -/

/-- **Monotonicity sharpness**: for $n = 3$, the pairwise distinct but non-monotone real
configuration $z = (0, 2, 1)$ with $\alpha = (0, 0, 0)$, $c_- = (-1, -1, -1)$, and
$c_+ = (1, 1, 1)$ satisfies $\mathrm{Re}(\alpha_k) > -1$ and `Function.Injective z`, yet the
$2 \times 2$ regularized Beta determinant vanishes (since $z_2 = 1$ pierces $(z_0, z_1) = (0, 2)$)
while the product formula evaluates to $-1$. -/
theorem det_regArrangementBetaEntry_not_eq_of_not_strictMono :
    let z : Fin 3 → ℝ := ![0, 2, 1]
    let α : Fin 3 → ℂ := ![0, 0, 0]
    let cNeg : Fin 3 → ℂ := ![-1, -1, -1]
    let cPos : Fin 3 → ℂ := ![1, 1, 1]
    Function.Injective z ∧ (∀ k, -1 < (α k).re) ∧
      (Matrix.of fun j l : Fin 2 ↦ regArrangementBetaEntry z α cNeg cPos j l.castSucc).det ≠
        (∏ k : Fin 3, Complex.Gamma (α k + 1)) *
          reciprocalGamma ((∑ k : Fin 3, α k) + 1) *
          ∏ j : Fin 3, ∏ l ∈ Finset.univ.erase j,
            rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l) := by
  intro z α cNeg cPos
  have hz0 : z 0 = 0 := rfl
  have hz1 : z 1 = 2 := rfl
  have hz2 : z 2 = 1 := rfl
  have hαk : ∀ k : Fin 3, α k = 0 := fun k ↦ by fin_cases k <;> rfl
  have hcNeg : ∀ k : Fin 3, cNeg k = -1 := fun k ↦ by fin_cases k <;> rfl
  have hcPos : ∀ k : Fin 3, cPos k = 1 := fun k ↦ by fin_cases k <;> rfl
  have hinj : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  have hα : ∀ k : Fin 3, -1 < (α k).re := fun k ↦ by rw [hαk k]; simp
  refine ⟨hinj, hα, ?_⟩
  have hval01 : ∀ t ∈ Ioo (0 : ℝ) 1, arrangementMasterFn z α cNeg cPos t = 1 := by
    intro t ht
    have h0 : 0 < t - 0 := by linarith [ht.1]
    have h2 : t - 2 < 0 := by linarith [ht.2]
    have h1 : t - 1 < 0 := by linarith [ht.2]
    rw [arrangementMasterFn_apply, Fin.prod_univ_three, hz0, hz1, hz2, hαk 0, hαk 1, hαk 2,
      hcNeg 0, hcNeg 1, hcNeg 2, hcPos 0, hcPos 1, hcPos 2, rayPowerBranch_of_pos h0,
      rayPowerBranch_of_neg h2, rayPowerBranch_of_neg h1]
    simp only [cpow_zero]
    ring
  have hval12 : ∀ t ∈ Ioo (1 : ℝ) 2, arrangementMasterFn z α cNeg cPos t = -1 := by
    intro t ht
    have h0 : 0 < t - 0 := by linarith [ht.1]
    have h2 : t - 2 < 0 := by linarith [ht.2]
    have h1 : 0 < t - 1 := by linarith [ht.1]
    rw [arrangementMasterFn_apply, Fin.prod_univ_three, hz0, hz1, hz2, hαk 0, hαk 1, hαk 2,
      hcNeg 0, hcNeg 1, hcNeg 2, hcPos 0, hcPos 1, hcPos 2, rayPowerBranch_of_pos h0,
      rayPowerBranch_of_neg h2, rayPowerBranch_of_pos h1]
    simp only [cpow_zero]
    ring
  have hint01 : ∫ t in (0 : ℝ)..1, arrangementMasterFn z α cNeg cPos t = 1 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hval01,
      intervalIntegral.integral_const]
    simp
  have hint12 : ∫ t in (1 : ℝ)..2, arrangementMasterFn z α cNeg cPos t = -1 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hval12,
      intervalIntegral.integral_const]
    norm_num
  have hble01 : IntervalIntegrable (arrangementMasterFn z α cNeg cPos) volume 0 1 := by
    have hc : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Ioo (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hc.congr_fun (fun t ht ↦ (hval01 t ht).symm) measurableSet_Ioo
  have hble12 : IntervalIntegrable (arrangementMasterFn z α cNeg cPos) volume 1 2 := by
    have hc : IntegrableOn (fun _ : ℝ ↦ (-1 : ℂ)) (Ioo (1 : ℝ) 2) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact hc.congr_fun (fun t ht ↦ (hval12 t ht).symm) measurableSet_Ioo
  have hint02 : ∫ t in (0 : ℝ)..2, arrangementMasterFn z α cNeg cPos t = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hble01 hble12, hint01, hint12,
      add_neg_cancel]
  have hrow00 : regArrangementBetaEntry z α cNeg cPos 0 0 = 0 := by
    rw [regArrangementBetaEntry_of_eq z α cNeg cPos 0 (r := 0) rfl]
    change (((z 1 - z 0 : ℝ) : ℂ)⁻¹) *
      ((1 + α 0 + α 1) * (∫ t in z 0..z 1, arrangementMasterFn z α cNeg cPos t) +
        ∑ k ∈ ((Finset.univ : Finset (Fin 3)).erase 0).erase 1,
          α k * ∫ t in z 0..z 1,
            arrangementMasterFn z α cNeg cPos t * ((t - z 1 : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ)) = 0
    have hsum0 : ∑ k ∈ ((Finset.univ : Finset (Fin 3)).erase 0).erase 1,
        α k * ∫ t in z 0..z 1,
          arrangementMasterFn z α cNeg cPos t * ((t - z 1 : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hαk k, zero_mul]
    rw [hsum0, hz0, hz1, hint02, mul_zero, add_zero, mul_zero]
  have hrow01 : regArrangementBetaEntry z α cNeg cPos 0 1 = 0 := by
    rw [regArrangementBetaEntry_of_eq_succ z α cNeg cPos 0 (r := 1) rfl]
    change -(((z 1 - z 0 : ℝ) : ℂ)⁻¹) *
      ((1 + α 0 + α 1) * (∫ t in z 0..z 1, arrangementMasterFn z α cNeg cPos t) +
        ∑ k ∈ ((Finset.univ : Finset (Fin 3)).erase 0).erase 1,
          α k * ∫ t in z 0..z 1,
            arrangementMasterFn z α cNeg cPos t * ((t - z 0 : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ)) = 0
    have hsum0 : ∑ k ∈ ((Finset.univ : Finset (Fin 3)).erase 0).erase 1,
        α k * ∫ t in z 0..z 1,
          arrangementMasterFn z α cNeg cPos t * ((t - z 0 : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hαk k, zero_mul]
    rw [hsum0, hz0, hz1, hint02, mul_zero, add_zero, mul_zero]
  have hdet0 :
      (Matrix.of fun j l : Fin 2 ↦ regArrangementBetaEntry z α cNeg cPos j l.castSucc).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one, hrow00, hrow01, zero_mul,
      sub_zero]
  have hrhs :
      (∏ k : Fin 3, Complex.Gamma (α k + 1)) *
        reciprocalGamma ((∑ k : Fin 3, α k) + 1) *
        (∏ j : Fin 3, ∏ l ∈ Finset.univ.erase j,
          rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l)) = -1 := by
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [Fin.prod_univ_three, Fin.sum_univ_three, Fin.prod_univ_three, he0, he1, he2,
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
      hz0, hz1, hz2, hαk 0, hαk 1, hαk 2, hcNeg 0, hcNeg 1, hcNeg 2, hcPos 0, hcPos 1, hcPos 2,
      rayPowerBranch_of_neg (by norm_num : (0 : ℝ) - 2 < 0),
      rayPowerBranch_of_neg (by norm_num : (0 : ℝ) - 1 < 0),
      rayPowerBranch_of_pos (by norm_num : (0 : ℝ) < 2 - 0),
      rayPowerBranch_of_pos (by norm_num : (0 : ℝ) < 2 - 1),
      rayPowerBranch_of_pos (by norm_num : (0 : ℝ) < 1 - 0),
      rayPowerBranch_of_neg (by norm_num : (1 : ℝ) - 2 < 0)]
    simp only [zero_add, Gamma_one, reciprocalGamma_one, cpow_zero]
    norm_num
  rw [hdet0, hrhs]
  norm_num

/-- **Endpoint non-integrability sharpness**: for $z = (0, 1)$ and $\alpha = (-1/2, -1/2)$ (which
satisfies $\mathrm{Re}(\alpha_k) = -1/2 > -1$), the unregularized integrand
$\Phi(t) / (t - z_0)$ is not Lebesgue interval-integrable on $[0, 1]$, demonstrating why the
analytically continued entry `Complex.regArrangementBetaEntry` is essential in the strip
$-1 < \mathrm{Re}(\alpha_k) \le 0$. -/
theorem not_intervalIntegrable_arrangementBeta_neg_half :
    let z : Fin 2 → ℝ := ![0, 1]
    let α : Fin 2 → ℂ := ![-(1 / 2 : ℂ), -(1 / 2 : ℂ)]
    ¬ IntervalIntegrable
      (fun t : ℝ ↦ arrangementMasterFn z α 1 1 t / ((t - z 0 : ℝ) : ℂ)) volume (z 0) (z 1) := by
  intro z α hint
  have hint_ioc : IntegrableOn
      (fun t : ℝ ↦ arrangementMasterFn z α 1 1 t / ((t - 0 : ℝ) : ℂ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
  have hint_ioo : IntegrableOn
      (fun t : ℝ ↦ arrangementMasterFn z α 1 1 t / ((t - 0 : ℝ) : ℂ)) (Ioo (0 : ℝ) (1 / 2)) :=
    hint_ioc.mono_set fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hrpow_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
    (measurable_id.pow_const (-(3 / 2 : ℝ))).aestronglyMeasurable
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Ioo (0 : ℝ) (1 / 2)) := by
    refine Integrable.mono' hint_ioo.norm hrpow_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    have h1t_le : 1 - t ≤ 1 := by linarith
    have hmaster : arrangementMasterFn z α 1 1 t =
        (t : ℂ) ^ (-(1 / 2 : ℂ)) * ((1 - t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
      have hp0 : 0 < t - 0 := by linarith
      have hn1 : t - 1 < 0 := by linarith
      rw [arrangementMasterFn_apply, Fin.prod_univ_two]
      change rayPowerBranch (-(1 / 2 : ℂ)) 1 1 (t - 0) *
        rayPowerBranch (-(1 / 2 : ℂ)) 1 1 (t - 1) = _
      rw [rayPowerBranch_of_pos hp0, rayPowerBranch_of_neg hn1, sub_zero, neg_sub, one_mul, one_mul]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), hmaster, sub_zero, norm_div, norm_mul,
      norm_cpow_eq_rpow_re_of_pos ht0, norm_cpow_eq_rpow_re_of_pos h1t_pos, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
    rw [hre]
    have h1t_ge_one : 1 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg h1t_pos.le]
      exact one_le_inv₀ (Real.rpow_pos_of_pos h1t_pos _) |>.mpr
        (Real.rpow_le_one h1t_pos.le h1t_le (by norm_num))
    have ht_eq : t ^ (-(1 / 2 : ℝ)) / t = t ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]
      norm_num
    calc
      t ^ (-(3 / 2 : ℝ)) = (t ^ (-(1 / 2 : ℝ)) / t) * 1 := by rw [ht_eq, mul_one]
      _ ≤ (t ^ (-(1 / 2 : ℝ)) / t) * (1 - t) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) / t := by ring
  have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
    hrpow_int
  linarith

/-! ### 2. Coordinatewise Holomorphic Continuation to $\mathrm{Re}(\alpha_k) > -1$ -/

private lemma norm_cpow_mul_log_le {ε M_u u : ℝ} {w₀ w : ℂ} (hε : 0 < ε)
    (hw₀ : w₀.re = -1 + 4 * ε) (hw : w ∈ Metric.ball w₀ ε) (hu₀ : 0 < u) (huM : u ≤ M_u) :
    ‖((u : ℝ) : ℂ) ^ w * Complex.log ((u : ℝ) : ℂ)‖ ≤
      max (1 / ε) (M_u ^ (max 0 (w₀.re + ε)) * M_u * M_u ^ (max 0 (1 - 2 * ε))) *
        u ^ (-1 + 2 * ε) := by
  set C : ℝ := max (1 / ε) (M_u ^ (max 0 (w₀.re + ε)) * M_u * M_u ^ (max 0 (1 - 2 * ε)))
  have hw_dist : ‖w - w₀‖ < ε := Complex.dist_eq w w₀ ▸ Metric.mem_ball.mp hw
  have hre_abs : |w.re - w₀.re| < ε := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm (w - w₀)).trans_lt hw_dist
  have hre_lo : -1 + 3 * ε ≤ w.re := by linarith [(abs_lt.mp hre_abs).1]
  have hre_hi : w.re ≤ w₀.re + ε := by linarith [(abs_lt.mp hre_abs).2]
  have hnorm_cpow : ‖((u : ℝ) : ℂ) ^ w‖ = u ^ w.re := Complex.norm_cpow_eq_rpow_re_of_pos hu₀ w
  have hnorm_log : ‖Complex.log ((u : ℝ) : ℂ)‖ = |Real.log u| := by
    rw [← Complex.ofReal_log hu₀.le, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, hnorm_cpow, hnorm_log]
  by_cases hu1 : u ≤ 1
  · have hpow_le : u ^ w.re ≤ u ^ (-1 + 3 * ε) :=
      Real.rpow_le_rpow_of_exponent_ge hu₀ hu1 hre_lo
    have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu₀.le hu1
    have hlog_eq : |Real.log u| = Real.log u⁻¹ := by
      rw [abs_of_nonpos hlog_nonpos, Real.log_inv]
    have hv_pos : 0 < u⁻¹ := inv_pos.mpr hu₀
    have hpow : (u⁻¹) ^ ε = u ^ (-ε) :=
      (Real.inv_rpow hu₀.le ε).trans (Real.rpow_neg hu₀.le ε).symm
    have hlog_pow : ε * Real.log u⁻¹ ≤ u ^ (-ε) := by
      rw [← Real.log_rpow hv_pos ε, hpow]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu₀ (-ε))]
    have hlog_le : |Real.log u| ≤ (1 / ε) * u ^ (-ε) := by
      rw [hlog_eq]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hprod_le : u ^ w.re * |Real.log u| ≤ (1 / ε) * u ^ (-1 + 2 * ε) := by
      calc
        u ^ w.re * |Real.log u|
          ≤ u ^ (-1 + 3 * ε) * ((1 / ε) * u ^ (-ε)) :=
            mul_le_mul hpow_le hlog_le (abs_nonneg _) (Real.rpow_nonneg hu₀.le _)
        _ = (1 / ε) * (u ^ (-1 + 3 * ε) * u ^ (-ε)) := by ring
        _ = (1 / ε) * u ^ (-1 + 2 * ε) := by
            rw [← Real.rpow_add hu₀]
            congr 2
            ring
    exact hprod_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu₀.le _))
  · have hu1' : 1 ≤ u := (not_le.mp hu1).le
    have hMu0 : 0 ≤ M_u := by linarith
    have hpow_le : u ^ w.re ≤ M_u ^ (max 0 (w₀.re + ε)) := by
      calc
        u ^ w.re ≤ u ^ (max 0 (w₀.re + ε)) :=
          Real.rpow_le_rpow_of_exponent_le hu1' (hre_hi.trans (le_max_right _ _))
        _ ≤ M_u ^ (max 0 (w₀.re + ε)) :=
          Real.rpow_le_rpow hu₀.le huM (le_max_left _ _)
    have hlog_le : |Real.log u| ≤ M_u := by
      rw [abs_of_nonneg (Real.log_nonneg hu1')]
      linarith [Real.log_le_sub_one_of_pos hu₀]
    have h1_le : 1 ≤ M_u ^ (max 0 (1 - 2 * ε)) * u ^ (-1 + 2 * ε) := by
      have hpow_inv : u ^ (1 - 2 * ε) ≤ M_u ^ (max 0 (1 - 2 * ε)) := by
        calc
          u ^ (1 - 2 * ε) ≤ u ^ (max 0 (1 - 2 * ε)) :=
            Real.rpow_le_rpow_of_exponent_le hu1' (le_max_right _ _)
          _ ≤ M_u ^ (max 0 (1 - 2 * ε)) :=
            Real.rpow_le_rpow hu₀.le huM (le_max_left _ _)
      have hcancel : u ^ (1 - 2 * ε) * u ^ (-1 + 2 * ε) = 1 := by
        rw [← Real.rpow_add hu₀, show (1 - 2 * ε) + (-1 + 2 * ε) = 0 by ring, Real.rpow_zero]
      calc
        1 = u ^ (1 - 2 * ε) * u ^ (-1 + 2 * ε) := hcancel.symm
        _ ≤ M_u ^ (max 0 (1 - 2 * ε)) * u ^ (-1 + 2 * ε) :=
            mul_le_mul_of_nonneg_right hpow_inv (Real.rpow_nonneg hu₀.le _)
    have hprod_le : u ^ w.re * |Real.log u| ≤
        (M_u ^ (max 0 (w₀.re + ε)) * M_u) * (M_u ^ (max 0 (1 - 2 * ε)) * u ^ (-1 + 2 * ε)) := by
      have hm : u ^ w.re * |Real.log u| ≤ M_u ^ (max 0 (w₀.re + ε)) * M_u :=
        mul_le_mul hpow_le hlog_le (abs_nonneg _) (Real.rpow_nonneg hMu0 _)
      calc
        u ^ w.re * |Real.log u| = (u ^ w.re * |Real.log u|) * 1 := (mul_one _).symm
        _ ≤ (M_u ^ (max 0 (w₀.re + ε)) * M_u) *
              (M_u ^ (max 0 (1 - 2 * ε)) * u ^ (-1 + 2 * ε)) :=
            mul_le_mul hm h1_le zero_le_one (mul_nonneg (Real.rpow_nonneg hMu0 _) hMu0)
    have hprod_le' : u ^ w.re * |Real.log u| ≤
        (M_u ^ (max 0 (w₀.re + ε)) * M_u * M_u ^ (max 0 (1 - 2 * ε))) * u ^ (-1 + 2 * ε) := by
      linarith [show (M_u ^ (max 0 (w₀.re + ε)) * M_u) *
          (M_u ^ (max 0 (1 - 2 * ε)) * u ^ (-1 + 2 * ε)) =
        (M_u ^ (max 0 (w₀.re + ε)) * M_u * M_u ^ (max 0 (1 - 2 * ε))) * u ^ (-1 + 2 * ε) by ring]
    exact hprod_le'.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu₀.le _))

private lemma rayPowerBranch_ones_eq_abs {α : ℂ} {u : ℝ} (hu : u ≠ 0) :
    rayPowerBranch α 1 1 u = ((|u| : ℝ) : ℂ) ^ α := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · rw [rayPowerBranch_of_neg hneg, one_mul, abs_of_neg hneg]
  · rw [rayPowerBranch_of_pos hpos, one_mul, abs_of_pos hpos]

private lemma norm_rayPowerBranch_ones_eq {α : ℂ} {u : ℝ} (hu : u ≠ 0) :
    ‖rayPowerBranch α 1 1 u‖ = |u| ^ α.re := by
  rw [rayPowerBranch_ones_eq_abs hu, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hu)]

private lemma sub_ne_zero_of_mem_Ioo {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (j : Fin (n - 1)) {t : ℝ} (ht : t ∈ Ioo (z ⟨j.val, by omega⟩) (z ⟨j.val + 1, by omega⟩))
    (k : Fin n) : t - z k ≠ 0 := by
  rcases le_or_gt k.val j.val with hk | hk
  · have hzk : z k ≤ z ⟨j.val, by omega⟩ := hz.monotone (Fin.le_def.mpr hk)
    linarith [ht.1]
  · have hzk : z ⟨j.val + 1, by omega⟩ ≤ z k := hz.monotone (Fin.le_def.mpr (by dsimp; omega))
    linarith [ht.2]

private lemma differentiableOn_integral_master_mul {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    {α : Fin n → ℂ} (hα : ∀ k, -1 < (α k).re) (k₀ : Fin n) (j : Fin (n - 1))
    {q : ℝ → ℂ} (hq_cont : ContinuousOn q (Icc (z ⟨j.val, by omega⟩) (z ⟨j.val + 1, by omega⟩))) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ t in z ⟨j.val, by omega⟩..z ⟨j.val + 1, by omega⟩,
        arrangementMasterFn z (Function.update α k₀ w) 1 1 t * q t)
      {w : ℂ | -1 < w.re} := by
  let j₀ : Fin n := ⟨j.val, by omega⟩
  let j₁ : Fin n := ⟨j.val + 1, by omega⟩
  have hz_lt : z j₀ < z j₁ := hz (by simp [j₀, j₁, Fin.lt_def])
  intro w₀ hw₀
  have hw₀_re : -1 < w₀.re := hw₀
  let ε : ℝ := (w₀.re + 1) / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hw₀_eps : w₀.re = -1 + 4 * ε := by dsimp only [ε]; ring
  let s : Set ℂ := Metric.ball w₀ ε
  have hs_nhds : s ∈ nhds w₀ := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)
  have hmem_re : ∀ w ∈ s, -1 + 3 * ε < w.re ∧ w.re < w₀.re + ε := by
    intro w hw
    have hw_dist : ‖w - w₀‖ < ε := Complex.dist_eq w w₀ ▸ Metric.mem_ball.mp hw
    have hre_abs : |w.re - w₀.re| < ε := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm (w - w₀)).trans_lt hw_dist
    exact ⟨by linarith [(abs_lt.mp hre_abs).1], by linarith [(abs_lt.mp hre_abs).2]⟩
  let rest : ℝ → ℂ := fun t ↦
    (∏ k ∈ Finset.univ.erase k₀, rayPowerBranch (α k) 1 1 (t - z k)) * q t
  let F : ℂ → ℝ → ℂ := fun w t ↦
    arrangementMasterFn z (Function.update α k₀ w) 1 1 t * q t
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    ((|t - z k₀| : ℝ) : ℂ) ^ w * Complex.log ((|t - z k₀| : ℝ) : ℂ) * rest t
  have hq_uIcc : ContinuousOn q (uIcc (z j₀) (z j₁)) := uIcc_of_le hz_lt.le ▸ hq_cont
  have hF_int : ∀ w ∈ s, IntervalIntegrable (F w) volume (z j₀) (z j₁) := by
    intro w hw
    have hw_re : -1 < w.re := by linarith [(hmem_re w hw).1]
    have hβ_re : ∀ k : Fin n, -1 < (Function.update α k₀ w k).re := by
      intro k
      by_cases hk : k = k₀
      · subst hk; simpa using hw_re
      · rw [Function.update_of_ne hk]; exact hα k
    exact (intervalIntegrable_arrangementMasterFn hz hβ_re 1 1 j).mul_continuousOn hq_uIcc
  have hF_meas : ∀ᶠ w in nhds w₀,
      AEStronglyMeasurable (F w) (volume.restrict (uIoc (z j₀) (z j₁))) := by
    filter_upwards [hs_nhds] with w hw
    rw [uIoc_of_le hz_lt.le]
    exact (hF_int w hw).1.aestronglyMeasurable
  have hFw₀_int : IntervalIntegrable (F w₀) volume (z j₀) (z j₁) :=
    hF_int w₀ (Metric.mem_ball_self hε_pos)
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (uIoc (z j₀) (z j₁))) := by
    let G : ℝ → ℂ := fun t ↦ Complex.log ((|t - z k₀| : ℝ) : ℂ) * F w₀ t
    have hG_meas : AEStronglyMeasurable G (volume.restrict (uIoc (z j₀) (z j₁))) := by
      have hlog_meas : Measurable (fun t : ℝ ↦ Complex.log ((|t - z k₀| : ℝ) : ℂ)) :=
        Complex.measurable_log.comp (Complex.continuous_ofReal.measurable.comp
          (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
      rw [uIoc_of_le hz_lt.le]
      exact hlog_meas.aestronglyMeasurable.mul hFw₀_int.1.aestronglyMeasurable
    have hG_ae : G =ᵐ[volume.restrict (uIoc (z j₀) (z j₁))] F' w₀ := by
      have hne1 : ∀ᵐ t ∂volume, t ≠ z j₁ :=
        mem_ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        ae_restrict_of_ae hne1] with t ht ht_ne
      rw [uIoc_of_le hz_lt.le] at ht
      have ht_oo : t ∈ Ioo (z j₀) (z j₁) := ⟨ht.1, lt_of_le_of_ne ht.2 ht_ne⟩
      have htk₀ : t - z k₀ ≠ 0 := sub_ne_zero_of_mem_Ioo hz j ht_oo k₀
      dsimp only [G, F', F, rest]
      rw [arrangementMasterFn_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        Function.update_self]
      simp only [Pi.one_apply]
      rw [rayPowerBranch_ones_eq_abs htk₀]
      have hprod_eq : (∏ k ∈ Finset.univ.erase k₀,
            rayPowerBranch (Function.update α k₀ w₀ k) 1 1 (t - z k)) =
          ∏ k ∈ Finset.univ.erase k₀, rayPowerBranch (α k) 1 1 (t - z k) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hprod_eq]
      ring
    exact hG_meas.congr hG_ae
  obtain ⟨M_q0, hM_q0⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  let M_q : ℝ := max 0 M_q0
  have hM_q : ∀ t ∈ Icc (z j₀) (z j₁), ‖q t‖ ≤ M_q := fun t ht ↦
    (hM_q0 t ht).trans (le_max_right _ _)
  let M_u : ℝ := max (|z j₀ - z k₀|) (|z j₁ - z k₀|) + 1
  let C : ℝ := max (1 / ε) (M_u ^ (max 0 (w₀.re + ε)) * M_u * M_u ^ (max 0 (1 - 2 * ε)))
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  let a_bound : Fin n → ℝ := Function.update (fun k ↦ (α k).re) k₀ (-1 + 2 * ε)
  have h_bound_re : ∀ k : Fin n, -1 < ((a_bound k : ℝ) : ℂ).re := by
    intro k
    rw [Complex.ofReal_re]
    by_cases hk : k = k₀
    · subst hk; simp only [a_bound, Function.update_self]; linarith
    · simp only [a_bound, Function.update_of_ne hk]; exact hα k
  let bound : ℝ → ℝ := fun t ↦
    C * M_q * ‖arrangementMasterFn z (fun k ↦ (a_bound k : ℂ)) 1 1 t‖
  have hbound_int : IntervalIntegrable bound volume (z j₀) (z j₁) :=
    (intervalIntegrable_arrangementMasterFn hz h_bound_re 1 1 j).norm.const_mul (C * M_q)
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc (z j₀) (z j₁) → ∀ w ∈ s, ‖F' w t‖ ≤ bound t := by
    have hne1 : ∀ᵐ t ∂volume, t ≠ z j₁ :=
      mem_ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne1] with t ht_ne ht w hw
    rw [uIoc_of_le hz_lt.le] at ht
    have ht_oo : t ∈ Ioo (z j₀) (z j₁) := ⟨ht.1, lt_of_le_of_ne ht.2 ht_ne⟩
    have htk₀ : t - z k₀ ≠ 0 := sub_ne_zero_of_mem_Ioo hz j ht_oo k₀
    have hu₀ : 0 < |t - z k₀| := abs_pos.mpr htk₀
    have huM : |t - z k₀| ≤ M_u := by
      have ht_lo : z j₀ - z k₀ ≤ t - z k₀ := sub_le_sub_right ht_oo.1.le (z k₀)
      have ht_hi : t - z k₀ ≤ z j₁ - z k₀ := sub_le_sub_right ht_oo.2.le (z k₀)
      have habs_le : |t - z k₀| ≤ max (|z j₀ - z k₀|) (|z j₁ - z k₀|) := by
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) ht_lo),
          le_trans ht_hi (le_trans (le_abs_self _) (le_max_right _ _))⟩
      dsimp only [M_u]
      linarith
    have hc_pow := norm_cpow_mul_log_le hε_pos hw₀_eps hw hu₀ huM
    have hrest_norm : ‖rest t‖ ≤
        (∏ k ∈ Finset.univ.erase k₀, |t - z k| ^ (α k).re) * M_q := by
      dsimp only [rest]
      rw [norm_mul, norm_prod]
      have hprod_norm : (∏ k ∈ Finset.univ.erase k₀, ‖rayPowerBranch (α k) 1 1 (t - z k)‖) =
          ∏ k ∈ Finset.univ.erase k₀, |t - z k| ^ (α k).re := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        exact norm_rayPowerBranch_ones_eq (sub_ne_zero_of_mem_Ioo hz j ht_oo k)
      rw [hprod_norm]
      exact mul_le_mul_of_nonneg_left (hM_q t (Ioo_subset_Icc_self ht_oo))
        (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hbound_eq : bound t =
        C * |t - z k₀| ^ (-1 + 2 * ε) *
          ((∏ k ∈ Finset.univ.erase k₀, |t - z k| ^ (α k).re) * M_q) := by
      dsimp only [bound]
      rw [arrangementMasterFn_apply, norm_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      simp only [Pi.one_apply]
      have hk₀_norm : ‖rayPowerBranch (a_bound k₀ : ℂ) 1 1 (t - z k₀)‖ =
          |t - z k₀| ^ (-1 + 2 * ε) := by
        rw [norm_rayPowerBranch_ones_eq htk₀, Complex.ofReal_re]
        simp only [a_bound, Function.update_self]
      have hother_norm : (∏ k ∈ Finset.univ.erase k₀,
            ‖rayPowerBranch (a_bound k : ℂ) 1 1 (t - z k)‖) =
          ∏ k ∈ Finset.univ.erase k₀, |t - z k| ^ (α k).re := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [norm_rayPowerBranch_ones_eq (sub_ne_zero_of_mem_Ioo hz j ht_oo k),
          Complex.ofReal_re]
        simp only [a_bound, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hk₀_norm, hother_norm]
      ring
    rw [hbound_eq]
    dsimp only [F']
    rw [norm_mul]
    exact mul_le_mul hc_pow hrest_norm (norm_nonneg _)
      (mul_nonneg hC0 (Real.rpow_nonneg (abs_nonneg _) _))
  have h_diff : ∀ᵐ t ∂volume,
      t ∈ uIoc (z j₀) (z j₁) → ∀ w ∈ s, HasDerivAt (F · t) (F' w t) w := by
    have hne1 : ∀ᵐ t ∂volume, t ≠ z j₁ :=
      mem_ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne1] with t ht_ne ht w _
    rw [uIoc_of_le hz_lt.le] at ht
    have ht_oo : t ∈ Ioo (z j₀) (z j₁) := ⟨ht.1, lt_of_le_of_ne ht.2 ht_ne⟩
    have htk₀ : t - z k₀ ≠ 0 := sub_ne_zero_of_mem_Ioo hz j ht_oo k₀
    have hc_ne : ((|t - z k₀| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_pos.mpr htk₀).ne'
    have hpow_d : HasDerivAt (fun w : ℂ ↦ ((|t - z k₀| : ℝ) : ℂ) ^ w)
        (((|t - z k₀| : ℝ) : ℂ) ^ w * Complex.log ((|t - z k₀| : ℝ) : ℂ)) w := by
      simpa only [mul_one] using (hasDerivAt_id' w).const_cpow (Or.inl hc_ne)
    have hmul_d : HasDerivAt (fun w : ℂ ↦ ((|t - z k₀| : ℝ) : ℂ) ^ w * rest t) (F' w t) w :=
      hpow_d.mul_const (rest t)
    refine hmul_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' ↦ ?_)
    dsimp only [F, rest]
    rw [arrangementMasterFn_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      Function.update_self]
    simp only [Pi.one_apply]
    rw [rayPowerBranch_ones_eq_abs htk₀]
    have hprod_eq : (∏ k ∈ Finset.univ.erase k₀,
          rayPowerBranch (Function.update α k₀ w' k) 1 1 (t - z k)) =
        ∏ k ∈ Finset.univ.erase k₀, rayPowerBranch (α k) 1 1 (t - z k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hprod_eq]
    ring
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    hFw₀_int hF'_meas h_bound hbound_int h_diff).2
  exact hd.differentiableAt.differentiableWithinAt

private lemma differentiableOn_regArrangementBetaEntry_update {n : ℕ} {z : Fin n → ℝ}
    (hz : StrictMono z) {α : Fin n → ℂ} (hα : ∀ k, -1 < (α k).re) (k₀ : Fin n)
    (j : Fin (n - 1)) (r : Fin n) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ regArrangementBetaEntry z (Function.update α k₀ w) 1 1 j r)
      {w : ℂ | -1 < w.re} := by
  let j₀ : Fin n := ⟨j.val, by omega⟩
  let j₁ : Fin n := ⟨j.val + 1, by omega⟩
  have hz_lt : z j₀ < z j₁ := hz (by simp [j₀, j₁, Fin.lt_def])
  have hcoord : ∀ k : Fin n, DifferentiableOn ℂ (fun w : ℂ ↦ Function.update α k₀ w k)
      {w : ℂ | -1 < w.re} := fun k ↦ by
    by_cases hk : k = k₀
    · subst hk
      simpa only [Function.update_self] using differentiable_fun_id.differentiableOn
    · simp_rw [Function.update_of_ne hk]
      exact differentiableOn_const _
  have hinv_cont : ∀ k : Fin n, k.val ≠ j.val → k.val ≠ j.val + 1 →
      ContinuousOn (fun t : ℝ ↦ (((t - z k : ℝ) : ℂ))⁻¹) (Icc (z j₀) (z j₁)) := by
    intro k hk₀ hk₁
    refine ContinuousOn.inv₀
      (continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn fun t ht ↦ ?_
    rw [Complex.ofReal_ne_zero]
    intro hsub
    have htk : t = z k := sub_eq_zero.mp hsub
    rcases lt_or_gt_of_ne (show k ≠ j₀ by simp [Fin.ext_iff, j₀, hk₀]) with hklt | hkgt
    · have hzk : z k < z j₀ := hz hklt
      linarith [ht.1]
    · have hkj₁ : j₁ < k := by
        simp only [Fin.lt_def, j₀, j₁] at hkgt ⊢
        omega
      have hzk : z j₁ < z k := hz hkj₁
      linarith [ht.2]
  by_cases hr : r.val ≠ j.val ∧ r.val ≠ j.val + 1
  · have heq : (fun w : ℂ ↦ regArrangementBetaEntry z (Function.update α k₀ w) 1 1 j r) =
        fun w : ℂ ↦ Function.update α k₀ w r *
          ∫ t in z j₀..z j₁,
            arrangementMasterFn z (Function.update α k₀ w) 1 1 t *
              (((t - z r : ℝ) : ℂ))⁻¹ := by
      funext w
      rw [regArrangementBetaEntry_of_ne z _ 1 1 j hr.1 hr.2, arrangementBetaEntry_apply]
      rfl
    rw [heq]
    exact (hcoord r).mul (differentiableOn_integral_master_mul hz hα k₀ j (hinv_cont r hr.1 hr.2))
  · by_cases hr₁ : r.val = j.val + 1
    · have heq : (fun w : ℂ ↦ regArrangementBetaEntry z (Function.update α k₀ w) 1 1 j r) =
          fun w : ℂ ↦ -(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
            ((1 + Function.update α k₀ w j₀ + Function.update α k₀ w j₁) *
              (∫ t in z j₀..z j₁, arrangementMasterFn z (Function.update α k₀ w) 1 1 t) +
              ∑ k ∈ (Finset.univ.erase j₀).erase j₁, Function.update α k₀ w k *
                ∫ t in z j₀..z j₁,
                  arrangementMasterFn z (Function.update α k₀ w) 1 1 t *
                    (((t - z j₀ : ℝ) : ℂ) * (((t - z k : ℝ) : ℂ))⁻¹)) := by
        funext w
        rw [regArrangementBetaEntry_of_eq_succ z _ 1 1 j hr₁]
        simp only [div_eq_mul_inv, mul_assoc]
        rfl
      rw [heq]
      refine (differentiableOn_const _).mul (((((differentiableOn_const 1).add (hcoord j₀)).add
        (hcoord j₁)).mul ?_).add (DifferentiableOn.fun_sum fun k hk ↦ (hcoord k).mul ?_))
      · simpa only [mul_one] using
          differentiableOn_integral_master_mul hz hα k₀ j (q := fun _ ↦ 1) continuousOn_const
      · rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hk₀ : k.val ≠ j.val := fun h ↦ hk.2.1 (Fin.ext h)
        have hk₁ : k.val ≠ j.val + 1 := fun h ↦ hk.1 (Fin.ext h)
        have hq : ContinuousOn (fun t : ℝ ↦ ((t - z j₀ : ℝ) : ℂ) * (((t - z k : ℝ) : ℂ))⁻¹)
            (Icc (z j₀) (z j₁)) :=
          (continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn.mul
            (hinv_cont k hk₀ hk₁)
        exact differentiableOn_integral_master_mul hz hα k₀ j hq
    · have hr₀ : r.val = j.val := by tauto
      have heq : (fun w : ℂ ↦ regArrangementBetaEntry z (Function.update α k₀ w) 1 1 j r) =
          fun w : ℂ ↦ (((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
            ((1 + Function.update α k₀ w j₀ + Function.update α k₀ w j₁) *
              (∫ t in z j₀..z j₁, arrangementMasterFn z (Function.update α k₀ w) 1 1 t) +
              ∑ k ∈ (Finset.univ.erase j₀).erase j₁, Function.update α k₀ w k *
                ∫ t in z j₀..z j₁,
                  arrangementMasterFn z (Function.update α k₀ w) 1 1 t *
                    (((t - z j₁ : ℝ) : ℂ) * (((t - z k : ℝ) : ℂ))⁻¹)) := by
        funext w
        rw [regArrangementBetaEntry_of_eq z _ 1 1 j hr₀]
        simp only [div_eq_mul_inv, mul_assoc]
        rfl
      rw [heq]
      refine (differentiableOn_const _).mul (((((differentiableOn_const 1).add (hcoord j₀)).add
        (hcoord j₁)).mul ?_).add (DifferentiableOn.fun_sum fun k hk ↦ (hcoord k).mul ?_))
      · simpa only [mul_one] using
          differentiableOn_integral_master_mul hz hα k₀ j (q := fun _ ↦ 1) continuousOn_const
      · rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hk₀ : k.val ≠ j.val := fun h ↦ hk.2.1 (Fin.ext h)
        have hk₁ : k.val ≠ j.val + 1 := fun h ↦ hk.1 (Fin.ext h)
        have hq : ContinuousOn (fun t : ℝ ↦ ((t - z j₁ : ℝ) : ℂ) * (((t - z k : ℝ) : ℂ))⁻¹)
            (Icc (z j₀) (z j₁)) :=
          (continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn.mul
            (hinv_cont k hk₀ hk₁)
        exact differentiableOn_integral_master_mul hz hα k₀ j hq

private lemma differentiableOn_varchenko_rhs_update {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (α : Fin n → ℂ) (k₀ : Fin n) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦
        (∏ k : Fin n, Complex.Gamma (Function.update α k₀ w k + 1)) *
          reciprocalGamma ((∑ k : Fin n, Function.update α k₀ w k) + 1) *
          ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
            rayPowerBranch (Function.update α k₀ w l) 1 1 (z j - z l))
      {w : ℂ | -1 < w.re} := by
  let U : Set ℂ := {w : ℂ | -1 < w.re}
  have hgam : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∏ k : Fin n, Complex.Gamma (Function.update α k₀ w k + 1)) U := by
    refine DifferentiableOn.fun_finsetProd fun k _ ↦ ?_
    by_cases hk : k = k₀
    · subst hk
      intro w hw
      have hw1 : ∀ m : ℕ, w + 1 ≠ -(m : ℂ) := by
        intro m hm
        have hre : -1 < w.re := hw
        have hm_re := congrArg Complex.re hm
        simp only [add_re, one_re, neg_re, natCast_re] at hm_re
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s + 1)) w :=
        (Complex.differentiableAt_Gamma (w + 1) hw1).comp w
          (differentiableAt_id.add (differentiableAt_const 1))
      simpa only [Function.update_self] using hd.differentiableWithinAt
    · simp_rw [Function.update_of_ne hk]
      exact differentiableOn_const _
  have hrec : DifferentiableOn ℂ
      (fun w : ℂ ↦ reciprocalGamma ((∑ k : Fin n, Function.update α k₀ w k) + 1)) U := by
    have hsum : Differentiable ℂ (fun w : ℂ ↦ (∑ k : Fin n, Function.update α k₀ w k) + 1) := by
      refine (Differentiable.fun_sum fun k _ ↦ ?_).add (differentiable_const 1)
      by_cases hk : k = k₀
      · subst hk; simpa only [Function.update_self] using differentiable_fun_id
      · simp_rw [Function.update_of_ne hk]; exact differentiable_const _
    exact (differentiable_reciprocalGamma.comp hsum).differentiableOn
  have hbranch : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
        rayPowerBranch (Function.update α k₀ w l) 1 1 (z j - z l)) U := by
    refine DifferentiableOn.fun_finsetProd fun j _ ↦ DifferentiableOn.fun_finsetProd fun l hl ↦ ?_
    have hne : z j - z l ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (Finset.ne_of_mem_erase hl).symm)
    by_cases hl₀ : l = k₀
    · subst hl₀
      have hcpow : Differentiable ℂ
          (fun w : ℂ ↦ ((|z j - z l| : ℝ) : ℂ) ^ w) := fun w ↦
        ((hasDerivAt_id' w).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (abs_pos.mpr hne).ne'))).differentiableAt
      have heq : (fun w : ℂ ↦ rayPowerBranch (Function.update α l w l) 1 1 (z j - z l)) =
          fun w : ℂ ↦ ((|z j - z l| : ℝ) : ℂ) ^ w := by
        funext w
        rw [Function.update_self, rayPowerBranch_ones_eq_abs hne]
      rw [heq]
      exact hcpow.differentiableOn
    · simp_rw [Function.update_of_ne hl₀]
      exact differentiableOn_const _
  exact (hgam.mul hrec).mul hbranch

private lemma varchenko_ones_of_real_gt_two {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℝ}
    (hz : StrictMono z) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) :
    (Matrix.of fun j l : Fin (n - 1) ↦
        regArrangementBetaEntry z (fun k ↦ (a k : ℂ)) 1 1 j ⟨l.val, by omega⟩).det =
      (∏ k : Fin n, Complex.Gamma ((a k : ℂ) + 1)) *
        reciprocalGamma ((∑ k : Fin n, (a k : ℂ)) + 1) *
        ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
          rayPowerBranch (a l : ℂ) 1 1 (z j - z l) := by
  have ha1 : ∀ k, 1 < a k := fun k ↦ by linarith [ha k]
  let M_real : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of fun j l ↦ Real.arrangementBetaEntry z a j ⟨l.val, by omega⟩
  have hmat : (Matrix.of fun j l : Fin (n - 1) ↦
        regArrangementBetaEntry z (fun k ↦ (a k : ℂ)) 1 1 j ⟨l.val, by omega⟩) =
      M_real.map Complex.ofRealHom := by
    ext j l
    simp only [Matrix.of_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, M_real]
    exact Complex.regArrangementBetaEntry_ofReal_eq hz ha1 j ⟨l.val, by omega⟩
  have hdet_real := Real.det_arrangementBetaEntry_eq hn hz ha
  have hsum_pos : 0 < (∑ k : Fin n, a k) + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h0 : 0 < a 0 := by linarith [ha 0]
    have hs : 0 ≤ ∑ k : Fin (m + 2), a k :=
      Finset.sum_nonneg fun k _ ↦ by linarith [ha k]
    linarith
  have hsum_re : 0 < ((∑ k : Fin n, (a k : ℂ)) + 1).re := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]
    exact hsum_pos
  have hsum_gam : reciprocalGamma ((∑ k : Fin n, (a k : ℂ)) + 1) =
      ((Real.Gamma ((∑ k : Fin n, a k) + 1) : ℝ) : ℂ)⁻¹ := by
    rw [reciprocalGamma_of_re_pos hsum_re, ← Complex.ofReal_sum, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.Gamma_ofReal]
  have hprod_c : (∏ k : Fin n, Complex.Gamma ((a k : ℂ) + 1)) =
      ((∏ k : Fin n, Real.Gamma (a k + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal]
  rw [hmat]
  change (Complex.ofRealHom.mapMatrix M_real).det = _
  rw [← Complex.ofRealHom.map_det, Complex.ofRealHom_eq_coe]
  rw [hdet_real, Complex.ofReal_mul, Complex.ofReal_div, hprod_c, hsum_gam,
    Complex.arrangementPairProd_ofReal_eq hz a, div_eq_mul_inv]

private lemma varchenko_ones_partial {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℝ} (hz : StrictMono z) :
    ∀ d : ℕ, d ≤ n → ∀ α : Fin n → ℂ, (∀ k, -1 < (α k).re) →
      (∀ k : Fin n, d ≤ k.val → ∃ r : ℝ, 2 < r ∧ α k = (r : ℂ)) →
      (Matrix.of fun j l : Fin (n - 1) ↦
          regArrangementBetaEntry z α 1 1 j ⟨l.val, by omega⟩).det =
        (∏ k : Fin n, Complex.Gamma (α k + 1)) *
          reciprocalGamma ((∑ k : Fin n, α k) + 1) *
          ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
            rayPowerBranch (α l) 1 1 (z j - z l) := by
  intro d
  induction d with
  | zero =>
    intro _ α _ hreal
    have hchoose : ∀ k : Fin n, 2 < Classical.choose (hreal k (Nat.zero_le k.val)) ∧
        α k = ((Classical.choose (hreal k (Nat.zero_le k.val)) : ℝ) : ℂ) :=
      fun k ↦ Classical.choose_spec (hreal k (Nat.zero_le k.val))
    let a : Fin n → ℝ := fun k ↦ Classical.choose (hreal k (Nat.zero_le k.val))
    have hα_eq : α = fun k ↦ (a k : ℂ) := funext fun k ↦ (hchoose k).2
    rw [hα_eq]
    exact varchenko_ones_of_real_gt_two hn hz fun k ↦ (hchoose k).1
  | succ d ih =>
    intro hd α hα hreal
    let k₀ : Fin n := ⟨d, by omega⟩
    let U : Set ℂ := {w : ℂ | -1 < w.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt (-1 : ℝ)).isPreconnected
    let lhsFn : ℂ → ℂ := fun w ↦
      (Matrix.of fun j l : Fin (n - 1) ↦
        regArrangementBetaEntry z (Function.update α k₀ w) 1 1 j ⟨l.val, by omega⟩).det
    let rhsFn : ℂ → ℂ := fun w ↦
      (∏ k : Fin n, Complex.Gamma (Function.update α k₀ w k + 1)) *
        reciprocalGamma ((∑ k : Fin n, Function.update α k₀ w k) + 1) *
        ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
          rayPowerBranch (Function.update α k₀ w l) 1 1 (z j - z l)
    have hlhs_diff : DifferentiableOn ℂ lhsFn U := by
      have hdet_eq : lhsFn = fun w : ℂ ↦ ∑ σ : Equiv.Perm (Fin (n - 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ l : Fin (n - 1),
              regArrangementBetaEntry z (Function.update α k₀ w) 1 1 (σ l) ⟨l.val, by omega⟩ := by
        funext w
        dsimp only [lhsFn]
        rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Matrix.of_apply]
      rw [hdet_eq]
      refine DifferentiableOn.fun_sum fun σ _ ↦ (differentiableOn_const _).mul
        (DifferentiableOn.fun_finsetProd fun l _ ↦
          differentiableOn_regArrangementBetaEntry_update hz hα k₀ (σ l) ⟨l.val, by omega⟩)
    have hrhs_diff : DifferentiableOn ℂ rhsFn U :=
      differentiableOn_varchenko_rhs_update hz α k₀
    have heq_gt_two : ∀ r : ℝ, 2 < r → lhsFn (r : ℂ) = rhsFn (r : ℂ) := by
      intro r hr
      have hβ_re : ∀ k : Fin n, -1 < (Function.update α k₀ (r : ℂ) k).re := by
        intro k
        by_cases hk : k = k₀
        · subst hk; simp only [Function.update_self, Complex.ofReal_re]; linarith
        · rw [Function.update_of_ne hk]; exact hα k
      have hβ_real : ∀ k : Fin n, d ≤ k.val →
          ∃ s : ℝ, 2 < s ∧ Function.update α k₀ (r : ℂ) k = (s : ℂ) := by
        intro k hk
        by_cases hkk₀ : k = k₀
        · subst hkk₀; exact ⟨r, hr, Function.update_self _ _ _⟩
        · have hk_succ : d + 1 ≤ k.val := by
            have hk_ne : k.val ≠ d := fun h ↦ hkk₀ (Fin.ext h)
            omega
          rw [Function.update_of_ne hkk₀]
          exact hreal k hk_succ
      exact ih (by omega) (Function.update α k₀ (r : ℂ)) hβ_re hβ_real
    have h3_mem : (3 : ℂ) ∈ U := by
      change -1 < ((3 : ℂ).re)
      norm_num
    have h3_clos : (3 : ℂ) ∈ closure ({w : ℂ | lhsFn w = rhsFn w} \ {(3 : ℂ)}) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      let r : ℝ := 3 + min (δ / 2) 1
      have hr2 : 2 < r := by
        have hmin : 0 < min (δ / 2) 1 := lt_min (by positivity) zero_lt_one
        dsimp only [r]; linarith
      have hr3 : r ≠ 3 := by
        have hmin : 0 < min (δ / 2) 1 := lt_min (by positivity) zero_lt_one
        dsimp only [r]; linarith
      refine ⟨(r : ℂ), ⟨heq_gt_two r hr2, ?_⟩, ?_⟩
      · simp only [Set.mem_singleton_iff]
        intro h
        have hc : ((r : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by simpa using h
        exact hr3 (Complex.ofReal_injective hc)
      · rw [Complex.dist_eq]
        have hsub : ((3 : ℂ) - (r : ℂ)) = ((-(min (δ / 2) 1) : ℝ) : ℂ) := by
          dsimp only [r]; push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (lt_min (by positivity) zero_lt_one)]
        exact (min_le_left _ _).trans_lt (by linarith)
    have heq_on : Set.EqOn lhsFn rhsFn U :=
      (hlhs_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_mem_closure
        (hrhs_diff.analyticOnNhd hU_open) hU_pre h3_mem h3_clos
    have hres := heq_on (hα k₀)
    have hupd : Function.update α k₀ (α k₀) = α := Function.update_eq_self k₀ α
    simpa only [lhsFn, rhsFn, hupd] using hres

/-! ### 3. Varchenko's Arrangement Beta-Integral Determinant Theorem and Corollary -/

/-- **Varchenko's Arrangement Beta-Integral Determinant Theorem**
(A. N. Varchenko, *Beta-function of Euler, Vandermonde's determinant, Legendre's equation, and
critical values of linear functions on a configuration of hyperplanes. I*, Izv. Akad. Nauk SSSR
Ser. Mat. 53 (1989), no. 6, 1206–1235, Theorem 1.1; A. N. Varchenko, *Determinant formula for
Selberg's integrals*, Funct. Anal. Appl. 25 (1991), no. 4, 304–305):
for $n \ge 2$, any strictly increasing real point configuration $z_0 < z_1 < \dots < z_{n-1}$,
any exponents $\alpha_0, \dots, \alpha_{n-1} \in \mathbb{C}$ with $\mathrm{Re}(\alpha_k) > -1$, and
any ray branch constants $c_-, c_+ : \mathrm{Fin}\,n \to \mathbb{C}$, the $(n - 1) \times (n - 1)$
matrix of analytically continued chamber Beta integrals
$(B^{\mathrm{reg}}_{j, l})_{0 \le j, l < n - 1}$ has determinant
$\left(\prod_{k=0}^{n-1} \Gamma(\alpha_k + 1)\right)
\mathrm{reciprocalGamma}\!\left(\sum_{k=0}^{n-1} \alpha_k + 1\right)
\prod_{j=0}^{n-1} \prod_{l \neq j} (z_j - z_l)^{\alpha_l}$. -/
theorem varchenko_arrangement_beta_determinant {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℝ}
    (hz : StrictMono z) {α cNeg cPos : Fin n → ℂ} (hα : ∀ k, -1 < (α k).re) :
    (Matrix.of fun j l : Fin (n - 1) ↦
      regArrangementBetaEntry z α cNeg cPos j ⟨l.val, by omega⟩).det =
      (∏ k : Fin n, Complex.Gamma (α k + 1)) *
        reciprocalGamma ((∑ k : Fin n, α k) + 1) *
        ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
          rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l) := by
  have hones := varchenko_ones_partial hn hz n le_rfl α hα fun k hk ↦ absurd k.isLt (not_lt.mpr hk)
  have hfac := det_regArrangementBetaEntry_eq_branch_mul_ones hz α cNeg cPos
  rw [hfac.1, hfac.2, hones]
  ring

private lemma det_succ_eq_neg_one_pow_mul_det_castSucc {m : ℕ} (B : Fin m → Fin (m + 1) → ℂ)
    (hB : ∀ j : Fin m, ∑ r : Fin (m + 1), B j r = 0) :
    (Matrix.of fun j l : Fin m ↦ B j l.succ).det =
      (-1 : ℂ) ^ m * (Matrix.of fun j l : Fin m ↦ B j l.castSucc).det := by
  rcases m with _ | k
  · simp
  · rw [← Matrix.det_transpose (Matrix.of fun j l : Fin (k + 1) ↦ B j l.succ),
      ← Matrix.det_transpose (Matrix.of fun j l : Fin (k + 1) ↦ B j l.castSucc)]
    let w : Fin (k + 2) → Fin (k + 1) → ℂ := fun r j ↦ B j r
    let u₁ : Fin (k + 1) → Fin (k + 1) → ℂ := fun l ↦ w l.succ
    let u₀ : Fin (k + 1) → Fin (k + 1) → ℂ := fun l ↦ w l.castSucc
    change (Matrix.detRowAlternating : AlternatingMap ℂ (Fin (k + 1) → ℂ) ℂ (Fin (k + 1))) u₁ =
      (-1 : ℂ) ^ (k + 1) *
        (Matrix.detRowAlternating : AlternatingMap ℂ (Fin (k + 1) → ℂ) ℂ (Fin (k + 1))) u₀
    set D : AlternatingMap ℂ (Fin (k + 1) → ℂ) ℂ (Fin (k + 1)) := Matrix.detRowAlternating
    have hw_last : w (Fin.last (k + 1)) = -∑ i : Fin (k + 1), w i.castSucc := by
      ext j
      have hsum := hB j
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [Pi.neg_apply, Finset.sum_apply, w]
      exact eq_neg_of_add_eq_zero_right hsum
    have hu₁_upd : u₁ = Function.update u₁ (Fin.last k) (-∑ i : Fin (k + 1), w i.castSucc) := by
      ext l j
      by_cases hl : l = Fin.last k
      · subst hl
        simp only [Function.update_self, u₁, Fin.succ_last, hw_last]
      · simp [Function.update_of_ne hl]
    have hD_upd : D u₁ = -D (Function.update u₁ (Fin.last k) (w 0)) := by
      conv_lhs => rw [hu₁_upd]
      rw [D.map_update_neg, D.map_update_sum, Fin.sum_univ_succ, Fin.castSucc_zero]
      have htail : ∑ r : Fin k, D (Function.update u₁ (Fin.last k) (w r.succ.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hcast_eq : w r.succ.castSucc = u₁ r.castSucc := by
          have hfin : r.succ.castSucc = r.castSucc.succ := by
            ext; simp
          simp [u₁, hfin]
        rw [hcast_eq]
        have hne : Fin.last k ≠ r.castSucc := (Fin.castSucc_lt_last r).ne'
        refine D.map_eq_zero_of_eq _ ?_ hne
        rw [Function.update_self, Function.update_of_ne hne.symm]
      rw [htail, add_zero]
    have hrot : Function.update u₁ (Fin.last k) (w 0) = u₀ ∘ finRotate (k + 1) := by
      ext l j
      by_cases hl : l = Fin.last k
      · subst hl
        simp [u₀]
      · have hlt : l.val < k := by
          have := l.isLt
          have hval : l.val ≠ k := fun h ↦ hl (Fin.ext h)
          omega
        simp [Function.update_of_ne hl, finRotate_of_lt hlt, u₁, u₀, w, Fin.succ, Fin.castSucc]
    rw [hD_upd, hrot, D.map_perm, sign_finRotate (k + 1)]
    simp only [Nat.add_sub_cancel, Units.smul_def, zsmul_eq_mul, pow_succ']
    push_cast
    ring

/-- **Shifted-column corollary of Varchenko's arrangement Beta-integral determinant**:
evaluating the minor on columns $r = 1, \dots, n - 1$ multiplies the determinant on columns
$r = 0, \dots, n - 2$ by $(-1)^{n - 1}$. -/
theorem varchenko_arrangement_beta_determinant_succ {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℝ}
    (hz : StrictMono z) {α cNeg cPos : Fin n → ℂ} (hα : ∀ k, -1 < (α k).re) :
    (Matrix.of fun j l : Fin (n - 1) ↦
      regArrangementBetaEntry z α cNeg cPos j ⟨l.val + 1, by omega⟩).det =
      (-1 : ℂ) ^ (n - 1) * (∏ k : Fin n, Complex.Gamma (α k + 1)) *
        reciprocalGamma ((∑ k : Fin n, α k) + 1) *
        ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
          rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hB : ∀ j : Fin (k + 1), ∑ r : Fin (k + 2), regArrangementBetaEntry z α cNeg cPos j r = 0 :=
    fun j ↦ sum_regArrangementBetaEntry_eq_zero hz hα cNeg cPos j
  have hshift := det_succ_eq_neg_one_pow_mul_det_castSucc
    (fun j : Fin (k + 1) ↦ fun r : Fin (k + 2) ↦ regArrangementBetaEntry z α cNeg cPos j r) hB
  have hmat₁ : (Matrix.of fun j l : Fin (k + 2 - 1) ↦
      regArrangementBetaEntry z α cNeg cPos j ⟨l.val + 1, by omega⟩) =
      (Matrix.of fun j l : Fin (k + 1) ↦ regArrangementBetaEntry z α cNeg cPos j l.succ) := by
    rfl
  have hmat₀ : (Matrix.of fun j l : Fin (k + 2 - 1) ↦
      regArrangementBetaEntry z α cNeg cPos j ⟨l.val, by omega⟩) =
      (Matrix.of fun j l : Fin (k + 1) ↦ regArrangementBetaEntry z α cNeg cPos j l.castSucc) := by
    rfl
  rw [hmat₁, hshift, ← hmat₀, varchenko_arrangement_beta_determinant hn hz hα]
  change (-1 : ℂ) ^ (k + 1) * _ = (-1 : ℂ) ^ (k + 1) * _ * _ * _
  ring

end Complex
end

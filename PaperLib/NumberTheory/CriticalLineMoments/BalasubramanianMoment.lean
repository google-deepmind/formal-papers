/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.Balasubramanian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Extensions of Balasubramanian's Critical-Line Second-Moment Error Estimate

This module extends `PaperLib.NumberTheory.CriticalLineMoments.Balasubramanian`
(`RiemannZeta.riemannZeta_balasubramanian_secondMoment` and
`RiemannZeta.atkinsonMain_sub_hardyLittlewoodMain`) with unconditional vertical-line bounds and
sharpness counterexamples for arbitrary $\sigma > 1$ and $\theta < 1$ under standard Lean axioms,
together with extensions for exponents $a \ge 1/3$, $o(T^{1/2})$, and
short-shift increments.

## Main declarations

- `RiemannZeta.norm_riemannZeta_add_mul_I_le_of_one_lt_re`,
  `RiemannZeta.integral_norm_riemannZeta_add_mul_I_sq_le_of_one_lt_re`: unconditional uniform
  pointwise and mean-square bounds on every vertical line $\sigma > 1$ under standard Lean axioms.
- `RiemannZeta.not_secondMoment_powerError_of_one_lt_re`: sharpness witness showing that shifting
  off the critical line to any $\sigma > 1$ violates any $O(T^\theta)$ ($\theta < 1$) remainder
  relative to `hardyLittlewoodMain`, proved under standard Lean axioms.
- `RiemannZeta.not_atkinsonMain_sub_hardyLittlewoodMain_isBigO_rpow_lt_one`: unconditional witness
  that `atkinsonMain T - hardyLittlewoodMain T = (1 - γ) T` is not $O(T^\theta)$ for any
  $\theta < 1$.
- `RiemannZeta.zetaMeanSq_sub_hardyLittlewoodMain_isBigO_of_ge`,
  `RiemannZeta.zetaMeanSq_sub_hardyLittlewoodMain_isLittleO_sqrt`,
  `RiemannZeta.zetaMeanSq_add_sub_zetaMeanSq_isBigO`: analytic
  consequences.

## References

* Jan Moser, *Jacob's ladders and wander from Hardy-Littlewood integral (1918) to the
  $ζ$-Platonic cube form of equivalent of the Fermat-Wiles theorem*, arXiv:2610.37723 (2026)
  (source licensed under CC BY 4.0).
-/

open Asymptotics Complex Filter MeasureTheory Real Set Topology

namespace RiemannZeta

public section

/-! ### 1. Unconditional Base-Case Bounds and Sharpness Witnesses ($\sigma > 1$) -/

private lemma summable_nat_add_one_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-σ) := by
  have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ σ)⁻¹ := Real.summable_nat_rpow_inv.mpr hσ
  have h1 : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ σ)⁻¹ :=
    h0.comp_injective Nat.succ_injective
  refine h1.congr fun n ↦ ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hn, Nat.cast_add, Nat.cast_one]

/-- Unconditional vertical-line bound for any $\sigma > 1$:
$\lvert \zeta(\sigma + it) \rvert \le \sum_{n=0}^\infty (n + 1)^{-\sigma}$ for all
$t \in \mathbb{R}$. -/
theorem norm_riemannZeta_add_mul_I_le_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hsre : 1 < s.re := by simp [s, hσ]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsre]
  have hhas : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-σ) := summable_nat_add_one_rpow_neg hσ
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ ((n : ℝ) + 1) ^ (-σ) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div, norm_inv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, show s.re = σ by simp [s],
      ← Real.rpow_neg hn_pos.le]
  have hsumm_norm : Summable fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ s‖ :=
    hhas.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsumm_norm).trans (hsumm_norm.tsum_le_tsum hterm hhas)

private lemma continuous_norm_riemannZeta_add_mul_I_sq {σ : ℝ} (hσ : 1 < σ) :
    Continuous fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  have hc : Continuous fun t : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  exact hc.norm.pow 2

/-- Unconditional second-moment upper bound on $\mathrm{Re}(s) = \sigma > 1$:
$\int_0^T \lvert \zeta(\sigma + it) \rvert^2\,dt \le
\bigl(\sum_{n=0}^\infty (n + 1)^{-\sigma}\bigr)^2 T$ for all $T \ge 0$. -/
theorem integral_norm_riemannZeta_add_mul_I_sq_le_of_one_lt_re {σ : ℝ} (hσ : 1 < σ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      (∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)) ^ 2 * T := by
  let M : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) volume 0 T :=
    (continuous_norm_riemannZeta_add_mul_I_sq hσ).intervalIntegrable 0 T
  calc
    ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ ∫ _ in (0 : ℝ)..T, M ^ 2 := by
          refine intervalIntegral.integral_mono_on hT hint intervalIntegrable_const fun t _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_riemannZeta_add_mul_I_le_of_one_lt_re hσ t) 2
    _ = M ^ 2 * T := by simp [mul_comm]

/-- Unconditional hypothesis-sharpness witness under standard Lean axioms: for any $\sigma > 1$
and $\theta < 1$, shifting off the critical line to $\mathrm{Re}(s) = \sigma$ violates any
$O(T^\theta)$ asymptotic remainder relative to `hardyLittlewoodMain`. -/
theorem not_secondMoment_powerError_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) {θ : ℝ} (hθ : θ < 1) :
    ¬ ((fun T : ℝ ↦
        (∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          hardyLittlewoodMain T) =O[atTop] fun T : ℝ ↦ T ^ θ) := by
  intro hO
  let M : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)
  let A : ℝ := |2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)| + M ^ 2
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hdiv : (fun T : ℝ ↦ T ^ θ) =o[atTop] fun T : ℝ ↦ T := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT h0
      exact absurd h0 hT.ne'
    · have hlt : θ - 1 < 0 := sub_neg.mpr hθ
      refine (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub hT, Real.rpow_one]
  have hO_T : (fun T : ℝ ↦
      (∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
        hardyLittlewoodMain T) =o[atTop] fun T : ℝ ↦ T :=
    hO.trans_isLittleO hdiv
  obtain ⟨T, hT_bnd, hT_log, hT_ge⟩ :=
    ((hO_T.bound (by norm_num : (0 : ℝ) < 1 / 2)).and
      ((hlog.eventually_gt_atTop (A + 1)).and (eventually_ge_atTop (1 : ℝ)))).exists
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge
  have hint_le : ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      M ^ 2 * T :=
    integral_norm_riemannZeta_add_mul_I_sq_le_of_one_lt_re hσ hT_pos.le
  have hHL_ge : T * Real.log T - A * T ≤
      hardyLittlewoodMain T -
        ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hardyLittlewoodMain_def]
    have hcoeff : -|2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)| ≤
        2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi) := neg_abs_le _
    have hmul : -|2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)| * T ≤
        (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) * T :=
      mul_le_mul_of_nonneg_right hcoeff hT_pos.le
    dsimp only [A]
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hT_pos.le] at hT_bnd
  have hsub_le : hardyLittlewoodMain T -
      ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      (1 / 2 : ℝ) * T := by
    have := (abs_le.mp hT_bnd).1
    linarith
  have hT_gt : (A + 1) * T < Real.log T * T := mul_lt_mul_of_pos_right hT_log hT_pos
  linarith

/-- Unconditional sharpness witness under standard Lean axioms: because $1 - \gamma > 0$,
the difference `atkinsonMain T - hardyLittlewoodMain T = (1 - γ) T` strictly dominates $T^\theta$
for every exponent $\theta < 1$ (in particular $\theta = 1/3 + \delta < 1$). -/
theorem not_atkinsonMain_sub_hardyLittlewoodMain_isBigO_rpow_lt_one {θ : ℝ} (hθ : θ < 1) :
    ¬ ((fun T : ℝ ↦ atkinsonMain T - hardyLittlewoodMain T) =O[atTop] fun T : ℝ ↦ T ^ θ) := by
  intro hO
  have h1γ : 0 < 1 - Real.eulerMascheroniConstant := by
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hdiv : (fun T : ℝ ↦ T ^ θ) =o[atTop] fun T : ℝ ↦ T := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT h0
      exact absurd h0 hT.ne'
    · refine (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub hT, Real.rpow_one]
  have hO_lo := hO.trans_isLittleO hdiv
  obtain ⟨T, hT_bnd, hT_pos⟩ :=
    ((hO_lo.bound (half_pos h1γ)).and (eventually_gt_atTop (0 : ℝ))).exists
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hT_pos.le] at hT_bnd
  rw [atkinsonMain_sub_hardyLittlewoodMain, abs_of_pos (mul_pos h1γ hT_pos)] at hT_bnd
  nlinarith

/-! ### 2. Consequences -/

/-- Balasubramanian's remainder bound extended to every exponent $a \ge 1/3$ and $\delta > 0$:
`zetaMeanSq T - hardyLittlewoodMain T = O(T ^ (a + δ))`. -/
theorem zetaMeanSq_sub_hardyLittlewoodMain_isBigO_of_ge {a : ℝ} (ha : 1 / 3 ≤ a)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) := by
  have hbase := riemannZeta_balasubramanian_secondMoment hδ
  have hcmp : (fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ)) =O[atTop] fun T : ℝ ↦ T ^ (a + δ) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
    have hTpos : 0 < T := zero_lt_one.trans_le hT1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  exact hbase.trans hcmp

/-- Strong square-root little-$o$ bound on the critical line:
`zetaMeanSq T - hardyLittlewoodMain T = o(T ^ (1 / 2))` as $T \to \infty$. -/
theorem zetaMeanSq_sub_hardyLittlewoodMain_isLittleO_sqrt :
    (fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =o[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) := by
  have hbase := riemannZeta_balasubramanian_secondMoment (by norm_num : (0 : ℝ) < 1 / 12)
  have hlo : (fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + 1 / 12)) =o[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT h0
      exact absurd h0 (Real.rpow_pos_of_pos hT _).ne'
    · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [← Real.rpow_sub hT]
      norm_num
  exact hbase.trans_isLittleO hlo

/-- Short-shift increment bound along the critical line: for any fixed $h \in \mathbb{R}$ and
$\delta > 0$, `zetaMeanSq (T + h) - zetaMeanSq T = O(T ^ (1 / 3 + δ))` as $T \to \infty$. -/
theorem zetaMeanSq_add_sub_zetaMeanSq_isBigO (h : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦ zetaMeanSq (T + h) - zetaMeanSq T) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) := by
  have hR := riemannZeta_balasubramanian_secondMoment hδ
  have hR_shift : (fun T : ℝ ↦ zetaMeanSq (T + h) - hardyLittlewoodMain (T + h)) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) := by
    have hcomp := hR.comp_tendsto (tendsto_id.atTop_add (tendsto_const_nhds (x := h)))
    have hrpow : (fun T : ℝ ↦ (T + h) ^ ((1 / 3 : ℝ) + δ)) =O[atTop]
        fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) := by
      rw [isBigO_iff]
      refine ⟨2 ^ ((1 / 3 : ℝ) + δ), ?_⟩
      filter_upwards [eventually_ge_atTop (max 1 (2 * |h|))] with T hT
      have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
      have hTh : |h| ≤ T / 2 := by
        have := (le_max_right (1 : ℝ) (2 * |h|)).trans hT
        linarith
      have hlo : 0 < T + h := by linarith [(abs_le.mp hTh).1]
      have hhi : T + h ≤ 2 * T := by linarith [(abs_le.mp hTh).2]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlo.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ T) _),
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ T)]
      exact Real.rpow_le_rpow hlo.le hhi (by positivity)
    exact hcomp.trans hrpow
  have hHL_diff : (fun T : ℝ ↦ hardyLittlewoodMain (T + h) - hardyLittlewoodMain T) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) := by
    let C₀ : ℝ := 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)
    have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt hardyLittlewoodMain (Real.log u + C₀) u := by
      intro u hu
      have hfn : hardyLittlewoodMain = fun x : ℝ ↦
          x * Real.log x + (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) * x :=
        funext hardyLittlewoodMain_def
      rw [hfn]
      have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log u + 1) u := by
        have hm := (hasDerivAt_id u).fun_mul (Real.hasDerivAt_log hu.ne')
        refine hm.congr_deriv ?_
        dsimp only [id]
        field_simp [hu.ne']
      have h2 := (hasDerivAt_id u).const_mul
        (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi))
      refine (h1.add h2).congr_deriv ?_
      dsimp only [C₀]
      ring
    have hlog_o : (fun T : ℝ ↦ Real.log T) =o[atTop] fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) :=
      isLittleO_log_rpow_atTop (by positivity)
    have hconst_o : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) := by
      refine isLittleO_const_left.mpr (Or.inr ?_)
      exact tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by positivity))
    have hbd_O : (fun T : ℝ ↦ |h| * (Real.log (2 * T) + |C₀|)) =O[atTop]
        fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) := by
      have hlog2 : (fun T : ℝ ↦ Real.log (2 * T)) =O[atTop] fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) := by
        have hcomp : (fun T : ℝ ↦ Real.log 2 + Real.log T) =O[atTop]
            fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) :=
          ((hconst_o.isBigO.const_mul_left (Real.log 2)).add hlog_o.isBigO).congr'
            (Eventually.of_forall fun T ↦ by ring) (EventuallyEq.refl _ _)
        refine hcomp.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        exact (Real.log_mul two_ne_zero hT.ne').symm
      exact ((hlog2.add (hconst_o.isBigO.const_mul_left |C₀|)).const_mul_left |h|).congr'
        (Eventually.of_forall fun T ↦ by ring) (EventuallyEq.refl _ _)
    rw [isBigO_iff] at hbd_O ⊢
    obtain ⟨C, hC_ev⟩ := hbd_O
    refine ⟨C, ?_⟩
    filter_upwards [hC_ev, eventually_ge_atTop (max 2 (2 * |h| + 1))] with T hC hT
    have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
    have hTh : |h| + 1 / 2 ≤ T / 2 := by
      have := (le_max_right (2 : ℝ) (2 * |h| + 1)).trans hT
      linarith
    have hlo_pos : 0 < T - |h| := by linarith
    have hdiff_le : |hardyLittlewoodMain (T + h) - hardyLittlewoodMain T| ≤
        |h| * (Real.log (2 * T) + |C₀|) := by
      rcases eq_or_ne h 0 with rfl | hh
      · simp
      · have hmvt : ∃ ξ ∈ Set.Icc (T - |h|) (T + |h|),
            hardyLittlewoodMain (T + h) - hardyLittlewoodMain T = (Real.log ξ + C₀) * h := by
          rcases lt_or_gt_of_ne hh with hneg | hpos
          · have hlt : T + h < T := by linarith
            have hcont : ContinuousOn hardyLittlewoodMain (Set.Icc (T + h) T) := fun x hx ↦
              (hderiv x
                (by linarith [hlo_pos, neg_abs_le h, hx.1])).continuousAt.continuousWithinAt
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope hardyLittlewoodMain
              (fun x ↦ Real.log x + C₀) hlt hcont
              fun x hx ↦ hderiv x (by linarith [hlo_pos, neg_abs_le h, hx.1])
            refine ⟨ξ, ⟨by linarith [hξ.1, neg_abs_le h],
              by linarith [hξ.2, abs_nonneg h]⟩, ?_⟩
            have hne : T - (T + h) ≠ 0 := by linarith
            rw [hslope]
            field_simp [hne]
            ring
          · have hlt : T < T + h := by linarith
            have hcont : ContinuousOn hardyLittlewoodMain (Set.Icc T (T + h)) := fun x hx ↦
              (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope hardyLittlewoodMain
              (fun x ↦ Real.log x + C₀) hlt hcont fun x hx ↦ hderiv x (by linarith [hx.1])
            refine ⟨ξ, ⟨by linarith [hξ.1, abs_nonneg h],
              by linarith [hξ.2, le_abs_self h]⟩, ?_⟩
            have hne : (T + h) - T ≠ 0 := by linarith
            rw [hslope]
            field_simp [hne]
            ring
        obtain ⟨ξ, ⟨hξ_lo, hξ_hi⟩, hmvt_eq⟩ := hmvt
        have hξ_ge1 : 1 ≤ ξ := by linarith [hlo_pos]
        have hξ_pos : 0 < ξ := by linarith
        have hξ_le2T : ξ ≤ 2 * T := by linarith
        have hlog_nn : 0 ≤ Real.log ξ := Real.log_nonneg hξ_ge1
        have hlog_le : Real.log ξ ≤ Real.log (2 * T) := Real.log_le_log hξ_pos hξ_le2T
        rw [hmvt_eq, abs_mul, mul_comm _ |h|]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
        calc
          |Real.log ξ + C₀| ≤ |Real.log ξ| + |C₀| := abs_add_le _ _
          _ = Real.log ξ + |C₀| := by rw [abs_of_nonneg hlog_nn]
          _ ≤ Real.log (2 * T) + |C₀| := by linarith [hlog_le]
    rw [Real.norm_eq_abs] at hC ⊢
    have hbd_nn : 0 ≤ |h| * (Real.log (2 * T) + |C₀|) := by
      have hlog2_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
      positivity
    rw [abs_of_nonneg hbd_nn] at hC
    exact hdiff_le.trans hC
  have hsum := (hR_shift.add hHL_diff).sub hR
  refine hsum.congr' (Eventually.of_forall fun T ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Pi.sub_apply, Pi.add_apply]
  ring

end

end RiemannZeta

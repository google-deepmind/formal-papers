/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Phase

import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Real-Order Olver Turning-Point Phase and Bessel Derivative Zeros

This module establishes the real-order Olver turning-point phase API for `Real.realBesselPhase`
and constructs the strictly increasing enumeration `Real.besselJDerivPosZero ν k` of the positive
zeros of `deriv (Real.besselJ ν)` across all real orders `ν ≥ 0`:

1. **Real-order Olver turning-point phase API** (`Real.realBesselPhase`): boundary vanishing on
   `(-∞, 0)` in order and on `(-∞, ν]` in argument, closed form on `[ν, ∞)`, exact derivative
   `√(x^2 - ν^2) / x` on `(ν, ∞)` for all `ν ≥ 0`, global continuity and monotonicity, strict
   monotonicity on `[ν, ∞)`, and linear large-argument asymptotics
   `realBesselPhase ν x - (x - ν * π / 2) → 0`.
2. **Real-order Bessel derivative zeros** (`Real.besselJDerivPosZero`): 0-indexed enumeration of
   the positive zeros of `deriv (Real.besselJ ν)` for all `ν ≥ 0`, agreeing with
   `Real.besselJDerivNatZero` on `ℕ`, satisfying `ν < besselJDerivPosZero ν k` for `ν ≥ 0`,
   `besselJDerivPosZero ν 0 < besselJOrderZero ν 1` for `ν > 0`, and the Airy-scale turning-point
   separation `√(ν^2 + ν^(4 / 3)) < besselJOrderZero ν 1` for `ν ≥ 1`.

## Main declarations

* `Real.realBesselPhase_of_lt_zero`, `Real.realBesselPhase_of_le`, `Real.realBesselPhase_self`,
  `Real.realBesselPhase_of_ge`, `Real.realBesselPhase_zero_left`,
  `Real.realBesselPhase_zero_of_nonneg`, `Real.hasDerivAt_realBesselPhase`,
  `Real.continuous_realBesselPhase`, `Real.strictMonoOn_realBesselPhase`,
  `Real.monotone_realBesselPhase`, `Real.realBesselPhase_nonneg`, `Real.realBesselPhase_pos`,
  `Real.realBesselPhase_le_sqrt_pow_three_div`, `Real.tendsto_realBesselPhase_sub_linear`,
  `Real.tendsto_realBesselPhase_atTop`.
* `Real.besselJDerivPosZero`, `Real.besselJDerivPosZero_def`,
  `Real.besselJDerivPosZero_zero`, `Real.besselJDerivPosZero_succ`,
  `Real.besselJDerivPosZero_natCast`, `Real.besselJDerivPosZero_zero_order`,
  `Real.strictMono_besselJDerivPosZero`, `Real.besselJDerivPosZero_pos`,
  `Real.deriv_besselJ_besselJDerivPosZero`, `Real.tendsto_besselJDerivPosZero_atTop`,
  `Real.deriv_besselJ_eq_zero_iff_exists_besselJDerivPosZero`, `Real.lt_besselJOrderZero`,
  `Real.lt_besselJDerivPosZero`, `Real.besselJDerivPosZero_zero_lt_besselJOrderZero_one`,
  `Real.sqrt_sq_add_rpow_lt_besselJOrderZero_one`.

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology Real ContDiff

namespace Real

/-! ### Real-order Olver turning-point phase function -/

/-- Vanishing of `Real.realBesselPhase ν x` for negative orders `ν < 0`. -/
@[simp, grind =]
theorem realBesselPhase_of_lt_zero {ν : ℝ} (hν : ν < 0) (x : ℝ) :
    realBesselPhase ν x = 0 := by
  rw [realBesselPhase_def, ite_eq_right_iff]
  exact fun h ↦ absurd h.1 hν.not_ge

/-- Vanishing of `Real.realBesselPhase ν x` in the turning-point shadow `x ≤ ν`. -/
@[simp, grind =]
theorem realBesselPhase_of_le {ν x : ℝ} (hx : x ≤ ν) : realBesselPhase ν x = 0 := by
  rw [realBesselPhase_def]
  split_ifs with h
  · have hxeq : x = ν := le_antisymm hx h.2
    subst hxeq
    rcases h.1.eq_or_lt with rfl | hpos
    · simp
    · rw [sub_self, sqrt_zero, div_self hpos.ne', arccos_one, mul_zero, sub_zero]
  · rfl

/-- Diagonal vanishing `Real.realBesselPhase ν ν = 0` for every `ν : ℝ`. -/
@[grind =]
theorem realBesselPhase_self (ν : ℝ) : realBesselPhase ν ν = 0 :=
  realBesselPhase_of_le le_rfl

/-- Explicit formula for `Real.realBesselPhase ν x` on the oscillatory region `0 ≤ ν ≤ x`. -/
theorem realBesselPhase_of_ge {ν x : ℝ} (hν : 0 ≤ ν) (hx : ν ≤ x) :
    realBesselPhase ν x = √(x ^ 2 - ν ^ 2) - ν * arccos (ν / x) := by
  simp [realBesselPhase_def, hν, hx]

/-- Order-`0` evaluation `Real.realBesselPhase 0 x = max x 0` for every `x : ℝ`. -/
@[simp, grind =]
theorem realBesselPhase_zero_left (x : ℝ) : realBesselPhase 0 x = max x 0 := by
  by_cases hx : 0 ≤ x
  · rw [realBesselPhase_of_ge le_rfl hx, max_eq_left hx]
    simp [sqrt_sq hx]
  · have hx' : x ≤ 0 := (not_le.mp hx).le
    rw [realBesselPhase_of_le hx', max_eq_right hx']

/-- Order-`0` evaluation `Real.realBesselPhase 0 x = x` for `x ≥ 0`. -/
theorem realBesselPhase_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : realBesselPhase 0 x = x := by
  rw [realBesselPhase_zero_left, max_eq_left hx]

private lemma hasDerivAt_sqrt_sq_sub {c x : ℝ} (h : c ^ 2 < x ^ 2) :
    HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - c ^ 2)) (x / √(x ^ 2 - c ^ 2)) x := by
  have hs : 0 < x ^ 2 - c ^ 2 := sub_pos.mpr h
  refine ((hasDerivAt_sqrt hs.ne').comp x (by simpa using (hasDerivAt_pow 2 x).sub_const (c ^ 2))
    ).congr_deriv ?_
  field_simp [(sqrt_pos.mpr hs).ne']

/-- Exact derivative `(d/dx) realBesselPhase ν x = √(x^2 - ν^2) / x` for all `0 ≤ ν < x`. -/
theorem hasDerivAt_realBesselPhase {ν x : ℝ} (hν : 0 ≤ ν) (hx : ν < x) :
    HasDerivAt (realBesselPhase ν) (√(x ^ 2 - ν ^ 2) / x) x := by
  have hx_pos : 0 < x := hν.trans_lt hx
  rcases hν.eq_or_lt with rfl | hν_pos
  · have hev : realBesselPhase 0 =ᶠ[𝓝 x] id := by
      filter_upwards [eventually_gt_nhds hx] with y hy using realBesselPhase_zero_of_nonneg hy.le
    refine (hasDerivAt_id' x).congr_of_eventuallyEq hev |>.congr_deriv ?_
    simp [sqrt_sq hx_pos.le, hx_pos.ne']
  · have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
    have hp_pos : 0 < √(x ^ 2 - ν ^ 2) := sqrt_pos.mpr hs_pos
    have hev : realBesselPhase ν =ᶠ[𝓝 x]
        fun y : ℝ ↦ √(y ^ 2 - ν ^ 2) - ν * arccos (ν / y) := by
      filter_upwards [eventually_gt_nhds hx] with y hy using realBesselPhase_of_ge hν hy.le
    have hrt : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - ν ^ 2)) (x / √(x ^ 2 - ν ^ 2)) x :=
      hasDerivAt_sqrt_sq_sub (by nlinarith)
    have hdiv : HasDerivAt (fun y : ℝ ↦ ν / y) (-(ν / x ^ 2)) x := by
      refine (((hasDerivAt_id' x).inv hx_pos.ne').const_mul ν).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (div_eq_mul_inv ν y).symm) |>.congr_deriv ?_
      ring
    have hrt1 : √(1 - (ν / x) ^ 2) = √(x ^ 2 - ν ^ 2) / x := by
      rw [show 1 - (ν / x) ^ 2 = (x ^ 2 - ν ^ 2) / x ^ 2 by field_simp [hx_pos.ne'],
        sqrt_div hs_pos.le, sqrt_sq hx_pos.le]
    have hnx_lt : ν / x < 1 := (div_lt_one hx_pos).mpr hx
    have hnx_gt : -1 < ν / x := by linarith [div_pos hν_pos hx_pos]
    have harc : HasDerivAt (fun y : ℝ ↦ ν * arccos (ν / y))
        (ν ^ 2 / (x * √(x ^ 2 - ν ^ 2))) x := by
      refine (((hasDerivAt_arccos hnx_gt.ne' hnx_lt.ne).comp x hdiv).const_mul ν).congr_deriv ?_
      rw [hrt1]; field_simp [hx_pos.ne', hp_pos.ne']
    refine ((hrt.fun_sub harc).congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hx_pos.ne', hp_pos.ne']
    exact (sq_sqrt hs_pos.le).symm

/-- Continuity of `Real.realBesselPhase ν` on `ℝ` for every `ν : ℝ`. -/
@[fun_prop]
theorem continuous_realBesselPhase (ν : ℝ) : Continuous (realBesselPhase ν) := by
  rcases lt_trichotomy ν 0 with hν_neg | rfl | hν_pos
  · rw [show realBesselPhase ν = fun _ ↦ 0 from funext (realBesselPhase_of_lt_zero hν_neg)]
    exact continuous_const
  · rw [show realBesselPhase 0 = fun x ↦ max x 0 from funext realBesselPhase_zero_left]
    exact continuous_id.max continuous_const
  · have h1 : ContinuousOn (realBesselPhase ν) (Iic ν) :=
      continuousOn_const.congr fun x hx ↦ realBesselPhase_of_le hx
    have h2 : ContinuousOn (realBesselPhase ν) (Ici ν) := by
      refine ContinuousOn.congr ?_ fun x hx ↦ realBesselPhase_of_ge hν_pos.le hx
      refine ContinuousOn.sub (continuous_sqrt.comp (by fun_prop)).continuousOn ?_
      refine continuousOn_const.mul (continuous_arccos.comp_continuousOn ?_)
      exact continuousOn_const.div continuousOn_id fun x hx ↦ (hν_pos.trans_le hx).ne'
    rw [← continuousOn_univ, ← Iic_union_Ici (a := ν)]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- Strict monotonicity of `Real.realBesselPhase ν` on `[ν, ∞)` for every `ν ≥ 0`. -/
theorem strictMonoOn_realBesselPhase {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMonoOn (realBesselPhase ν) (Ici ν) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici ν) (continuous_realBesselPhase ν).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  change ν < x at hx
  rw [(hasDerivAt_realBesselPhase hν hx).deriv]
  exact div_pos (sqrt_pos.mpr (by nlinarith)) (hν.trans_lt hx)

/-- Global monotonicity of `Real.realBesselPhase ν` on `ℝ` for every `ν : ℝ`. -/
theorem monotone_realBesselPhase (ν : ℝ) : Monotone (realBesselPhase ν) := by
  by_cases hν : 0 ≤ ν
  · intro x y hxy
    by_cases hx : ν ≤ x
    · exact (strictMonoOn_realBesselPhase hν).monotoneOn hx (hx.trans hxy) hxy
    · rw [realBesselPhase_of_le (not_le.mp hx).le]
      by_cases hy : ν ≤ y
      · rw [← realBesselPhase_self ν]
        exact (strictMonoOn_realBesselPhase hν).monotoneOn le_rfl hy hy
      · rw [realBesselPhase_of_le (not_le.mp hy).le]
  · intro x y _
    rw [realBesselPhase_of_lt_zero (not_le.mp hν), realBesselPhase_of_lt_zero (not_le.mp hν)]

/-- Global nonnegativity `0 ≤ Real.realBesselPhase ν x` for all `ν, x : ℝ`. -/
theorem realBesselPhase_nonneg (ν x : ℝ) : 0 ≤ realBesselPhase ν x := by
  by_cases hx : ν ≤ x
  · simpa [realBesselPhase_self] using monotone_realBesselPhase ν hx
  · rw [realBesselPhase_of_le (not_le.mp hx).le]

/-- Strict positivity `0 < Real.realBesselPhase ν x` for `0 ≤ ν < x`. -/
theorem realBesselPhase_pos {ν x : ℝ} (hν : 0 ≤ ν) (hx : ν < x) :
    0 < realBesselPhase ν x := by
  simpa [realBesselPhase_self] using strictMonoOn_realBesselPhase hν le_rfl hx.le hx

/-- Cubic turning-point upper bound `realBesselPhase ν x ≤ √(x^2 - ν^2)^3 / (3 * ν^2)` for
`0 < ν ≤ x`. -/
theorem realBesselPhase_le_sqrt_pow_three_div {ν x : ℝ} (hν : 0 < ν) (hx : ν ≤ x) :
    realBesselPhase ν x ≤ √(x ^ 2 - ν ^ 2) ^ 3 / (3 * ν ^ 2) := by
  let hfun : ℝ → ℝ := fun y ↦ √(y ^ 2 - ν ^ 2) ^ 3 / (3 * ν ^ 2) - realBesselPhase ν y
  have hmn : MonotoneOn hfun (Ici ν) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ν)
      (f' := fun y ↦ (↑3 * √(y ^ 2 - ν ^ 2) ^ (3 - 1) * (y / √(y ^ 2 - ν ^ 2))) /
        (3 * ν ^ 2) - √(y ^ 2 - ν ^ 2) / y)
      ((((continuous_sqrt.comp (by fun_prop)).pow 3).div_const _).continuousOn.sub
        (continuous_realBesselPhase ν).continuousOn) ?_ ?_
    · intro y hy; rw [interior_Ici] at hy
      have hy_gt : ν < y := hy
      exact ((((hasDerivAt_sqrt_sq_sub (by nlinarith : ν ^ 2 < y ^ 2)).pow 3).div_const
        (3 * ν ^ 2)).fun_sub (hasDerivAt_realBesselPhase hν.le hy_gt)).hasDerivWithinAt
    · intro y hy; rw [interior_Ici] at hy
      have hy_gt : ν < y := hy
      have hy0 : 0 < y := hν.trans hy_gt
      have hs_pos : 0 < y ^ 2 - ν ^ 2 := by nlinarith
      set p := √(y ^ 2 - ν ^ 2)
      have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
      have hp_sq : p ^ 2 = y ^ 2 - ν ^ 2 := sq_sqrt hs_pos.le
      suffices hgoal : (↑3 * p ^ (3 - 1) * (y / p)) / (3 * ν ^ 2) - p / y =
          p ^ 3 / (y * ν ^ 2) by
        change 0 ≤ (↑3 * p ^ (3 - 1) * (y / p)) / (3 * ν ^ 2) - p / y
        rw [hgoal]; positivity
      have hmul : (3 * y * p * ν ^ 2) * ((↑3 * p ^ (3 - 1) * (y / p)) / (3 * ν ^ 2) - p / y) =
          (3 * y * p * ν ^ 2) * (p ^ 3 / (y * ν ^ 2)) := by
        field_simp [hy0.ne', hν.ne', hp_pos.ne']
        linear_combination (-p ^ 2) * hp_sq
      exact mul_left_cancel₀ (by positivity) hmul
  have hge := hmn le_rfl hx hx
  rw [show hfun ν = 0 by
    dsimp only [hfun]
    rw [realBesselPhase_self, sub_self, sqrt_zero, zero_pow (by omega), zero_div, sub_zero]] at hge
  dsimp only [hfun] at hge
  linarith

/-- Large-argument linear asymptotics `realBesselPhase ν x - (x - ν * π / 2) → 0` as `x → ∞`
for every `ν ≥ 0`. -/
theorem tendsto_realBesselPhase_sub_linear {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x : ℝ ↦ realBesselPhase ν x - (x - ν * π / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ √(x ^ 2 - ν ^ 2) - x) atTop (𝓝 0) := by
    have hev : (fun x : ℝ ↦ √(x ^ 2 - ν ^ 2) - x) =ᶠ[atTop]
        fun x : ℝ ↦ -(ν ^ 2) / (√(x ^ 2 - ν ^ 2) + x) := by
      filter_upwards [eventually_gt_atTop (ν + 1)] with x hx
      have hx0 : 0 < x := by linarith
      rw [eq_div_iff (by positivity : √(x ^ 2 - ν ^ 2) + x ≠ 0)]
      linear_combination sq_sqrt (by nlinarith : 0 ≤ x ^ 2 - ν ^ 2)
    rw [tendsto_congr' hev]
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ ν ^ 2 / x) ?_
      (by simpa using tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (ν + 1)] with x hx
    have hx0 : 0 < x := by linarith
    rw [norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by positivity : 0 < √(x ^ 2 - ν ^ 2) + x)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hx0
      (by linarith [sqrt_nonneg (x ^ 2 - ν ^ 2)])
  have h2 : Tendsto (fun x : ℝ ↦ ν * arcsin (ν / x)) atTop (𝓝 0) := by
    simpa using ((continuous_arcsin.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_id)).const_mul ν
  refine (by simpa using h1.add h2 : Tendsto (fun x : ℝ ↦ (√(x ^ 2 - ν ^ 2) - x) +
    ν * arcsin (ν / x)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop ν] with x hx
  rw [realBesselPhase_of_ge hν hx, arccos_eq_pi_div_two_sub_arcsin]; ring

/-- Divergence `lim_{x → ∞} realBesselPhase ν x = ∞` for every `ν ≥ 0`. -/
theorem tendsto_realBesselPhase_atTop {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (realBesselPhase ν) atTop atTop := by
  have hev :=
    (tendsto_realBesselPhase_sub_linear hν).eventually (Metric.ball_mem_nhds 0 zero_lt_one)
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -(ν * π / 2 + 1))))
  filter_upwards [hev] with x hx
  rw [Real.dist_eq, sub_zero, abs_lt] at hx
  dsimp only [id]
  linarith [hx.1]

/-! ### Real-order Bessel derivative zeros and turning-point enclosures -/

private def besselJDerivReduced (ν w : ℝ) : ℝ :=
  ν * besselJOrderReduced ν w - w * (1 / 2) * besselJOrderReduced (ν + 1) w

private lemma analyticAt_besselJDerivReduced (ν w : ℝ) :
    AnalyticAt ℝ (besselJDerivReduced ν) w :=
  (analyticAt_const.mul (analyticAt_besselJOrderReduced ν w)).sub
    ((analyticAt_id.mul analyticAt_const).mul (analyticAt_besselJOrderReduced (ν + 1) w))

private lemma contDiff_besselJDerivReduced (ν : ℝ) : ContDiff ℝ ∞ (besselJDerivReduced ν) :=
  AnalyticOnNhd.contDiff fun w _ ↦ analyticAt_besselJDerivReduced ν w

private lemma besselJDerivReduced_zero (ν : ℝ) :
    besselJDerivReduced ν 0 = ν * (Gamma (ν + 1))⁻¹ := by
  simp [besselJDerivReduced]

private lemma mul_deriv_besselJ_eq_rpow_mul_besselJDerivReduced (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    r * deriv (besselJ ν) r = (r / 2) ^ ν * besselJDerivReduced ν (r ^ 2) := by
  rw [deriv_besselJ ν hr, besselJ_eq_rpow_mul_besselJOrderReduced,
    besselJ_eq_rpow_mul_besselJOrderReduced, rpow_add_one (half_pos hr).ne' ν,
    besselJDerivReduced]
  field_simp [hr.ne']

private lemma deriv_besselJ_eq_zero_iff_besselJDerivReduced_sq {ν r : ℝ} (hr : 0 < r) :
    deriv (besselJ ν) r = 0 ↔ besselJDerivReduced ν (r ^ 2) = 0 := by
  have h := mul_deriv_besselJ_eq_rpow_mul_besselJDerivReduced ν hr
  refine ⟨fun hd ↦ ?_, fun hred ↦ ?_⟩
  · rw [hd, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (rpow_pos_of_pos (half_pos hr) ν).ne'
  · rw [hred, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hr.ne'

private lemma eventually_besselJDerivReduced_sq_ne_zero {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    ∀ᶠ r in 𝓝[≠] a, besselJDerivReduced ν (r ^ 2) ≠ 0 := by
  have han : AnalyticOnNhd ℝ (besselJDerivReduced ν) univ := fun w _ ↦
    analyticAt_besselJDerivReduced ν w
  have hne_sq : ∀ᶠ u in 𝓝[≠] (a ^ 2), besselJDerivReduced ν u ≠ 0 :=
    (han (a ^ 2) trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦ by
      have h0 : besselJDerivReduced ν 0 = 0 :=
        han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero trivial
      rw [besselJDerivReduced_zero] at h0
      exact (mul_pos hν (inv_pos.mpr (Gamma_pos_of_pos (by linarith)))).ne' h0
  have htend : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[≠] a) (𝓝[≠] (a ^ 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    have hneq_neg : ∀ᶠ r in 𝓝[≠] a, r ≠ -a := by
      rcases eq_or_ne a 0 with rfl | ha0
      · filter_upwards [self_mem_nhdsWithin] with r hr; simpa using hr
      · exact nhdsWithin_le_nhds (eventually_ne_nhds fun h ↦ ha0 (by linarith))
    filter_upwards [self_mem_nhdsWithin, hneq_neg] with r hr1 hr2 hsq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim hr1 hr2
  exact htend.eventually hne_sq

private lemma exists_deriv_besselJ_zero_gt {ν : ℝ} (hν : -1 < ν) (a : ℝ) :
    ∃ r : ℝ, a < r ∧ deriv (besselJ ν) r = 0 := by
  obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJOrderZero_atTop hν)) (max a 0 + 1)
  have hm1 : max a 0 + 1 ≤ besselJOrderZero ν (m + 1) := hm (m + 1) (Nat.le_succ m)
  have ha_pos : 0 < besselJOrderZero ν (m + 1) := by linarith [le_max_right a 0]
  have hlt : besselJOrderZero ν (m + 1) < besselJOrderZero ν (m + 2) :=
    strictMono_besselJOrderZero hν (Nat.lt_succ_self (m + 1))
  have hcont : ContinuousOn (besselJ ν) (Icc (besselJOrderZero ν (m + 1))
      (besselJOrderZero ν (m + 2))) :=
    (contDiffOn_besselJ ν).continuousOn.mono fun _ hx ↦ ha_pos.trans_le hx.1
  obtain ⟨r, hr, hdr⟩ := exists_deriv_eq_zero hlt hcont
    (by rw [besselJ_besselJOrderZero hν (by omega), besselJ_besselJOrderZero hν (by omega)])
  exact ⟨r, lt_of_le_of_lt (le_max_left a 0) (by linarith [hr.1]), hdr⟩

private lemma sInf_deriv_besselJ_gt_spec {ν a : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) :
    a < sInf {r : ℝ | a < r ∧ deriv (besselJ ν) r = 0} ∧
      deriv (besselJ ν) (sInf {r : ℝ | a < r ∧ deriv (besselJ ν) r = 0}) = 0 := by
  let S : Set ℝ := {r : ℝ | a < r ∧ deriv (besselJ ν) r = 0}
  have hne : S.Nonempty := exists_deriv_besselJ_zero_gt (by linarith) a
  have hclos : sInf S ∈ closure S := csInf_mem_closure hne ⟨a, fun _ hx ↦ hx.1.le⟩
  have hlt : a < sInf S := lt_of_le_of_ne (le_csInf hne fun _ hx ↦ hx.1.le) fun heq ↦ by
    rw [← heq, Metric.mem_closure_iff] at hclos
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (eventually_besselJDerivReduced_sq_ne_zero hν a))
    obtain ⟨y, hyS, hydist⟩ := hclos ε hε
    rw [dist_comm] at hydist
    exact hball hydist hyS.1.ne'
      ((deriv_besselJ_eq_zero_iff_besselJDerivReduced_sq (ha.trans_lt hyS.1)).mp hyS.2)
  refine ⟨hlt, (deriv_besselJ_eq_zero_iff_besselJDerivReduced_sq (ha.trans_lt hlt)).mpr ?_⟩
  have hcont : Continuous (fun y : ℝ ↦ besselJDerivReduced ν (y ^ 2)) :=
    (contDiff_besselJDerivReduced ν).continuous.comp (continuous_pow 2)
  exact ((isClosed_eq hcont continuous_const).closure_subset_iff.mpr fun r (hr : r ∈ S) ↦
    (deriv_besselJ_eq_zero_iff_besselJDerivReduced_sq (ha.trans_lt hr.1)).mp hr.2) hclos

/-- Increasing 0-indexed enumeration `j'_{ν, k + 1}` (`k : ℕ`) of the positive zeros of
`deriv (Real.besselJ ν)`; `besselJDerivPosZero ν 0` is the first positive critical point of
`Real.besselJ ν`. -/
def besselJDerivPosZero (ν : ℝ) : ℕ → ℝ
  | 0 => sInf {r : ℝ | 0 < r ∧ deriv (besselJ ν) r = 0}
  | k + 1 => sInf {r : ℝ | besselJDerivPosZero ν k < r ∧ deriv (besselJ ν) r = 0}

/-- Unfolding formula for `Real.besselJDerivPosZero`. -/
lemma besselJDerivPosZero_def (ν : ℝ) (k : ℕ) : besselJDerivPosZero ν k = match k with
    | 0 => sInf {r : ℝ | 0 < r ∧ deriv (besselJ ν) r = 0}
    | m + 1 => sInf {r : ℝ | besselJDerivPosZero ν m < r ∧ deriv (besselJ ν) r = 0} := by
  cases k <;> rfl

/-- First positive critical point formula
`besselJDerivPosZero ν 0 = sInf {r | 0 < r ∧ deriv (besselJ ν) r = 0}`. -/
@[simp, grind =]
theorem besselJDerivPosZero_zero (ν : ℝ) :
    besselJDerivPosZero ν 0 = sInf {r : ℝ | 0 < r ∧ deriv (besselJ ν) r = 0} := rfl

/-- Step recurrence
`besselJDerivPosZero ν (k + 1) = sInf {r | besselJDerivPosZero ν k < r ∧ J_ν'(r) = 0}`. -/
@[simp, grind =]
theorem besselJDerivPosZero_succ (ν : ℝ) (k : ℕ) :
    besselJDerivPosZero ν (k + 1) =
      sInf {r : ℝ | besselJDerivPosZero ν k < r ∧ deriv (besselJ ν) r = 0} := rfl

/-- Compatibility of `Real.besselJDerivPosZero` with `Real.besselJDerivNatZero` on `ℕ`. -/
@[simp, grind =]
theorem besselJDerivPosZero_natCast (n k : ℕ) :
    besselJDerivPosZero (n : ℝ) k = besselJDerivNatZero n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [besselJDerivPosZero_succ, besselJDerivNatZero_succ, ih]

/-- At order `0`, `besselJDerivPosZero 0 k = besselJOrderZero 1 (k + 1)` for every `k : ℕ`. -/
theorem besselJDerivPosZero_zero_order (k : ℕ) :
    besselJDerivPosZero 0 k = besselJOrderZero 1 (k + 1) := by
  rw [← Nat.cast_zero, besselJDerivPosZero_natCast,
    besselJDerivNatZero_zero_eq_besselJNatZero, ← besselJOrderZero_natCast, Nat.cast_one]

/-- Strict positivity `0 < Real.besselJDerivPosZero ν k` for every `ν ≥ 0` and `k : ℕ`. -/
theorem besselJDerivPosZero_pos {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    0 < besselJDerivPosZero ν k := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · have h := besselJDerivPosZero_natCast 0 k
    rw [Nat.cast_zero] at h
    rw [h]
    exact besselJDerivNatZero_pos 0 k
  · induction k with
    | zero => exact (sInf_deriv_besselJ_gt_spec hν_pos le_rfl).1
    | succ k ih => exact ih.trans (sInf_deriv_besselJ_gt_spec hν_pos ih.le).1

/-- Strict monotonicity of `k ↦ Real.besselJDerivPosZero ν k` for every `ν ≥ 0`. -/
theorem strictMono_besselJDerivPosZero {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMono (besselJDerivPosZero ν) := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [← Nat.cast_zero, show besselJDerivPosZero ((0 : ℕ) : ℝ) = besselJDerivNatZero 0 from
      funext (besselJDerivPosZero_natCast 0)]
    exact strictMono_besselJDerivNatZero 0
  · exact strictMono_nat_of_lt_succ fun k ↦
      (sInf_deriv_besselJ_gt_spec hν_pos (besselJDerivPosZero_pos hν k).le).1

/-- Every `Real.besselJDerivPosZero ν k` (`ν ≥ 0`) is a root of `deriv (Real.besselJ ν)`. -/
@[simp, grind =]
theorem deriv_besselJ_besselJDerivPosZero {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    deriv (besselJ ν) (besselJDerivPosZero ν k) = 0 := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · have h1 := besselJDerivPosZero_natCast 0 k
    have h2 := deriv_besselJ_besselJDerivNatZero 0 k
    rw [Nat.cast_zero] at h1 h2
    rwa [h1]
  · cases k with
    | zero => exact (sInf_deriv_besselJ_gt_spec hν_pos le_rfl).2
    | succ k =>
      exact (sInf_deriv_besselJ_gt_spec hν_pos (besselJDerivPosZero_pos hν k).le).2

/-- Divergence `lim_{k → ∞} besselJDerivPosZero ν k = ∞` for every `ν ≥ 0`. -/
theorem tendsto_besselJDerivPosZero_atTop {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (besselJDerivPosZero ν) atTop atTop := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [← Nat.cast_zero, show besselJDerivPosZero ((0 : ℕ) : ℝ) = besselJDerivNatZero 0 from
      funext (besselJDerivPosZero_natCast 0)]
    exact tendsto_besselJDerivNatZero_atTop 0
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  suffices ∃ k : ℕ, B ≤ besselJDerivPosZero ν k from
    let ⟨k, hk⟩ := this
    ⟨k, fun m hm ↦ hk.trans ((strictMono_besselJDerivPosZero hν).monotone hm)⟩
  by_contra! hlt
  have hbdd : BddAbove (range (besselJDerivPosZero ν)) :=
    ⟨B, forall_mem_range.mpr fun k ↦ (hlt k).le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (eventually_besselJDerivReduced_sq_ne_zero hν_pos (⨆ k : ℕ, besselJDerivPosZero ν k)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_atTop_ciSup (strictMono_besselJDerivPosZero hν).monotone hbdd)) ε hε
  exact hball (hN N le_rfl)
    (lt_of_lt_of_le (strictMono_besselJDerivPosZero hν (Nat.lt_succ_self N))
      (le_ciSup hbdd (N + 1))).ne
    ((deriv_besselJ_eq_zero_iff_besselJDerivReduced_sq (besselJDerivPosZero_pos hν N)).mp
      (deriv_besselJ_besselJDerivPosZero hν N))

/-- Exhaustion of positive roots of `deriv (Real.besselJ ν)` (`ν ≥ 0`): for `r > 0`,
`deriv (Real.besselJ ν) r = 0 ↔ ∃ k : ℕ, r = Real.besselJDerivPosZero ν k`. -/
theorem deriv_besselJ_eq_zero_iff_exists_besselJDerivPosZero {ν : ℝ} (hν : 0 ≤ ν) {r : ℝ}
    (hr : 0 < r) :
    deriv (besselJ ν) r = 0 ↔ ∃ k : ℕ, r = besselJDerivPosZero ν k := by
  refine ⟨fun hfr ↦ ?_, fun ⟨k, hrk⟩ ↦ hrk ▸ deriv_besselJ_besselJDerivPosZero hν k⟩
  by_contra! hnot
  have hlt_all : ∀ k : ℕ, besselJDerivPosZero ν k < r := fun k ↦ by
    induction k with
    | zero => exact lt_of_le_of_ne (csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hr, hfr⟩) (hnot 0).symm
    | succ k ih =>
      exact lt_of_le_of_ne
        (csInf_le ⟨besselJDerivPosZero ν k, fun _ hy ↦ hy.1.le⟩ ⟨ih, hfr⟩) (hnot (k + 1)).symm
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJDerivPosZero_atTop hν)) r
  exact (hlt_all N).not_ge (hN N le_rfl)

/-- Every positive zero `j_{ν, m}` (`ν ≥ 0`, `m ≥ 1`) strictly exceeds the order `ν`. -/
theorem lt_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) {m : ℕ} (hm : 1 ≤ m) :
    ν < besselJOrderZero ν m := by
  have hle := sqrt_sub_quarter_sq_add_sq_le_besselJOrderZero hν hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlt : ν < √(((m : ℝ) - 1 / 4) ^ 2 + ν ^ 2) := by
    conv_lhs => rw [← sqrt_sq hν]
    exact sqrt_lt_sqrt (sq_nonneg ν) (by nlinarith)
  exact hlt.trans_le hle

private lemma hasDerivAt_deriv_besselJ_pos (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) r) r := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 r] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hr] with y hy using deriv_besselJ_eq_sub_div ν hy
  exact ((((hasDerivAt_besselJ_div (ν - 1) hr).sub
    (hasDerivAt_besselJ_div (ν + 1) hr)).div_const 2).congr_of_eventuallyEq hev
    ).differentiableAt.hasDerivAt

private lemma deriv_besselJ_pos_of_le_order {ν r : ℝ} (hν : 0 < ν) (hr0 : 0 < r) (hrν : r ≤ ν) :
    0 < deriv (besselJ ν) r := by
  let g : ℝ → ℝ := fun x ↦ x * deriv (besselJ ν) x
  have hg_deriv : ∀ x > 0, HasDerivAt g ((ν ^ 2 - x ^ 2) / x * besselJ ν x) x := fun x hx ↦ by
    refine ((hasDerivAt_id' x).fun_mul (hasDerivAt_deriv_besselJ_pos ν hx)).congr_deriv ?_
    have ho := sq_mul_deriv_deriv_besselJ_add ν hx
    field_simp [hx.ne']; linear_combination ho
  have hmono : MonotoneOn g (Ioc 0 ν) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 ν)
      (fun x hx ↦ (hg_deriv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [(hg_deriv x hx.1).deriv]
    have hJ : 0 < besselJ ν x := besselJ_pos_of_pos_of_lt_first_zero (by linarith) hx.1
      (hx.2.trans (lt_besselJOrderZero hν.le le_rfl))
    exact mul_nonneg (div_nonneg (by nlinarith [hx.1, hx.2]) hx.1.le) hJ.le
  have htend0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ (x / 2) ^ ν) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (x / 2) ^ ν) 0 :=
        ((continuousAt_id.div_const 2)).rpow_const (Or.inr hν.le)
      simpa [zero_rpow hν.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcont_red : Continuous (fun x : ℝ ↦ besselJDerivReduced ν (x ^ 2)) :=
      (contDiff_besselJDerivReduced ν).continuous.comp (continuous_pow 2)
    have hred : Tendsto (fun x : ℝ ↦ besselJDerivReduced ν (x ^ 2)) (𝓝[>] 0)
        (𝓝 (besselJDerivReduced ν (0 ^ 2))) :=
      (hcont_red.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun x : ℝ ↦ (x / 2) ^ ν * besselJDerivReduced ν (x ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hpow.mul hred
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (mul_deriv_besselJ_eq_rpow_mul_besselJDerivReduced ν hx).symm
  have hnn_half : 0 ≤ g (r / 2) := by
    refine le_of_tendsto htend0 ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr0)] with x hx
    exact hmono ⟨hx.1, by linarith [hx.2]⟩ ⟨half_pos hr0, by linarith⟩ hx.2.le
  have hstrict : StrictMonoOn g (Icc (r / 2) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (r / 2) r)
      (fun x hx ↦ (hg_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [(hg_deriv x hx0).deriv]
    have hJ : 0 < besselJ ν x := besselJ_pos_of_pos_of_lt_first_zero (by linarith) hx0
      ((hx.2.trans_le hrν).trans (lt_besselJOrderZero hν.le le_rfl))
    exact mul_pos (div_pos (by nlinarith [hx0, hx.2, hrν]) hx0) hJ
  have hgr : 0 < g r := hnn_half.trans_lt
    (hstrict (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (half_lt_self hr0))
  exact (mul_pos_iff_of_pos_left hr0).mp hgr

/-- Every positive zero of `deriv (Real.besselJ ν)` (`ν ≥ 0`) strictly exceeds the turning point
`ν`: `ν < besselJDerivPosZero ν k` for all `k : ℕ`. -/
theorem lt_besselJDerivPosZero {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    ν < besselJDerivPosZero ν k := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · exact besselJDerivPosZero_pos le_rfl k
  · by_contra! hle
    exact (deriv_besselJ_pos_of_le_order hν_pos (besselJDerivPosZero_pos hν k) hle).ne'
      (deriv_besselJ_besselJDerivPosZero hν k)

/-- For every `ν > 0`, the first positive critical point `besselJDerivPosZero ν 0` precedes the
first positive zero `besselJOrderZero ν 1` of `J_ν`. -/
theorem besselJDerivPosZero_zero_lt_besselJOrderZero_one {ν : ℝ} (hν : 0 < ν) :
    besselJDerivPosZero ν 0 < besselJOrderZero ν 1 := by
  have hz1_pos : 0 < besselJOrderZero ν 1 := besselJOrderZero_pos (by linarith) le_rfl
  have hcont : ContinuousOn (besselJ ν) (Icc 0 (besselJOrderZero ν 1)) := by
    have heq : besselJ ν = fun x ↦ (x / 2) ^ ν * besselJOrderReduced ν (x ^ 2) :=
      funext (besselJ_eq_rpow_mul_besselJOrderReduced ν)
    rw [heq]
    exact ((continuousOn_id.div_const 2).rpow_const fun _ _ ↦ Or.inr hν.le).mul
      ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)).continuousOn
  have h0_val : besselJ ν 0 = 0 := by
    rw [besselJ_zero, ite_eq_right_iff]; exact fun h ↦ absurd h hν.ne'
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hz1_pos hcont
    (by rw [h0_val, besselJ_besselJOrderZero (by linarith) le_rfl])
  exact lt_of_le_of_lt (csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc.1, hdc⟩) hc.2

private lemma deriv_nonpos_of_eq_zero_of_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : DifferentiableAt ℝ f b) (hb : f b = 0) (hf : ∀ x ∈ Ioo a b, 0 < f x) :
    deriv f b ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1 ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field, hb, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hf x hx).le (sub_nonpos.mpr hx.2.le)

/-- **Airy-scale turning-point separation for `j_{ν, 1}`**: for every real order `ν ≥ 1`,
`√(ν^2 + ν^(4 / 3)) < besselJOrderZero ν 1`. -/
theorem sqrt_sq_add_rpow_lt_besselJOrderZero_one {ν : ℝ} (hν : 1 ≤ ν) :
    √(ν ^ 2 + ν ^ (4 / 3 : ℝ)) < besselJOrderZero ν 1 := by
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  set u₁ : ℝ := ν ^ (2 / 3 : ℝ)
  have hu₁_ge1 : 1 ≤ u₁ := one_le_rpow hν (by norm_num)
  have hu₁_sq : u₁ ^ 2 = ν ^ (4 / 3 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hν0.le]; norm_num
  have hu₁_cube : u₁ ^ 3 = ν ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hν0.le]; norm_num
  rw [← hu₁_sq]
  set x₁ : ℝ := √(ν ^ 2 + u₁ ^ 2)
  have hx₁_sq : x₁ ^ 2 = ν ^ 2 + u₁ ^ 2 := sq_sqrt (by positivity)
  have hx₁_gt : ν < x₁ := by
    conv_lhs => rw [← sqrt_sq hν0.le]
    exact sqrt_lt_sqrt (sq_nonneg ν) (by nlinarith)
  set z₁ : ℝ := besselJOrderZero ν 1
  have hz₁_gt : ν < z₁ := lt_besselJOrderZero hν0.le le_rfl
  by_contra! hz₁_le
  set c₀ : ℝ := √(u₁ ^ 2 + 1 / 4) / x₁
  have hc₀_pos : 0 < c₀ := div_pos (sqrt_pos.mpr (by positivity)) (hν0.trans hx₁_gt)
  have hc₀_sq : c₀ ^ 2 = (u₁ ^ 2 + 1 / 4) / x₁ ^ 2 := by
    dsimp only [c₀]; rw [div_pow, sq_sqrt (by positivity)]
  have hprod_lt : c₀ * (x₁ - ν) < π / 2 := by
    have hdiff : x₁ - ν = u₁ ^ 2 / (x₁ + ν) := by
      rw [eq_div_iff (by linarith : x₁ + ν ≠ 0)]; nlinarith [hx₁_sq]
    have hsub_lt : x₁ - ν < u₁ ^ 2 / (2 * ν) := by
      rw [hdiff]; exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    have hsq_lt : (c₀ * (x₁ - ν)) ^ 2 < 1 := by
      have h1 : c₀ ^ 2 ≤ (5 / 4 * u₁ ^ 2) / ν ^ 2 := by
        rw [hc₀_sq]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by nlinarith [hx₁_sq])).trans
          (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
      have h2 : (x₁ - ν) ^ 2 < u₁ ^ 4 / (4 * ν ^ 2) := by
        calc (x₁ - ν) ^ 2 < (u₁ ^ 2 / (2 * ν)) ^ 2 :=
              sq_lt_sq'
                (by linarith [div_pos (by positivity : 0 < u₁ ^ 2) (by positivity : 0 < 2 * ν)])
                hsub_lt
          _ = u₁ ^ 4 / (4 * ν ^ 2) := by ring
      calc (c₀ * (x₁ - ν)) ^ 2 = c₀ ^ 2 * (x₁ - ν) ^ 2 := mul_pow _ _ 2
        _ < ((5 / 4 * u₁ ^ 2) / ν ^ 2) * (u₁ ^ 4 / (4 * ν ^ 2)) :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2 (sq_nonneg _) (by positivity)
        _ = 5 / 16 * (u₁ ^ 3) ^ 2 / ν ^ 4 := by ring
        _ = 5 / 16 := by rw [hu₁_cube]; field_simp [hν0.ne']
        _ < 1 := by norm_num
    have hlt1 : c₀ * (x₁ - ν) < 1 := by nlinarith [mul_pos hc₀_pos (sub_pos.mpr hx₁_gt)]
    linarith [pi_gt_three]
  let u : ℝ → ℝ := fun y ↦ √y * besselJ ν y
  let du : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y
  let W : ℝ → ℝ := fun y ↦ du y * cos (c₀ * (y - ν)) + u y * (c₀ * sin (c₀ * (y - ν)))
  have hW_deriv : ∀ y > 0, HasDerivAt W
      ((c₀ ^ 2 - (1 - (4 * ν ^ 2 - 1) / (4 * y ^ 2))) * u y * cos (c₀ * (y - ν))) y := fun y hy ↦ by
    have hs : √y ≠ 0 := (sqrt_pos.mpr hy).ne'
    have hu_d : HasDerivAt u (du y) y :=
      (hasDerivAt_sqrt hy.ne').mul (hasDerivAt_besselJ ν hy).differentiableAt.hasDerivAt
    have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / (2 * √t)) (-(1 / (4 * y * √y))) y := by
      refine ((((hasDerivAt_sqrt hy.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
        ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ one_div (2 * √t))).congr_deriv ?_
      field_simp [hy.ne', hs]; rw [sq_sqrt hy.le]; ring
    have hdu_d : HasDerivAt du (-(1 - (4 * ν ^ 2 - 1) / (4 * y ^ 2)) * u y) y := by
      refine ((hd_inv.mul (hasDerivAt_besselJ ν hy).differentiableAt.hasDerivAt).add
        ((hasDerivAt_sqrt hy.ne').mul (hasDerivAt_deriv_besselJ_pos ν hy))).congr_deriv ?_
      have ho := sq_mul_deriv_deriv_besselJ_add ν hy
      dsimp only [u]; field_simp [hy.ne', hs]; rw [sq_sqrt hy.le]; linear_combination 8 * y * ho
    have hlin : HasDerivAt (fun t : ℝ ↦ c₀ * (t - ν)) c₀ y := by
      simpa using ((hasDerivAt_id' y).sub_const ν).const_mul c₀
    have hcos : HasDerivAt (fun t : ℝ ↦ cos (c₀ * (t - ν))) (-c₀ * sin (c₀ * (y - ν))) y :=
      hlin.cos.congr_deriv (by ring)
    have hsin : HasDerivAt (fun t : ℝ ↦ c₀ * sin (c₀ * (t - ν))) (c₀ ^ 2 * cos (c₀ * (y - ν))) y :=
      (hlin.sin.const_mul c₀).congr_deriv (by ring)
    exact ((hdu_d.mul hcos).add (hu_d.mul hsin)).congr_deriv (by ring)
  have hmono : MonotoneOn W (Icc ν z₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ν z₁)
      (fun y hy ↦ (hW_deriv y (hν0.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hW_deriv y (hν0.trans_le (interior_subset hy).1)
        ).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    rw [interior_Icc] at hy
    have hy0 : 0 < y := hν0.trans hy.1
    rw [(hW_deriv y hy0).deriv]
    have hcoef : 0 ≤ c₀ ^ 2 - (1 - (4 * ν ^ 2 - 1) / (4 * y ^ 2)) := by
      have hy_le : y ^ 2 ≤ x₁ ^ 2 := by nlinarith [hy.2, hz₁_le]
      have hdiv_le : (4 * ν ^ 2 - 1) / (4 * x₁ ^ 2) ≤ (4 * ν ^ 2 - 1) / (4 * y ^ 2) :=
        div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by linarith)
      have hc₀_eq : c₀ ^ 2 = 1 - (4 * ν ^ 2 - 1) / (4 * x₁ ^ 2) := by
        rw [hc₀_sq, hx₁_sq]; field_simp [(by positivity : x₁ ^ 2 ≠ 0)]; ring
      linarith
    have huy : 0 < u y := mul_pos (sqrt_pos.mpr hy0)
      (besselJ_pos_of_pos_of_lt_first_zero (by linarith) hy0 hy.2)
    have hcos_pos : 0 < cos (c₀ * (y - ν)) := cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos, mul_pos hc₀_pos (sub_pos.mpr hy.1)],
        (mul_lt_mul_of_pos_left (by linarith [hy.2, hz₁_le]) hc₀_pos).trans hprod_lt⟩
    positivity
  have hle_W := hmono (left_mem_Icc.mpr hz₁_gt.le) (right_mem_Icc.mpr hz₁_gt.le) hz₁_gt.le
  have hWν_pos : 0 < W ν := by
    simp only [W, sub_self, mul_zero, cos_zero, sin_zero, mul_one, add_zero, du]
    have hJν : 0 < besselJ ν ν :=
      besselJ_pos_of_pos_of_lt_first_zero (by linarith) hν0 hz₁_gt
    have hdJν : 0 < deriv (besselJ ν) ν := deriv_besselJ_pos_of_le_order hν0 hν0 le_rfl
    positivity
  have hWz₁_le : W z₁ ≤ 0 := by
    have hz₁_zero : besselJ ν z₁ = 0 := besselJ_besselJOrderZero (by linarith) le_rfl
    have hdz₁_le : deriv (besselJ ν) z₁ ≤ 0 :=
      deriv_nonpos_of_eq_zero_of_pos (hν0.trans hz₁_gt)
        (hasDerivAt_besselJ ν (hν0.trans hz₁_gt)).differentiableAt hz₁_zero fun x hx ↦
          besselJ_pos_of_pos_of_lt_first_zero (by linarith) hx.1 hx.2
    have hcos_nn : 0 ≤ cos (c₀ * (z₁ - ν)) := (cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos, mul_pos hc₀_pos (sub_pos.mpr hz₁_gt)],
        (mul_le_mul_of_nonneg_left (by linarith) hc₀_pos.le).trans_lt hprod_lt⟩).le
    simp only [W, u, du, hz₁_zero, mul_zero, zero_add, zero_mul, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg z₁) hdz₁_le) hcos_nn
  linarith

end Real

end

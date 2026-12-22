/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Energy Integrals and First-Zero Bounds for Bessel Functions

This module develops positivity before the first positive zero, the globally smooth normalized
radial Bessel profile `Real.besselJRadial`, the exact radial energy integration-by-parts
identity and Filonov–Bessel gradient-energy inequality for all real orders `ν > -1`, sharp
quantitative bounds on `j_{ν, 1}` and `j_{0, 1}` (`2 < j_{0, 1} < 5 / 2`), and concrete
non-vacuity and sharpness witnesses.

## Main declarations

* `Real.besselJOrderReduced_pos_of_lt_first_zero`, `Real.besselJ_pos_of_pos_of_lt_first_zero`,
  `Real.besselJ_nonneg_of_nonneg_of_le_first_zero`,
  `Real.besselJ_add_one_nonneg_of_nonneg_of_le_first_zero`: positivity and nonnegativity of
  `J_ν` and `J_{ν + 1}` up to `j_{ν, 1}` for `ν > -1`.
* `Real.besselJRadial`, `Real.besselJRadial_def`, `Real.besselJRadial_zero`,
  `Real.besselJRadial_eq_rpow_neg_mul_besselJ`, `Real.contDiff_besselJRadial`,
  `Real.besselJRadial_first_zero`, `Real.besselJRadial_pos_of_lt_first_zero`,
  `Real.hasDerivAt_besselJRadial`, `Real.deriv_besselJRadial_of_pos`,
  `Real.deriv_rpow_neg_mul_besselJ_eq`, `Real.besselJRadial_sq_mul_rpow_eq`: the globally
  smooth radial Bessel function `g_ν(t) = 2^(-ν) Φ_ν(t^2)` (`= t^(-ν) J_ν(t)` on `(0, ∞)`).
* `Real.integral_deriv_besselJRadial_sq_mul_rpow`,
  `Real.integral_deriv_rpow_neg_mul_besselJ_sq_mul_rpow`,
  `Real.integral_deriv_besselJRadial_sq_le`,
  `Real.integral_deriv_besselJRadial_sq_eq_at_first_zero`,
  `Real.integral_deriv_rpow_neg_mul_besselJ_sq_le`: exact radial energy identity and Filonov–Bessel
  inequality `∫_0^s (g_ν')^2 t^{2ν + 1} dt ≤ ∫_0^s J_ν^2 t dt` on `[0, j_{ν, 1}]`.
* `Real.besselJOrderZero_one_le`, `Real.two_lt_besselJOrderZero_zero_one`,
  `Real.besselJOrderZero_zero_one_lt_five_div_two`, `Real.inv_eight_pi_lt_filonov_const`,
  `Real.filonov_const_lt_inv_four_pi`, `Real.besselJOrderZero_zero_one_eq_besselJZero`:
  Sturm–Picone upper bound on `j_{ν, 1}`, enclosure `2 < j_{0, 1} < 5 / 2`, and Filonov constant
  comparison `1 / (8 π) < 1 / (2 √3 j_{0, 1}^2) < 1 / (4 π)`.
* `Real.integral_deriv_besselJRadial_sq_neg_one_half`,
  `Real.integral_deriv_besselJRadial_sq_zero_five_div_two_gt`: concrete positive witness at
  `ν = -1 / 2` and sharpness counterexample at `ν = 0`, `s = 5 / 2 > j_{0, 1}`.

## References

* N. Filonov, *On the P\'olya conjecture for the Neumann problem in planar convex domains*,
  arXiv:2309.01432 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

namespace Real

/-! ### Positivity before the first positive zero -/

/-- For `ν > -1` and `0 ≤ t < j_{ν, 1}`, the reduced Bessel factor `besselJOrderReduced ν (t^2)`
is strictly positive. -/
theorem besselJOrderReduced_pos_of_lt_first_zero {ν t : ℝ} (hν : -1 < ν) (ht0 : 0 ≤ t)
    (ht1 : t < besselJOrderZero ν 1) : 0 < besselJOrderReduced ν (t ^ 2) := by
  have h0 : 0 < besselJOrderReduced ν (0 ^ 2) := by
    rw [zero_pow two_ne_zero, besselJOrderReduced_zero]
    exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  by_contra! hle
  have hcont : ContinuousOn (fun y : ℝ ↦ besselJOrderReduced ν (y ^ 2)) (Icc 0 t) :=
    ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht0 hcont ⟨hle, h0.le⟩
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · exact h0.ne' hfc
  · change besselJOrderReduced ν (c ^ 2) = 0 at hfc
    have hj0 : besselJ ν c = 0 := by
      rw [besselJ_eq_rpow_mul_besselJOrderReduced, hfc, mul_zero]
    have hle_j1 : besselJOrderZero ν 1 ≤ c := by
      rw [besselJOrderZero_succ]
      exact csInf_le ⟨besselJOrderZero ν 0, fun _ hy ↦ hy.1.le⟩ ⟨by simpa using hc_pos, hj0⟩
    linarith [hc.2]

/-- For `ν > -1` and `0 < t < j_{ν, 1}`, `0 < J_ν(t)`. -/
theorem besselJ_pos_of_pos_of_lt_first_zero {ν t : ℝ} (hν : -1 < ν) (ht0 : 0 < t)
    (ht1 : t < besselJOrderZero ν 1) : 0 < besselJ ν t := by
  rw [besselJ_eq_rpow_mul_besselJOrderReduced]
  exact mul_pos (rpow_pos_of_pos (half_pos ht0) ν)
    (besselJOrderReduced_pos_of_lt_first_zero hν ht0.le ht1)

/-- For `ν > -1` and `0 ≤ t ≤ j_{ν, 1}`, `0 ≤ J_ν(t)`. -/
theorem besselJ_nonneg_of_nonneg_of_le_first_zero {ν t : ℝ} (hν : -1 < ν) (ht0 : 0 ≤ t)
    (ht1 : t ≤ besselJOrderZero ν 1) : 0 ≤ besselJ ν t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · rw [besselJ_zero]; split_ifs <;> norm_num
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · rw [besselJ_besselJOrderZero hν le_rfl]
  · exact (besselJ_pos_of_pos_of_lt_first_zero hν ht0' ht1').le

/-- For `ν > -1` and `0 ≤ t ≤ j_{ν, 1}`, `0 ≤ J_{ν + 1}(t)` (since `j_{ν, 1} < j_{ν + 1, 1}`). -/
theorem besselJ_add_one_nonneg_of_nonneg_of_le_first_zero {ν t : ℝ} (hν : -1 < ν) (ht0 : 0 ≤ t)
    (ht1 : t ≤ besselJOrderZero ν 1) : 0 ≤ besselJ (ν + 1) t :=
  besselJ_nonneg_of_nonneg_of_le_first_zero (by linarith) ht0
    (ht1.trans (besselJOrderZero_lt_add_one_lt_succ hν le_rfl).1.le)

/-! ### Normalized radial Bessel profile `besselJRadial` -/

/-- Globally smooth radial Bessel profile `g_ν(t) = 2^(-ν) Φ_ν(t^2)`, agreeing with
`t^(-ν) J_ν(t)` on `(0, ∞)`. -/
def besselJRadial (ν t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-ν) * besselJOrderReduced ν (t ^ 2)

/-- Unfolding formula for `Real.besselJRadial`. -/
lemma besselJRadial_def (ν t : ℝ) :
    besselJRadial ν t = (2 : ℝ) ^ (-ν) * besselJOrderReduced ν (t ^ 2) := rfl

/-- Value of `Real.besselJRadial` at the origin: `g_ν(0) = 2^(-ν) / Γ(ν + 1)`. -/
@[simp, grind =]
theorem besselJRadial_zero (ν : ℝ) :
    besselJRadial ν 0 = (2 : ℝ) ^ (-ν) * (Gamma (ν + 1))⁻¹ := by
  rw [besselJRadial, zero_pow two_ne_zero, besselJOrderReduced_zero]

private lemma div_two_rpow_eq {t : ℝ} (ht : 0 < t) (μ : ℝ) :
    (t / 2) ^ μ = (2 : ℝ) ^ (-μ) * t ^ μ := by
  rw [div_eq_mul_inv, mul_rpow ht.le (by positivity : (0 : ℝ) ≤ 2⁻¹),
    inv_rpow (by positivity), ← rpow_neg (by positivity : (0 : ℝ) ≤ 2), mul_comm]

/-- On `(0, ∞)`, `Real.besselJRadial ν t = t ^ (-ν) * J_ν(t)`. -/
theorem besselJRadial_eq_rpow_neg_mul_besselJ (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    besselJRadial ν t = t ^ (-ν) * besselJ ν t := by
  rw [besselJRadial, besselJ_eq_rpow_mul_besselJOrderReduced, div_two_rpow_eq ht ν,
    rpow_neg ht.le]
  have ht_ne : t ^ ν ≠ 0 := (rpow_pos_of_pos ht ν).ne'
  field_simp [ht_ne]

/-- Smoothness (`C^∞`) of `Real.besselJRadial ν` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_besselJRadial (ν : ℝ) : ContDiff ℝ ∞ (besselJRadial ν) :=
  contDiff_const.mul ((contDiff_besselJOrderReduced ν).comp (contDiff_id.pow 2))

/-- Vanishing of `Real.besselJRadial ν` at the first positive zero `j_{ν, 1}` for `ν > -1`. -/
theorem besselJRadial_first_zero {ν : ℝ} (hν : -1 < ν) :
    besselJRadial ν (besselJOrderZero ν 1) = 0 := by
  rw [besselJRadial_eq_rpow_neg_mul_besselJ ν (besselJOrderZero_pos hν le_rfl),
    besselJ_besselJOrderZero hν le_rfl, mul_zero]

/-- Strict positivity of `Real.besselJRadial ν t` for `ν > -1` and `0 ≤ t < j_{ν, 1}`. -/
theorem besselJRadial_pos_of_lt_first_zero {ν t : ℝ} (hν : -1 < ν) (ht0 : 0 ≤ t)
    (ht1 : t < besselJOrderZero ν 1) : 0 < besselJRadial ν t :=
  mul_pos (rpow_pos_of_pos zero_lt_two (-ν))
    (besselJOrderReduced_pos_of_lt_first_zero hν ht0 ht1)

/-- Global derivative of `Real.besselJRadial ν` on `ℝ`:
`g_ν'(t) = -2^(-ν - 1) t Φ_{ν + 1}(t^2)`. -/
theorem hasDerivAt_besselJRadial (ν t : ℝ) :
    HasDerivAt (besselJRadial ν)
      (-(2 : ℝ) ^ (-ν - 1) * t * besselJOrderReduced (ν + 1) (t ^ 2)) t := by
  have hL : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 4) (-t / 2) t := by
    convert ((hasDerivAt_pow 2 t).neg.div_const 4) using 1; ring
  have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
    (-(t ^ 2) / 4)).comp t hL
  have hred : HasDerivAt (fun y : ℝ ↦ besselJOrderReduced ν (y ^ 2))
      (-(t / 2) * besselJOrderReduced (ν + 1) (t ^ 2)) t := by
    refine (hF.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · dsimp only [Function.comp_apply]; rw [besselJOrderReduced_def]
      rw [show ((-(y ^ 2) / 4 : ℝ) : ℂ) = -((y ^ 2 : ℝ) : ℂ) / 4 by push_cast; ring,
        Complex.ofReal_add, Complex.ofReal_one]
    · rw [besselJOrderReduced_def]
      rw [show ((-(t ^ 2) / 4 : ℝ) : ℂ) = -((t ^ 2 : ℝ) : ℂ) / 4 by push_cast; ring,
        show ((ν + 1 : ℝ) : ℂ) + 1 = ((ν + 1 : ℝ) + 1 : ℂ) by push_cast; ring]
      ring
  refine (hred.const_mul ((2 : ℝ) ^ (-ν))).congr_deriv ?_
  have h2 : (2 : ℝ) ^ (-ν - 1) = (2 : ℝ) ^ (-ν) * (2 : ℝ)⁻¹ := by
    rw [sub_eq_add_neg, rpow_add zero_lt_two, rpow_neg_one]
  rw [h2]; ring

/-- On `(0, ∞)`, `deriv (besselJRadial ν) t = -t ^ (-ν) * J_{ν + 1}(t)`. -/
theorem deriv_besselJRadial_of_pos (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (besselJRadial ν) t = -t ^ (-ν) * besselJ (ν + 1) t := by
  rw [(hasDerivAt_besselJRadial ν t).deriv, besselJ_eq_rpow_mul_besselJOrderReduced,
    div_two_rpow_eq ht (ν + 1), rpow_neg ht.le, rpow_add ht, rpow_one,
    show -(ν + 1) = -ν - 1 by ring]
  have ht_ne : t ^ ν ≠ 0 := (rpow_pos_of_pos ht ν).ne'
  field_simp [ht_ne]

/-- On `(0, ∞)`, `deriv (fun u ↦ u ^ (-ν) * J_ν(u)) t = -t ^ (-ν) * J_{ν + 1}(t)`. -/
theorem deriv_rpow_neg_mul_besselJ_eq (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ u ^ (-ν) * besselJ ν u) t = -t ^ (-ν) * besselJ (ν + 1) t := by
  have hev : (fun u : ℝ ↦ u ^ (-ν) * besselJ ν u) =ᶠ[𝓝 t] besselJRadial ν := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    exact (besselJRadial_eq_rpow_neg_mul_besselJ ν hu).symm
  rw [Filter.EventuallyEq.deriv_eq hev, deriv_besselJRadial_of_pos ν ht]

/-- Pointwise radial energy density identity: for `t > 0`,
`besselJRadial ν t ^ 2 * t ^ (2 * ν + 1) = besselJ ν t ^ 2 * t`. -/
theorem besselJRadial_sq_mul_rpow_eq (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    besselJRadial ν t ^ 2 * t ^ (2 * ν + 1) = besselJ ν t ^ 2 * t := by
  rw [besselJRadial_eq_rpow_neg_mul_besselJ ν ht, mul_pow, ← rpow_natCast (t ^ (-ν)) 2,
    ← rpow_mul ht.le]
  calc t ^ (-ν * ((2 : ℕ) : ℝ)) * besselJ ν t ^ 2 * t ^ (2 * ν + 1)
      = besselJ ν t ^ 2 * (t ^ (-ν * ((2 : ℕ) : ℝ)) * t ^ (2 * ν + 1)) := by ring
    _ = besselJ ν t ^ 2 * t := by
      rw [← rpow_add ht, show -ν * ((2 : ℕ) : ℝ) + (2 * ν + 1) = 1 by push_cast; ring, rpow_one]

/-! ### Radial energy integration by parts and the Filonov–Bessel inequality -/

private lemma deriv_besselJRadial_sq_mul_rpow_eq (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (besselJRadial ν) t ^ 2 * t ^ (2 * ν + 1) =
      (2 : ℝ) ^ (-2 * ν - 2) * besselJOrderReduced (ν + 1) (t ^ 2) ^ 2 *
        t ^ (2 * ν + 3) := by
  rw [(hasDerivAt_besselJRadial ν t).deriv]
  have hp : ((2 : ℝ) ^ (-ν - 1)) ^ 2 = (2 : ℝ) ^ (-2 * ν - 2) := by
    rw [← rpow_natCast ((2 : ℝ) ^ (-ν - 1)) 2, ← rpow_mul zero_le_two]
    congr 1; push_cast; ring
  have htp : t ^ (2 : ℕ) * t ^ (2 * ν + 1) = t ^ (2 * ν + 3) := by
    rw [← rpow_natCast t 2, ← rpow_add ht]; congr 1; push_cast; ring
  calc (-(2 : ℝ) ^ (-ν - 1) * t * besselJOrderReduced (ν + 1) (t ^ 2)) ^ 2 * t ^ (2 * ν + 1)
      = ((2 : ℝ) ^ (-ν - 1)) ^ 2 * besselJOrderReduced (ν + 1) (t ^ 2) ^ 2 *
          (t ^ 2 * t ^ (2 * ν + 1)) := by ring
    _ = (2 : ℝ) ^ (-2 * ν - 2) * besselJOrderReduced (ν + 1) (t ^ 2) ^ 2 *
          t ^ (2 * ν + 3) := by rw [hp, htp]

private lemma besselJ_sq_mul_eq (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    besselJ ν t ^ 2 * t =
      (2 : ℝ) ^ (-2 * ν) * besselJOrderReduced ν (t ^ 2) ^ 2 * t ^ (2 * ν + 1) := by
  rw [besselJ_eq_rpow_mul_besselJOrderReduced, div_two_rpow_eq ht ν, mul_pow, mul_pow,
    ← rpow_natCast ((2 : ℝ) ^ (-ν)) 2, ← rpow_mul zero_le_two,
    ← rpow_natCast (t ^ ν) 2, ← rpow_mul ht.le]
  have h2 : -ν * ((2 : ℕ) : ℝ) = -2 * ν := by push_cast; ring
  have htp : t ^ (ν * ((2 : ℕ) : ℝ)) * t = t ^ (2 * ν + 1) := by
    nth_rw 2 [← rpow_one t]
    rw [← rpow_add ht]; congr 1; push_cast; ring
  rw [h2]; linear_combination
    (2 : ℝ) ^ (-2 * ν) * besselJOrderReduced ν (t ^ 2) ^ 2 * htp

private lemma boundaryTerm_eq {ν : ℝ} (hν : -1 < ν) {t : ℝ} (ht : 0 ≤ t) :
    -t * besselJ ν t * besselJ (ν + 1) t =
      -(2 : ℝ) ^ (-2 * ν - 1) * t ^ (2 * ν + 2) *
        besselJOrderReduced ν (t ^ 2) * besselJOrderReduced (ν + 1) (t ^ 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp only [neg_zero, zero_mul]
    rw [zero_rpow (by linarith), mul_zero, zero_mul, zero_mul]
  · have hJ0 : besselJ ν t = (2 : ℝ) ^ (-ν) * t ^ ν * besselJOrderReduced ν (t ^ 2) := by
      rw [besselJ_eq_rpow_mul_besselJOrderReduced, div_two_rpow_eq ht0 ν]
    have hJ1 : besselJ (ν + 1) t =
        (2 : ℝ) ^ (-ν - 1) * t ^ (ν + 1) * besselJOrderReduced (ν + 1) (t ^ 2) := by
      rw [besselJ_eq_rpow_mul_besselJOrderReduced, div_two_rpow_eq ht0 (ν + 1),
        show -(ν + 1) = -ν - 1 by ring]
    have h2 : (2 : ℝ) ^ (-ν) * (2 : ℝ) ^ (-ν - 1) = (2 : ℝ) ^ (-2 * ν - 1) := by
      rw [← rpow_add zero_lt_two]; congr 1; ring
    have htpow : t * t ^ ν * t ^ (ν + 1) = t ^ (2 * ν + 2) := by
      nth_rw 1 [← rpow_one t]
      rw [← rpow_add ht0, ← rpow_add ht0]; congr 1; ring
    rw [hJ0, hJ1]
    calc -t * ((2 : ℝ) ^ (-ν) * t ^ ν * besselJOrderReduced ν (t ^ 2)) *
          ((2 : ℝ) ^ (-ν - 1) * t ^ (ν + 1) * besselJOrderReduced (ν + 1) (t ^ 2))
        = -((2 : ℝ) ^ (-ν) * (2 : ℝ) ^ (-ν - 1)) * (t * t ^ ν * t ^ (ν + 1)) *
            besselJOrderReduced ν (t ^ 2) * besselJOrderReduced (ν + 1) (t ^ 2) := by ring
      _ = -(2 : ℝ) ^ (-2 * ν - 1) * t ^ (2 * ν + 2) *
            besselJOrderReduced ν (t ^ 2) * besselJOrderReduced (ν + 1) (t ^ 2) := by
        rw [h2, htpow]

private lemma intervalIntegrable_rpow_mul_cont {p s : ℝ} (hp : -1 < p) {f : ℝ → ℝ}
    (hf : Continuous f) : IntervalIntegrable (fun t : ℝ ↦ f t * t ^ p) volume 0 s :=
  (intervalIntegral.intervalIntegrable_rpow' hp).continuousOn_mul hf.continuousOn

private lemma hasDerivAt_boundaryTerm (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ -u * besselJ ν u * besselJ (ν + 1) u)
      (deriv (besselJRadial ν) t ^ 2 * t ^ (2 * ν + 1) - besselJ ν t ^ 2 * t) t := by
  have hev : (fun u : ℝ ↦ -u * besselJ ν u * besselJ (ν + 1) u) =ᶠ[𝓝 t]
      ((fun u : ℝ ↦ -(u ^ (ν + 1) * besselJ (ν + 1) u)) * besselJRadial ν) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    dsimp only [Pi.mul_apply]
    rw [besselJRadial_eq_rpow_neg_mul_besselJ ν hu]
    have hpow : u ^ (ν + 1) * u ^ (-ν) = u := by
      rw [← rpow_add hu, show ν + 1 + -ν = 1 by ring, rpow_one]
    calc -u * besselJ ν u * besselJ (ν + 1) u
        = -(u ^ (ν + 1) * u ^ (-ν)) * besselJ ν u * besselJ (ν + 1) u := by rw [hpow]
      _ = -(u ^ (ν + 1) * besselJ (ν + 1) u) * (u ^ (-ν) * besselJ ν u) := by ring
  have hd1 : HasDerivAt (fun u : ℝ ↦ -(u ^ (ν + 1) * besselJ (ν + 1) u))
      (-(t ^ (ν + 1) * besselJ ν t)) t :=
    (hasDerivAt_rpow_add_one_mul_besselJ_add_one ν ht).neg
  have hd2 : HasDerivAt (besselJRadial ν) (-t ^ (-ν) * besselJ (ν + 1) t) t := by
    rw [← deriv_besselJRadial_of_pos ν ht]
    exact (hasDerivAt_besselJRadial ν t).differentiableAt.hasDerivAt
  refine ((hd1.mul hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [besselJRadial_eq_rpow_neg_mul_besselJ ν ht, deriv_besselJRadial_of_pos ν ht]
  have h1 : t ^ (ν + 1) * t ^ (-ν) = t := by
    rw [← rpow_add ht, show ν + 1 + -ν = 1 by ring, rpow_one]
  have h3 : (t ^ (-ν)) ^ 2 * t ^ (2 * ν + 1) = t := by
    rw [← rpow_natCast (t ^ (-ν)) 2, ← rpow_mul ht.le, ← rpow_add ht]
    have hexp : -ν * ((2 : ℕ) : ℝ) + (2 * ν + 1) = 1 := by push_cast; ring
    rw [hexp, rpow_one]
  calc -(t ^ (ν + 1) * besselJ ν t) * (t ^ (-ν) * besselJ ν t) +
        -(t ^ (ν + 1) * besselJ (ν + 1) t) * (-t ^ (-ν) * besselJ (ν + 1) t)
      = -(t ^ (ν + 1) * t ^ (-ν)) * besselJ ν t ^ 2 +
          (t ^ (ν + 1) * t ^ (-ν)) * besselJ (ν + 1) t ^ 2 := by ring
    _ = -t * besselJ ν t ^ 2 +
          ((t ^ (-ν)) ^ 2 * t ^ (2 * ν + 1)) * besselJ (ν + 1) t ^ 2 := by rw [h1, h3]
    _ = (-t ^ (-ν) * besselJ (ν + 1) t) ^ 2 * t ^ (2 * ν + 1) - besselJ ν t ^ 2 * t := by ring

/-- **Exact radial energy integration-by-parts identity** for `Real.besselJRadial`: for every
real order `ν > -1` and `s ≥ 0`,
`∫ t in 0..s, (g_ν'(t))^2 t^{2ν + 1} dt = (∫ t in 0..s, J_ν(t)^2 t dt) - s J_ν(s) J_{ν + 1}(s)`. -/
theorem integral_deriv_besselJRadial_sq_mul_rpow {ν s : ℝ} (hν : -1 < ν) (hs : 0 ≤ s) :
    ∫ t in (0 : ℝ)..s, deriv (besselJRadial ν) t ^ 2 * t ^ (2 * ν + 1) =
      (∫ t in (0 : ℝ)..s, besselJ ν t ^ 2 * t) - s * besselJ ν s * besselJ (ν + 1) s := by
  let F : ℝ → ℝ := fun t ↦ -(2 : ℝ) ^ (-2 * ν - 1) * t ^ (2 * ν + 2) *
    besselJOrderReduced ν (t ^ 2) * besselJOrderReduced (ν + 1) (t ^ 2)
  let f₁ : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-2 * ν - 2) * besselJOrderReduced (ν + 1) (t ^ 2) ^ 2 *
    t ^ (2 * ν + 3)
  let f₂ : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-2 * ν) * besselJOrderReduced ν (t ^ 2) ^ 2 *
    t ^ (2 * ν + 1)
  have hF_cont : ContinuousOn F (Icc 0 s) := by
    refine (((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).mul
      ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2))).mul
      ((contDiff_besselJOrderReduced (ν + 1)).continuous.comp (continuous_pow 2))).continuousOn
  have hF_deriv : ∀ t ∈ Ioo 0 s, HasDerivAt F (f₁ t - f₂ t) t := fun t ht ↦ by
    have hev : (fun u : ℝ ↦ -u * besselJ ν u * besselJ (ν + 1) u) =ᶠ[𝓝 t] F := by
      filter_upwards [eventually_gt_nhds ht.1] with u hu
      exact boundaryTerm_eq hν hu.le
    refine ((hasDerivAt_boundaryTerm ν ht.1).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [deriv_besselJRadial_sq_mul_rpow_eq ν ht.1, besselJ_sq_mul_eq ν ht.1]
  have hf₁_int : IntervalIntegrable f₁ volume 0 s :=
    intervalIntegrable_rpow_mul_cont (by linarith)
      (continuous_const.mul (((contDiff_besselJOrderReduced (ν + 1)).continuous.comp
        (continuous_pow 2)).pow 2))
  have hf₂_int : IntervalIntegrable f₂ volume 0 s :=
    intervalIntegrable_rpow_mul_cont (by linarith)
      (continuous_const.mul (((contDiff_besselJOrderReduced ν).continuous.comp
        (continuous_pow 2)).pow 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv
    (hf₁_int.sub hf₂_int)
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [zero_rpow (by linarith), mul_zero, zero_mul, zero_mul]
  have hFs : F s = -s * besselJ ν s * besselJ (ν + 1) s := (boundaryTerm_eq hν hs).symm
  have h_ae1 : ∀ᵐ t ∂volume, t ∈ uIoc 0 s →
      deriv (besselJRadial ν) t ^ 2 * t ^ (2 * ν + 1) = f₁ t := by
    filter_upwards with t ht
    rw [uIoc_of_le hs] at ht
    exact deriv_besselJRadial_sq_mul_rpow_eq ν ht.1
  have h_ae2 : ∀ᵐ t ∂volume, t ∈ uIoc 0 s → besselJ ν t ^ 2 * t = f₂ t := by
    filter_upwards with t ht
    rw [uIoc_of_le hs] at ht
    exact besselJ_sq_mul_eq ν ht.1
  rw [intervalIntegral.integral_congr_ae h_ae1, intervalIntegral.integral_congr_ae h_ae2]
  rw [intervalIntegral.integral_sub hf₁_int hf₂_int, hFs, hF0, sub_zero] at hftc
  linarith

/-- **Exact radial energy integration-by-parts identity** in terms of `t^(-ν) J_ν(t)`: for `ν > -1`
and `s ≥ 0`,
`∫ t in 0..s, (d/dt (t^(-ν) J_ν(t)))^2 t^{2ν + 1} dt =`
`(∫ t in 0..s, J_ν(t)^2 t dt) - s J_ν(s) J_{ν + 1}(s)`. -/
theorem integral_deriv_rpow_neg_mul_besselJ_sq_mul_rpow {ν s : ℝ} (hν : -1 < ν) (hs : 0 ≤ s) :
    ∫ t in (0 : ℝ)..s, deriv (fun u : ℝ ↦ u ^ (-ν) * besselJ ν u) t ^ 2 * t ^ (2 * ν + 1) =
      (∫ t in (0 : ℝ)..s, besselJ ν t ^ 2 * t) - s * besselJ ν s * besselJ (ν + 1) s := by
  have h_ae : ∀ᵐ t ∂volume, t ∈ uIoc 0 s →
      deriv (fun u : ℝ ↦ u ^ (-ν) * besselJ ν u) t ^ 2 * t ^ (2 * ν + 1) =
        deriv (besselJRadial ν) t ^ 2 * t ^ (2 * ν + 1) := by
    filter_upwards with t ht
    rw [uIoc_of_le hs] at ht
    rw [deriv_rpow_neg_mul_besselJ_eq ν ht.1, deriv_besselJRadial_of_pos ν ht.1]
  rw [intervalIntegral.integral_congr_ae h_ae]
  exact integral_deriv_besselJRadial_sq_mul_rpow hν hs

/-- **Filonov–Bessel radial energy inequality** for `Real.besselJRadial`: for every `ν > -1`
and `0 ≤ s ≤ j_{ν, 1}`,
`∫ t in 0..s, (g_ν'(t))^2 t^{2ν + 1} dt ≤ ∫ t in 0..s, J_ν(t)^2 t dt`. -/
theorem integral_deriv_besselJRadial_sq_le {ν s : ℝ} (hν : -1 < ν) (hs0 : 0 ≤ s)
    (hs1 : s ≤ besselJOrderZero ν 1) :
    ∫ t in (0 : ℝ)..s, deriv (besselJRadial ν) t ^ 2 * t ^ (2 * ν + 1) ≤
      ∫ t in (0 : ℝ)..s, besselJ ν t ^ 2 * t := by
  rw [integral_deriv_besselJRadial_sq_mul_rpow hν hs0]
  have hJ0 := besselJ_nonneg_of_nonneg_of_le_first_zero hν hs0 hs1
  have hJ1 := besselJ_add_one_nonneg_of_nonneg_of_le_first_zero hν hs0 hs1
  linarith [mul_nonneg (mul_nonneg hs0 hJ0) hJ1]

/-- **Sharp equality in the Filonov–Bessel inequality** at `s = j_{ν, 1}` (`ν > -1`). -/
theorem integral_deriv_besselJRadial_sq_eq_at_first_zero {ν : ℝ} (hν : -1 < ν) :
    ∫ t in (0 : ℝ)..(besselJOrderZero ν 1),
        deriv (besselJRadial ν) t ^ 2 * t ^ (2 * ν + 1) =
      ∫ t in (0 : ℝ)..(besselJOrderZero ν 1), besselJ ν t ^ 2 * t := by
  rw [integral_deriv_besselJRadial_sq_mul_rpow hν (besselJOrderZero_nonneg hν 1),
    besselJ_besselJOrderZero hν le_rfl, mul_zero, zero_mul, sub_zero]

/-- **Filonov–Bessel radial energy inequality** for `t ↦ t^(-ν) J_ν(t)`: for every `ν > -1` and
`0 ≤ s ≤ j_{ν, 1}`,
`∫ t in 0..s, (d/dt (t^(-ν) J_ν(t)))^2 t^{2ν + 1} dt ≤ ∫ t in 0..s, J_ν(t)^2 t dt`. -/
theorem integral_deriv_rpow_neg_mul_besselJ_sq_le {ν s : ℝ} (hν : -1 < ν) (hs0 : 0 ≤ s)
    (hs1 : s ≤ besselJOrderZero ν 1) :
    ∫ t in (0 : ℝ)..s, deriv (fun u : ℝ ↦ u ^ (-ν) * besselJ ν u) t ^ 2 * t ^ (2 * ν + 1) ≤
      ∫ t in (0 : ℝ)..s, besselJ ν t ^ 2 * t := by
  rw [integral_deriv_rpow_neg_mul_besselJ_sq_mul_rpow hν hs0]
  have hJ0 := besselJ_nonneg_of_nonneg_of_le_first_zero hν hs0 hs1
  have hJ1 := besselJ_add_one_nonneg_of_nonneg_of_le_first_zero hν hs0 hs1
  linarith [mul_nonneg (mul_nonneg hs0 hJ0) hJ1]

/-! ### First-zero bounds and numerical comparison for `j_{0, 1}` -/

/-- Sturm–Picone upper bound on the first positive zero: for every `ν : ℝ`,
`j_{ν, 1} ≤ |ν| √2 + 1 + √2 π`. -/
theorem besselJOrderZero_one_le (ν : ℝ) :
    besselJOrderZero ν 1 ≤ |ν| * √2 + 1 + √2 * π := by
  set a : ℝ := |ν| * √2 + 1
  have ha : 0 < a := by positivity
  have hνa : |ν| * √2 ≤ a := by linarith
  obtain ⟨r, hr, hr0⟩ := exists_besselJ_order_zero_mem_Icc ν ha hνa
  have hle : besselJOrderZero ν 1 ≤ r := by
    rw [besselJOrderZero_succ]
    exact csInf_le ⟨besselJOrderZero ν 0, fun _ hy ↦ hy.1.le⟩
      ⟨by simpa using hr.1.trans_lt' ha, hr0⟩
  exact hle.trans hr.2

/-- Strict lower bound `2 < j_{0, 1}` for the first positive zero of `J_0`. -/
theorem two_lt_besselJOrderZero_zero_one : 2 < besselJOrderZero 0 1 := by
  simpa using two_mul_sqrt_lt_besselJOrderZero_one (ν := 0) (by norm_num)

private lemma besselJ_zero_five_div_two_neg : besselJ 0 (5 / 2 : ℝ) < 0 := by
  have hsum := hasSum_besselJ_natCast 0 (5 / 2 : ℝ)
  let t : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (5 / 2 / 2 : ℝ) ^ (2 * j + 0) / (j ! * (j + 0)!)
  have ht_eq (j : ℕ) :
      t j = (-1 : ℝ) ^ j * (25 / 16 : ℝ) ^ j / ((j ! : ℝ) ^ 2) := by
    dsimp only [t]
    rw [add_zero, pow_mul]; norm_num; ring
  have h04 : t 0 + t 1 + t 2 + t 3 + t 4 = -(601013 : ℝ) / 12582912 := by
    rw [ht_eq 0, ht_eq 1, ht_eq 2, ht_eq 3, ht_eq 4]; norm_num [Nat.factorial]
  have htail : HasSum (fun k : ℕ ↦ t (k + 5))
      (besselJ 0 (5 / 2) - (t 0 + t 1 + t 2 + t 3 + t 4)) := by
    have h5 := (hasSum_nat_add_iff' 5).mpr hsum
    simpa [t, Finset.sum_range_succ, add_assoc] using h5
  have hse : Summable (fun k : ℕ ↦ t (2 * k + 5)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have hso : Summable (fun k : ℕ ↦ t (2 * k + 1 + 5)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have hpair_le (k : ℕ) : t (2 * k + 5) + t (2 * k + 1 + 5) ≤ 0 := by
    have hodd : 2 * k + 5 = 2 * (k + 2) + 1 := by omega
    have hev : 2 * k + 1 + 5 = 2 * (k + 3) := by omega
    have hs1 : (-1 : ℝ) ^ (2 * (k + 2) + 1) = -1 := by simp [pow_add, pow_mul]
    have hs2 : (-1 : ℝ) ^ (2 * (k + 3)) = 1 := by simp [pow_mul]
    have hfac_succ : ((2 * (k + 3)).factorial : ℝ) =
        ((2 * (k + 2) + 2 : ℕ) : ℝ) * ((2 * (k + 2) + 1).factorial : ℝ) := by
      have hnat : (2 * (k + 3)).factorial =
          (2 * (k + 2) + 2) * (2 * (k + 2) + 1).factorial := by
        rw [show 2 * (k + 3) = (2 * (k + 2) + 1) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast hnat
    have hpow_succ : (25 / 16 : ℝ) ^ (2 * (k + 3)) =
        (25 / 16 : ℝ) ^ (2 * (k + 2) + 1) * (25 / 16) := by
      rw [show 2 * (k + 3) = (2 * (k + 2) + 1) + 1 by omega, pow_succ]
    rw [ht_eq (2 * k + 5), ht_eq (2 * k + 1 + 5), hodd, hev, hs1, hs2, neg_one_mul, one_mul,
      hfac_succ, hpow_succ]
    have hfac : ((2 * (k + 2) + 1).factorial : ℝ) ≠ 0 := by positivity
    have hk_ge : (6 : ℝ) ≤ (2 * (k + 2) + 2 : ℕ) := by
      exact_mod_cast (by omega : 6 ≤ 2 * (k + 2) + 2)
    have hpos_term : 0 < (25 / 16 : ℝ) ^ (2 * (k + 2) + 1) /
        ((2 * (k + 2) + 1).factorial : ℝ) ^ 2 := by positivity
    have hsub : -(25 / 16 : ℝ) ^ (2 * (k + 2) + 1) / ((2 * (k + 2) + 1).factorial : ℝ) ^ 2 +
        (25 / 16 : ℝ) ^ (2 * (k + 2) + 1) * (25 / 16) /
          (((2 * (k + 2) + 2 : ℕ) : ℝ) * ((2 * (k + 2) + 1).factorial : ℝ)) ^ 2 =
        -((25 / 16 : ℝ) ^ (2 * (k + 2) + 1) / ((2 * (k + 2) + 1).factorial : ℝ) ^ 2) *
          (1 - (25 / 16 : ℝ) / (((2 * (k + 2) + 2 : ℕ) : ℝ) ^ 2)) := by
      field_simp [hfac]; ring
    rw [hsub]
    refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos_term.le) (sub_nonneg.mpr ?_)
    rw [div_le_one (by positivity)]
    nlinarith
  have htail_eq : besselJ 0 (5 / 2) - (t 0 + t 1 + t 2 + t 3 + t 4) =
      ∑' k : ℕ, (t (2 * k + 5) + t (2 * k + 1 + 5)) := by
    rw [← htail.tsum_eq, ← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
  have htail_le : besselJ 0 (5 / 2) - (t 0 + t 1 + t 2 + t 3 + t 4) ≤ 0 := by
    rw [htail_eq]
    simpa using (hse.add hso).tsum_le_tsum hpair_le summable_zero
  linarith

/-- Strict upper bound `j_{0, 1} < 5 / 2` for the first positive zero of `J_0`. -/
theorem besselJOrderZero_zero_one_lt_five_div_two : besselJOrderZero 0 1 < 5 / 2 := by
  have h0 : 0 < besselJ 0 0 := by simp
  have h52 : besselJ 0 (5 / 2) < 0 := besselJ_zero_five_div_two_neg
  have hcont : ContinuousOn (besselJ 0) (Icc 0 (5 / 2)) := by
    simpa using (continuous_besselJ_natCast 0).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by norm_num) hcont ⟨h52.le, h0.le⟩
  have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by subst h; linarith
  have hc_lt : c < 5 / 2 := lt_of_le_of_ne hc.2 fun h ↦ by subst h; linarith
  have hle : besselJOrderZero 0 1 ≤ c := by
    rw [besselJOrderZero_succ]
    exact csInf_le ⟨besselJOrderZero 0 0, fun _ hy ↦ hy.1.le⟩ ⟨by simpa using hc_pos, hfc⟩
  exact hle.trans_lt hc_lt

/-- Lower numerical comparison for the Filonov radial constant:
`1 / (8 π) < 1 / (2 √3 j_{0, 1}^2)`. -/
theorem inv_eight_pi_lt_filonov_const :
    1 / (8 * π) < 1 / (2 * √3 * besselJOrderZero 0 1 ^ 2) := by
  have hj_pos : 0 < besselJOrderZero 0 1 := besselJOrderZero_pos (by norm_num) le_rfl
  have hj_lt : besselJOrderZero 0 1 < 5 / 2 := besselJOrderZero_zero_one_lt_five_div_two
  have hj_sq : besselJOrderZero 0 1 ^ 2 < 25 / 4 := by nlinarith
  have hsqrt3 : √3 < 7 / 4 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have hpi : 11 / 4 < π := by linarith [pi_gt_three]
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  nlinarith [sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Upper numerical comparison for the Filonov radial constant:
`1 / (2 √3 j_{0, 1}^2) < 1 / (4 π)`. -/
theorem filonov_const_lt_inv_four_pi :
    1 / (2 * √3 * besselJOrderZero 0 1 ^ 2) < 1 / (4 * π) := by
  have hj_gt : 2 < besselJOrderZero 0 1 := two_lt_besselJOrderZero_zero_one
  have hj_sq : 4 < besselJOrderZero 0 1 ^ 2 := by nlinarith
  have hsqrt3 : 17 / 10 < √3 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hpi : π < 3.15 := pi_lt_d2
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  nlinarith

/-- Compatibility between `Real.besselJOrderZero 0` and `Real.besselJZero`:
`Real.besselJOrderZero 0 1 = Real.besselJZero 1`. -/
theorem besselJOrderZero_zero_one_eq_besselJZero :
    besselJOrderZero 0 1 = besselJZero 1 := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, besselJOrderZero_natCast,
    besselJNatZero_zero_eq_besselJZero]

/-! ### Concrete witnesses and sharpness counterexample -/

/-- Concrete evaluation witness at `ν = -1 / 2`: for `s = π / 2 = j_{-1/2, 1}`, the exact radial
energy identity holds with zero boundary term (`J_{-1/2}(π / 2) = 0`). -/
theorem integral_deriv_besselJRadial_sq_neg_one_half :
    ∫ t in (0 : ℝ)..(π / 2),
        deriv (besselJRadial (-1 / 2)) t ^ 2 * t ^ (2 * (-1 / 2 : ℝ) + 1) =
      ∫ t in (0 : ℝ)..(π / 2), besselJ (-1 / 2) t ^ 2 * t := by
  have h := integral_deriv_besselJRadial_sq_mul_rpow (ν := -1 / 2) (s := π / 2)
    (by norm_num) (by positivity)
  have hJ : besselJ (-1 / 2) (π / 2) = 0 := by
    rw [besselJ_neg_one_half (by positivity), cos_pi_div_two, mul_zero]
  simpa [hJ] using h

/-- **Sharpness counterexample** beyond the first positive zero (`ν = 0`, `s = 5 / 2 > j_{0, 1}`):
at `s = 5 / 2`, `J_0(5 / 2) < 0` and `0 < J_1(5 / 2)`, so the boundary term
`-s J_0(s) J_1(s)` is strictly positive and the Filonov–Bessel inequality strictly reverses. -/
theorem integral_deriv_besselJRadial_sq_zero_five_div_two_gt :
    ∫ t in (0 : ℝ)..(5 / 2 : ℝ), besselJ 0 t ^ 2 * t <
      ∫ t in (0 : ℝ)..(5 / 2 : ℝ),
        deriv (besselJRadial 0) t ^ 2 * t ^ (2 * (0 : ℝ) + 1) := by
  have hJ0 : besselJ 0 (5 / 2 : ℝ) < 0 := besselJ_zero_five_div_two_neg
  have hJ1 : 0 < besselJ 1 (5 / 2 : ℝ) := by
    have hj : (5 / 2 : ℝ) < besselJOrderZero 1 1 := by
      have h1 : 2 * √((1 : ℝ) + 1) < besselJOrderZero 1 1 :=
        two_mul_sqrt_lt_besselJOrderZero_one (by norm_num)
      have hsq : (5 / 2 : ℝ) < 2 * √((1 : ℝ) + 1) := by
        rw [show (5 / 2 : ℝ) = 2 * (5 / 4) by norm_num, mul_lt_mul_iff_right₀ two_pos,
          lt_sqrt (by norm_num)]
        norm_num
      exact hsq.trans h1
    simpa using besselJ_pos_of_pos_of_lt_first_zero (ν := 1) (by norm_num) (by norm_num) hj
  have hid := integral_deriv_besselJRadial_sq_mul_rpow (ν := 0) (s := 5 / 2)
    (by norm_num) (by norm_num)
  rw [zero_add] at hid
  have hneg : (5 / 2 : ℝ) * besselJ 0 (5 / 2) * besselJ 1 (5 / 2) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hJ0) hJ1
  linarith

end Real

end

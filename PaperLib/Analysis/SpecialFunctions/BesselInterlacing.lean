/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselZero

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real-Order Bessel Zeros, Strict Interlacing, and Sturm Lower Bounds

This module extends `PaperLib.Analysis.SpecialFunctions.Bessel` and
`PaperLib.Analysis.SpecialFunctions.BesselZero` from natural orders `n : ℕ` to arbitrary real
orders `ν > -1`:
1. The real-order entire reduced Bessel factor `Real.besselJOrderReduced` and positive-ray
   derivative recurrences, including `(x^(ν + 1) J_{ν + 1}(x))' = x^(ν + 1) J_ν(x)`.
2. The Liouville normal form for `√r * J_ν(r)` on `(0, ∞)`, Sturm–Picone oscillation for all
   `ν : ℝ`, isolation and simplicity of positive zeros for `ν > -1`, and the strictly increasing
   enumeration `Real.besselJOrderZero ν m` agreeing with `Real.besselJNatZero` on `ℕ`.
3. Watson's strict interlacing theorem `j_{ν, m} < j_{ν + 1, m} < j_{ν, m + 1}` for `ν > -1` and
   `m ≥ 1`, its natural-order corollary, and the sharpness counterexample at `ν = -1`.
4. First-zero and consecutive-gap Sturm comparison bounds yielding
   `√((m - 1 / 4)^2 + ν^2) ≤ j_{ν, m}` for all `ν ≥ 0` and `m ≥ 1`, including `n = 0, 1`.

## Main declarations

* `Real.besselJOrderReduced`, `Real.besselJ_eq_rpow_mul_besselJOrderReduced`,
  `Real.analyticAt_besselJOrderReduced`, `Real.contDiff_besselJOrderReduced`,
  `Real.hasDerivAt_rpow_add_one_mul_besselJ_add_one`, `Real.deriv_besselJ_zero_eq_neg_besselJ_one`.
* `Real.contDiffOn_besselJ`, `Real.sqrt_mul_besselJ_liouville_ode`,
  `Real.exists_besselJ_order_zero_mem_Ioo`, `Real.exists_besselJ_order_zero_mem_Icc`,
  `Real.not_bddAbove_posZeros_besselJ`, `Real.infinite_posZeros_besselJ`,
  `Real.eventually_besselJOrderReduced_sq_ne_zero`, `Real.deriv_besselJ_ne_zero_of_eq_zero`,
  `Real.besselJOrderZero`, `Real.strictMono_besselJOrderZero`, `Real.besselJOrderZero_pos`,
  `Real.besselJ_besselJOrderZero`, `Real.deriv_besselJ_besselJOrderZero_ne_zero`,
  `Real.tendsto_besselJOrderZero_atTop`, `Real.besselJ_eq_zero_iff_exists_besselJOrderZero`,
  `Real.besselJOrderZero_natCast`.
* `Real.besselJOrderZero_lt_add_one_lt_succ`, `Real.besselJNatZero_lt_succ_order_lt_succ`,
  `Real.besselJOrderZero_lt_add_one_iff`, `Real.besselJ_neg_one`, `Real.besselJOrderZero_neg_one`,
  `Real.besselJ_neg_one_first_pos_zero_gt_besselJNatZero_zero_one`,
  `Real.not_besselJOrderZero_neg_one_lt_add_one`.
* `Real.two_mul_sqrt_lt_besselJOrderZero_one`, `Real.pi_le_besselJOrderZero_succ_sub`,
  `Real.sqrt_sub_quarter_sq_add_sq_le_besselJOrderZero`,
  `Real.sqrt_sub_quarter_sq_add_sq_le_besselJNatZero`,
  `Real.sqrt_sub_quarter_sq_add_sq_le_besselJNatZero_zero`,
  `Real.sqrt_sub_quarter_sq_add_sq_le_besselJNatZero_one`.

## References

* Shaghayegh Fazliani, *Hausdorff measure bound for the nodal sets of Neumann Laplace
  eigenfunctions*, arXiv:2311.09686 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology Real ContDiff

namespace Real

/-! ### Real-order reduced Bessel function and positive-ray recurrences -/

/-- Reduced entire factor `besselJOrderReduced ν w = Re(₀F̃₁(; ν + 1; -w / 4))` of `Real.besselJ ν`
for any real order `ν : ℝ`. -/
def besselJOrderReduced (ν w : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-(w : ℂ) / 4)).re

/-- Unfolding formula for `Real.besselJOrderReduced`. -/
lemma besselJOrderReduced_def (ν w : ℝ) :
    besselJOrderReduced ν w = (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-(w : ℂ) / 4)).re := rfl

/-- Value at the origin: `besselJOrderReduced ν 0 = (Γ(ν + 1))⁻¹`. -/
@[simp, grind =]
theorem besselJOrderReduced_zero (ν : ℝ) : besselJOrderReduced ν 0 = (Gamma (ν + 1))⁻¹ := by
  rw [besselJOrderReduced, Complex.ofReal_zero, neg_zero, zero_div,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]

/-- Compatibility with `Real.besselJReduced` at natural orders `n : ℕ`. -/
@[simp, grind =]
theorem besselJOrderReduced_natCast (n : ℕ) (w : ℝ) :
    besselJOrderReduced (n : ℝ) w = besselJReduced n w := by
  rw [besselJOrderReduced, besselJReduced_def, Complex.ofReal_natCast]

/-- Factorization `J_ν(r) = (r / 2)^ν * besselJOrderReduced ν (r^2)` for all `ν, r : ℝ`. -/
theorem besselJ_eq_rpow_mul_besselJOrderReduced (ν r : ℝ) :
    besselJ ν r = (r / 2) ^ ν * besselJOrderReduced ν (r ^ 2) := by
  rw [besselJ_eq_rpow_mul, besselJOrderReduced,
    show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring,
    show ((-((r / 2) ^ 2) : ℝ) : ℂ) = -((r ^ 2 : ℝ) : ℂ) / 4 by push_cast; ring]

/-- Real analyticity of `Real.besselJOrderReduced ν` everywhere on `ℝ`. -/
theorem analyticAt_besselJOrderReduced (ν w : ℝ) : AnalyticAt ℝ (besselJOrderReduced ν) w := by
  let L : ℝ →L[ℝ] ℂ := (-(1 / 4 : ℝ)) • Complex.ofRealCLM
  rw [show besselJOrderReduced ν = fun y : ℝ ↦
      Complex.reCLM (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (L y)) from funext fun y ↦ by
    simp only [besselJOrderReduced, L, Complex.reCLM_apply, smul_apply,
      Complex.ofRealCLM_apply, Complex.real_smul]
    congr 2; push_cast; ring]
  exact (Complex.reCLM.analyticAt _).comp
    (((Complex.analyticAt_regularizedHGFun_zero (L w)).restrictScalars).comp (L.analyticAt w))

/-- Smoothness (`C^∞`) of `Real.besselJOrderReduced ν` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_besselJOrderReduced (ν : ℝ) : ContDiff ℝ ∞ (besselJOrderReduced ν) :=
  AnalyticOnNhd.contDiff fun w _ ↦ analyticAt_besselJOrderReduced ν w

/-- Positive-ray raising derivative `d/dx (x^(ν + 1) J_{ν + 1}(x)) = x^(ν + 1) J_ν(x)`. -/
theorem hasDerivAt_rpow_add_one_mul_besselJ_add_one (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x ↦ x ^ (ν + 1) * besselJ (ν + 1) x) (r ^ (ν + 1) * besselJ ν r) r := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (ν + 1)) ((ν + 1) * r ^ (ν + 1 - 1)) r :=
    hasDerivAt_rpow_const (Or.inl hr.ne')
  refine (hpow.mul (hasDerivAt_besselJ_div (ν + 1) hr)).congr_deriv ?_
  have hrp : r ^ (ν + 1) = r ^ ν * r := rpow_add_one hr.ne' ν
  have hrec := two_mul_self_mul_besselJ (ν + 1) r
  rw [show ν + 1 - 1 = ν by ring] at hrec ⊢
  rw [hrp]; linear_combination r ^ ν / 2 * hrec

/-- Zero-order derivative identity `deriv (Real.besselJ 0) r = -Real.besselJ 1 r` on `ℝ`. -/
theorem deriv_besselJ_zero_eq_neg_besselJ_one (r : ℝ) :
    deriv (besselJ 0) r = -besselJ 1 r :=
  deriv_besselJ_zero r

/-! ### Liouville normal form, Sturm–Picone oscillation, and real-order zeros -/

/-- Smoothness (`C^∞`) of `Real.besselJ ν` on `(0, ∞)` for every real order `ν : ℝ`. -/
theorem contDiffOn_besselJ (ν : ℝ) : ContDiffOn ℝ ∞ (besselJ ν) (Ioi 0) := by
  rw [show besselJ ν = fun r : ℝ ↦ (r / 2) ^ ν * besselJOrderReduced ν (r ^ 2) from
    funext (besselJ_eq_rpow_mul_besselJOrderReduced ν)]
  exact (show ContDiffOn ℝ ∞ (fun r : ℝ ↦ (r / 2) ^ ν) (Ioi 0) from fun _ (hr : 0 < _) ↦
    ((contDiffAt_id.div_const 2).rpow_const_of_ne (half_pos hr).ne').contDiffWithinAt).mul
    ((contDiff_besselJOrderReduced ν).comp (contDiff_id.pow 2)).contDiffOn

private lemma hasDerivAt_sqrt_mul_besselJ (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ √y * besselJ ν y)
      (1 / (2 * √r) * besselJ ν r + √r * deriv (besselJ ν) r) r :=
  (hasDerivAt_sqrt hr.ne').mul (hasDerivAt_besselJ ν hr).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_besselJ (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) r) r := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 r] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hr] with y hy using deriv_besselJ_eq_sub_div ν hy
  exact ((((hasDerivAt_besselJ_div (ν - 1) hr).sub
    (hasDerivAt_besselJ_div (ν + 1) hr)).div_const 2).congr_of_eventuallyEq hev
    ).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_sqrt_mul_besselJ (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y)
      (-(1 - (4 * ν ^ 2 - 1) / (4 * r ^ 2)) * (√r * besselJ ν r)) r := by
  have hs : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * r * √r))) r := by
    refine ((((hasDerivAt_sqrt hr.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
    field_simp [hr.ne', hs]; rw [sq_sqrt hr.le]; ring
  refine ((hd_inv.mul (hasDerivAt_besselJ ν hr).differentiableAt.hasDerivAt).add
    ((hasDerivAt_sqrt hr.ne').mul (hasDerivAt_deriv_besselJ ν hr))).congr_deriv ?_
  have ho := sq_mul_deriv_deriv_besselJ_add ν hr
  field_simp [hr.ne', hs]; rw [sq_sqrt hr.le]; linear_combination 8 * r * ho

/-- **Liouville normal-form ODE** for `u(r) = √r J_ν(r)` on `(0, ∞)` for any real order `ν : ℝ`. -/
theorem sqrt_mul_besselJ_liouville_ode (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv 2 (fun y : ℝ ↦ √y * besselJ ν y) r +
      (1 - (4 * ν ^ 2 - 1) / (4 * r ^ 2)) * (√r * besselJ ν r) = 0 := by
  have h1 : deriv (fun y : ℝ ↦ √y * besselJ ν y) =ᶠ[𝓝 r]
      fun y : ℝ ↦ 1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y :=
    eventually_of_mem (Ioi_mem_nhds hr) fun y hy ↦ (hasDerivAt_sqrt_mul_besselJ ν hy).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    ((hasDerivAt_deriv_sqrt_mul_besselJ ν hr).congr_of_eventuallyEq h1).deriv]; ring

private def sturmWronskian (ν a k y : ℝ) : ℝ :=
  (1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y) * sin (k * (y - a)) -
    (√y * besselJ ν y) * (k * cos (k * (y - a)))

private lemma hasDerivAt_sturmWronskian (ν a k : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sturmWronskian ν a k)
      (((4 * ν ^ 2 - 1) / (4 * r ^ 2) + k ^ 2 - 1) * (√r * besselJ ν r) *
        sin (k * (r - a))) r := by
  have hlin : HasDerivAt (fun y : ℝ ↦ k * (y - a)) k r := by
    simpa using ((hasDerivAt_id' r).sub_const a).const_mul k
  have hsin : HasDerivAt (fun y : ℝ ↦ sin (k * (y - a))) (k * cos (k * (r - a))) r :=
    hlin.sin.congr_deriv (mul_comm _ _)
  have hcos : HasDerivAt (fun y : ℝ ↦ k * cos (k * (y - a)))
      (-(k ^ 2) * sin (k * (r - a))) r :=
    (hlin.cos.const_mul k).congr_deriv (by ring)
  exact (((hasDerivAt_deriv_sqrt_mul_besselJ ν hr).mul hsin).sub
    ((hasDerivAt_sqrt_mul_besselJ ν hr).mul hcos)).congr_deriv (by ring)

private lemma continuousOn_sturmWronskian (ν a k : ℝ) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ContinuousOn (sturmWronskian ν a k) s :=
  fun _ hr ↦ (hasDerivAt_sturmWronskian ν a k (hs hr)).continuousAt.continuousWithinAt

private lemma sturm_picone_contradiction (ν : ℝ) {a σ : ℝ} (ha : 0 < a)
    (hνa : |ν| * √2 ≤ a) (hpos : ∀ r ∈ Icc a (a + √2 * π), 0 ≤ σ * besselJ ν r)
    (ha_pos : 0 < σ * besselJ ν a) : False := by
  have hs2 : 0 < √2 := sqrt_pos.mpr zero_lt_two
  have hab : a ≤ a + √2 * π := by nlinarith [pi_pos, hs2]
  have hsub : Icc a (a + √2 * π) ⊆ Ioi 0 := fun _ hr ↦ ha.trans_le hr.1
  have hanti : AntitoneOn (fun y ↦ σ * sturmWronskian ν a (1 / √2) y) (Icc a (a + √2 * π)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((continuousOn_sturmWronskian ν a (1 / √2) hsub).const_mul σ)
      (fun _ hr ↦ ((hasDerivAt_sturmWronskian ν a (1 / √2)
        (hsub (interior_subset hr))).const_mul σ).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr0 : 0 < r := ha.trans hr.1
    rw [((hasDerivAt_sturmWronskian ν a (1 / √2) hr0).const_mul σ).deriv]
    have hsq_le : (|ν| * √2) ^ 2 ≤ r ^ 2 := sq_le_sq'
      (by linarith [mul_nonneg (abs_nonneg ν) hs2.le, hr0]) (hνa.trans hr.1.le)
    rw [mul_pow, sq_abs, sq_sqrt zero_le_two] at hsq_le
    have hcoef : (4 * ν ^ 2 - 1) / (4 * r ^ 2) + (1 / √2) ^ 2 - 1 ≤ 0 := by
      rw [one_div, inv_pow, sq_sqrt zero_le_two,
        show (4 * ν ^ 2 - 1) / (4 * r ^ 2) + 2⁻¹ - 1 =
          (4 * ν ^ 2 - 1 - 2 * r ^ 2) / (4 * r ^ 2) by field_simp [hr0.ne']; ring]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hsin : 0 ≤ sin (1 / √2 * (r - a)) := sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (one_div_nonneg.mpr hs2.le) (sub_nonneg.mpr hr.1.le))
      (by rw [one_div, inv_mul_le_iff₀ hs2]; linarith [hr.2])
    have hJ : 0 ≤ σ * besselJ ν r := hpos r (Ioo_subset_Icc_self hr)
    have hrew : σ * (((4 * ν ^ 2 - 1) / (4 * r ^ 2) + (1 / √2) ^ 2 - 1) *
        (√r * besselJ ν r) * sin (1 / √2 * (r - a))) =
        ((4 * ν ^ 2 - 1) / (4 * r ^ 2) + (1 / √2) ^ 2 - 1) *
          (√r * (σ * besselJ ν r) * sin (1 / √2 * (r - a))) := by ring
    rw [hrew]; exact mul_nonpos_of_nonpos_of_nonneg hcoef (by positivity)
  have hle := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hWa : σ * sturmWronskian ν a (1 / √2) a = -(1 / √2) * √a * (σ * besselJ ν a) := by
    simp only [sturmWronskian, sub_self, mul_zero, sin_zero, cos_zero]; ring
  have hWb : σ * sturmWronskian ν a (1 / √2) (a + √2 * π) =
      (1 / √2) * √(a + √2 * π) * (σ * besselJ ν (a + √2 * π)) := by
    simp only [sturmWronskian, add_sub_cancel_left]
    rw [show 1 / √2 * (√2 * π) = π by field_simp [hs2.ne'], sin_pi, cos_pi]; ring
  have hWa_neg : σ * sturmWronskian ν a (1 / √2) a < 0 := by
    rw [hWa]; have hpos_prod : 0 < 1 / √2 * √a * (σ * besselJ ν a) := by positivity
    linarith
  have hWb_nn : 0 ≤ σ * sturmWronskian ν a (1 / √2) (a + √2 * π) := by
    rw [hWb]; exact mul_nonneg (by positivity) (hpos _ (right_mem_Icc.mpr hab))
  linarith

/-- **Open-interval Sturm–Picone oscillation** for `J_ν` on `(a, a + √2 * π)` for any `ν : ℝ`. -/
theorem exists_besselJ_order_zero_mem_Ioo (ν : ℝ) {a : ℝ} (ha : 0 < a) (hνa : |ν| * √2 ≤ a)
    (hna : besselJ ν a ≠ 0) : ∃ r ∈ Ioo a (a + √2 * π), besselJ ν r = 0 := by
  by_contra! hne
  let σ : ℝ := if 0 < besselJ ν a then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have ha_pos : 0 < σ * besselJ ν a := by
    dsimp only [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hna]
  refine sturm_picone_contradiction ν ha hνa (fun r hr ↦ ?_) ha_pos
  by_contra! hr_neg
  have hcont : ContinuousOn (fun x ↦ σ * besselJ ν x) (Icc a r) :=
    ((contDiffOn_besselJ ν).continuousOn.mono fun _ (hx : _ ∈ Icc a r) ↦
      ha.trans_le hx.1).const_mul σ
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hr.1 hcont ⟨hr_neg.le, ha_pos.le⟩
  have hc_lt : c < a + √2 * π := lt_of_le_of_ne (hc.2.trans hr.2) fun heq ↦
    hr_neg.ne (by rw [le_antisymm hr.2 (heq ▸ hc.2), ← heq]; exact hc0)
  have hj0 : besselJ ν c = 0 := (mul_eq_zero.mp hc0).resolve_left hσ_ne
  exact (eq_or_lt_of_le hc.1).elim (fun h ↦ hna (h ▸ hj0)) fun hlt ↦ hne c ⟨hlt, hc_lt⟩ hj0

/-- **Sturm–Picone oscillation** for `J_ν` on `[a, a + √2 * π]` for any `ν : ℝ`. -/
theorem exists_besselJ_order_zero_mem_Icc (ν : ℝ) {a : ℝ} (ha : 0 < a) (hνa : |ν| * √2 ≤ a) :
    ∃ r ∈ Icc a (a + √2 * π), besselJ ν r = 0 :=
  if h0 : besselJ ν a = 0 then
    ⟨a, ⟨le_rfl, by nlinarith [pi_pos, sqrt_pos.mpr zero_lt_two]⟩, h0⟩
  else let ⟨r, hr, hr0⟩ := exists_besselJ_order_zero_mem_Ioo ν ha hνa h0
    ⟨r, Ioo_subset_Icc_self hr, hr0⟩

/-- The set of positive zeros `{r > 0 : J_ν(r) = 0}` is unbounded above for every `ν : ℝ`. -/
theorem not_bddAbove_posZeros_besselJ (ν : ℝ) :
    ¬ BddAbove {r : ℝ | 0 < r ∧ besselJ ν r = 0} := by
  rintro ⟨M, hM⟩
  set a : ℝ := max (max M 0) (|ν| * √2) + 1
  have ha : 0 < a := by linarith [le_trans (le_max_right M 0) (le_max_left _ (|ν| * √2))]
  obtain ⟨r, hr, hr0⟩ := exists_besselJ_order_zero_mem_Icc ν ha
    (by linarith [le_max_right (max M 0) (|ν| * √2)])
  exact (lt_of_le_of_lt ((le_max_left M 0).trans (le_max_left _ _)) (by linarith [hr.1])).not_ge
    (hM ⟨ha.trans_le hr.1, hr0⟩)

/-- The set of positive zeros `{r > 0 : J_ν(r) = 0}` is infinite for every `ν : ℝ`. -/
theorem infinite_posZeros_besselJ (ν : ℝ) :
    {r : ℝ | 0 < r ∧ besselJ ν r = 0}.Infinite :=
  fun hfin ↦ not_bddAbove_posZeros_besselJ ν hfin.bddAbove

/-- For `ν > -1`, zeros of `r ↦ besselJOrderReduced ν (r^2)` are isolated at every `a : ℝ`. -/
theorem eventually_besselJOrderReduced_sq_ne_zero {ν : ℝ} (hν : -1 < ν) (a : ℝ) :
    ∀ᶠ r in 𝓝[≠] a, besselJOrderReduced ν (r ^ 2) ≠ 0 := by
  have han : AnalyticOnNhd ℝ (besselJOrderReduced ν) univ := fun w _ ↦
    analyticAt_besselJOrderReduced ν w
  have hne_sq : ∀ᶠ u in 𝓝[≠] (a ^ 2), besselJOrderReduced ν u ≠ 0 :=
    (han (a ^ 2) trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦ by
      have h0 : besselJOrderReduced ν 0 = 0 :=
        han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero trivial
      rw [besselJOrderReduced_zero] at h0
      exact (inv_pos.mpr (Gamma_pos_of_pos (by linarith))).ne' h0
  have htend : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[≠] a) (𝓝[≠] (a ^ 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    have hneq_neg : ∀ᶠ r in 𝓝[≠] a, r ≠ -a := by
      rcases eq_or_ne a 0 with rfl | ha0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simpa using hr
      · exact nhdsWithin_le_nhds (eventually_ne_nhds fun h ↦ ha0 (by linarith))
    filter_upwards [self_mem_nhdsWithin, hneq_neg] with r hr1 hr2 hsq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim hr1 hr2
  exact htend.eventually hne_sq

private lemma besselJ_eq_zero_iff_besselJOrderReduced_sq {ν r : ℝ} (hr : 0 < r) :
    besselJ ν r = 0 ↔ besselJOrderReduced ν (r ^ 2) = 0 := by
  rw [besselJ_eq_rpow_mul_besselJOrderReduced, mul_eq_zero,
    or_iff_right (rpow_pos_of_pos (half_pos hr) ν).ne']

/-- Simplicity of positive zeros of `J_ν` (`ν > -1`): if `0 < r` and `J_ν(r) = 0`, then
`J_ν'(r) ≠ 0`. -/
theorem deriv_besselJ_ne_zero_of_eq_zero {ν : ℝ} (hν : -1 < ν) {r : ℝ} (hr : 0 < r)
    (hz : besselJ ν r = 0) : deriv (besselJ ν) r ≠ 0 := by
  intro hdz
  set C : ℝ := ν ^ 2 / r ^ 2
  let E : ℝ → ℝ := fun t ↦ besselJ ν t ^ 2 + deriv (besselJ ν) t ^ 2
  let F : ℝ → ℝ := fun t ↦ exp (-C * t) * E t
  have hF_deriv : ∀ t ∈ Ici r, HasDerivAt F
      (exp (-C * t) * (-(2 * deriv (besselJ ν) t ^ 2 / t) -
        (ν ^ 2 / t ^ 2) * (besselJ ν t - deriv (besselJ ν) t) ^ 2 -
        (C - ν ^ 2 / t ^ 2) * E t)) t := fun t (ht : r ≤ t) ↦ by
    have ht0 : 0 < t := hr.trans_le ht
    have hE : HasDerivAt E (-2 * deriv (besselJ ν) t ^ 2 / t +
        2 * (ν ^ 2 / t ^ 2) * besselJ ν t * deriv (besselJ ν) t) t := by
      refine ((((hasDerivAt_besselJ ν ht0).differentiableAt.hasDerivAt).pow 2).add
        ((hasDerivAt_deriv_besselJ ν ht0).pow 2)).congr_deriv ?_
      have ho := sq_mul_deriv_deriv_besselJ_add ν ht0
      field_simp [ht0.ne']; linear_combination 2 * deriv (besselJ ν) t * ho
    have hexp : HasDerivAt (fun y : ℝ ↦ exp (-C * y)) (-C * exp (-C * t)) t :=
      (((hasDerivAt_id' t).const_mul (-C)).exp).congr_deriv (by ring)
    exact (hexp.mul hE).congr_deriv (by dsimp only [E]; ring)
  have hanti : AntitoneOn F (Ici r) := antitoneOn_of_deriv_nonpos (convex_Ici r)
    (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht_le : r ≤ t := interior_subset ht
      have ht_pos : 0 < t := hr.trans_le ht_le
      have hC_ge : ν ^ 2 / t ^ 2 ≤ C := by dsimp only [C]; gcongr
      rw [(hF_deriv t ht_le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by
        have h1 : 0 ≤ 2 * deriv (besselJ ν) t ^ 2 / t := by positivity
        have h2 : 0 ≤ (ν ^ 2 / t ^ 2) * (besselJ ν t - deriv (besselJ ν) t) ^ 2 := by positivity
        have h3 : 0 ≤ (C - ν ^ 2 / t ^ 2) * E t := mul_nonneg (sub_nonneg.mpr hC_ge) (by positivity)
        linarith)
  have hzero_Ioi : ∀ t ∈ Ioi r, besselJOrderReduced ν (t ^ 2) = 0 := fun t (ht : r < t) ↦ by
    have hle : F t ≤ F r := hanti self_mem_Ici ht.le ht.le
    rw [show F r = 0 by simp [F, E, hz, hdz]] at hle
    have hEt : E t ≤ 0 := nonpos_of_mul_nonpos_right hle (exp_pos _)
    exact (besselJ_eq_zero_iff_besselJOrderReduced_sq (hr.trans ht)).mp
      (by nlinarith [sq_nonneg (besselJ ν t), sq_nonneg (deriv (besselJ ν) t)])
  obtain ⟨t, ht⟩ := ((eventually_besselJOrderReduced_sq_ne_zero hν (r + 1)).and
    (nhdsWithin_le_nhds (eventually_of_mem (Ioi_mem_nhds (lt_add_one r)) hzero_Ioi))).exists
  exact ht.1 ht.2

private lemma sInf_besselJ_gt_spec {ν a : ℝ} (hν : -1 < ν) (ha : 0 ≤ a) :
    a < sInf {r : ℝ | a < r ∧ besselJ ν r = 0} ∧
      besselJ ν (sInf {r : ℝ | a < r ∧ besselJ ν r = 0}) = 0 := by
  let S : Set ℝ := {r : ℝ | a < r ∧ besselJ ν r = 0}
  have hne : S.Nonempty := by
    set b : ℝ := max a (|ν| * √2) + 1
    have hb : 0 < b := by linarith [le_max_left a (|ν| * √2)]
    obtain ⟨r, hr, hr0⟩ := exists_besselJ_order_zero_mem_Icc ν hb
      (by linarith [le_max_right a (|ν| * √2)])
    exact ⟨r, by linarith [le_max_left a (|ν| * √2), hr.1], hr0⟩
  have hclos : sInf S ∈ closure S := csInf_mem_closure hne ⟨a, fun _ hx ↦ hx.1.le⟩
  have hlt : a < sInf S := lt_of_le_of_ne (le_csInf hne fun _ hx ↦ hx.1.le) fun heq ↦ by
    rw [← heq, Metric.mem_closure_iff] at hclos
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (eventually_besselJOrderReduced_sq_ne_zero hν a))
    obtain ⟨y, hyS, hydist⟩ := hclos ε hε
    rw [dist_comm] at hydist
    exact hball hydist hyS.1.ne'
      ((besselJ_eq_zero_iff_besselJOrderReduced_sq (ha.trans_lt hyS.1)).mp hyS.2)
  refine ⟨hlt, (besselJ_eq_zero_iff_besselJOrderReduced_sq (ha.trans_lt hlt)).mpr ?_⟩
  have hcont : Continuous (fun y : ℝ ↦ besselJOrderReduced ν (y ^ 2)) :=
    (contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)
  exact ((isClosed_eq hcont continuous_const).closure_subset_iff.mpr fun r (hr : r ∈ S) ↦
    (besselJ_eq_zero_iff_besselJOrderReduced_sq (ha.trans_lt hr.1)).mp hr.2) hclos

/-- Increasing enumeration `j_{ν, m}` of the positive zeros of `Real.besselJ ν`, anchored at `0`. -/
def besselJOrderZero (ν : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => sInf {r : ℝ | besselJOrderZero ν m < r ∧ besselJ ν r = 0}

/-- Unfolding formula for `Real.besselJOrderZero`. -/
lemma besselJOrderZero_def (ν : ℝ) (m : ℕ) : besselJOrderZero ν m = match m with
    | 0 => 0 | k + 1 => sInf {r : ℝ | besselJOrderZero ν k < r ∧ besselJ ν r = 0} := by
  cases m <;> rfl

/-- Anchor value `besselJOrderZero ν 0 = 0`. -/
@[simp, grind =]
theorem besselJOrderZero_zero (ν : ℝ) : besselJOrderZero ν 0 = 0 := rfl

/-- Step recurrence
`besselJOrderZero ν (m + 1) = sInf {r | besselJOrderZero ν m < r ∧ besselJ ν r = 0}`. -/
@[simp, grind =]
theorem besselJOrderZero_succ (ν : ℝ) (m : ℕ) :
    besselJOrderZero ν (m + 1) = sInf {r : ℝ | besselJOrderZero ν m < r ∧ besselJ ν r = 0} := rfl

/-- Nonnegativity `0 ≤ Real.besselJOrderZero ν m` for `ν > -1` and all `m : ℕ`. -/
theorem besselJOrderZero_nonneg {ν : ℝ} (hν : -1 < ν) (m : ℕ) : 0 ≤ besselJOrderZero ν m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (sInf_besselJ_gt_spec hν ih).1.le

/-- Strict monotonicity of `m ↦ Real.besselJOrderZero ν m` for every `ν > -1`. -/
theorem strictMono_besselJOrderZero {ν : ℝ} (hν : -1 < ν) : StrictMono (besselJOrderZero ν) :=
  strictMono_nat_of_lt_succ fun m ↦ (sInf_besselJ_gt_spec hν (besselJOrderZero_nonneg hν m)).1

/-- Strict positivity `0 < Real.besselJOrderZero ν m` for every `ν > -1` and `m ≥ 1`. -/
theorem besselJOrderZero_pos {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    0 < besselJOrderZero ν m := by
  simpa [besselJOrderZero_zero] using strictMono_besselJOrderZero hν (Nat.pos_of_ne_zero (by omega))

/-- Every `Real.besselJOrderZero ν m` (`ν > -1`, `m ≥ 1`) is a root of `Real.besselJ ν`. -/
@[simp, grind =]
theorem besselJ_besselJOrderZero {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    besselJ ν (besselJOrderZero ν m) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact (sInf_besselJ_gt_spec hν (besselJOrderZero_nonneg hν k)).2

/-- Every `Real.besselJOrderZero ν m` (`ν > -1`, `m ≥ 1`) is a simple root of `J_ν`. -/
theorem deriv_besselJ_besselJOrderZero_ne_zero {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    deriv (besselJ ν) (besselJOrderZero ν m) ≠ 0 :=
  deriv_besselJ_ne_zero_of_eq_zero hν (besselJOrderZero_pos hν hm) (besselJ_besselJOrderZero hν hm)

/-- Divergence `lim_{m → ∞} j_{ν, m} = ∞` for every `ν > -1`. -/
theorem tendsto_besselJOrderZero_atTop {ν : ℝ} (hν : -1 < ν) :
    Tendsto (besselJOrderZero ν) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  suffices ∃ m : ℕ, B ≤ besselJOrderZero ν m from
    let ⟨m, hm⟩ := this; ⟨m, fun k hk ↦ hm.trans ((strictMono_besselJOrderZero hν).monotone hk)⟩
  by_contra! hlt
  have hbdd : BddAbove (range (besselJOrderZero ν)) := ⟨B, forall_mem_range.mpr fun m ↦ (hlt m).le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (eventually_besselJOrderReduced_sq_ne_zero hν (⨆ m : ℕ, besselJOrderZero ν m)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_atTop_ciSup (strictMono_besselJOrderZero hν).monotone hbdd)) ε hε
  exact hball (hN (N + 1) (by omega))
    (lt_of_lt_of_le (strictMono_besselJOrderZero hν (Nat.lt_succ_self (N + 1)))
      (le_ciSup hbdd (N + 2))).ne
    ((besselJ_eq_zero_iff_besselJOrderReduced_sq (besselJOrderZero_pos hν (by omega))).mp
      (besselJ_besselJOrderZero hν (by omega)))

/-- Positive zeros of `Real.besselJ ν` (`ν > -1`) are precisely `besselJOrderZero ν m` (`m ≥ 1`). -/
theorem besselJ_eq_zero_iff_exists_besselJOrderZero {ν : ℝ} (hν : -1 < ν) {r : ℝ} (hr : 0 < r) :
    besselJ ν r = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ r = besselJOrderZero ν m := by
  refine ⟨fun hfr ↦ ?_, fun ⟨m, hm, hrm⟩ ↦ hrm ▸ besselJ_besselJOrderZero hν hm⟩
  by_contra! hnot
  have hlt_all : ∀ m : ℕ, besselJOrderZero ν m < r := fun m ↦ by
    induction m with
    | zero => simpa [besselJOrderZero_zero] using hr
    | succ m ih =>
      exact lt_of_le_of_ne (csInf_le ⟨besselJOrderZero ν m, fun _ hy ↦ hy.1.le⟩ ⟨ih, hfr⟩)
        (hnot (m + 1) (by omega)).symm
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJOrderZero_atTop hν)) r
  exact (hlt_all N).not_ge (hN N le_rfl)

/-- Compatibility with `Real.besselJNatZero` at natural orders `n : ℕ`. -/
@[simp, grind =]
theorem besselJOrderZero_natCast (n m : ℕ) : besselJOrderZero (n : ℝ) m = besselJNatZero n m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [besselJOrderZero_succ, besselJNatZero_succ, ih]

/-! ### Strict interlacing of consecutive-order Bessel zeros and `ν = -1` sharpness -/

private lemma besselJOrderZero_succ_le_of_eq_zero {ν r : ℝ} (m : ℕ)
    (hgt : besselJOrderZero ν m < r) (hz : besselJ ν r = 0) :
    besselJOrderZero ν (m + 1) ≤ r :=
  csInf_le ⟨besselJOrderZero ν m, fun _ hy ↦ hy.1.le⟩ ⟨hgt, hz⟩

private lemma exists_besselJ_eq_zero_of_add_one {ν a b : ℝ} (hν : -1 < ν) (ha : 0 ≤ a)
    (hab : a < b) (hza : a = 0 ∨ besselJ (ν + 1) a = 0) (hzb : besselJ (ν + 1) b = 0) :
    ∃ c ∈ Ioo a b, besselJ ν c = 0 := by
  let g : ℝ → ℝ := fun x ↦ x ^ (ν + 1) * besselJ (ν + 1) x
  have hcont : ContinuousOn g (Icc a b) := by
    have heq : g = fun x ↦
        x ^ (ν + 1) * ((x / 2) ^ (ν + 1) * besselJOrderReduced (ν + 1) (x ^ 2)) :=
      funext fun x ↦ by simp [g, besselJ_eq_rpow_mul_besselJOrderReduced]
    rw [heq]
    exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      (((continuousOn_id.div_const 2).rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        ((contDiff_besselJOrderReduced (ν + 1)).continuous.comp (continuous_pow 2)).continuousOn)
  have hga : g a = 0 := hza.elim (fun h ↦ by simp [g, h, zero_rpow (by linarith : ν + 1 ≠ 0)])
    (fun h ↦ by simp [g, h])
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hab hcont (by simp [g, hga, hzb])
  have hc0 : 0 < c := ha.trans_lt hc.1
  have hd := (hasDerivAt_rpow_add_one_mul_besselJ_add_one ν hc0).deriv
  change deriv g c = c ^ (ν + 1) * besselJ ν c at hd
  exact ⟨c, hc, (mul_eq_zero.mp (hd.symm.trans hdc)).resolve_left (rpow_pos_of_pos hc0 _).ne'⟩

private lemma exists_besselJ_add_one_eq_zero {ν a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hza : besselJ ν a = 0) (hzb : besselJ ν b = 0) :
    ∃ c ∈ Ioo a b, besselJ (ν + 1) c = 0 := by
  let g : ℝ → ℝ := fun x ↦ (x / 2) ^ (-ν) * besselJ ν x
  have hcont : ContinuousOn g (Icc a b) :=
    ((continuousOn_id.div_const 2).rpow_const fun _ (hx : _ ∈ Icc a b) ↦
      Or.inl (half_pos (ha.trans_le hx.1)).ne').mul
      ((contDiffOn_besselJ ν).continuousOn.mono fun _ (hx : _ ∈ Icc a b) ↦ ha.trans_le hx.1)
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hab hcont (by simp [g, hza, hzb])
  have hc0 : 0 < c := ha.trans hc.1
  have hd := (hasDerivAt_rpow_neg_mul_besselJ ν hc0).deriv
  change deriv g c = -(c / 2) ^ (-ν) * besselJ (ν + 1) c at hd
  exact ⟨c, hc, (mul_eq_zero.mp (hd.symm.trans hdc)).resolve_left
    (neg_ne_zero.mpr (rpow_pos_of_pos (half_pos hc0) _).ne')⟩

/-- **Strict Interlacing of Consecutive-Order Bessel Zeros** (Watson §15.22): for every real order
`ν > -1` and `m ≥ 1`, `j_{ν, m} < j_{ν + 1, m} < j_{ν, m + 1}`. -/
theorem besselJOrderZero_lt_add_one_lt_succ {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    besselJOrderZero ν m < besselJOrderZero (ν + 1) m ∧
      besselJOrderZero (ν + 1) m < besselJOrderZero ν (m + 1) := by
  have hν1 : -1 < ν + 1 := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  rw [add_comm 1 k]
  refine ⟨?_, ?_⟩
  · induction k with
    | zero =>
      obtain ⟨c, hc, hfc⟩ := exists_besselJ_eq_zero_of_add_one hν le_rfl
        (besselJOrderZero_pos hν1 le_rfl) (Or.inl rfl) (besselJ_besselJOrderZero hν1 le_rfl)
      exact lt_of_le_of_lt (besselJOrderZero_succ_le_of_eq_zero 0 hc.1 hfc) hc.2
    | succ k ih =>
      obtain ⟨c, hc, hfc⟩ := exists_besselJ_eq_zero_of_add_one hν
        (besselJOrderZero_nonneg hν1 (k + 1))
        (strictMono_besselJOrderZero hν1 (Nat.lt_succ_self (k + 1)))
        (Or.inr (besselJ_besselJOrderZero hν1 (Nat.succ_pos k)))
        (besselJ_besselJOrderZero hν1 (Nat.succ_pos (k + 1)))
      exact lt_of_le_of_lt (besselJOrderZero_succ_le_of_eq_zero (k + 1) (ih.trans hc.1) hfc) hc.2
  · induction k with
    | zero =>
      obtain ⟨c, hc, hfc⟩ := exists_besselJ_add_one_eq_zero (besselJOrderZero_pos hν le_rfl)
        (strictMono_besselJOrderZero hν (Nat.lt_succ_self 1))
        (besselJ_besselJOrderZero hν le_rfl) (besselJ_besselJOrderZero hν (by omega))
      exact lt_of_le_of_lt
        (besselJOrderZero_succ_le_of_eq_zero 0 ((besselJOrderZero_pos hν le_rfl).trans hc.1) hfc)
        hc.2
    | succ k ih =>
      obtain ⟨c, hc, hfc⟩ := exists_besselJ_add_one_eq_zero
        (besselJOrderZero_pos hν (Nat.succ_pos (k + 1)))
        (strictMono_besselJOrderZero hν (Nat.lt_succ_self (k + 2)))
        (besselJ_besselJOrderZero hν (Nat.succ_pos (k + 1)))
        (besselJ_besselJOrderZero hν (Nat.succ_pos (k + 2)))
      exact lt_of_le_of_lt (besselJOrderZero_succ_le_of_eq_zero (k + 1) (ih.trans hc.1) hfc) hc.2

/-- Strict interlacing for natural-order Bessel zeros:
`j_{n, m} < j_{n + 1, m} < j_{n, m + 1}` for all `n : ℕ` and `m ≥ 1`. -/
theorem besselJNatZero_lt_succ_order_lt_succ (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    besselJNatZero n m < besselJNatZero (n + 1) m ∧
      besselJNatZero (n + 1) m < besselJNatZero n (m + 1) := by
  have h := besselJOrderZero_lt_add_one_lt_succ (ν := (n : ℝ))
    (by linarith [n.cast_nonneg (α := ℝ)]) hm
  rw [besselJOrderZero_natCast, ← Nat.cast_add_one, besselJOrderZero_natCast,
    besselJOrderZero_natCast] at h
  exact h

/-- Interlacing index characterization: for `ν > -1`, `ℓ : ℕ`, and `m ≥ 1`,
`j_{ν, ℓ} < j_{ν + 1, m} ↔ ℓ ≤ m`. -/
theorem besselJOrderZero_lt_add_one_iff {ν : ℝ} (hν : -1 < ν) (ℓ : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    besselJOrderZero ν ℓ < besselJOrderZero (ν + 1) m ↔ ℓ ≤ m := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ lt_of_le_of_lt ((strictMono_besselJOrderZero hν).monotone hle)
    (besselJOrderZero_lt_add_one_lt_succ hν hm).1⟩
  by_contra hnot
  linarith [(besselJOrderZero_lt_add_one_lt_succ hν hm).2,
    (strictMono_besselJOrderZero hν).monotone (show m + 1 ≤ ℓ by omega)]

/-- Order-`-1` reflection identity `J_{-1}(x) = -J_1(x)` for every `x : ℝ`. -/
theorem besselJ_neg_one (x : ℝ) : besselJ (-1 : ℝ) x = -besselJ 1 x := by
  simpa using besselJ_neg_int 1 x

/-- At `ν = -1`, `Real.besselJOrderZero (-1) m = Real.besselJNatZero 1 m` for every `m : ℕ`. -/
@[simp, grind =]
theorem besselJOrderZero_neg_one (m : ℕ) : besselJOrderZero (-1) m = besselJNatZero 1 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [besselJOrderZero_succ, besselJNatZero_succ, ih]
    congr 1; ext r; simp [besselJ_neg_one]

/-- **Sharpness counterexample at `ν = -1`**: the smallest positive zero of `J_{-1}` equals
`j_{1, 1}`, which strictly exceeds `j_{0, 1}`. -/
theorem besselJ_neg_one_first_pos_zero_gt_besselJNatZero_zero_one :
    besselJNatZero 0 1 < besselJOrderZero (-1) 1 := by
  rw [besselJOrderZero_neg_one]
  exact (besselJNatZero_lt_succ_order_lt_succ 0 le_rfl).1

/-- Negated interlacing inequality at `ν = -1`: `¬ j_{-1, 1} < j_{-1 + 1, 1}`. -/
theorem not_besselJOrderZero_neg_one_lt_add_one :
    ¬ besselJOrderZero (-1) 1 < besselJOrderZero (-1 + 1) 1 := by
  rw [neg_add_cancel, show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp, besselJOrderZero_natCast, not_lt]
  exact besselJ_neg_one_first_pos_zero_gt_besselJNatZero_zero_one.le

/-! ### First-zero, consecutive-gap, and Watson lower bounds -/

private lemma besselJOrderReduced_sq_pos_of_sq_le {ν r : ℝ} (hν : -1 < ν)
    (hr : (r / 2) ^ 2 ≤ ν + 1) : 0 < besselJOrderReduced ν (r ^ 2) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zero_pow two_ne_zero, besselJOrderReduced_zero]
    exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  have hsum : HasSum (fun k : ℕ ↦ (-((r / 2) ^ 2)) ^ k / (k ! * Gamma (ν + 1 + k)))
      (besselJOrderReduced ν (r ^ 2)) := by
    have h := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (ν + 1) (-((r / 2) ^ 2))
    rwa [show (((ν + 1 : ℝ) : ℂ)) = (ν : ℂ) + 1 by push_cast; ring,
      show ((-((r / 2) ^ 2) : ℝ) : ℂ) = -((r ^ 2 : ℝ) : ℂ) / 4 by push_cast; ring] at h
  let t : ℕ → ℝ := fun k ↦ (-((r / 2) ^ 2)) ^ k / (k ! * Gamma (ν + 1 + k))
  have hse : Summable (fun k ↦ t (2 * k)) :=
    hsum.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have hso : Summable (fun k ↦ t (2 * k + 1)) :=
    hsum.summable.comp_injective fun _ _ h ↦ by omega
  have heven_pos (k : ℕ) : 0 < t (2 * k) := by
    dsimp only [t]; rw [pow_mul, neg_sq]
    have hG : 0 < Gamma (ν + 1 + ((2 * k : ℕ) : ℝ)) :=
      Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
    have hr2 : 0 < (r / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hr0 two_ne_zero)
    positivity
  have hpair (k : ℕ) : t (2 * k) + t (2 * k + 1) =
      t (2 * k) * (1 - (r / 2) ^ 2 / (((2 * k : ℝ) + 1) * (ν + 1 + 2 * k))) := by
    dsimp only [t]
    have hpos : 0 < ν + 1 + 2 * (k : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
    have hG1 : Gamma (ν + 1 + ((2 * k + 1 : ℕ) : ℝ)) =
        (ν + 1 + 2 * (k : ℝ)) * Gamma (ν + 1 + ((2 * k : ℕ) : ℝ)) := by
      rw [show ν + 1 + ((2 * k + 1 : ℕ) : ℝ) = (ν + 1 + 2 * (k : ℝ)) + 1 by push_cast; ring,
        Gamma_add_one hpos.ne']; congr 2; push_cast; ring
    have hG0 : Gamma (ν + 1 + ((2 * k : ℕ) : ℝ)) ≠ 0 :=
      (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])).ne'
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ, Nat.factorial_succ, hG1]; push_cast
    field_simp [hG0, hfac, hk1, hpos.ne']; ring
  rw [← hsum.tsum_eq, ← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
  refine (hse.add hso).tsum_pos (fun k ↦ ?_) 1 ?_
  · rw [hpair k]
    refine mul_nonneg (heven_pos k).le (sub_nonneg.mpr ?_)
    have h1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    have h2 : ν + 1 ≤ ν + 1 + 2 * (k : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
    rw [div_le_one (by nlinarith : 0 < (2 * (k : ℝ) + 1) * (ν + 1 + 2 * (k : ℝ)))]; nlinarith
  · rw [hpair 1]
    refine mul_pos (heven_pos 1) (sub_pos.mpr ?_)
    rw [Nat.cast_one, div_lt_one (by nlinarith : 0 < (2 * (1 : ℝ) + 1) * (ν + 1 + 2 * (1 : ℝ)))]
    linarith

/-- First-zero lower bound `2 * √(ν + 1) < j_{ν, 1}` for every `ν > -1`. -/
theorem two_mul_sqrt_lt_besselJOrderZero_one {ν : ℝ} (hν : -1 < ν) :
    2 * √(ν + 1) < besselJOrderZero ν 1 := by
  by_contra! hle
  have hsq : (besselJOrderZero ν 1 / 2) ^ 2 ≤ ν + 1 := by
    have h1 : (besselJOrderZero ν 1 / 2) ^ 2 ≤ √(ν + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith [besselJOrderZero_nonneg hν 1]) (by linarith) 2
    rwa [sq_sqrt (by linarith)] at h1
  exact (besselJOrderReduced_sq_pos_of_sq_le hν hsq).ne'
    ((besselJ_eq_zero_iff_besselJOrderReduced_sq (besselJOrderZero_pos hν le_rfl)).mp
      (besselJ_besselJOrderZero hν le_rfl))

private lemma besselJ_pos_of_lt_besselJOrderZero_one {ν r : ℝ} (hν : -1 < ν)
    (hr0 : 0 < r) (hr1 : r < besselJOrderZero ν 1) : 0 < besselJ ν r := by
  rw [besselJ_eq_rpow_mul_besselJOrderReduced]
  refine mul_pos (rpow_pos_of_pos (half_pos hr0) ν) ?_
  by_contra! hle
  have h0 : 0 < besselJOrderReduced ν (0 ^ 2) := by
    rw [zero_pow two_ne_zero, besselJOrderReduced_zero]
    exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  have hcont : ContinuousOn (fun y : ℝ ↦ besselJOrderReduced ν (y ^ 2)) (Icc 0 r) :=
    ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hr0.le hcont ⟨hle, h0.le⟩
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · exact h0.ne' hfc
  · have hzc : besselJ ν c = 0 := (besselJ_eq_zero_iff_besselJOrderReduced_sq hc_pos).mpr hfc
    linarith [hc.2, besselJOrderZero_succ_le_of_eq_zero 0 hc_pos hzc]

private lemma deriv_nonpos_of_eq_zero_of_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : DifferentiableAt ℝ f b) (hb : f b = 0) (hf : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    deriv f b ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1 ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field, hb, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hf x hx) (sub_nonpos.mpr hx.2.le)

/-- **Consecutive-zero gap `≥ π` for `ν ≥ 1 / 2`**: `π ≤ j_{ν, m + 1} - j_{ν, m}` for `m ≥ 1`. -/
theorem pi_le_besselJOrderZero_succ_sub {ν : ℝ} (hν : 1 / 2 ≤ ν) {m : ℕ} (hm : 1 ≤ m) :
    π ≤ besselJOrderZero ν (m + 1) - besselJOrderZero ν m := by
  have hν0 : -1 < ν := by linarith
  set a := besselJOrderZero ν m
  set b := besselJOrderZero ν (m + 1)
  have ha : 0 < a := besselJOrderZero_pos hν0 hm
  have hab : a < b := strictMono_besselJOrderZero hν0 (Nat.lt_succ_self m)
  have hza : besselJ ν a = 0 := besselJ_besselJOrderZero hν0 hm
  have hzb : besselJ ν b = 0 := besselJ_besselJOrderZero hν0 (by omega)
  have hne : ∀ x ∈ Ioo a b, besselJ ν x ≠ 0 := fun _ hx h0 ↦
    hx.2.not_ge (besselJOrderZero_succ_le_of_eq_zero m hx.1 h0)
  by_contra! hlt
  have hmid_ne : besselJ ν ((a + b) / 2) ≠ 0 := hne _ ⟨by linarith, by linarith⟩
  let σ : ℝ := if 0 < besselJ ν ((a + b) / 2) then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have hmid_pos : 0 < σ * besselJ ν ((a + b) / 2) := by
    dsimp only [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hmid_ne]
  have hσ : ∀ x ∈ Ioo a b, 0 < σ * besselJ ν x := fun x hx ↦ by
    by_contra! hx_le
    have hcont : ContinuousOn (fun y ↦ σ * besselJ ν y) (Ioo a b) :=
      ((contDiffOn_besselJ ν).continuousOn.mono fun _ (hy : _ ∈ Ioo a b) ↦
        ha.trans hy.1).const_mul σ
    obtain ⟨c, hc, hc0⟩ := isPreconnected_Ioo.intermediate_value hx ⟨by linarith, by linarith⟩
      hcont ⟨hx_le, hmid_pos.le⟩
    exact hne c hc ((mul_eq_zero.mp hc0).resolve_left hσ_ne)
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx ↦ ha.trans_le hx.1
  have hmono : MonotoneOn (fun y ↦ σ * sturmWronskian ν a 1 y) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((continuousOn_sturmWronskian ν a 1 hsub).const_mul σ)
      (fun _ hr ↦ ((hasDerivAt_sturmWronskian ν a 1
        (hsub (interior_subset hr))).const_mul σ).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr0 : 0 < r := ha.trans hr.1
    rw [((hasDerivAt_sturmWronskian ν a 1 hr0).const_mul σ).deriv]
    have hcoef : 0 ≤ (4 * ν ^ 2 - 1) / (4 * r ^ 2) + (1 : ℝ) ^ 2 - 1 := by
      have : 0 ≤ (4 * ν ^ 2 - 1) / (4 * r ^ 2) := div_nonneg (by nlinarith) (by positivity)
      linarith
    have hsin : 0 ≤ sin (1 * (r - a)) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) (by linarith [hr.2])
    have hrew : σ * (((4 * ν ^ 2 - 1) / (4 * r ^ 2) + (1 : ℝ) ^ 2 - 1) *
        (√r * besselJ ν r) * sin (1 * (r - a))) =
        ((4 * ν ^ 2 - 1) / (4 * r ^ 2) + (1 : ℝ) ^ 2 - 1) *
          (√r * (σ * besselJ ν r) * sin (1 * (r - a))) := by ring
    rw [hrew]; have hpos := hσ r hr; positivity
  have hle := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hWa : σ * sturmWronskian ν a 1 a = 0 := by simp [sturmWronskian, hza]
  have hdb_le : σ * deriv (besselJ ν) b ≤ 0 := by
    have h := deriv_nonpos_of_eq_zero_of_nonneg hab
      ((hasDerivAt_besselJ ν (ha.trans hab)).differentiableAt.const_mul σ) (by simp [hzb])
      fun x hx ↦ (hσ x hx).le
    rwa [deriv_const_mul_field] at h
  have hdb_lt : σ * deriv (besselJ ν) b < 0 := lt_of_le_of_ne hdb_le
    (mul_ne_zero hσ_ne (deriv_besselJ_besselJOrderZero_ne_zero hν0 (by omega)))
  have hWb : σ * sturmWronskian ν a 1 b < 0 := by
    simp only [sturmWronskian, hzb, mul_zero, zero_add, zero_mul, sub_zero, one_mul]
    have hsin : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) hlt
    rw [show σ * (√b * deriv (besselJ ν) b * sin (b - a)) =
      (√b * sin (b - a)) * (σ * deriv (besselJ ν) b) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos (sqrt_pos.mpr (ha.trans hab)) hsin) hdb_lt
  linarith

private lemma besselJOrderZero_one_add_mul_pi_le {ν : ℝ} (hν : 1 / 2 ≤ ν) (k : ℕ) :
    besselJOrderZero ν 1 + (k : ℝ) * π ≤ besselJOrderZero ν (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := pi_le_besselJOrderZero_succ_sub hν (Nat.succ_pos k)
    push_cast; linarith

private lemma tendsto_sturmWronskian_nhdsGT_zero {ν k : ℝ} (hν1 : 1 < ν) :
    Tendsto (sturmWronskian ν 0 k) (𝓝[>] 0) (𝓝 0) := by
  have hterm (c p μ : ℝ) (hp : 0 < p) :
      Tendsto (fun y : ℝ ↦ c * y ^ p * besselJOrderReduced μ (y ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun y : ℝ ↦ y ^ p) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow hp.ne'] using
        (continuousAt_rpow_const (0 : ℝ) p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
    have hred : Tendsto (fun y : ℝ ↦ besselJOrderReduced μ (y ^ 2)) (𝓝[>] 0)
        (𝓝 (besselJOrderReduced μ (0 ^ 2))) :=
      (((contDiff_besselJOrderReduced μ).continuous.comp (continuous_pow 2)
        ).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    convert (hpow.const_mul c).mul hred using 1; simp
  have h1 := (hterm ((ν + 1 / 2) * (1 / 2) ^ ν) (ν - 1 / 2) ν (by linarith)).sub
    (hterm ((1 / 2) ^ (ν + 1)) (ν + 3 / 2) (ν + 1) (by linarith))
  have h2 := hterm ((1 / 2) ^ ν) (ν + 1 / 2) ν (by linarith)
  have hsin : Tendsto (fun y : ℝ ↦ sin (k * (y - 0))) (𝓝[>] 0) (𝓝 (sin (k * (0 - 0)))) :=
    (by fun_prop : Continuous fun y : ℝ ↦ sin (k * (y - 0))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hcos : Tendsto (fun y : ℝ ↦ k * cos (k * (y - 0))) (𝓝[>] 0)
      (𝓝 (k * cos (k * (0 - 0)))) :=
    (by fun_prop : Continuous fun y : ℝ ↦ k * cos (k * (y - 0))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim : Tendsto (fun y : ℝ ↦
      ((ν + 1 / 2) * (1 / 2) ^ ν * y ^ (ν - 1 / 2) * besselJOrderReduced ν (y ^ 2) -
        (1 / 2) ^ (ν + 1) * y ^ (ν + 3 / 2) * besselJOrderReduced (ν + 1) (y ^ 2)) *
        sin (k * (y - 0)) -
      ((1 / 2) ^ ν * y ^ (ν + 1 / 2) * besselJOrderReduced ν (y ^ 2)) *
        (k * cos (k * (y - 0)))) (𝓝[>] 0) (𝓝 0) := by
    convert (h1.mul hsin).sub (h2.mul hcos) using 1; simp
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [sturmWronskian, deriv_besselJ ν hy, besselJ_eq_rpow_mul_besselJOrderReduced]
  have hy2 (p : ℝ) : (y / 2) ^ p = (1 / 2) ^ p * y ^ p := by
    rw [div_eq_mul_inv, mul_comm, mul_rpow (by positivity) hy.le, one_div]
  have hsy : √y = y ^ (1 / 2 : ℝ) := sqrt_eq_rpow y
  have hsy_inv : 1 / √y = y ^ (-1 / 2 : ℝ) := by rw [hsy, one_div, ← rpow_neg hy.le, neg_div]
  have hp1 : y ^ (-1 / 2 : ℝ) * y ^ ν = y ^ (ν - 1 / 2) := by rw [← rpow_add hy]; congr 1; ring
  have hp2 : y ^ (1 / 2 : ℝ) * y ^ ν = y ^ (ν + 1 / 2) := by rw [← rpow_add hy]; congr 1; ring
  have hp3 : y ^ (1 / 2 : ℝ) * (y⁻¹ * y ^ ν) = y ^ (ν - 1 / 2) := by
    rw [← rpow_neg_one y, ← mul_assoc, ← rpow_add hy, ← rpow_add hy]; congr 1; ring
  have hp4 : y ^ (1 / 2 : ℝ) * y ^ (ν + 1) = y ^ (ν + 3 / 2) := by rw [← rpow_add hy]; congr 1; ring
  rw [hy2 ν, hy2 (ν + 1), show 1 / (2 * √y) = (1 / 2) * (1 / √y) by ring, hsy_inv, hsy,
    show ν / y = ν * y⁻¹ by ring]
  linear_combination
    -((1 / 2) * (1 / 2) ^ ν * besselJOrderReduced ν (y ^ 2) * sin (k * (y - 0))) * hp1 -
    (ν * (1 / 2) ^ ν * besselJOrderReduced ν (y ^ 2) * sin (k * (y - 0))) * hp3 +
    ((1 / 2) ^ (ν + 1) * besselJOrderReduced (ν + 1) (y ^ 2) * sin (k * (y - 0))) * hp4 +
    ((1 / 2) ^ ν * besselJOrderReduced ν (y ^ 2) * (k * cos (k * (y - 0)))) * hp2

private lemma sq_add_three_fourths_le_besselJOrderZero_one_sq {ν : ℝ} (hν : 0 ≤ ν) :
    ν ^ 2 + 3 / 4 ≤ besselJOrderZero ν 1 ^ 2 := by
  have hν' : -1 < ν := by linarith
  by_cases hν1 : ν ≤ 1
  · have hsq : (2 * √(ν + 1)) ^ 2 ≤ besselJOrderZero ν 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) (two_mul_sqrt_lt_besselJOrderZero_one hν').le 2
    rw [mul_pow, sq_sqrt (by positivity)] at hsq; nlinarith
  push Not at hν1
  set z1 := besselJOrderZero ν 1
  have hz1_gt2 : 2 < z1 := by
    have h1 : (1 : ℝ) ≤ √(ν + 1) := le_sqrt_of_sq_le (by linarith)
    linarith [two_mul_sqrt_lt_besselJOrderZero_one hν']
  have hz1_pos : 0 < z1 := by linarith
  set k := π / (2 * z1)
  have hk_pos : 0 < k := div_pos pi_pos (by linarith)
  have hkz1 : k * (z1 - 0) = π / 2 := by dsimp only [k]; rw [sub_zero]; field_simp [hz1_pos.ne']
  by_contra! hlt
  have hk_coef : (1 - k ^ 2) * z1 ^ 2 ≤ ν ^ 2 - 1 / 4 := by
    have hkz2 : k ^ 2 * z1 ^ 2 = π ^ 2 / 4 := by
      calc k ^ 2 * z1 ^ 2 = (k * (z1 - 0)) ^ 2 := by ring
        _ = (π / 2) ^ 2 := by rw [hkz1]
        _ = π ^ 2 / 4 := by ring
    nlinarith [two_le_pi]
  have hmono : MonotoneOn (sturmWronskian ν 0 k) (Ioc 0 z1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 z1)
      (continuousOn_sturmWronskian ν 0 k fun _ hx ↦ hx.1)
      (fun _ hr ↦ (hasDerivAt_sturmWronskian ν 0 k (interior_subset hr).1
        ).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    rw [interior_Ioc] at hr
    rw [(hasDerivAt_sturmWronskian ν 0 k hr.1).deriv]
    have hsin : 0 ≤ sin (k * (r - 0)) := sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hk_pos.le (by linarith [hr.1]))
      (by have : k * (r - 0) ≤ k * (z1 - 0) :=
            mul_le_mul_of_nonneg_left (by linarith [hr.2]) hk_pos.le
          linarith [pi_pos])
    have hJ : 0 < besselJ ν r := besselJ_pos_of_lt_besselJOrderZero_one hν' hr.1 hr.2
    have hcoef : 0 ≤ (4 * ν ^ 2 - 1) / (4 * r ^ 2) + k ^ 2 - 1 := by
      have hk1 : 0 ≤ 1 - k ^ 2 := by
        have hk_le1 : k ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [pi_le_four])
        nlinarith
      have hr2 : (1 - k ^ 2) * r ^ 2 ≤ (1 - k ^ 2) * z1 ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hr.1, hr.2]) hk1
      rw [show (4 * ν ^ 2 - 1) / (4 * r ^ 2) + k ^ 2 - 1 =
          (ν ^ 2 - 1 / 4 - (1 - k ^ 2) * r ^ 2) / r ^ 2 by field_simp [hr.1.ne']; ring]
      exact div_nonneg (by linarith) (sq_nonneg r)
    positivity
  have hWz1_nn : 0 ≤ sturmWronskian ν 0 k z1 := by
    refine le_of_tendsto (tendsto_sturmWronskian_nhdsGT_zero (k := k) hν1) ?_
    filter_upwards [Ioo_mem_nhdsGT hz1_pos] with r hr
    exact hmono ⟨hr.1, hr.2.le⟩ ⟨hz1_pos, le_rfl⟩ hr.2.le
  have hz1_zero : besselJ ν z1 = 0 := besselJ_besselJOrderZero hν' le_rfl
  have hdz1_lt : deriv (besselJ ν) z1 < 0 := lt_of_le_of_ne
    (deriv_nonpos_of_eq_zero_of_nonneg hz1_pos (hasDerivAt_besselJ ν hz1_pos).differentiableAt
      hz1_zero fun x hx ↦ (besselJ_pos_of_lt_besselJOrderZero_one hν' hx.1 hx.2).le)
    (deriv_besselJ_besselJOrderZero_ne_zero hν' le_rfl)
  have hWz1_neg : sturmWronskian ν 0 k z1 < 0 := by
    rw [sturmWronskian, hz1_zero, hkz1, sin_pi_div_two, cos_pi_div_two]
    simp only [mul_zero, zero_add, mul_one, sub_zero]
    exact mul_neg_of_pos_of_neg (sqrt_pos.mpr hz1_pos) hdz1_lt
  linarith

/-- **Watson-type lower bound on positive Bessel zeros**: for all `ν ≥ 0` and `m ≥ 1`,
`√((m - 1 / 4)^2 + ν^2) ≤ j_{ν, m}`. -/
theorem sqrt_sub_quarter_sq_add_sq_le_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) {m : ℕ} (hm : 1 ≤ m) :
    √(((m : ℝ) - 1 / 4) ^ 2 + ν ^ 2) ≤ besselJOrderZero ν m := by
  have hν' : -1 < ν := by linarith
  rw [sqrt_le_left (besselJOrderZero_nonneg hν' m)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k]
  by_cases hν_half : 1 / 2 ≤ ν
  · have h1 := sq_add_three_fourths_le_besselJOrderZero_one_sq hν
    have h2 := besselJOrderZero_one_add_mul_pi_le hν_half k
    have hz1_pos : 0 < besselJOrderZero ν 1 := besselJOrderZero_pos hν' le_rfl
    have hz1_ge1 : 1 ≤ besselJOrderZero ν 1 := by nlinarith
    have h3 : besselJOrderZero ν 1 + 2 * (k : ℝ) ≤ besselJOrderZero ν (k + 1) := by
      nlinarith [two_le_pi, k.cast_nonneg (α := ℝ)]
    have hsq := pow_le_pow_left₀ (by positivity) h3 2
    push_cast; nlinarith
  push Not at hν_half
  cases k with
  | zero =>
    have h1 := sq_add_three_fourths_le_besselJOrderZero_one_sq hν
    push_cast; linarith
  | succ k =>
    have hint := (besselJOrderZero_lt_add_one_lt_succ hν' (Nat.succ_pos k)).2
    have hlt1 := two_mul_sqrt_lt_besselJOrderZero_one (by linarith : -1 < ν + 1)
    have hsq1 : (2 * √(ν + 1 + 1)) ^ 2 ≤ besselJOrderZero (ν + 1) 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlt1.le 2
    rw [mul_pow, sq_sqrt (by positivity)] at hsq1
    have h2 := besselJOrderZero_one_add_mul_pi_le (by linarith : 1 / 2 ≤ ν + 1) k
    have hz1_pos : 0 < besselJOrderZero (ν + 1) 1 := besselJOrderZero_pos (by linarith) le_rfl
    have hz1_ge2 : 2 ≤ besselJOrderZero (ν + 1) 1 := by nlinarith
    have h3 : besselJOrderZero (ν + 1) 1 + 2 * (k : ℝ) ≤ besselJOrderZero ν (k + 1 + 1) := by
      nlinarith [two_le_pi, k.cast_nonneg (α := ℝ)]
    have hsq := pow_le_pow_left₀ (by positivity) h3 2
    push_cast; nlinarith

/-- Lower bound `√((m - 1 / 4)^2 + n^2) ≤ j_{n, m}` for all natural orders `n : ℕ` and `m ≥ 1`. -/
theorem sqrt_sub_quarter_sq_add_sq_le_besselJNatZero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    √(((m : ℝ) - 1 / 4) ^ 2 + (n : ℝ) ^ 2) ≤ besselJNatZero n m := by
  simpa using sqrt_sub_quarter_sq_add_sq_le_besselJOrderZero (Nat.cast_nonneg n) hm

/-- Order-`0` lower bound `√((m - 1 / 4)^2 + 0^2) ≤ j_{0, m}` for all `m ≥ 1`. -/
theorem sqrt_sub_quarter_sq_add_sq_le_besselJNatZero_zero {m : ℕ} (hm : 1 ≤ m) :
    √(((m : ℝ) - 1 / 4) ^ 2 + 0 ^ 2) ≤ besselJNatZero 0 m := by
  simpa using sqrt_sub_quarter_sq_add_sq_le_besselJNatZero 0 hm

/-- Order-`1` lower bound `√((m - 1 / 4)^2 + 1^2) ≤ j_{1, m}` for all `m ≥ 1`. -/
theorem sqrt_sub_quarter_sq_add_sq_le_besselJNatZero_one {m : ℕ} (hm : 1 ≤ m) :
    √(((m : ℝ) - 1 / 4) ^ 2 + 1 ^ 2) ≤ besselJNatZero 1 m := by
  simpa using sqrt_sub_quarter_sq_add_sq_le_besselJNatZero 1 hm

end Real

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing

import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Watson's Upper Bound on the First Positive Bessel Zero

Watson's sharp upper bound `j_{ν, 1} < √(2 (ν + 1) (ν + 3))` (and `j_{ν, 1}^2 < 2 (ν + 1) (ν + 3)`)
for the first positive zero of the Bessel function `Real.besselJ ν` across all real orders `ν > -1`
(Watson, *A Treatise on the Theory of Bessel Functions*, §15.3, p. 486), proved via the Picone
differential inequality / weighted Rayleigh quotient with trial profile `u(r) = 1 - r^2` on
`(0, 1)`.

All results are proved under standard Lean axioms.

## Main declarations

* `Real.besselJOrderZero_one_sq_lt_two_mul`, `Real.besselJOrderZero_one_lt_sqrt_two_mul`:
  Watson's upper bound `j_{ν, 1}^2 < 2 (ν + 1) (ν + 3)` and `j_{ν, 1} < √(2 (ν + 1) (ν + 3))` for
  every real order `ν > -1`.
* `Real.besselJNatZero_one_sq_lt_two_mul`, `Real.besselJNatZero_one_lt_sqrt_two_mul`:
  specialization to natural orders `n : ℕ`.
* `Real.besselJOrderZero_half_dim_sub_one_sq_lt`, `Real.besselJOrderZero_half_dim_sub_one_lt`:
  half-dimension specialization `ν = n / 2 - 1` (`n ≥ 1`), giving
  `j_{n/2 - 1, 1}^2 < n (n + 4) / 2` and `j_{n/2 - 1, 1} < √(n (n + 4) / 2)`.
* `Real.besselJOrderZero_zero_one_lt_sqrt_six`,
  `Real.besselJOrderZero_neg_one_half_one_bounds`,
  `Real.besselJOrderZero_one_half_one_bounds`,
  `Real.not_besselJOrderZero_neg_one_one_sq_lt_two_mul`,
  `Real.not_besselJOrderZero_neg_one_one_lt_sqrt_two_mul`:
  concrete numerical checks at `ν = 0, -1/2, 1/2` (`j_{0, 1} < √6`,
  `√2 < j_{-1/2, 1} = π / 2 < √(5 / 2)`, `√6 < j_{1/2, 1} = π < √(21 / 2)`) and boundary
  sharpness showing failure at `ν = -1`.

## References

* Kei Funano, *Some universal inequalities for Dirichlet eigenvalues of the Laplacian on a
  Euclidean convex domain*, arXiv:2604.11114 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real ContDiff

namespace Real

private lemma hasDerivAt_regZeroSingleton_upper (b w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(y : ℂ) / 4)).re)
      (-(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 4) w := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y / 4) (-1 / 4) w := by
    simpa [neg_div] using (hasDerivAt_id' w).neg.div_const 4
  refine (((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b (-w / 4)).comp w hq
    ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_apply]; congr 2; push_cast; ring)).congr_deriv ?_
  rw [show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring]
  ring

private lemma besselJOrderReduced_ode_aux (ν w : ℝ) :
    4 * w * deriv (deriv (besselJOrderReduced ν)) w +
      4 * (ν + 1) * deriv (besselJOrderReduced ν) w + besselJOrderReduced ν w = 0 := by
  set b : ℝ := ν + 1
  have hfun : (fun z : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(z : ℂ) / 4)).re) =
      besselJOrderReduced ν := funext fun z ↦ by
    rw [besselJOrderReduced_def]; congr 2; simp [b]
  have hd1 (y : ℝ) : deriv (besselJOrderReduced ν) y =
      -(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re / 4 :=
    (hfun ▸ hasDerivAt_regZeroSingleton_upper b y).deriv
  have hd2 : HasDerivAt (deriv (besselJOrderReduced ν))
      ((Complex.regularizedHGFun 0 {((b + 2 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 16) w :=
    (show deriv (besselJOrderReduced ν) = fun y : ℝ ↦
        (-(1 / 4 : ℝ)) *
          (Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re from
      funext fun y ↦ by rw [hd1]; ring) ▸
    ((hasDerivAt_regZeroSingleton_upper (b + 1) w).const_mul (-(1 / 4 : ℝ))).congr_deriv
      (by rw [show b + 1 + 1 = b + 2 by ring]; ring)
  have hc := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (b : ℂ) (-(w : ℂ) / 4))
  rw [Complex.add_re, Complex.re_ofReal_mul,
    show (-(w : ℂ) / 4) = ((-w / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) + 2 = ((b + 2 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring] at hc
  rw [hd2.deriv, hd1 w, ← congrFun hfun w, hc]; dsimp only [b]; ring

private lemma hasDerivAt_rescaledReduced (ν j r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ besselJOrderReduced ν (j ^ 2 * t ^ 2))
      (2 * j ^ 2 * r * deriv (besselJOrderReduced ν) (j ^ 2 * r ^ 2)) r := by
  have hΦ : HasDerivAt (besselJOrderReduced ν)
      (deriv (besselJOrderReduced ν) (j ^ 2 * r ^ 2)) (j ^ 2 * r ^ 2) :=
    (ContDiff.differentiable (contDiff_besselJOrderReduced ν) (by simp) _).hasDerivAt
  have hq : HasDerivAt (fun t : ℝ ↦ j ^ 2 * t ^ 2) (2 * j ^ 2 * r) r := by
    refine ((hasDerivAt_pow 2 r).const_mul (j ^ 2)).congr_deriv ?_
    simp; ring
  refine (hΦ.comp r hq).congr_deriv ?_
  ring

private lemma hasDerivAt_rpow_mul_deriv_rescaledReduced (ν j : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ t ^ (2 * ν + 1) *
        deriv (fun s : ℝ ↦ besselJOrderReduced ν (j ^ 2 * s ^ 2)) t)
      (-j ^ 2 * r ^ (2 * ν + 1) * besselJOrderReduced ν (j ^ 2 * r ^ 2)) r := by
  let w : ℝ → ℝ := fun s ↦ besselJOrderReduced ν (j ^ 2 * s ^ 2)
  have hdw : ∀ t : ℝ, deriv w t =
      2 * j ^ 2 * t * deriv (besselJOrderReduced ν) (j ^ 2 * t ^ 2) :=
    fun t ↦ (hasDerivAt_rescaledReduced ν j t).deriv
  have hev : (fun t : ℝ ↦ 2 * j ^ 2 *
        (t ^ (2 * ν + 2) * deriv (besselJOrderReduced ν) (j ^ 2 * t ^ 2))) =ᶠ[𝓝 r]
      fun t : ℝ ↦ t ^ (2 * ν + 1) * deriv w t := by
    filter_upwards [eventually_gt_nhds hr] with t ht
    rw [hdw t]
    have htp : t ^ (2 * ν + 1) * t = t ^ (2 * ν + 2) := by
      nth_rw 2 [← rpow_one t]
      rw [← rpow_add ht, show 2 * ν + 1 + 1 = 2 * ν + 2 by ring]
    linear_combination -2 * j ^ 2 * deriv (besselJOrderReduced ν) (j ^ 2 * t ^ 2) * htp
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * ν + 2))
      ((2 * ν + 2) * r ^ (2 * ν + 1)) r := by
    simpa [show 2 * ν + 2 - 1 = 2 * ν + 1 by ring] using
      (hasDerivAt_rpow_const (p := 2 * ν + 2) (Or.inl hr.ne'))
  have hd_Φ' : HasDerivAt (fun t : ℝ ↦ deriv (besselJOrderReduced ν) (j ^ 2 * t ^ 2))
      (2 * j ^ 2 * r * deriv (deriv (besselJOrderReduced ν)) (j ^ 2 * r ^ 2)) r := by
    have hdiff : HasDerivAt (deriv (besselJOrderReduced ν))
        (deriv (deriv (besselJOrderReduced ν)) (j ^ 2 * r ^ 2)) (j ^ 2 * r ^ 2) :=
      ((ContDiff.differentiable_deriv_two
        ((contDiff_besselJOrderReduced ν).of_le (by simp))) _).hasDerivAt
    have hq : HasDerivAt (fun t : ℝ ↦ j ^ 2 * t ^ 2) (2 * j ^ 2 * r) r := by
      refine ((hasDerivAt_pow 2 r).const_mul (j ^ 2)).congr_deriv ?_
      simp; ring
    refine (hdiff.comp r hq).congr_deriv ?_
    ring
  refine (((hd_pow.fun_mul hd_Φ').const_mul (2 * j ^ 2)).congr_of_eventuallyEq
    hev.symm).congr_deriv ?_
  have hrp : r ^ (2 * ν + 2) * r = r ^ (2 * ν + 1) * r ^ 2 := by
    rw [show 2 * ν + 2 = (2 * ν + 1) + 1 by ring, rpow_add_one hr.ne']
    ring
  have hode := besselJOrderReduced_ode_aux ν (j ^ 2 * r ^ 2)
  change 2 * j ^ 2 * ((2 * ν + 2) * r ^ (2 * ν + 1) *
      deriv (besselJOrderReduced ν) (j ^ 2 * r ^ 2) +
    r ^ (2 * ν + 2) *
      (2 * j ^ 2 * r * deriv (deriv (besselJOrderReduced ν)) (j ^ 2 * r ^ 2))) =
    -j ^ 2 * r ^ (2 * ν + 1) * besselJOrderReduced ν (j ^ 2 * r ^ 2)
  linear_combination
    4 * j ^ 4 * deriv (deriv (besselJOrderReduced ν)) (j ^ 2 * r ^ 2) * hrp +
    j ^ 2 * r ^ (2 * ν + 1) * hode

/-- **Watson's upper bound on the square of the first positive Bessel zero**: for every real order
`ν > -1`, `j_{ν, 1}^2 < 2 * (ν + 1) * (ν + 3)`. -/
theorem besselJOrderZero_one_sq_lt_two_mul {ν : ℝ} (hν : -1 < ν) :
    besselJOrderZero ν 1 ^ 2 < 2 * (ν + 1) * (ν + 3) := by
  set j : ℝ := besselJOrderZero ν 1
  have hj_pos : 0 < j := besselJOrderZero_pos hν le_rfl
  have hj_zero : besselJ ν j = 0 := besselJ_besselJOrderZero hν le_rfl
  have hj_dne : deriv (besselJ ν) j ≠ 0 := deriv_besselJ_besselJOrderZero_ne_zero hν le_rfl
  let w : ℝ → ℝ := fun r ↦ besselJOrderReduced ν (j ^ 2 * r ^ 2)
  have hw_cd : ContDiff ℝ ∞ w :=
    (contDiff_besselJOrderReduced ν).comp (contDiff_const.mul (contDiff_id.pow 2))
  have hw_cont : Continuous w := hw_cd.continuous
  have hdw_cont : Continuous (deriv w) := ContDiff.continuous_deriv hw_cd (by simp)
  have hdw_diff : Differentiable ℝ (deriv w) :=
    ContDiff.differentiable_deriv_two (hw_cd.of_le (by simp))
  have hw_diff : Differentiable ℝ w := ContDiff.differentiable hw_cd (by simp)
  have hw0_pos : 0 < w 0 := by
    dsimp only [w]
    rw [zero_pow two_ne_zero, mul_zero, besselJOrderReduced_zero]
    exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  have hw1 : w 1 = 0 := by
    dsimp only [w]
    have hfac := besselJ_eq_rpow_mul_besselJOrderReduced ν j
    rw [hj_zero] at hfac
    rw [one_pow, mul_one]
    exact (mul_eq_zero.mp hfac.symm).resolve_left (rpow_pos_of_pos (half_pos hj_pos) ν).ne'
  have hw_pos : ∀ r ∈ Ico (0 : ℝ) 1, 0 < w r := fun r hr ↦ by
    have h0 : 0 ≤ j * r := mul_nonneg hj_pos.le hr.1
    have h1 : j * r < j := by nlinarith [hr.2]
    simpa [w, mul_pow] using besselJOrderReduced_pos_of_lt_first_zero hν h0 h1
  have hdw0 : deriv w 0 = 0 := by
    have hd0 : HasDerivAt w (deriv w 0) 0 := (hw_diff 0).hasDerivAt
    have hd_comp : HasDerivAt (w ∘ Neg.neg) (deriv w 0 * (-1)) 0 :=
      (by simpa using hd0 : HasDerivAt w (deriv w 0) (-0)).comp 0 (hasDerivAt_neg (0 : ℝ))
    have hd_neg : HasDerivAt w (-deriv w 0) 0 := by
      refine (hd_comp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv
        (by ring)
      simp [w]
    linarith [hd0.unique hd_neg]
  have hdw1_ne : deriv w 1 ≠ 0 := by
    have hev : (fun t : ℝ ↦ besselJ ν (j * t)) = fun t : ℝ ↦ (j * t / 2) ^ ν * w t :=
      funext fun t ↦ by simpa [w, mul_pow] using besselJ_eq_rpow_mul_besselJOrderReduced ν (j * t)
    have hdL : HasDerivAt (fun t : ℝ ↦ besselJ ν (j * t)) (j * deriv (besselJ ν) j) 1 := by
      have hJ : HasDerivAt (besselJ ν) (deriv (besselJ ν) j) (j * 1) := by
        simpa using (hasDerivAt_besselJ ν hj_pos).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ ↦ j * t) j 1 := by
        simpa using (hasDerivAt_id' (1 : ℝ)).const_mul j
      exact (hJ.comp 1 hlin).congr_deriv (by ring)
    have hd_pow := (((hasDerivAt_id' (1 : ℝ)).const_mul j).div_const 2).rpow_const
      (p := ν) (Or.inl (by positivity))
    have hdR : HasDerivAt (fun t : ℝ ↦ (j * t / 2) ^ ν * w t)
        ((j / 2) ^ ν * deriv w 1) 1 := by
      have hdw := (hw_diff 1).hasDerivAt
      simpa [hw1] using hd_pow.fun_mul hdw
    have heq := hdL.unique (hev ▸ hdR)
    intro h0
    rw [h0, mul_zero] at heq
    exact mul_ne_zero hj_pos.ne' hj_dne heq
  let u : ℝ → ℝ := fun r ↦ 1 - r ^ 2
  let u' : ℝ → ℝ := fun r ↦ -2 * r
  have hu_deriv (r : ℝ) : HasDerivAt u (u' r) r := by
    simpa [u, u'] using ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_pow 2 r)).congr_deriv
      (by ring)
  let F : ℝ → ℝ := fun r ↦ r ^ (2 * ν + 1) * deriv w r * u r ^ 2 / w r
  let q : ℝ → ℝ := fun r ↦ r ^ (2 * ν + 1) * (u' r - u r * deriv w r / w r) ^ 2
  let G : ℝ → ℝ := fun r ↦ 4 / (2 * ν + 4) * r ^ (2 * ν + 4) -
    j ^ 2 * (1 / (2 * ν + 2) * r ^ (2 * ν + 2) - 2 / (2 * ν + 4) * r ^ (2 * ν + 4) +
      1 / (2 * ν + 6) * r ^ (2 * ν + 6))
  let H : ℝ → ℝ := fun r ↦ G r - F r
  have hν1_pos : 0 < ν + 1 := by linarith
  have hν2_pos : 0 < ν + 2 := by linarith
  have hν3_pos : 0 < ν + 3 := by linarith
  have hν1 : ν + 1 ≠ 0 := hν1_pos.ne'
  have hν2 : ν + 2 ≠ 0 := hν2_pos.ne'
  have hν3 : ν + 3 ≠ 0 := hν3_pos.ne'
  have h2ν2 : 2 * ν + 2 ≠ 0 := by linarith
  have h2ν4 : 2 * ν + 4 ≠ 0 := by linarith
  have h2ν6 : 2 * ν + 6 ≠ 0 := by linarith
  have hG_deriv {r : ℝ} (hr : 0 < r) :
      HasDerivAt G (r ^ (2 * ν + 1) * (u' r ^ 2 - j ^ 2 * u r ^ 2)) r := by
    have hd2 := hasDerivAt_rpow_const (p := 2 * ν + 2) (Or.inl hr.ne')
    have hd4 := hasDerivAt_rpow_const (p := 2 * ν + 4) (Or.inl hr.ne')
    have hd6 := hasDerivAt_rpow_const (p := 2 * ν + 6) (Or.inl hr.ne')
    rw [show 2 * ν + 2 - 1 = 2 * ν + 1 by ring] at hd2
    rw [show 2 * ν + 4 - 1 = 2 * ν + 3 by ring] at hd4
    rw [show 2 * ν + 6 - 1 = 2 * ν + 5 by ring] at hd6
    have hr3 : r ^ (2 * ν + 3) = r ^ (2 * ν + 1) * r ^ 2 := by
      rw [← rpow_natCast r 2, ← rpow_add hr]; congr 1; push_cast; ring
    have hr5 : r ^ (2 * ν + 5) = r ^ (2 * ν + 1) * r ^ 4 := by
      rw [← rpow_natCast r 4, ← rpow_add hr]; congr 1; push_cast; ring
    have hcomb := (hd4.const_mul (4 / (2 * ν + 4))).fun_sub
      ((((hd2.const_mul (1 / (2 * ν + 2))).fun_sub
        (hd4.const_mul (2 / (2 * ν + 4)))).fun_add
        (hd6.const_mul (1 / (2 * ν + 6)))).const_mul (j ^ 2))
    refine hcomb.congr_deriv ?_
    dsimp only [u, u']
    rw [show 2 * ν + 2 = 2 * (ν + 1) by ring, show 2 * ν + 4 = 2 * (ν + 2) by ring,
      show 2 * ν + 6 = 2 * (ν + 3) by ring, hr3, hr5]
    field_simp [hν1, hν2, hν3]; ring
  have hF_deriv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (r ^ (2 * ν + 1) * (u' r ^ 2 - j ^ 2 * u r ^ 2) - q r) r := by
    have hw_ne : w r ≠ 0 := (hw_pos r ⟨hr.1.le, hr.2⟩).ne'
    have hA : HasDerivAt (fun t : ℝ ↦ t ^ (2 * ν + 1) * deriv w t)
        (-j ^ 2 * r ^ (2 * ν + 1) * w r) r :=
      hasDerivAt_rpow_mul_deriv_rescaledReduced ν j hr.1
    have hB : HasDerivAt (fun t : ℝ ↦ u t ^ 2 / w t)
        ((2 * u r * u' r * w r - u r ^ 2 * deriv w r) / w r ^ 2) r := by
      have hu2 : HasDerivAt (fun t : ℝ ↦ u t ^ 2) (2 * u r * u' r) r := by
        simpa [pow_one] using (hu_deriv r).fun_pow 2
      have hdw := (hw_diff r).hasDerivAt
      simpa using hu2.fun_div hdw hw_ne
    refine ((hA.fun_mul hB).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [F]; ring)).congr_deriv ?_
    dsimp only [q]
    field_simp [hw_ne]; ring
  have hH_deriv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt H (q r) r :=
    ((hG_deriv hr.1).fun_sub (hF_deriv hr)).congr_deriv (by ring)
  have hH_mono : MonotoneOn H (Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun r hr ↦ (hH_deriv hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hH_deriv (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    have hr' : r ∈ Ioo (0 : ℝ) 1 := interior_subset hr
    rw [(hH_deriv hr').deriv]
    exact mul_nonneg (rpow_nonneg hr'.1.le _) (sq_nonneg _)
  have h14_mem : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h12_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hH_strict : H (1 / 4) < H (1 / 2) := by
    refine lt_of_le_of_ne (hH_mono h14_mem h12_mem (by norm_num)) fun heq ↦ ?_
    have hq0 : ∀ r ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ), q r = 0 := fun r hr ↦ by
      have hIoo : Ioo (1 / 4 : ℝ) (1 / 2 : ℝ) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hconst : H =ᶠ[𝓝 r] fun _ ↦ H (1 / 4) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
        have ht1 : H (1 / 4) ≤ H t := hH_mono h14_mem (hIoo ht) ht.1.le
        have ht2 : H t ≤ H (1 / 2) := hH_mono (hIoo ht) h12_mem ht.2.le
        linarith
      have hd0 : deriv H r = 0 := by rw [Filter.EventuallyEq.deriv_eq hconst, deriv_const']
      rwa [(hH_deriv (hIoo hr)).deriv] at hd0
    have huw_deriv : ∀ r ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ u t / w t) 0 r := fun r hr ↦ by
      have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hw_ne : w r ≠ 0 := (hw_pos r ⟨hr01.1.le, hr01.2⟩).ne'
      have hq_r := hq0 r hr
      have hr_pow : r ^ (2 * ν + 1) ≠ 0 := (rpow_pos_of_pos hr01.1 _).ne'
      have hzero : u' r - u r * deriv w r / w r = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hq_r).resolve_left hr_pow)
      have hzero' : u' r * w r = u r * deriv w r := (eq_div_iff hw_ne).mp (sub_eq_zero.mp hzero)
      have hdw := (hw_diff r).hasDerivAt
      refine ((hu_deriv r).fun_div hdw hw_ne).congr_deriv ?_
      rw [hzero', sub_self, zero_div]
    have huw_const : ∀ r ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ),
        u r / w r = u (1 / 3) / w (1 / 3) := fun r hr ↦ by
      have hmono : MonotoneOn (fun t : ℝ ↦ u t / w t) (Ioo (1 / 4 : ℝ) (1 / 2 : ℝ)) :=
        monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
          (fun t ht ↦ (huw_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (huw_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by rw [(huw_deriv t (interior_subset ht)).deriv]
      have hanti : AntitoneOn (fun t : ℝ ↦ u t / w t) (Ioo (1 / 4 : ℝ) (1 / 2 : ℝ)) :=
        antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
          (fun t ht ↦ (huw_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (huw_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by rw [(huw_deriv t (interior_subset ht)).deriv]
      have h13 : (1 / 3 : ℝ) ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ) := by norm_num
      rcases le_total r (1 / 3) with hle | hle
      · exact le_antisymm (hmono hr h13 hle) (hanti hr h13 hle)
      · exact le_antisymm (hanti h13 hr hle) (hmono h13 hr hle)
    set C : ℝ := u (1 / 3) / w (1 / 3)
    have hev_uw : ∀ r ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ), u r = C * w r := fun r hr ↦ by
      have hw_ne : w r ≠ 0 := (hw_pos r ⟨by linarith [hr.1], by linarith [hr.2]⟩).ne'
      exact (div_eq_iff hw_ne).mp (huw_const r hr)
    have h_eval : ∀ r ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ),
        j ^ 2 * (1 - r ^ 2) = 2 * (2 * ν + 2) := fun r hr ↦ by
      have hr_pos : 0 < r := by linarith [hr.1]
      have hev1 : (fun t : ℝ ↦ C * (t ^ (2 * ν + 1) * deriv w t)) =ᶠ[𝓝 r]
          fun t : ℝ ↦ -2 * t ^ (2 * ν + 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hev_t : u =ᶠ[𝓝 t] fun s ↦ C * w s := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hev_uw s hs
        have hdu : deriv u t = C * deriv w t := by
          rw [Filter.EventuallyEq.deriv_eq hev_t, deriv_const_mul _ (hw_diff t)]
        rw [(hu_deriv t).deriv] at hdu
        dsimp only [u'] at hdu
        have htp : t ^ (2 * ν + 2) = t ^ (2 * ν + 1) * t := by
          nth_rw 3 [← rpow_one t]
          rw [← rpow_add ht_pos, show 2 * ν + 1 + 1 = 2 * ν + 2 by ring]
        rw [htp]
        linear_combination -t ^ (2 * ν + 1) * hdu
      have hdL : HasDerivAt (fun t : ℝ ↦ -2 * t ^ (2 * ν + 2))
          (-2 * (2 * ν + 2) * r ^ (2 * ν + 1)) r := by
        have hpow := hasDerivAt_rpow_const (p := 2 * ν + 2) (Or.inl hr_pos.ne')
        rw [show 2 * ν + 2 - 1 = 2 * ν + 1 by ring] at hpow
        exact (hpow.const_mul (-2)).congr_deriv (by ring)
      have hdR : HasDerivAt (fun t : ℝ ↦ C * (t ^ (2 * ν + 1) * deriv w t))
          (C * (-j ^ 2 * r ^ (2 * ν + 1) * w r)) r :=
        (hasDerivAt_rpow_mul_deriv_rescaledReduced ν j hr_pos).const_mul C
      have heq := hdL.unique (hdR.congr_of_eventuallyEq hev1.symm)
      have hCw : C * w r = 1 - r ^ 2 := (hev_uw r hr).symm
      rw [show C * (-j ^ 2 * r ^ (2 * ν + 1) * w r) =
          -j ^ 2 * r ^ (2 * ν + 1) * (C * w r) by ring, hCw] at heq
      have hrp_ne : r ^ (2 * ν + 1) ≠ 0 := (rpow_pos_of_pos hr_pos _).ne'
      exact mul_right_cancel₀ (neg_ne_zero.mpr hrp_ne) (by linear_combination -heq)
    have h1 := h_eval (1 / 3) (by norm_num)
    have h2 := h_eval (3 / 8) (by norm_num)
    nlinarith [sq_pos_of_pos hj_pos]
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun r : ℝ ↦ r ^ (2 * ν + 2) * (deriv w r / r) * (u r ^ 2 / w r)) =ᶠ[𝓝[>] 0] F := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      dsimp only [F]
      have hrp : r ^ (2 * ν + 1) = r ^ (2 * ν + 2) * r⁻¹ := by
        rw [← rpow_neg_one r, ← rpow_add hr.1, show 2 * ν + 2 + -1 = 2 * ν + 1 by ring]
      rw [hrp]; ring
    have ht1 : Tendsto (fun r : ℝ ↦ r ^ (2 * ν + 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ ↦ r ^ (2 * ν + 2)) 0 :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
      simpa [zero_rpow h2ν2] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun r : ℝ ↦ deriv w r / r) (𝓝[>] 0) (𝓝 (deriv (deriv w) 0)) := by
      have hs : Tendsto (fun r : ℝ ↦ slope (deriv w) 0 r) (𝓝[>] 0)
          (𝓝 (deriv (deriv w) 0)) :=
        (hasDerivAt_iff_tendsto_slope.mp ((hdw_diff 0).hasDerivAt)).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)
      simpa [slope_def_field, hdw0] using hs
    have ht3 : Tendsto (fun r : ℝ ↦ u r ^ 2 / w r) (𝓝[>] 0) (𝓝 (u 0 ^ 2 / w 0)) := by
      have hu_cont : Continuous u := by dsimp only [u]; fun_prop
      exact ((hu_cont.pow 2).continuousAt.div hw_cont.continuousAt hw0_pos.ne').tendsto.mono_left
        nhdsWithin_le_nhds
    have hprod : Tendsto (fun r : ℝ ↦ r ^ (2 * ν + 2) * (deriv w r / r) * (u r ^ 2 / w r))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (ht1.mul ht2).mul ht3
    exact hprod.congr' hev
  have hG_zero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hc2 : ContinuousAt (fun r : ℝ ↦ r ^ (2 * ν + 2)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    have hc4 : ContinuousAt (fun r : ℝ ↦ r ^ (2 * ν + 4)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    have hc6 : ContinuousAt (fun r : ℝ ↦ r ^ (2 * ν + 6)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    have hGc : ContinuousAt G 0 := by
      dsimp only [G]
      exact (continuousAt_const.mul hc4).sub
        (((continuousAt_const.mul hc2).sub (continuousAt_const.mul hc4)).add
          (continuousAt_const.mul hc6) |>.const_mul (j ^ 2))
    have hG0 : G 0 = 0 := by
      simp [G, zero_rpow h2ν2, zero_rpow h2ν4, zero_rpow h2ν6]
    simpa [hG0] using hGc.tendsto.mono_left nhdsWithin_le_nhds
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    simpa [H] using hG_zero.sub hF_zero
  have hF_one : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hev : (fun r : ℝ ↦ r ^ (2 * ν + 1) * deriv w r * (1 + r) ^ 2 * (r - 1) *
        ((w r - w 1) / (r - 1))⁻¹) =ᶠ[𝓝[<] 1] F := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.2.ne
      have hw_ne : w r ≠ 0 := (hw_pos r ⟨hr.1.le, hr.2⟩).ne'
      dsimp only [F, u]
      rw [hw1, sub_zero, inv_div]
      field_simp [hr1, hw_ne]; ring
    have ht_pow : Tendsto (fun r : ℝ ↦ r ^ (2 * ν + 1)) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun r : ℝ ↦ r ^ (2 * ν + 1)) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have ht_dw : Tendsto (deriv w) (𝓝[<] 1) (𝓝 (deriv w 1)) :=
      hdw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_lin : Tendsto (fun r : ℝ ↦ (1 + r) ^ 2) (𝓝[<] 1) (𝓝 4) := by
      have hc : Continuous (fun r : ℝ ↦ (1 + r) ^ 2) := by fun_prop
      simpa [show (1 + 1 : ℝ) ^ 2 = 4 by norm_num] using
        (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    have ht_sub : Tendsto (fun r : ℝ ↦ r - 1) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r - 1) := by fun_prop
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    have ht_slope : Tendsto (fun r : ℝ ↦ ((w r - w 1) / (r - 1))⁻¹) (𝓝[<] 1)
        (𝓝 (deriv w 1)⁻¹) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp ((hw_diff 1).hasDerivAt)).mono_left
        (nhdsWithin_mono (1 : ℝ) (s := Iio 1) fun _ hx ↦ ne_of_lt hx)
      simpa [slope_def_field] using hs.inv₀ hdw1_ne
    have hprod : Tendsto (fun r : ℝ ↦ r ^ (2 * ν + 1) * deriv w r * (1 + r) ^ 2 * (r - 1) *
        ((w r - w 1) / (r - 1))⁻¹) (𝓝[<] 1) (𝓝 0) := by
      simpa using (((ht_pow.mul ht_dw).mul ht_lin).mul ht_sub).mul ht_slope
    exact hprod.congr' hev
  have hG_one : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) := by
    have hc2 : ContinuousAt (fun r : ℝ ↦ r ^ (2 * ν + 2)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    have hc4 : ContinuousAt (fun r : ℝ ↦ r ^ (2 * ν + 4)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    have hc6 : ContinuousAt (fun r : ℝ ↦ r ^ (2 * ν + 6)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    have hGc : ContinuousAt G 1 := by
      dsimp only [G]
      exact (continuousAt_const.mul hc4).sub
        (((continuousAt_const.mul hc2).sub (continuousAt_const.mul hc4)).add
          (continuousAt_const.mul hc6) |>.const_mul (j ^ 2))
    exact hGc.tendsto.mono_left nhdsWithin_le_nhds
  have hH_one : Tendsto H (𝓝[<] 1) (𝓝 (G 1)) := by
    simpa [H] using hG_one.sub hF_one
  have hR_bound : ∀ᶠ R in 𝓝[<] 1, H (1 / 2) - H (1 / 4) ≤ H R := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with R hR
    have hR_mem : R ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hR.1], hR.2⟩
    have hδ_bound : ∀ᶠ δ in 𝓝[>] 0, H (1 / 2) - H (1 / 4) ≤ H R - H δ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ hδ
      have hδ_mem : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1, by linarith [hδ.2]⟩
      linarith [hH_mono hδ_mem h14_mem hδ.2.le, hH_mono h12_mem hR_mem hR.1.le]
    have hlim : Tendsto (fun δ : ℝ ↦ H R - H δ) (𝓝[>] 0) (𝓝 (H R)) := by
      simpa using tendsto_const_nhds.sub hH_zero
    exact ge_of_tendsto hlim hδ_bound
  have hG1_pos : 0 < G 1 := lt_of_lt_of_le (sub_pos.mpr hH_strict) (ge_of_tendsto hH_one hR_bound)
  have hG1_eq : G 1 = (2 * (ν + 1) * (ν + 3) - j ^ 2) / ((ν + 1) * (ν + 2) * (ν + 3)) := by
    dsimp only [G]
    rw [one_rpow, one_rpow, one_rpow, show 2 * ν + 2 = 2 * (ν + 1) by ring,
      show 2 * ν + 4 = 2 * (ν + 2) by ring, show 2 * ν + 6 = 2 * (ν + 3) by ring]
    field_simp [hν1, hν2, hν3]; ring
  rw [hG1_eq] at hG1_pos
  have hden : 0 < (ν + 1) * (ν + 2) * (ν + 3) := by positivity
  exact sub_pos.mp (pos_of_mul_pos_left hG1_pos (inv_nonneg.mpr hden.le))

/-- **Watson's upper bound on the first positive Bessel zero**: for every real order `ν > -1`,
`j_{ν, 1} < √(2 * (ν + 1) * (ν + 3))`. -/
theorem besselJOrderZero_one_lt_sqrt_two_mul {ν : ℝ} (hν : -1 < ν) :
    besselJOrderZero ν 1 < √(2 * (ν + 1) * (ν + 3)) :=
  lt_sqrt_of_sq_lt (besselJOrderZero_one_sq_lt_two_mul hν)

/-- Specialization of Watson's squared upper bound to natural orders `n : ℕ`:
`j_{n, 1}^2 < 2 * (n + 1) * (n + 3)`. -/
theorem besselJNatZero_one_sq_lt_two_mul (n : ℕ) :
    besselJNatZero n 1 ^ 2 < 2 * ((n : ℝ) + 1) * ((n : ℝ) + 3) := by
  rw [← besselJOrderZero_natCast]
  exact besselJOrderZero_one_sq_lt_two_mul (by linarith [n.cast_nonneg (α := ℝ)])

/-- Specialization of Watson's upper bound to natural orders `n : ℕ`:
`j_{n, 1} < √(2 * (n + 1) * (n + 3))`. -/
theorem besselJNatZero_one_lt_sqrt_two_mul (n : ℕ) :
    besselJNatZero n 1 < √(2 * ((n : ℝ) + 1) * ((n : ℝ) + 3)) :=
  lt_sqrt_of_sq_lt (besselJNatZero_one_sq_lt_two_mul n)

/-- Half-dimension specialization of Watson's squared upper bound: for `n ≥ 1`,
`j_{n / 2 - 1, 1}^2 < n * (n + 4) / 2`. -/
theorem besselJOrderZero_half_dim_sub_one_sq_lt {n : ℕ} (hn : 1 ≤ n) :
    besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 < (n : ℝ) * ((n : ℝ) + 4) / 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := besselJOrderZero_one_sq_lt_two_mul (ν := (n : ℝ) / 2 - 1) (by linarith)
  rwa [show 2 * (((n : ℝ) / 2 - 1) + 1) * (((n : ℝ) / 2 - 1) + 3) =
    (n : ℝ) * ((n : ℝ) + 4) / 2 by ring] at h

/-- Half-dimension specialization of Watson's upper bound: for `n ≥ 1`,
`j_{n / 2 - 1, 1} < √(n * (n + 4) / 2)`. -/
theorem besselJOrderZero_half_dim_sub_one_lt {n : ℕ} (hn : 1 ≤ n) :
    besselJOrderZero ((n : ℝ) / 2 - 1) 1 < √((n : ℝ) * ((n : ℝ) + 4) / 2) :=
  lt_sqrt_of_sq_lt (besselJOrderZero_half_dim_sub_one_sq_lt hn)

/-- Concrete zero-order bound `j_{0, 1} < √6` (sharpening `j_{0, 1} < 5 / 2`). -/
theorem besselJOrderZero_zero_one_lt_sqrt_six : besselJOrderZero 0 1 < √6 := by
  have h := besselJOrderZero_one_lt_sqrt_two_mul (ν := 0) (by norm_num)
  rwa [show 2 * ((0 : ℝ) + 1) * ((0 : ℝ) + 3) = 6 by norm_num] at h

/-- Concrete check and sharpness witness at `ν = -1 / 2`:
`j_{-1/2, 1} = π / 2` and `√2 < π / 2 < √(5 / 2)`. -/
theorem besselJOrderZero_neg_one_half_one_bounds :
    besselJOrderZero (-1 / 2) 1 = π / 2 ∧ √2 < π / 2 ∧ π / 2 < √(5 / 2) := by
  have hj : besselJOrderZero (-1 / 2) 1 = π / 2 := by
    rw [besselJOrderZero_neg_one_half (m := 1) le_rfl]
    norm_num; ring
  have hpi_lo : 3 < π := pi_gt_three
  have hpi_hi : π < 3.15 := pi_lt_d2
  refine ⟨hj, ?_, ?_⟩
  · rw [sqrt_lt' (by linarith)]; nlinarith
  · exact lt_sqrt_of_sq_lt (by nlinarith)

/-- Concrete check and sharpness witness at `ν = 1 / 2`:
`j_{1/2, 1} = π` and `√6 < π < √(21 / 2)`. -/
theorem besselJOrderZero_one_half_one_bounds :
    besselJOrderZero (1 / 2) 1 = π ∧ √6 < π ∧ π < √(21 / 2) := by
  have hj : besselJOrderZero (1 / 2) 1 = π := by
    simpa using besselJOrderZero_one_half 1
  have hpi_lo : 3 < π := pi_gt_three
  have hpi_hi : π < 3.15 := pi_lt_d2
  refine ⟨hj, ?_, ?_⟩
  · rw [sqrt_lt' (by linarith)]; nlinarith
  · exact lt_sqrt_of_sq_lt (by nlinarith)

/-- Boundary sharpness at `ν = -1`: the squared upper bound fails because
`j_{-1, 1} = j_{1, 1} > 0` whereas `2 * (-1 + 1) * (-1 + 3) = 0`. -/
theorem not_besselJOrderZero_neg_one_one_sq_lt_two_mul :
    ¬ besselJOrderZero (-1) 1 ^ 2 < 2 * (-1 + 1) * (-1 + 3) := by
  rw [show 2 * (-1 + 1 : ℝ) * (-1 + 3) = 0 by norm_num, not_lt]
  exact sq_nonneg _

/-- Boundary sharpness at `ν = -1`: the upper bound fails because
`j_{-1, 1} = j_{1, 1} > 0` whereas `√(2 * (-1 + 1) * (-1 + 3)) = 0`. -/
theorem not_besselJOrderZero_neg_one_one_lt_sqrt_two_mul :
    ¬ besselJOrderZero (-1) 1 < √(2 * (-1 + 1) * (-1 + 3)) := by
  rw [show 2 * (-1 + 1 : ℝ) * (-1 + 3) = 0 by norm_num, sqrt_zero, not_lt,
    besselJOrderZero_neg_one]
  exact (besselJNatZero_pos 1 le_rfl).le

end Real

end

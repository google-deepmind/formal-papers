/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Polynomial.ExpPolynomial.Basic
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Positive Zeros of Bessel Derivatives, Watson's Bound, and Spherical Bessel Generators

This module develops the theory of positive zeros `j'_{ν, m}` of the derivative `J_ν'` of real
Bessel functions of the first kind for all real orders `ν > -1`, together with the smooth odd
spherical Bessel generator `f_n(x)` used in Extended Chebyshev system constructions:
1. **Positive zeros of `deriv (Real.besselJ ν)`**: small-argument sign on `𝓝[>] 0`, real
   analyticity on `(0, ∞)` and isolation of zeros on `[0, ∞)`, Rolle zeros between consecutive
   zeros of `J_ν`, strictly increasing divergent enumeration
   `PaperLib.Real.besselJDerivOrderZero ν m` for `ν > -1`, positivity and strict monotonicity of
   `J_ν` on `[0, j'_{ν, 1}]` for `ν > 0`, Watson's lower bound `|ν| < j'_{ν, m}` (Watson 1922,
   p. 485), complete interlacing chains between `j'_{ν, m}` and `j_{ν, m}`, and the order-`0`
   benchmark `j'_{0, m} = j_{1, m} > 1`.
2. **Spherical Bessel generator `PaperLib.Real.sphericalBesselFn`**: global entire definition
   `f_n(x) = (√π / 2^{n + 1}) x^{2n + 1} ₀F̃₁(; n + 3/2; -x² / 4)` and Maclaurin series,
   oddness, real analyticity and `C^∞` smoothness on `ℝ`, nonnegative-axis representation
   `√(π / 2) x^{n + 1/2} J_{n + 1/2}(x)`, global derivative ladder `f_{n + 1}'(x) = x f_n(x)`,
   recurrence and second-order ODE on `ℝ`, explicit closed forms for `n = 0, 1, 2`, exact zero
   multiplicity `2n + 1` and leading derivative `2^n n!` at `0`, and positive zero
   characterizations, sign intervals, strict monotonicity on `[0, j'_{n + 1/2, 1}]`, and
   `j'_{n + 1/2, 1} < j_1(f_n')`.

## Main declarations

* `PaperLib.Real.besselJDerivOrderZero`, `PaperLib.Real.besselJDerivOrderZero_def`,
  `PaperLib.Real.besselJDerivOrderZero_zero`, `PaperLib.Real.besselJDerivOrderZero_succ`,
  `PaperLib.Real.eventually_deriv_besselJ_pos`, `PaperLib.Real.eventually_deriv_besselJ_neg`,
  `PaperLib.Real.analyticAt_besselJ`, `PaperLib.Real.analyticAt_deriv_besselJ`,
  `PaperLib.Real.eventually_deriv_besselJ_ne_zero`,
  `PaperLib.Real.exists_deriv_besselJ_eq_zero_mem_Ioo_zero`,
  `PaperLib.Real.exists_deriv_besselJ_eq_zero_mem_Ioo`,
  `PaperLib.Real.not_bddAbove_posZeros_deriv_besselJ`,
  `PaperLib.Real.infinite_posZeros_deriv_besselJ`,
  `PaperLib.Real.besselJDerivOrderZero_nonneg`,
  `PaperLib.Real.strictMono_besselJDerivOrderZero`,
  `PaperLib.Real.besselJDerivOrderZero_pos`,
  `PaperLib.Real.deriv_besselJ_besselJDerivOrderZero`,
  `PaperLib.Real.tendsto_besselJDerivOrderZero_atTop`,
  `PaperLib.Real.deriv_besselJ_eq_zero_iff_exists_besselJDerivOrderZero`,
  `PaperLib.Real.besselJDerivOrderZero_one_lt_besselJOrderZero_one`,
  `PaperLib.Real.deriv_besselJ_pos_of_lt_besselJDerivOrderZero_one`,
  `PaperLib.Real.deriv_besselJ_neg_of_lt_besselJDerivOrderZero_one`,
  `PaperLib.Real.besselJ_pos_of_le_besselJDerivOrderZero_one`,
  `PaperLib.Real.strictMonoOn_besselJ_Icc_besselJDerivOrderZero_one`,
  `PaperLib.Real.lt_besselJDerivOrderZero_one`,
  `PaperLib.Real.besselJDerivOrderZero_zero_order`,
  `PaperLib.Real.one_lt_besselJDerivOrderZero_zero`,
  `PaperLib.Real.besselJOrderZero_one_lt_besselJDerivOrderZero_one`,
  `PaperLib.Real.abs_lt_besselJDerivOrderZero_one`,
  `PaperLib.Real.abs_lt_besselJDerivOrderZero`,
  `PaperLib.Real.deriv_deriv_besselJ_besselJDerivOrderZero_ne_zero`,
  `PaperLib.Real.besselJDerivOrderZero_lt_besselJOrderZero_lt_succ`,
  `PaperLib.Real.besselJOrderZero_lt_besselJDerivOrderZero_lt_succ`.
* `PaperLib.Real.sphericalBesselFn`, `PaperLib.Real.sphericalBesselFn_def`,
  `PaperLib.Real.hasSum_sphericalBesselFn`,
  `PaperLib.Real.sphericalBesselFn_zero_right`, `PaperLib.Real.sphericalBesselFn_neg`,
  `PaperLib.Real.analyticAt_sphericalBesselFn`, `PaperLib.Real.contDiff_sphericalBesselFn`,
  `PaperLib.Real.sphericalBesselFn_eq_mul_besselJ`,
  `PaperLib.Real.hasDerivAt_sphericalBesselFn_succ`,
  `PaperLib.Real.deriv_sphericalBesselFn_succ`,
  `PaperLib.Real.deriv_sphericalBesselFn_of_one_le`, `PaperLib.Real.sphericalBesselFn_zero`,
  `PaperLib.Real.deriv_sphericalBesselFn_zero`, `PaperLib.Real.sphericalBesselFn_succ`,
  `PaperLib.Real.sphericalBesselFn_succ_succ`,
  `PaperLib.Real.mul_deriv_deriv_sphericalBesselFn_sub`,
  `PaperLib.Real.deriv_deriv_sphericalBesselFn_sub`, `PaperLib.Real.sphericalBesselFn_one`,
  `PaperLib.Real.sphericalBesselFn_two`,
  `PaperLib.Real.hasZeroMultiplicityAt_sphericalBesselFn_zero`,
  `PaperLib.Real.iteratedDeriv_two_mul_add_one_sphericalBesselFn_zero`,
  `PaperLib.Real.iteratedDeriv_two_mul_add_one_sphericalBesselFn_zero_ne_zero`,
  `PaperLib.Real.sphericalBesselFn_eq_zero_iff_besselJ`,
  `PaperLib.Real.deriv_sphericalBesselFn_eq_zero_iff_besselJ`,
  `PaperLib.Real.besselJOrderZero_sub_half_lt_add_half`,
  `PaperLib.Real.sphericalBesselFn_pos_of_lt_besselJOrderZero_one`,
  `PaperLib.Real.deriv_sphericalBesselFn_pos_of_lt_besselJOrderZero_one`,
  `PaperLib.Real.deriv_sphericalBesselFn_neg_of_mem_Ioo`,
  `PaperLib.Real.deriv_sphericalBesselFn_pos_of_mem_Ioc`,
  `PaperLib.Real.strictMonoOn_sphericalBesselFn_Icc`,
  `PaperLib.Real.besselJDerivOrderZero_lt_besselJOrderZero_sub_half`,
  `PaperLib.Real.besselJDerivOrderZero_half_lt_pi_div_two`.

## References

* Ognyan Kounchev, Hermann Render, *On the critical length conjecture for spherical Bessel
  functions in CAGD*, arXiv:2505.09964 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology Real ContDiff

namespace PaperLib.Real

open _root_.Real

/-! ### Positive zeros `j'_{ν, m}` of `deriv (Real.besselJ ν)` and Watson's lower bound -/

/-- Increasing enumeration `j'_{ν, m}` of the positive zeros of `deriv (Real.besselJ ν)`,
anchored at `0`. -/
@[expose] def besselJDerivOrderZero (ν : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => sInf {r : ℝ | besselJDerivOrderZero ν m < r ∧ deriv (besselJ ν) r = 0}

/-- Unfolding formula for `PaperLib.Real.besselJDerivOrderZero`. -/
lemma besselJDerivOrderZero_def (ν : ℝ) (m : ℕ) : besselJDerivOrderZero ν m = match m with
    | 0 => 0
    | k + 1 => sInf {r : ℝ | besselJDerivOrderZero ν k < r ∧ deriv (besselJ ν) r = 0} := by
  cases m <;> rfl

/-- Anchor value `besselJDerivOrderZero ν 0 = 0`. -/
@[simp, grind =]
theorem besselJDerivOrderZero_zero (ν : ℝ) : besselJDerivOrderZero ν 0 = 0 := rfl

/-- Step recurrence
`besselJDerivOrderZero ν (m + 1) = sInf {r | besselJDerivOrderZero ν m < r ∧ J_ν'(r) = 0}`. -/
@[grind =]
theorem besselJDerivOrderZero_succ (ν : ℝ) (m : ℕ) :
    besselJDerivOrderZero ν (m + 1) =
      sInf {r : ℝ | besselJDerivOrderZero ν m < r ∧ deriv (besselJ ν) r = 0} := rfl

private lemma besselJ_pos_of_lt_besselJOrderZero_one_aux {ν r : ℝ} (hν : -1 < ν) (hr0 : 0 < r)
    (hr1 : r < besselJOrderZero ν 1) : 0 < besselJ ν r := by
  rw [besselJ_eq_rpow_mul_besselJOrderReduced]
  refine mul_pos (rpow_pos_of_pos (half_pos hr0) ν) ?_
  by_contra! hle
  have h0 : 0 < besselJOrderReduced ν (0 ^ 2) := by
    rw [zero_pow two_ne_zero, besselJOrderReduced_zero]
    exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  have hcont : ContinuousOn (fun y : ℝ ↦ besselJOrderReduced ν (y ^ 2)) (Icc 0 r) :=
    ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hr0.le hcont ⟨hle, h0.le⟩
  dsimp only at hfc
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · exact h0.ne' hfc
  · have hzc : besselJ ν c = 0 := by
      rw [besselJ_eq_rpow_mul_besselJOrderReduced, hfc, mul_zero]
    have hle1 : besselJOrderZero ν 1 ≤ c := by
      rw [besselJOrderZero_succ, besselJOrderZero_zero]
      exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hzc⟩
    linarith [hc.2]

private lemma deriv_besselJ_eq_factor_mul {ν r : ℝ} (hr : 0 < r) :
    deriv (besselJ ν) r =
      ((r / 2) ^ ν / r) *
        (ν * besselJOrderReduced ν (r ^ 2) - r ^ 2 / 2 * besselJOrderReduced (ν + 1) (r ^ 2)) := by
  rw [deriv_besselJ ν hr, besselJ_eq_rpow_mul_besselJOrderReduced,
    besselJ_eq_rpow_mul_besselJOrderReduced, rpow_add_one (half_pos hr).ne']
  field_simp [hr.ne']

/-- Small-argument positivity of `deriv (Real.besselJ ν)` on `𝓝[>] 0` for `ν > 0`. -/
theorem eventually_deriv_besselJ_pos {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ r in 𝓝[>] 0, 0 < deriv (besselJ ν) r := by
  let ψ : ℝ → ℝ := fun r ↦
    ν * besselJOrderReduced ν (r ^ 2) - r ^ 2 / 2 * besselJOrderReduced (ν + 1) (r ^ 2)
  have hcont : Continuous ψ :=
    (continuous_const.mul ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2))).sub
      (((continuous_pow 2).div_const 2).mul
        ((contDiff_besselJOrderReduced (ν + 1)).continuous.comp (continuous_pow 2)))
  have hψ0 : 0 < ψ 0 := by
    simp only [ψ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, besselJOrderReduced_zero,
      zero_div, zero_mul, sub_zero]
    exact mul_pos hν (inv_pos.mpr (Gamma_pos_of_pos (by linarith)))
  have hψ_pos : ∀ᶠ r in 𝓝[>] 0, 0 < ψ r :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds hψ0))
  filter_upwards [self_mem_nhdsWithin, hψ_pos] with r hr hψr
  rw [deriv_besselJ_eq_factor_mul hr]
  exact mul_pos (div_pos (rpow_pos_of_pos (half_pos hr) ν) hr) hψr

/-- Small-argument negativity of `deriv (Real.besselJ ν)` on `𝓝[>] 0` for `-1 < ν ≤ 0`. -/
theorem eventually_deriv_besselJ_neg {ν : ℝ} (hν : -1 < ν) (hν0 : ν ≤ 0) :
    ∀ᶠ r in 𝓝[>] 0, deriv (besselJ ν) r < 0 := by
  rcases hν0.eq_or_lt with rfl | hν_neg
  · have hz1 : 0 < besselJOrderZero 1 1 := besselJOrderZero_pos (by norm_num) le_rfl
    filter_upwards [Ioo_mem_nhdsGT hz1] with r hr
    rw [deriv_besselJ_zero_eq_neg_besselJ_one]
    exact neg_lt_zero.mpr (besselJ_pos_of_lt_besselJOrderZero_one_aux (by norm_num) hr.1 hr.2)
  · let ψ : ℝ → ℝ := fun r ↦
      ν * besselJOrderReduced ν (r ^ 2) - r ^ 2 / 2 * besselJOrderReduced (ν + 1) (r ^ 2)
    have hcont : Continuous ψ :=
      (continuous_const.mul ((contDiff_besselJOrderReduced ν).continuous.comp
        (continuous_pow 2))).sub
        (((continuous_pow 2).div_const 2).mul
          ((contDiff_besselJOrderReduced (ν + 1)).continuous.comp (continuous_pow 2)))
    have hψ0 : ψ 0 < 0 := by
      simp only [ψ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        besselJOrderReduced_zero, zero_div, zero_mul, sub_zero]
      exact mul_neg_of_neg_of_pos hν_neg (inv_pos.mpr (Gamma_pos_of_pos (by linarith)))
    have hψ_neg : ∀ᶠ r in 𝓝[>] 0, ψ r < 0 :=
      nhdsWithin_le_nhds (hcont.continuousAt.eventually (gt_mem_nhds hψ0))
    filter_upwards [self_mem_nhdsWithin, hψ_neg] with r hr hψr
    rw [deriv_besselJ_eq_factor_mul hr]
    exact mul_neg_of_pos_of_neg (div_pos (rpow_pos_of_pos (half_pos hr) ν) hr) hψr

private lemma analyticAt_besselJOrderReduced_sq (ν r : ℝ) :
    AnalyticAt ℝ (fun x : ℝ ↦ besselJOrderReduced ν (x ^ 2)) r := by
  have heq : (fun x : ℝ ↦ besselJOrderReduced ν (x ^ 2)) = fun x : ℝ ↦
      Complex.reCLM (Complex.regularizedHGFun 0 {(ν : ℂ) + 1}
        ((-(1 / 4 : ℂ)) * ((x : ℂ) * (x : ℂ)))) := funext fun x ↦ by
    simp only [besselJOrderReduced_def, Complex.reCLM_apply]
    congr 2; push_cast; ring
  rw [heq]
  have hc : AnalyticAt ℝ (fun x : ℝ ↦ (x : ℂ)) r := Complex.ofRealCLM.analyticAt r
  have hq : AnalyticAt ℝ (fun x : ℝ ↦ (-(1 / 4 : ℂ)) * ((x : ℂ) * (x : ℂ))) r :=
    analyticAt_const.fun_mul (hc.fun_mul hc)
  exact (Complex.reCLM.analyticAt _).comp
    (((Complex.analyticAt_regularizedHGFun_zero _).restrictScalars).comp hq)

/-- Real analyticity of `Real.besselJ ν` at every positive real number `r > 0`. -/
theorem analyticAt_besselJ (ν : ℝ) {r : ℝ} (hr : 0 < r) : AnalyticAt ℝ (besselJ ν) r := by
  have hev : (fun x : ℝ ↦ _root_.Real.exp (_root_.Real.log (x / 2) * ν) *
      besselJOrderReduced ν (x ^ 2)) =ᶠ[𝓝 r] besselJ ν := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [besselJ_eq_rpow_mul_besselJOrderReduced, rpow_def_of_pos (half_pos hx)]
  have hdiv : AnalyticAt ℝ (fun x : ℝ ↦ x / 2) r := analyticAt_id.div_const (c := 2)
  have hlog : AnalyticAt ℝ (fun x : ℝ ↦ _root_.Real.log (x / 2)) r := hdiv.log (half_pos hr)
  have hpow : AnalyticAt ℝ (fun x : ℝ ↦ _root_.Real.exp (_root_.Real.log (x / 2) * ν)) r :=
    (hlog.fun_mul analyticAt_const).rexp'
  exact (hpow.fun_mul (analyticAt_besselJOrderReduced_sq ν r)).congr hev

/-- Real analyticity of `deriv (Real.besselJ ν)` at every positive real number `r > 0`. -/
theorem analyticAt_deriv_besselJ (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    AnalyticAt ℝ (deriv (besselJ ν)) r :=
  (analyticAt_besselJ ν hr).deriv

private lemma eventually_deriv_besselJ_ne_zero_nhdsGT_zero {ν : ℝ} (hν : -1 < ν) :
    ∀ᶠ r in 𝓝[>] 0, deriv (besselJ ν) r ≠ 0 := by
  rcases lt_or_ge 0 ν with hpos | hle
  · exact (eventually_deriv_besselJ_pos hpos).mono fun _ hr ↦ hr.ne'
  · exact (eventually_deriv_besselJ_neg hν hle).mono fun _ hr ↦ hr.ne

private lemma eventually_deriv_besselJ_ne_zero_nhdsNE {ν : ℝ} (hν : -1 < ν) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[≠] a, deriv (besselJ ν) r ≠ 0 := by
  have han : AnalyticOnNhd ℝ (deriv (besselJ ν)) (Ioi 0) :=
    fun _ hx ↦ analyticAt_deriv_besselJ ν hx
  refine (han a ha).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦ ?_
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi ha hzero
  have hmem : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  obtain ⟨r, hr_ne, hr_pos⟩ := ((eventually_deriv_besselJ_ne_zero_nhdsGT_zero hν).and hmem).exists
  exact hr_ne (heq hr_pos)

/-- Analytic isolation of zeros of `deriv (Real.besselJ ν)` to the right of every `a ≥ 0`
for `ν > -1`. -/
theorem eventually_deriv_besselJ_ne_zero {ν : ℝ} (hν : -1 < ν) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ r in 𝓝[>] a, deriv (besselJ ν) r ≠ 0 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · exact eventually_deriv_besselJ_ne_zero_nhdsGT_zero hν
  · exact (eventually_deriv_besselJ_ne_zero_nhdsNE hν ha_pos).filter_mono
      (nhdsWithin_mono a fun _ hr ↦ ne_of_gt hr)

/-- Rolle's theorem on `(0, j_{ν, 1})`: for `ν > 0`, `deriv (Real.besselJ ν)` has a zero in
`(0, besselJOrderZero ν 1)`. -/
theorem exists_deriv_besselJ_eq_zero_mem_Ioo_zero {ν : ℝ} (hν : 0 < ν) :
    ∃ r ∈ Ioo 0 (besselJOrderZero ν 1), deriv (besselJ ν) r = 0 := by
  have hν' : -1 < ν := by linarith
  have hz1 : 0 < besselJOrderZero ν 1 := besselJOrderZero_pos hν' le_rfl
  have hcont : ContinuousOn (besselJ ν) (Icc 0 (besselJOrderZero ν 1)) := by
    rw [show besselJ ν = fun x : ℝ ↦ (x / 2) ^ ν * besselJOrderReduced ν (x ^ 2) from
      funext (besselJ_eq_rpow_mul_besselJOrderReduced ν)]
    exact ((continuousOn_id.div_const 2).rpow_const fun _ _ ↦ Or.inr hν.le).mul
      ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)).continuousOn
  have h01 : besselJ ν 0 = besselJ ν (besselJOrderZero ν 1) := by
    rw [besselJ_zero, ite_eq_right hν.ne', besselJ_besselJOrderZero hν' le_rfl]
  exact exists_deriv_eq_zero hz1 hcont h01

/-- Rolle's theorem on `(j_{ν, m}, j_{ν, m + 1})`: for `ν > -1` and `m ≥ 1`,
`deriv (Real.besselJ ν)` has a zero between consecutive positive zeros of `J_ν`. -/
theorem exists_deriv_besselJ_eq_zero_mem_Ioo {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    ∃ r ∈ Ioo (besselJOrderZero ν m) (besselJOrderZero ν (m + 1)), deriv (besselJ ν) r = 0 := by
  have ha : 0 < besselJOrderZero ν m := besselJOrderZero_pos hν hm
  have hab : besselJOrderZero ν m < besselJOrderZero ν (m + 1) :=
    strictMono_besselJOrderZero hν (Nat.lt_succ_self m)
  have hcont : ContinuousOn (besselJ ν) (Icc (besselJOrderZero ν m) (besselJOrderZero ν (m + 1))) :=
    (contDiffOn_besselJ ν).continuousOn.mono fun _ hx ↦ ha.trans_le hx.1
  have hza : besselJ ν (besselJOrderZero ν m) = besselJ ν (besselJOrderZero ν (m + 1)) := by
    rw [besselJ_besselJOrderZero hν hm, besselJ_besselJOrderZero hν (by omega)]
  exact exists_deriv_eq_zero hab hcont hza

/-- The set of positive zeros `{r > 0 : deriv (Real.besselJ ν) r = 0}` is unbounded above for
every `ν > -1`. -/
theorem not_bddAbove_posZeros_deriv_besselJ {ν : ℝ} (hν : -1 < ν) :
    ¬ BddAbove {r : ℝ | 0 < r ∧ deriv (besselJ ν) r = 0} := by
  rintro ⟨M, hM⟩
  obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJOrderZero_atTop hν)) (max M 1)
  have hm1 : 1 ≤ max m 1 := le_max_right m 1
  obtain ⟨r, hr, hdr⟩ := exists_deriv_besselJ_eq_zero_mem_Ioo hν hm1
  have hr_gt_M : M < r :=
    lt_of_le_of_lt ((le_max_left M 1).trans (hm (max m 1) (le_max_left m 1))) hr.1
  have hr_pos : 0 < r := (besselJOrderZero_pos hν hm1).trans hr.1
  exact hr_gt_M.not_ge (hM ⟨hr_pos, hdr⟩)

/-- The set of positive zeros `{r > 0 : deriv (Real.besselJ ν) r = 0}` is infinite for every
`ν > -1`. -/
theorem infinite_posZeros_deriv_besselJ {ν : ℝ} (hν : -1 < ν) :
    {r : ℝ | 0 < r ∧ deriv (besselJ ν) r = 0}.Infinite :=
  fun hfin ↦ not_bddAbove_posZeros_deriv_besselJ hν hfin.bddAbove

private lemma sInf_deriv_besselJ_gt_spec {ν a : ℝ} (hν : -1 < ν) (ha : 0 ≤ a) :
    a < sInf {r : ℝ | a < r ∧ deriv (besselJ ν) r = 0} ∧
      deriv (besselJ ν) (sInf {r : ℝ | a < r ∧ deriv (besselJ ν) r = 0}) = 0 := by
  let S : Set ℝ := {r : ℝ | a < r ∧ deriv (besselJ ν) r = 0}
  have hne : S.Nonempty := by
    by_contra hnot
    refine not_bddAbove_posZeros_deriv_besselJ hν ⟨a, fun r hr ↦ ?_⟩
    by_contra! hlt
    exact hnot ⟨r, hlt, hr.2⟩
  have hclos : sInf S ∈ closure S := csInf_mem_closure hne ⟨a, fun _ hx ↦ hx.1.le⟩
  have hlt : a < sInf S := lt_of_le_of_ne (le_csInf hne fun _ hx ↦ hx.1.le) fun heq ↦ by
    rw [← heq] at hclos
    have hU : {x : ℝ | x ∈ Ioi a → deriv (besselJ ν) x ≠ 0} ∈ 𝓝 a :=
      eventually_nhdsWithin_iff.mp (eventually_deriv_besselJ_ne_zero hν ha)
    obtain ⟨y, hyU, hyS⟩ := (mem_closure_iff_nhds.mp hclos) _ hU
    exact hyU hyS.1 hyS.2
  refine ⟨hlt, ?_⟩
  by_contra hne0
  have hU : {r : ℝ | deriv (besselJ ν) r ≠ 0} ∈ 𝓝 (sInf S) :=
    (analyticAt_deriv_besselJ ν (ha.trans_lt hlt)).continuousAt.eventually_ne hne0
  obtain ⟨y, hy_ne, hyS⟩ := (mem_closure_iff_nhds.mp hclos) _ hU
  exact hy_ne hyS.2

/-- Nonnegativity `0 ≤ PaperLib.Real.besselJDerivOrderZero ν m` for `ν > -1` and all `m : ℕ`. -/
theorem besselJDerivOrderZero_nonneg {ν : ℝ} (hν : -1 < ν) (m : ℕ) :
    0 ≤ besselJDerivOrderZero ν m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (sInf_deriv_besselJ_gt_spec hν ih).1.le

/-- Strict monotonicity of `m ↦ PaperLib.Real.besselJDerivOrderZero ν m` for every `ν > -1`. -/
theorem strictMono_besselJDerivOrderZero {ν : ℝ} (hν : -1 < ν) :
    StrictMono (besselJDerivOrderZero ν) :=
  strictMono_nat_of_lt_succ fun m ↦
    (sInf_deriv_besselJ_gt_spec hν (besselJDerivOrderZero_nonneg hν m)).1

/-- Strict positivity `0 < PaperLib.Real.besselJDerivOrderZero ν m` for every `ν > -1` and
`m ≥ 1`. -/
theorem besselJDerivOrderZero_pos {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    0 < besselJDerivOrderZero ν m := by
  rw [← besselJDerivOrderZero_zero ν]
  exact strictMono_besselJDerivOrderZero hν (Nat.pos_of_ne_zero (by omega))

/-- Every `PaperLib.Real.besselJDerivOrderZero ν m` (`ν > -1`, `m ≥ 1`) is a root of
`deriv (Real.besselJ ν)`. -/
@[simp, grind =]
theorem deriv_besselJ_besselJDerivOrderZero {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    deriv (besselJ ν) (besselJDerivOrderZero ν m) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact (sInf_deriv_besselJ_gt_spec hν (besselJDerivOrderZero_nonneg hν k)).2

/-- Divergence `lim_{m → ∞} j'_{ν, m} = ∞` for every `ν > -1`. -/
theorem tendsto_besselJDerivOrderZero_atTop {ν : ℝ} (hν : -1 < ν) :
    Tendsto (besselJDerivOrderZero ν) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  suffices ∃ m : ℕ, B ≤ besselJDerivOrderZero ν m from
    let ⟨m, hm⟩ := this
    ⟨m, fun k hk ↦ hm.trans ((strictMono_besselJDerivOrderZero hν).monotone hk)⟩
  by_contra! hlt
  have hbdd : BddAbove (range (besselJDerivOrderZero ν)) :=
    ⟨B, forall_mem_range.mpr fun m ↦ (hlt m).le⟩
  set L := ⨆ m : ℕ, besselJDerivOrderZero ν m
  have hL_pos : 0 < L := lt_of_lt_of_le (besselJDerivOrderZero_pos hν le_rfl) (le_ciSup hbdd 1)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_deriv_besselJ_ne_zero_nhdsNE hν hL_pos))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_atTop_ciSup (strictMono_besselJDerivOrderZero hν).monotone hbdd)) ε hε
  exact hball (hN (N + 1) (by omega))
    (lt_of_lt_of_le (strictMono_besselJDerivOrderZero hν (Nat.lt_succ_self (N + 1)))
      (le_ciSup hbdd (N + 2))).ne
    (deriv_besselJ_besselJDerivOrderZero hν (by omega))

/-- Positive zeros of `deriv (Real.besselJ ν)` (`ν > -1`) are precisely
`besselJDerivOrderZero ν m` (`m ≥ 1`). -/
theorem deriv_besselJ_eq_zero_iff_exists_besselJDerivOrderZero {ν : ℝ} (hν : -1 < ν) {r : ℝ}
    (hr : 0 < r) :
    deriv (besselJ ν) r = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ r = besselJDerivOrderZero ν m := by
  refine ⟨fun hfr ↦ ?_, fun ⟨m, hm, hrm⟩ ↦ hrm ▸ deriv_besselJ_besselJDerivOrderZero hν hm⟩
  by_contra! hnot
  have hlt_all : ∀ m : ℕ, besselJDerivOrderZero ν m < r := fun m ↦ by
    induction m with
    | zero => simpa [besselJDerivOrderZero_zero] using hr
    | succ m ih =>
      exact lt_of_le_of_ne (csInf_le ⟨besselJDerivOrderZero ν m, fun _ hy ↦ hy.1.le⟩ ⟨ih, hfr⟩)
        (hnot (m + 1) (by omega)).symm
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJDerivOrderZero_atTop hν)) r
  exact (hlt_all N).not_ge (hN N le_rfl)

/-- For every `ν > 0`, the first positive zero of `J_ν'` precedes the first positive zero of `J_ν`:
`j'_{ν, 1} < j_{ν, 1}`. -/
theorem besselJDerivOrderZero_one_lt_besselJOrderZero_one {ν : ℝ} (hν : 0 < ν) :
    besselJDerivOrderZero ν 1 < besselJOrderZero ν 1 := by
  obtain ⟨c, hc, hdc⟩ := exists_deriv_besselJ_eq_zero_mem_Ioo_zero hν
  have hle : besselJDerivOrderZero ν 1 ≤ c := by
    rw [besselJDerivOrderZero_succ, besselJDerivOrderZero_zero]
    exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc.1, hdc⟩
  exact hle.trans_lt hc.2

/-- Strict positivity `0 < deriv (Real.besselJ ν) r` on `(0, j'_{ν, 1})` for `ν > 0`. -/
theorem deriv_besselJ_pos_of_lt_besselJDerivOrderZero_one {ν r : ℝ} (hν : 0 < ν) (hr0 : 0 < r)
    (hr1 : r < besselJDerivOrderZero ν 1) : 0 < deriv (besselJ ν) r := by
  by_contra! hle
  have hIoo : ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 r := Ioo_mem_nhdsGT hr0
  obtain ⟨δ, hδ_Ioo, hδ_pos⟩ := (hIoo.and (eventually_deriv_besselJ_pos hν)).exists
  have hcont : ContinuousOn (deriv (besselJ ν)) (Icc δ r) := fun _ hx ↦
    (analyticAt_deriv_besselJ ν (hδ_Ioo.1.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hδ_Ioo.2.le hcont ⟨hle, hδ_pos.le⟩
  have hc_pos : 0 < c := hδ_Ioo.1.trans_le hc.1
  have hj_le : besselJDerivOrderZero ν 1 ≤ c := by
    rw [besselJDerivOrderZero_succ, besselJDerivOrderZero_zero]
    exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hfc⟩
  linarith [hc.2]

/-- Strict negativity `deriv (Real.besselJ ν) r < 0` on `(0, j'_{ν, 1})` for `-1 < ν ≤ 0`. -/
theorem deriv_besselJ_neg_of_lt_besselJDerivOrderZero_one {ν r : ℝ} (hν : -1 < ν) (hν0 : ν ≤ 0)
    (hr0 : 0 < r) (hr1 : r < besselJDerivOrderZero ν 1) : deriv (besselJ ν) r < 0 := by
  by_contra! hle
  have hIoo : ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 r := Ioo_mem_nhdsGT hr0
  obtain ⟨δ, hδ_Ioo, hδ_neg⟩ := (hIoo.and (eventually_deriv_besselJ_neg hν hν0)).exists
  have hcont : ContinuousOn (deriv (besselJ ν)) (Icc δ r) := fun _ hx ↦
    (analyticAt_deriv_besselJ ν (hδ_Ioo.1.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hδ_Ioo.2.le hcont ⟨hδ_neg.le, hle⟩
  have hc_pos : 0 < c := hδ_Ioo.1.trans_le hc.1
  have hj_le : besselJDerivOrderZero ν 1 ≤ c := by
    rw [besselJDerivOrderZero_succ, besselJDerivOrderZero_zero]
    exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hfc⟩
  linarith [hc.2]

/-- Positivity `0 < Real.besselJ ν r` on `(0, j'_{ν, 1}]` for `ν > 0`. -/
theorem besselJ_pos_of_le_besselJDerivOrderZero_one {ν r : ℝ} (hν : 0 < ν) (hr0 : 0 < r)
    (hr1 : r ≤ besselJDerivOrderZero ν 1) : 0 < besselJ ν r :=
  besselJ_pos_of_lt_besselJOrderZero_one_aux (by linarith) hr0
    (hr1.trans_lt (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν))

/-- Strict monotonicity of `Real.besselJ ν` on `[0, j'_{ν, 1}]` for `ν > 0`. -/
theorem strictMonoOn_besselJ_Icc_besselJDerivOrderZero_one {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (besselJ ν) (Icc 0 (besselJDerivOrderZero ν 1)) := by
  have hcont : ContinuousOn (besselJ ν) (Icc 0 (besselJDerivOrderZero ν 1)) := by
    rw [show besselJ ν = fun x : ℝ ↦ (x / 2) ^ ν * besselJOrderReduced ν (x ^ 2) from
      funext (besselJ_eq_rpow_mul_besselJOrderReduced ν)]
    exact ((continuousOn_id.div_const 2).rpow_const fun _ _ ↦ Or.inr hν.le).mul
      ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_besselJ_pos_of_lt_besselJDerivOrderZero_one hν hx.1 hx.2

private lemma deriv_nonpos_of_eq_zero_of_pos_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : DifferentiableAt ℝ f b) (hb : f b = 0) (hf : ∀ x ∈ Ioo a b, 0 < f x) :
    deriv f b ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1 ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field, hb, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hf x hx).le (sub_nonpos.mpr hx.2.le)

/-- **Watson's lower bound** (Watson 1922, p. 485): for every `ν > 0`,
`ν < besselJDerivOrderZero ν 1`. -/
theorem lt_besselJDerivOrderZero_one {ν : ℝ} (hν : 0 < ν) : ν < besselJDerivOrderZero ν 1 := by
  have hν' : -1 < ν := by linarith
  set j1 := besselJDerivOrderZero ν 1
  have hj1_pos : 0 < j1 := besselJDerivOrderZero_pos hν' le_rfl
  have hj1_zero : deriv (besselJ ν) j1 = 0 := deriv_besselJ_besselJDerivOrderZero hν' le_rfl
  have hJ_pos : 0 < besselJ ν j1 := by
    have hlt := (strictMonoOn_besselJ_Icc_besselJDerivOrderZero_one hν)
      (left_mem_Icc.mpr hj1_pos.le) (right_mem_Icc.mpr hj1_pos.le) hj1_pos
    rw [besselJ_zero, ite_eq_right hν.ne'] at hlt
    exact hlt
  have hd2_le : deriv (deriv (besselJ ν)) j1 ≤ 0 :=
    deriv_nonpos_of_eq_zero_of_pos_on_Ioo hj1_pos
      (analyticAt_deriv_besselJ ν hj1_pos).differentiableAt hj1_zero
      fun r hr ↦ deriv_besselJ_pos_of_lt_besselJDerivOrderZero_one hν hr.1 hr.2
  have hode := sq_mul_deriv_deriv_besselJ_add ν hj1_pos
  rw [hj1_zero, mul_zero, add_zero] at hode
  by_contra! hle
  rcases hle.lt_or_eq with hlt | heq
  · have h1 : 0 < (ν ^ 2 - j1 ^ 2) * besselJ ν j1 := mul_pos (by nlinarith) hJ_pos
    have h2 : j1 ^ 2 * deriv (deriv (besselJ ν)) j1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg j1) hd2_le
    linarith
  · have hj1_eq : j1 = ν := heq
    have hd2_zero : deriv (deriv (besselJ ν)) ν = 0 := by
      have hode' : ν ^ 2 * deriv (deriv (besselJ ν)) ν = 0 := by
        simpa [hj1_eq] using hode
      exact (mul_eq_zero.mp hode').resolve_left (pow_ne_zero 2 hν.ne')
    have hf0 : AnalyticAt ℝ (besselJ ν) ν := analyticAt_besselJ ν hν
    have hf1 : AnalyticAt ℝ (deriv (besselJ ν)) ν := hf0.deriv
    have hf2 : AnalyticAt ℝ (deriv (deriv (besselJ ν))) ν := hf1.deriv
    let G : ℝ → ℝ := fun x ↦
      x ^ 2 * deriv (deriv (besselJ ν)) x + x * deriv (besselJ ν) x +
        (x ^ 2 - ν ^ 2) * besselJ ν x
    have hG_ev : G =ᶠ[𝓝 ν] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hν] with x hx
      exact sq_mul_deriv_deriv_besselJ_add ν hx
    have hG_deriv : HasDerivAt G
        (ν ^ 2 * deriv (deriv (deriv (besselJ ν))) ν + 2 * ν * besselJ ν ν) ν := by
      have h1 := ((hasDerivAt_pow 2 ν).mul hf2.differentiableAt.hasDerivAt)
      have h2 := ((hasDerivAt_id' ν).mul hf1.differentiableAt.hasDerivAt)
      have h3 := (((hasDerivAt_pow 2 ν).sub_const (ν ^ 2)).mul hf0.differentiableAt.hasDerivAt)
      refine ((h1.add h2).add h3).congr_deriv ?_
      rw [show deriv (besselJ ν) ν = 0 from hj1_eq ▸ hj1_zero, hd2_zero]
      ring
    have hG_zero : deriv G ν = 0 := by rw [hG_ev.deriv_eq, deriv_const']
    have hd3_neg : deriv (deriv (deriv (besselJ ν))) ν < 0 := by
      have hval : ν ^ 2 * deriv (deriv (deriv (besselJ ν))) ν + 2 * ν * besselJ ν ν = 0 :=
        hG_deriv.deriv.symm.trans hG_zero
      have hJν : 0 < besselJ ν ν := hj1_eq ▸ hJ_pos
      nlinarith
    have hslope : Tendsto (slope (deriv (deriv (besselJ ν))) ν) (𝓝[<] ν)
        (𝓝 (deriv (deriv (deriv (besselJ ν))) ν)) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp hf2.differentiableAt.hasDerivAt).1
    have hlt_slope : ∀ᶠ x in 𝓝[<] ν, slope (deriv (deriv (besselJ ν))) ν x < 0 :=
      hslope.eventually (gt_mem_nhds hd3_neg)
    have hpos_deriv2 : ∀ᶠ x in 𝓝[<] ν, 0 < deriv (deriv (besselJ ν)) x := by
      filter_upwards [self_mem_nhdsWithin, hlt_slope] with x (hx : x < ν) hsx
      rw [slope_def_field, hd2_zero, sub_zero] at hsx
      by_contra! hle
      have hnonneg : 0 ≤ deriv (deriv (besselJ ν)) x / (x - ν) :=
        div_nonneg_of_nonpos hle (sub_nonpos.mpr hx.le)
      linarith
    obtain ⟨a, ha_lt, ha_pos⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hpos_deriv2
    set m := (max a 0 + ν) / 2
    have hm_pos : 0 < m := by
      have : 0 ≤ max a 0 := le_max_right a 0
      dsimp only [m]; linarith
    have hm_lt : m < ν := by
      have : max a 0 < ν := max_lt ha_lt hν
      dsimp only [m]; linarith
    have hm_gt_a : a < m := by
      have : a ≤ max a 0 := le_max_left a 0
      have : max a 0 < ν := max_lt ha_lt hν
      dsimp only [m]; linarith
    have hcont : ContinuousOn (deriv (besselJ ν)) (Icc m ν) := fun x hx ↦
      (analyticAt_deriv_besselJ ν (hm_pos.trans_le hx.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (deriv (besselJ ν)) (Ioo m ν) := fun x hx ↦
      (analyticAt_deriv_besselJ ν (hm_pos.trans hx.1)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope_c⟩ := exists_deriv_eq_slope (deriv (besselJ ν)) hm_lt hcont hdiff
    have hc_pos : 0 < deriv (deriv (besselJ ν)) c := ha_pos ⟨hm_gt_a.trans hc.1, hc.2⟩
    have hm_lt_j1 : m < besselJDerivOrderZero ν 1 := by
      change m < j1; rw [hj1_eq]; exact hm_lt
    have hm_deriv : 0 < deriv (besselJ ν) m :=
      deriv_besselJ_pos_of_lt_besselJDerivOrderZero_one hν hm_pos hm_lt_j1
    rw [show deriv (besselJ ν) ν = 0 from hj1_eq ▸ hj1_zero, zero_sub] at hslope_c
    have hc_neg : deriv (deriv (besselJ ν)) c < 0 := by
      rw [hslope_c]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hm_deriv) (sub_pos.mpr hm_lt)
    linarith

/-- Benchmark at `ν = 0`: `PaperLib.Real.besselJDerivOrderZero 0 m = Real.besselJNatZero 1 m` for
every `m : ℕ`. -/
@[simp, grind =]
theorem besselJDerivOrderZero_zero_order (m : ℕ) :
    besselJDerivOrderZero 0 m = besselJNatZero 1 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [besselJDerivOrderZero_succ, besselJNatZero_succ, ih]
    congr 1; ext r
    simp [deriv_besselJ_zero_eq_neg_besselJ_one]

/-- Benchmark lower bound at `ν = 0`: `1 < PaperLib.Real.besselJDerivOrderZero 0 m` for every
`m ≥ 1`. -/
theorem one_lt_besselJDerivOrderZero_zero {m : ℕ} (hm : 1 ≤ m) :
    1 < besselJDerivOrderZero 0 m := by
  have h1 : (5 / 4 : ℝ) ≤ besselJDerivOrderZero 0 1 := by
    rw [besselJDerivOrderZero_zero_order]
    have hlb := sqrt_sub_quarter_sq_add_sq_le_besselJNatZero_one (m := 1) le_rfl
    have hsq : √(((1 : ℝ) - 1 / 4) ^ 2 + 1 ^ 2) = 5 / 4 := by
      rw [show ((1 : ℝ) - 1 / 4) ^ 2 + 1 ^ 2 = (5 / 4 : ℝ) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    linarith
  have hmono : besselJDerivOrderZero 0 1 ≤ besselJDerivOrderZero 0 m :=
    (strictMono_besselJDerivOrderZero (by norm_num : (-1 : ℝ) < 0)).monotone hm
  linarith

/-- For `-1 < ν ≤ 0`, the first positive zero of `J_ν` strictly precedes the first positive zero
of `J_ν'`: `j_{ν, 1} < j'_{ν, 1}`. -/
theorem besselJOrderZero_one_lt_besselJDerivOrderZero_one {ν : ℝ} (hν : -1 < ν) (hν0 : ν ≤ 0) :
    besselJOrderZero ν 1 < besselJDerivOrderZero ν 1 := by
  rcases hν0.eq_or_lt with rfl | hν_neg
  · rw [besselJDerivOrderZero_zero_order, ← besselJOrderZero_natCast 1 1]
    simpa using (besselJOrderZero_lt_add_one_lt_succ (ν := 0) (by norm_num) (m := 1) le_rfl).1
  · have hpos_j1 : 0 < besselJDerivOrderZero ν 1 := besselJDerivOrderZero_pos hν le_rfl
    have hderiv_neg : ∀ r ∈ Ioc 0 (besselJOrderZero ν 1), deriv (besselJ ν) r < 0 := by
      intro r hr
      have hint := (besselJOrderZero_lt_add_one_lt_succ hν (m := 1) le_rfl).1
      have hJ1_pos : 0 < besselJ (ν + 1) r :=
        besselJ_pos_of_lt_besselJOrderZero_one_aux (by linarith) hr.1 (hr.2.trans_lt hint)
      have hJ_nn : 0 ≤ besselJ ν r := by
        rcases hr.2.eq_or_lt with rfl | hlt
        · rw [besselJ_besselJOrderZero hν le_rfl]
        · exact (besselJ_pos_of_lt_besselJOrderZero_one_aux hν hr.1 hlt).le
      rw [deriv_besselJ ν hr.1]
      have hterm : ν / r * besselJ ν r ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hν_neg.le hr.1.le) hJ_nn
      linarith
    by_contra! hle
    exact (hderiv_neg _ ⟨hpos_j1, hle⟩).ne (deriv_besselJ_besselJDerivOrderZero hν le_rfl)

private lemma besselJ_neg_on_Ioo_one_two {ν : ℝ} (hν : -1 < ν) {r : ℝ}
    (hr1 : besselJOrderZero ν 1 < r) (hr2 : r < besselJOrderZero ν 2) : besselJ ν r < 0 := by
  have hz1 : 0 < besselJOrderZero ν 1 := besselJOrderZero_pos hν le_rfl
  have hd_lt : deriv (besselJ ν) (besselJOrderZero ν 1) < 0 :=
    lt_of_le_of_ne
      (deriv_nonpos_of_eq_zero_of_pos_on_Ioo hz1
        (analyticAt_besselJ ν hz1).differentiableAt (besselJ_besselJOrderZero hν le_rfl)
        fun x hx ↦ besselJ_pos_of_lt_besselJOrderZero_one_aux hν hx.1 hx.2)
      (deriv_besselJ_besselJOrderZero_ne_zero hν le_rfl)
  have hslope : Tendsto (slope (besselJ ν) (besselJOrderZero ν 1)) (𝓝[>] (besselJOrderZero ν 1))
      (𝓝 (deriv (besselJ ν) (besselJOrderZero ν 1))) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp
      (analyticAt_besselJ ν hz1).differentiableAt.hasDerivAt).2
  have hneg_ev : ∀ᶠ y in 𝓝[>] (besselJOrderZero ν 1), besselJ ν y < 0 := by
    filter_upwards [self_mem_nhdsWithin, hslope.eventually (gt_mem_nhds hd_lt)] with y
      (hy : besselJOrderZero ν 1 < y) hsy
    rw [slope_def_field, besselJ_besselJOrderZero hν le_rfl, sub_zero] at hsy
    have hmul : besselJ ν y / (y - besselJOrderZero ν 1) * (y - besselJOrderZero ν 1) < 0 :=
      mul_neg_of_neg_of_pos hsy (sub_pos.mpr hy)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hy.ne')] at hmul
  have hIoo : ∀ᶠ y in 𝓝[>] (besselJOrderZero ν 1), y ∈ Ioo (besselJOrderZero ν 1) r :=
    Ioo_mem_nhdsGT hr1
  obtain ⟨y, hy_Ioo, hy_neg⟩ := (hIoo.and hneg_ev).exists
  by_contra! hr_nn
  have hcont : ContinuousOn (besselJ ν) (Icc y r) :=
    (contDiffOn_besselJ ν).continuousOn.mono fun _ ht ↦ (hz1.trans hy_Ioo.1).trans_le ht.1
  obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc hy_Ioo.2.le hcont ⟨hy_neg.le, hr_nn⟩
  have hle2 : besselJOrderZero ν 2 ≤ c := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, besselJOrderZero_succ]
    exact csInf_le ⟨besselJOrderZero ν 1, fun _ hy ↦ hy.1.le⟩ ⟨hy_Ioo.1.trans_le hc.1, hzc⟩
  linarith [hc.2]

private lemma two_mul_add_one_doubleFactorial_pos (k : ℕ) : 0 < (2 * k + 1)‼ := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two]
    positivity

/-- **Watson's lower bound** for all real orders `ν > -1`: `|ν| < j'_{ν, 1}`. -/
theorem abs_lt_besselJDerivOrderZero_one {ν : ℝ} (hν : -1 < ν) :
    |ν| < besselJDerivOrderZero ν 1 := by
  rcases lt_trichotomy ν 0 with hν_neg | rfl | hν_pos
  · have hν0 : ν ≤ 0 := hν_neg.le
    have hlt_j1 := besselJOrderZero_one_lt_besselJDerivOrderZero_one hν hν0
    by_cases hcase : |ν| ≤ besselJOrderZero ν 1
    · exact hcase.trans_lt hlt_j1
    push Not at hcase
    have hlt_j2 : |ν| < besselJOrderZero ν 2 := by
      have habs : |ν| < 1 := by rw [abs_of_neg hν_neg]; linarith
      have h1_lt : (1 : ℝ) < √(ν + 2) := by
        rw [← sqrt_one]
        exact sqrt_lt_sqrt (by norm_num) (by linarith)
      have h2_lt := two_mul_sqrt_lt_besselJOrderZero_one (ν := ν + 1) (by linarith)
      rw [show ν + 1 + 1 = ν + 2 by ring] at h2_lt
      have hint := (besselJOrderZero_lt_add_one_lt_succ hν (m := 1) le_rfl).2
      linarith
    have hz1 : 0 < besselJOrderZero ν 1 := besselJOrderZero_pos hν le_rfl
    have hJ_le : ∀ r ∈ Icc (besselJOrderZero ν 1) |ν|, besselJ ν r ≤ 0 := by
      intro r hr
      rcases hr.1.eq_or_lt with rfl | hlt1
      · rw [besselJ_besselJOrderZero hν le_rfl]
      · exact (besselJ_neg_on_Ioo_one_two hν hlt1 (hr.2.trans_lt hlt_j2)).le
    let g : ℝ → ℝ := fun x ↦ x * deriv (besselJ ν) x
    have hcont : ContinuousOn g (Icc (besselJOrderZero ν 1) |ν|) := fun x hx ↦
      ((continuousAt_id).mul (analyticAt_deriv_besselJ ν
        (hz1.trans_le hx.1)).continuousAt).continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Icc (besselJOrderZero ν 1) |ν|)) :=
      fun x hx ↦ by
        rw [interior_Icc] at hx
        exact ((differentiableAt_id).mul (analyticAt_deriv_besselJ ν
          (hz1.trans hx.1)).differentiableAt).differentiableWithinAt
    have hanti : AntitoneOn g (Icc (besselJOrderZero ν 1) |ν|) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := hz1.trans hx.1
      have hd : HasDerivAt g (x * deriv (deriv (besselJ ν)) x + deriv (besselJ ν) x) x := by
        have := (hasDerivAt_id' x).mul
          (analyticAt_deriv_besselJ ν hx_pos).differentiableAt.hasDerivAt
        exact this.congr_deriv (by ring)
      have hode := sq_mul_deriv_deriv_besselJ_add ν hx_pos
      have hdg : deriv g x = (ν ^ 2 - x ^ 2) / x * besselJ ν x := by
        rw [hd.deriv]; field_simp [hx_pos.ne']; linarith
      rw [hdg]
      have hsq : x ^ 2 ≤ ν ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hx_pos.le hx.2.le 2
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr hsq) hx_pos.le)
        (hJ_le x ⟨hx.1.le, hx.2.le⟩)
    have hdz1 : deriv (besselJ ν) (besselJOrderZero ν 1) < 0 := by
      have hint := (besselJOrderZero_lt_add_one_lt_succ hν (m := 1) le_rfl).1
      have hJ1 : 0 < besselJ (ν + 1) (besselJOrderZero ν 1) :=
        besselJ_pos_of_lt_besselJOrderZero_one_aux (by linarith) hz1 hint
      rw [deriv_besselJ ν hz1, besselJ_besselJOrderZero hν le_rfl, mul_zero, zero_sub]
      exact neg_lt_zero.mpr hJ1
    have hg_neg : ∀ r ∈ Ioc 0 |ν|, deriv (besselJ ν) r < 0 := by
      intro r hr
      rcases le_or_gt r (besselJOrderZero ν 1) with hle1 | hgt1
      · exact deriv_besselJ_neg_of_lt_besselJDerivOrderZero_one hν hν0 hr.1 (hle1.trans_lt hlt_j1)
      · have hle_g := hanti (left_mem_Icc.mpr hcase.le) ⟨hgt1.le, hr.2⟩ hgt1.le
        have h1 : r * deriv (besselJ ν) r < 0 :=
          hle_g.trans_lt (mul_neg_of_pos_of_neg hz1 hdz1)
        by_contra! hd_nn
        linarith [mul_nonneg hr.1.le hd_nn]
    by_contra! hle
    exact (hg_neg _ ⟨besselJDerivOrderZero_pos hν le_rfl, hle⟩).ne
      (deriv_besselJ_besselJDerivOrderZero hν le_rfl)
  · simpa using besselJDerivOrderZero_pos hν le_rfl
  · rw [abs_of_pos hν_pos]
    exact lt_besselJDerivOrderZero_one hν_pos

/-- **Watson's lower bound** for all `ν > -1` and `m ≥ 1`: `|ν| < j'_{ν, m}`. -/
theorem abs_lt_besselJDerivOrderZero {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    |ν| < besselJDerivOrderZero ν m :=
  (abs_lt_besselJDerivOrderZero_one hν).trans_le ((strictMono_besselJDerivOrderZero hν).monotone hm)

/-- Every positive zero `j'_{ν, m}` (`ν > -1`, `m ≥ 1`) of `deriv (Real.besselJ ν)` is simple:
`deriv (deriv (Real.besselJ ν)) (besselJDerivOrderZero ν m) ≠ 0`. -/
theorem deriv_deriv_besselJ_besselJDerivOrderZero_ne_zero {ν : ℝ} (hν : -1 < ν) {m : ℕ}
    (hm : 1 ≤ m) :
    deriv (deriv (besselJ ν)) (besselJDerivOrderZero ν m) ≠ 0 := by
  set r := besselJDerivOrderZero ν m
  have hr_pos : 0 < r := besselJDerivOrderZero_pos hν hm
  have hJ_ne : besselJ ν r ≠ 0 := fun hJz ↦
    deriv_besselJ_ne_zero_of_eq_zero hν hr_pos hJz (deriv_besselJ_besselJDerivOrderZero hν hm)
  have hode := sq_mul_deriv_deriv_besselJ_add ν hr_pos
  rw [deriv_besselJ_besselJDerivOrderZero hν hm, mul_zero, add_zero] at hode
  have hlt : |ν| < r := abs_lt_besselJDerivOrderZero hν hm
  have hdiff_ne : r ^ 2 - ν ^ 2 ≠ 0 := by
    have : ν ^ 2 < r ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg ν]) hlt
    linarith
  intro hdd
  rw [hdd, mul_zero, zero_add] at hode
  rcases mul_eq_zero.mp hode with h0 | h0
  · exact hdiff_ne h0
  · exact hJ_ne h0

private lemma sign_const_on_Ioo_of_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hne : ∀ x ∈ Ioo a b, f x ≠ 0) :
    (∀ x ∈ Ioo a b, f x < 0) ∨ (∀ x ∈ Ioo a b, 0 < f x) := by
  set mid := (a + b) / 2
  have hmid : mid ∈ Ioo a b := by dsimp only [mid]; exact ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne mid hmid) with hm_neg | hm_pos
  · left; intro x hx; by_contra! hx_nn
    rcases le_total x mid with hxm | hmx
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hxm
        (hcont.mono (Icc_subset_Icc hx.1.le hmid.2.le)) ⟨hm_neg.le, hx_nn⟩
      exact hne c ⟨hx.1.trans_le hc.1, hc.2.trans_lt hmid.2⟩ hfc
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hmx
        (hcont.mono (Icc_subset_Icc hmid.1.le hx.2.le)) ⟨hm_neg.le, hx_nn⟩
      exact hne c ⟨hmid.1.trans_le hc.1, hc.2.trans_lt hx.2⟩ hfc
  · right; intro x hx; by_contra! hx_np
    rcases le_total x mid with hxm | hmx
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hxm
        (hcont.mono (Icc_subset_Icc hx.1.le hmid.2.le)) ⟨hx_np, hm_pos.le⟩
      exact hne c ⟨hx.1.trans_le hc.1, hc.2.trans_lt hmid.2⟩ hfc
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hmx
        (hcont.mono (Icc_subset_Icc hmid.1.le hx.2.le)) ⟨hx_np, hm_pos.le⟩
      exact hne c ⟨hmid.1.trans_le hc.1, hc.2.trans_lt hx.2⟩ hfc

private lemma second_deriv_sign_at_deriv_zero {ν σ : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m)
    (hsign : 0 < σ * besselJ ν (besselJDerivOrderZero ν m)) :
    σ * deriv (deriv (besselJ ν)) (besselJDerivOrderZero ν m) < 0 := by
  set r := besselJDerivOrderZero ν m
  have hr_pos : 0 < r := besselJDerivOrderZero_pos hν hm
  have hode := sq_mul_deriv_deriv_besselJ_add ν hr_pos
  rw [deriv_besselJ_besselJDerivOrderZero hν hm, mul_zero, add_zero] at hode
  have hsq_pos : 0 < r ^ 2 - ν ^ 2 := by
    have : ν ^ 2 < r ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg ν])
        (abs_lt_besselJDerivOrderZero hν hm)
    linarith
  have hprod : r ^ 2 * (σ * deriv (deriv (besselJ ν)) r) < 0 := by
    have : r ^ 2 * (σ * deriv (deriv (besselJ ν)) r) = -(r ^ 2 - ν ^ 2) * (σ * besselJ ν r) := by
      linear_combination σ * hode
    rw [this]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsq_pos) hsign
  by_contra! hle
  linarith [mul_nonneg (sq_nonneg r) hle]

private lemma unique_deriv_besselJ_eq_zero_of_pos_mul {ν a b σ : ℝ} (hν : -1 < ν) (ha : 0 ≤ a)
    (hsign : ∀ x ∈ Ioo a b, 0 < σ * besselJ ν x) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioo a b)
    (hr₂ : r₂ ∈ Ioo a b) (hr₁₂ : r₁ < r₂) (hz₁ : deriv (besselJ ν) r₁ = 0)
    (hz₂ : deriv (besselJ ν) r₂ = 0) : False := by
  have hr₁_pos : 0 < r₁ := ha.trans_lt hr₁.1
  obtain ⟨k, hk1, rfl⟩ := (deriv_besselJ_eq_zero_iff_exists_besselJDerivOrderZero hν hr₁_pos).mp hz₁
  set r₂' := besselJDerivOrderZero ν (k + 1)
  have hr₁_lt' : besselJDerivOrderZero ν k < r₂' :=
    strictMono_besselJDerivOrderZero hν (Nat.lt_succ_self k)
  have hr₂'_le : r₂' ≤ r₂ := by
    rw [show r₂' = sInf {r : ℝ | besselJDerivOrderZero ν k < r ∧ deriv (besselJ ν) r = 0} from
      besselJDerivOrderZero_succ ν k]
    exact csInf_le ⟨besselJDerivOrderZero ν k, fun _ hy ↦ hy.1.le⟩ ⟨hr₁₂, hz₂⟩
  have hr₂'_mem : r₂' ∈ Ioo a b := ⟨hr₁.1.trans hr₁_lt', hr₂'_le.trans_lt hr₂.2⟩
  have hσ_ne : σ ≠ 0 := by
    intro h0; have := hsign _ hr₁; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  have hnozero : ∀ x ∈ Ioo (besselJDerivOrderZero ν k) r₂', σ * deriv (besselJ ν) x ≠ 0 := by
    intro x hx hzx
    have hx_le : r₂' ≤ x := by
      rw [show r₂' = sInf {r : ℝ | besselJDerivOrderZero ν k < r ∧ deriv (besselJ ν) r = 0} from
        besselJDerivOrderZero_succ ν k]
      exact csInf_le ⟨besselJDerivOrderZero ν k, fun _ hy ↦ hy.1.le⟩
        ⟨hx.1, (mul_eq_zero.mp hzx).resolve_left hσ_ne⟩
    linarith [hx.2]
  have hcont : ContinuousOn (fun x ↦ σ * deriv (besselJ ν) x)
      (Icc (besselJDerivOrderZero ν k) r₂') := fun x hx ↦
    (continuousAt_const.mul (analyticAt_deriv_besselJ ν
      (hr₁_pos.trans_le hx.1)).continuousAt).continuousWithinAt
  rcases sign_const_on_Ioo_of_ne_zero hr₁_lt' hcont hnozero with hneg | hpos
  · have hr₂'_pos : 0 < r₂' := hr₁_pos.trans hr₁_lt'
    have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp
      ((analyticAt_deriv_besselJ ν hr₂'_pos).differentiableAt.const_mul σ).hasDerivAt).1
    have hd_nn : 0 ≤ deriv (fun x ↦ σ * deriv (besselJ ν) x) r₂' := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsLT hr₁_lt'] with x hx
      rw [slope_def_field, deriv_besselJ_besselJDerivOrderZero hν (by omega), mul_zero, sub_zero]
      exact div_nonneg_of_nonpos (hneg x hx).le (sub_nonpos.mpr hx.2.le)
    rw [deriv_const_mul _ (analyticAt_deriv_besselJ ν hr₂'_pos).differentiableAt] at hd_nn
    linarith [second_deriv_sign_at_deriv_zero hν (m := k + 1) (by omega) (hsign r₂' hr₂'_mem)]
  · have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp
      ((analyticAt_deriv_besselJ ν hr₁_pos).differentiableAt.const_mul σ).hasDerivAt).2
    have hd_nn : 0 ≤ deriv (fun x ↦ σ * deriv (besselJ ν) x) (besselJDerivOrderZero ν k) := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT hr₁_lt'] with x hx
      rw [slope_def_field, deriv_besselJ_besselJDerivOrderZero hν hk1, mul_zero, sub_zero]
      exact div_nonneg (hpos x hx).le (sub_nonneg.mpr hx.1.le)
    rw [deriv_const_mul _ (analyticAt_deriv_besselJ ν hr₁_pos).differentiableAt] at hd_nn
    linarith [second_deriv_sign_at_deriv_zero hν hk1 (hsign _ hr₁)]

private lemma besselJ_constant_sign_on_Ioo {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    ∃ σ : ℝ, ∀ x ∈ Ioo (besselJOrderZero ν m) (besselJOrderZero ν (m + 1)),
      0 < σ * besselJ ν x := by
  have ha : 0 < besselJOrderZero ν m := besselJOrderZero_pos hν hm
  have hab : besselJOrderZero ν m < besselJOrderZero ν (m + 1) :=
    strictMono_besselJOrderZero hν (Nat.lt_succ_self m)
  have hnozero : ∀ x ∈ Ioo (besselJOrderZero ν m) (besselJOrderZero ν (m + 1)),
      besselJ ν x ≠ 0 := by
    intro x hx hzx
    obtain ⟨k, _, hxk⟩ := (besselJ_eq_zero_iff_exists_besselJOrderZero hν (ha.trans hx.1)).mp hzx
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · linarith [hx.1, (strictMono_besselJOrderZero hν) hlt, hxk]
    · linarith [hx.1, hxk]
    · have : m + 1 ≤ k := hgt
      linarith [hx.2, (strictMono_besselJOrderZero hν).monotone this, hxk]
  have hcont : ContinuousOn (besselJ ν) (Icc (besselJOrderZero ν m) (besselJOrderZero ν (m + 1))) :=
    (contDiffOn_besselJ ν).continuousOn.mono fun _ hy ↦ ha.trans_le hy.1
  rcases sign_const_on_Ioo_of_ne_zero hab hcont hnozero with hneg | hpos
  · exact ⟨-1, fun x hx ↦ by linarith [hneg x hx]⟩
  · exact ⟨1, fun x hx ↦ by linarith [hpos x hx]⟩

/-- **Complete strict interlacing for `ν > 0`**: for every `ν > 0` and `m ≥ 1`,
`j'_{ν, m} < j_{ν, m} < j'_{ν, m + 1}`. -/
theorem besselJDerivOrderZero_lt_besselJOrderZero_lt_succ {ν : ℝ} (hν : 0 < ν) {m : ℕ}
    (hm : 1 ≤ m) :
    besselJDerivOrderZero ν m < besselJOrderZero ν m ∧
      besselJOrderZero ν m < besselJDerivOrderZero ν (m + 1) := by
  have hν' : -1 < ν := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  rw [add_comm 1 k]
  induction k with
  | zero =>
    have hlt1 := besselJDerivOrderZero_one_lt_besselJOrderZero_one hν
    refine ⟨hlt1, ?_⟩
    by_contra! hle
    have hlt2 : besselJDerivOrderZero ν 2 < besselJOrderZero ν 1 :=
      lt_of_le_of_ne hle fun heq ↦
        deriv_besselJ_besselJOrderZero_ne_zero hν' le_rfl
          (heq ▸ deriv_besselJ_besselJDerivOrderZero hν' (by omega))
    exact unique_deriv_besselJ_eq_zero_of_pos_mul (σ := 1) hν' le_rfl
      (fun x hx ↦ by
        rw [one_mul]
        exact besselJ_pos_of_lt_besselJOrderZero_one_aux hν' hx.1 hx.2)
      ⟨besselJDerivOrderZero_pos hν' le_rfl, hlt1⟩
      ⟨besselJDerivOrderZero_pos hν' (by omega), hlt2⟩
      (strictMono_besselJDerivOrderZero hν' (by omega))
      (deriv_besselJ_besselJDerivOrderZero hν' le_rfl)
      (deriv_besselJ_besselJDerivOrderZero hν' (by omega))
  | succ k ih =>
    obtain ⟨ih1, hgt⟩ := ih
    obtain ⟨r, hr_mem, hdr⟩ := exists_deriv_besselJ_eq_zero_mem_Ioo hν' (by omega : 1 ≤ k + 1)
    obtain ⟨j, hj1, rfl⟩ := (deriv_besselJ_eq_zero_iff_exists_besselJDerivOrderZero hν'
      ((besselJOrderZero_pos hν' (by omega)).trans hr_mem.1)).mp hdr
    have hj_gt : k + 1 < j := (strictMono_besselJDerivOrderZero hν').lt_iff_lt.mp
      (ih1.trans hr_mem.1)
    have hle_next : besselJDerivOrderZero ν (k + 2) ≤ besselJDerivOrderZero ν j :=
      (strictMono_besselJDerivOrderZero hν').monotone (by omega)
    have hlt_next : besselJDerivOrderZero ν (k + 2) < besselJOrderZero ν (k + 2) :=
      hle_next.trans_lt hr_mem.2
    refine ⟨hlt_next, ?_⟩
    by_contra! hle
    have hlt2 : besselJDerivOrderZero ν (k + 3) < besselJOrderZero ν (k + 2) :=
      lt_of_le_of_ne hle fun heq ↦
        deriv_besselJ_besselJOrderZero_ne_zero hν' (by omega)
          (heq ▸ deriv_besselJ_besselJDerivOrderZero hν' (by omega))
    obtain ⟨σ, hsign⟩ := besselJ_constant_sign_on_Ioo hν' (by omega : 1 ≤ k + 1)
    exact unique_deriv_besselJ_eq_zero_of_pos_mul hν' (besselJOrderZero_nonneg hν' (k + 1))
      hsign ⟨hgt, hlt_next⟩ ⟨hgt.trans (strictMono_besselJDerivOrderZero hν' (by omega)), hlt2⟩
      (strictMono_besselJDerivOrderZero hν' (by omega))
      (deriv_besselJ_besselJDerivOrderZero hν' (by omega))
      (deriv_besselJ_besselJDerivOrderZero hν' (by omega))

/-- **Complete strict interlacing for `-1 < ν ≤ 0`**: for every `-1 < ν ≤ 0` and `m ≥ 1`,
`j_{ν, m} < j'_{ν, m} < j_{ν, m + 1}`. -/
theorem besselJOrderZero_lt_besselJDerivOrderZero_lt_succ {ν : ℝ} (hν : -1 < ν) (hν0 : ν ≤ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    besselJOrderZero ν m < besselJDerivOrderZero ν m ∧
      besselJDerivOrderZero ν m < besselJOrderZero ν (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  rw [add_comm 1 k]
  induction k with
  | zero =>
    have h1 := besselJOrderZero_one_lt_besselJDerivOrderZero_one hν hν0
    refine ⟨h1, ?_⟩
    obtain ⟨r, hr_mem, hdr⟩ := exists_deriv_besselJ_eq_zero_mem_Ioo hν (m := 1) le_rfl
    obtain ⟨j, hj1, rfl⟩ := (deriv_besselJ_eq_zero_iff_exists_besselJDerivOrderZero hν
      ((besselJOrderZero_pos hν le_rfl).trans hr_mem.1)).mp hdr
    have hj_le : besselJDerivOrderZero ν 1 ≤ besselJDerivOrderZero ν j :=
      (strictMono_besselJDerivOrderZero hν).monotone hj1
    exact hj_le.trans_lt hr_mem.2
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hgt : besselJOrderZero ν (k + 2) < besselJDerivOrderZero ν (k + 2) := by
      by_contra! hle
      have hlt2 : besselJDerivOrderZero ν (k + 2) < besselJOrderZero ν (k + 2) :=
        lt_of_le_of_ne hle fun heq ↦
          deriv_besselJ_besselJOrderZero_ne_zero hν (by omega)
            (heq ▸ deriv_besselJ_besselJDerivOrderZero hν (by omega))
      obtain ⟨σ, hsign⟩ := besselJ_constant_sign_on_Ioo hν (by omega : 1 ≤ k + 1)
      exact unique_deriv_besselJ_eq_zero_of_pos_mul hν (besselJOrderZero_nonneg hν (k + 1))
        hsign ⟨ih1, ih2⟩
        ⟨ih1.trans (strictMono_besselJDerivOrderZero hν (by omega)), hlt2⟩
        (strictMono_besselJDerivOrderZero hν (by omega))
        (deriv_besselJ_besselJDerivOrderZero hν (by omega))
        (deriv_besselJ_besselJDerivOrderZero hν (by omega))
    refine ⟨hgt, ?_⟩
    obtain ⟨r, hr_mem, hdr⟩ := exists_deriv_besselJ_eq_zero_mem_Ioo hν (by omega : 1 ≤ k + 2)
    obtain ⟨j, hj1, rfl⟩ := (deriv_besselJ_eq_zero_iff_exists_besselJDerivOrderZero hν
      ((besselJOrderZero_pos hν (by omega)).trans hr_mem.1)).mp hdr
    have hj_gt : k + 1 < j := (strictMono_besselJDerivOrderZero hν).lt_iff_lt.mp
      (ih2.trans hr_mem.1)
    have hle_next : besselJDerivOrderZero ν (k + 2) ≤ besselJDerivOrderZero ν j :=
      (strictMono_besselJDerivOrderZero hν).monotone (by omega)
    exact hle_next.trans_lt hr_mem.2

/-! ### Smooth spherical Bessel generator `f_n` -/

/-- Smooth odd spherical Bessel generator
`f_n(x) = (√π / 2^{n+1}) x^{2n+1} ₀F̃₁(; n + 3/2; -x² / 4)` on `ℝ`. -/
@[expose] def sphericalBesselFn (n : ℕ) (x : ℝ) : ℝ :=
  √_root_.Real.pi / 2 ^ (n + 1) * x ^ (2 * n + 1) *
    besselJOrderReduced ((n : ℝ) + 1 / 2) (x ^ 2)

/-- Unfolding formula for `PaperLib.Real.sphericalBesselFn`. -/
lemma sphericalBesselFn_def (n : ℕ) (x : ℝ) :
    sphericalBesselFn n x =
      √_root_.Real.pi / 2 ^ (n + 1) * x ^ (2 * n + 1) *
        besselJOrderReduced ((n : ℝ) + 1 / 2) (x ^ 2) := rfl

/-- Maclaurin power-series expansion of `PaperLib.Real.sphericalBesselFn n` on all of `ℝ`:
`f_n(x) = ∑_{k=0}^∞ (-1)^k x^{2n + 2k + 1} / (2^k k! (2(n + k) + 1)!!)`. -/
theorem hasSum_sphericalBesselFn (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (2 * n + 2 * k + 1) /
      (2 ^ k * (k ! : ℝ) * ((2 * (n + k) + 1)‼ : ℝ))) (sphericalBesselFn n x) := by
  have hsum := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re
    ((n : ℝ) + 3 / 2) (-(x ^ 2) / 4)
  rw [show (((n : ℝ) + 3 / 2 : ℝ) : ℂ) = ((n : ℝ) + 1 / 2 : ℝ) + 1 by push_cast; ring,
    show ((-(x ^ 2) / 4 : ℝ) : ℂ) = -((x ^ 2 : ℝ) : ℂ) / 4 by push_cast; ring,
    ← besselJOrderReduced_def ((n : ℝ) + 1 / 2) (x ^ 2)] at hsum
  have hmul := hsum.mul_left (√π / 2 ^ (n + 1) * x ^ (2 * n + 1))
  rw [← sphericalBesselFn_def] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hgam : Gamma ((n : ℝ) + 3 / 2 + (k : ℝ)) =
      ((2 * (n + k) + 1)‼ : ℝ) * √π / 2 ^ (n + k + 1) := by
    have heq : (n : ℝ) + 3 / 2 + (k : ℝ) = ((n + k + 1 : ℕ) : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [heq, Gamma_nat_add_half (n + k + 1),
      show 2 * (n + k + 1) - 1 = 2 * (n + k) + 1 by omega]
  rw [hgam]
  have hsq : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2df : ((2 * (n + k) + 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (two_mul_add_one_doubleFactorial_pos (n + k)).ne'
  have h2n : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * 2 ^ k := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  rw [div_pow, neg_pow, h4k,
    show (2 : ℝ) ^ (n + k + 1) = 2 ^ (n + 1) * 2 ^ k by rw [← pow_add]; congr 1; omega,
    show x ^ (2 * n + 2 * k + 1) = x ^ (2 * n + 1) * (x ^ 2) ^ k by
      rw [← pow_mul, ← pow_add]; congr 1; omega]
  field_simp [hsq, hfac, h2df, h2n, h2k]
  ring

/-- Value at the origin: `PaperLib.Real.sphericalBesselFn n 0 = 0`. -/
@[simp, grind =]
theorem sphericalBesselFn_zero_right (n : ℕ) : sphericalBesselFn n 0 = 0 := by
  simp [sphericalBesselFn_def, zero_pow (by omega : 2 * n + 1 ≠ 0)]

/-- Oddness of `PaperLib.Real.sphericalBesselFn n`: `f_n(-x) = -f_n(x)` for all `x : ℝ`. -/
theorem sphericalBesselFn_neg (n : ℕ) (x : ℝ) :
    sphericalBesselFn n (-x) = -sphericalBesselFn n x := by
  simp only [sphericalBesselFn_def, neg_sq]
  rw [Odd.neg_pow (by use n) x]
  ring

/-- Real analyticity of `PaperLib.Real.sphericalBesselFn n` everywhere on `ℝ`. -/
theorem analyticAt_sphericalBesselFn (n : ℕ) (x : ℝ) : AnalyticAt ℝ (sphericalBesselFn n) x := by
  have heq : sphericalBesselFn n = fun y : ℝ ↦
      (√π / 2 ^ (n + 1) * y ^ (2 * n + 1)) *
        besselJOrderReduced ((n : ℝ) + 1 / 2) (y ^ 2) :=
    funext (sphericalBesselFn_def n)
  rw [heq]
  have h1 : AnalyticAt ℝ (fun y : ℝ ↦ √π / 2 ^ (n + 1) * y ^ (2 * n + 1)) x :=
    analyticAt_const.fun_mul (analyticAt_id.fun_pow (2 * n + 1))
  exact h1.fun_mul (analyticAt_besselJOrderReduced_sq ((n : ℝ) + 1 / 2) x)

/-- Smoothness (`C^∞`) of `PaperLib.Real.sphericalBesselFn n` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_sphericalBesselFn (n : ℕ) : ContDiff ℝ ∞ (sphericalBesselFn n) :=
  AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_sphericalBesselFn n x

/-- Nonnegative-axis representation
`f_n(x) = √(π / 2) * x^{n + 1 / 2} * J_{n + 1 / 2}(x)` for `x ≥ 0`. -/
theorem sphericalBesselFn_eq_mul_besselJ (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    sphericalBesselFn n x =
      √(_root_.Real.pi / 2) * x ^ ((n : ℝ) + 1 / 2) * besselJ ((n : ℝ) + 1 / 2) x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [sphericalBesselFn_zero_right, besselJ_zero, ite_eq_right (by positivity), mul_zero]
  rw [sphericalBesselFn_def, besselJ_eq_rpow_mul_besselJOrderReduced,
    div_rpow hx_pos.le zero_le_two]
  have hxp : x ^ ((n : ℝ) + 1 / 2) * x ^ ((n : ℝ) + 1 / 2) = x ^ (2 * n + 1) := by
    rw [← rpow_add hx_pos, show (n : ℝ) + 1 / 2 + ((n : ℝ) + 1 / 2) = ((2 * n + 1 : ℕ) : ℝ) by
      push_cast; ring, rpow_natCast]
  have h2p : (2 : ℝ) ^ ((n : ℝ) + 1 / 2) = 2 ^ n * √2 := by
    rw [rpow_add zero_lt_two, rpow_natCast, ← sqrt_eq_rpow]
  have hsqpi : √(π / 2) = √π / √2 := sqrt_div pi_pos.le 2
  have hs2 : √2 ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← hxp, h2p, hsqpi, pow_succ]
  field_simp [hs2, h2n]
  rw [sq_sqrt zero_le_two]
  ring

private lemma deriv_sphericalBesselFn_succ_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (sphericalBesselFn (n + 1)) x = x * sphericalBesselFn n x := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hev : (fun y ↦ √(π / 2) * (y ^ (ν + 1) * besselJ (ν + 1) y)) =ᶠ[𝓝 x]
      sphericalBesselFn (n + 1) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [sphericalBesselFn_eq_mul_besselJ (n + 1) hy.le,
      show ((n + 1 : ℕ) : ℝ) + 1 / 2 = ν + 1 by push_cast [ν]; ring]
    ring
  have hd := ((hasDerivAt_rpow_add_one_mul_besselJ_add_one ν hx).const_mul
    (√(π / 2))).congr_of_eventuallyEq hev.symm
  rw [hd.deriv, rpow_add_one hx.ne' ν, sphericalBesselFn_eq_mul_besselJ n hx.le]
  dsimp only [ν]
  ring

/-- Global derivative ladder `deriv (sphericalBesselFn (n + 1)) x = x * sphericalBesselFn n x`
on all of `ℝ`. -/
theorem deriv_sphericalBesselFn_succ (n : ℕ) (x : ℝ) :
    deriv (sphericalBesselFn (n + 1)) x = x * sphericalBesselFn n x := by
  let F : ℝ → ℝ := fun y ↦ deriv (sphericalBesselFn (n + 1)) y - y * sphericalBesselFn n y
  have han : AnalyticOnNhd ℝ F univ := fun y _ ↦
    (analyticAt_sphericalBesselFn (n + 1) y).deriv.sub
      (analyticAt_id.mul (analyticAt_sphericalBesselFn n y))
  have heq : F =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with y hy
    exact sub_eq_zero.mpr (deriv_sphericalBesselFn_succ_of_pos n hy)
  exact sub_eq_zero.mp
    (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 1) heq
      (mem_univ x))

/-- Global `HasDerivAt` ladder for `PaperLib.Real.sphericalBesselFn (n + 1)` on all of `ℝ`. -/
theorem hasDerivAt_sphericalBesselFn_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (sphericalBesselFn (n + 1)) (x * sphericalBesselFn n x) x :=
  (analyticAt_sphericalBesselFn (n + 1) x).differentiableAt.hasDerivAt.congr_deriv
    (deriv_sphericalBesselFn_succ n x)

/-- Global derivative ladder for `n ≥ 1`:
`deriv (sphericalBesselFn n) x = x * sphericalBesselFn (n - 1) x`. -/
theorem deriv_sphericalBesselFn_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv (sphericalBesselFn n) x = x * sphericalBesselFn (n - 1) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact deriv_sphericalBesselFn_succ k x

/-- Closed form at `n = 0`: `PaperLib.Real.sphericalBesselFn 0 x = Real.sin x` for all `x : ℝ`. -/
theorem sphericalBesselFn_zero (x : ℝ) : sphericalBesselFn 0 x = _root_.Real.sin x := by
  have hpos : ∀ y : ℝ, 0 < y → sphericalBesselFn 0 y = _root_.Real.sin y := fun y hy ↦ by
    rw [sphericalBesselFn_eq_mul_besselJ 0 hy.le, Nat.cast_zero, zero_add, besselJ_one_half hy,
      ← sqrt_eq_rpow, ← mul_assoc, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity),
      show π / 2 * y * (2 / (π * y)) = 1 by field_simp [hy.ne', pi_ne_zero], sqrt_one, one_mul]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · conv_lhs => rw [← neg_neg x]
    rw [sphericalBesselFn_neg, hpos (-x) (neg_pos.mpr hx), _root_.Real.sin_neg, neg_neg]
  · simp
  · exact hpos x hx

/-- Derivative at `n = 0`: `deriv (PaperLib.Real.sphericalBesselFn 0) x = Real.cos x` on `ℝ`. -/
@[simp]
theorem deriv_sphericalBesselFn_zero (x : ℝ) :
    deriv (sphericalBesselFn 0) x = _root_.Real.cos x := by
  rw [show sphericalBesselFn 0 = _root_.Real.sin from funext sphericalBesselFn_zero,
    _root_.Real.deriv_sin]

/-- Three-term differential recurrence on all of `ℝ`:
`f_{n + 1}(x) = (2n + 1) f_n(x) - x f_n'(x)`. -/
theorem sphericalBesselFn_succ (n : ℕ) (x : ℝ) :
    sphericalBesselFn (n + 1) x =
      (2 * (n : ℝ) + 1) * sphericalBesselFn n x - x * deriv (sphericalBesselFn n) x := by
  have hpos : ∀ y : ℝ, 0 < y →
      sphericalBesselFn (n + 1) y =
        (2 * (n : ℝ) + 1) * sphericalBesselFn n y - y * deriv (sphericalBesselFn n) y := by
    intro y hy
    set ν : ℝ := (n : ℝ) + 1 / 2
    have hev : (fun t ↦ √(π / 2) * (t ^ ν * besselJ ν t)) =ᶠ[𝓝 y] sphericalBesselFn n := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [sphericalBesselFn_eq_mul_besselJ n ht.le]; ring
    have hd : HasDerivAt (sphericalBesselFn n)
        (√(π / 2) * (ν * y ^ (ν - 1) * besselJ ν y +
          y ^ ν * (ν / y * besselJ ν y - besselJ (ν + 1) y))) y :=
      (((hasDerivAt_rpow_const (Or.inl hy.ne')).fun_mul
        (hasDerivAt_besselJ ν hy)).const_mul (√(π / 2))).congr_of_eventuallyEq hev.symm
    have hmul1 : y * y ^ (ν - 1) = y ^ ν := by
      rw [mul_comm, ← rpow_add_one hy.ne' (ν - 1), sub_add_cancel]
    have hmul2 : y * y ^ ν = y ^ (ν + 1) := by rw [mul_comm, rpow_add_one hy.ne' ν]
    rw [hd.deriv, sphericalBesselFn_eq_mul_besselJ n hy.le,
      sphericalBesselFn_eq_mul_besselJ (n + 1) hy.le,
      show ((n + 1 : ℕ) : ℝ) + 1 / 2 = ν + 1 by push_cast [ν]; ring]
    rw [show y * (√(π / 2) * (ν * y ^ (ν - 1) * besselJ ν y +
        y ^ ν * (ν / y * besselJ ν y - besselJ (ν + 1) y))) =
      √(π / 2) * (ν * (y * y ^ (ν - 1)) * besselJ ν y +
        ν * y ^ ν * besselJ ν y - (y * y ^ ν) * besselJ (ν + 1) y) by
      field_simp [hy.ne']; ring]
    rw [hmul1, hmul2]
    dsimp only [ν]
    ring
  let F : ℝ → ℝ := fun y ↦
    sphericalBesselFn (n + 1) y -
      ((2 * (n : ℝ) + 1) * sphericalBesselFn n y - y * deriv (sphericalBesselFn n) y)
  have han : AnalyticOnNhd ℝ F univ := fun y _ ↦
    (analyticAt_sphericalBesselFn (n + 1) y).sub
      ((analyticAt_const.fun_mul (analyticAt_sphericalBesselFn n y)).sub
        (analyticAt_id.fun_mul (analyticAt_sphericalBesselFn n y).deriv))
  have heq : F =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with y hy
    exact sub_eq_zero.mpr (hpos y hy)
  exact sub_eq_zero.mp
    (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 1) heq
      (mem_univ x))

/-- Three-term algebraic recurrence on all of `ℝ`:
`f_{n + 2}(x) = (2n + 3) f_{n + 1}(x) - x^2 f_n(x)`. -/
theorem sphericalBesselFn_succ_succ (n : ℕ) (x : ℝ) :
    sphericalBesselFn (n + 2) x =
      (2 * (n : ℝ) + 3) * sphericalBesselFn (n + 1) x - x ^ 2 * sphericalBesselFn n x := by
  rw [sphericalBesselFn_succ (n + 1) x, deriv_sphericalBesselFn_succ n x]
  push_cast
  ring

/-- Global second-order ODE for `PaperLib.Real.sphericalBesselFn n` on all of `ℝ`:
`x f_n''(x) - 2n f_n'(x) + x f_n(x) = 0`. -/
theorem mul_deriv_deriv_sphericalBesselFn_sub (n : ℕ) (x : ℝ) :
    x * deriv (deriv (sphericalBesselFn n)) x - 2 * (n : ℝ) * deriv (sphericalBesselFn n) x +
      x * sphericalBesselFn n x = 0 := by
  have hd0 : DifferentiableAt ℝ (sphericalBesselFn n) x :=
    (analyticAt_sphericalBesselFn n x).differentiableAt
  have hd1 : DifferentiableAt ℝ (deriv (sphericalBesselFn n)) x :=
    (analyticAt_sphericalBesselFn n x).deriv.differentiableAt
  have hRHS : HasDerivAt
      (fun y : ℝ ↦ (2 * (n : ℝ) + 1) * sphericalBesselFn n y -
        y * deriv (sphericalBesselFn n) y)
      (2 * (n : ℝ) * deriv (sphericalBesselFn n) x -
        x * deriv (deriv (sphericalBesselFn n)) x) x := by
    refine ((hd0.hasDerivAt.const_mul _).sub ((hasDerivAt_id' x).mul hd1.hasDerivAt)).congr_deriv ?_
    ring
  have hEqFun : (fun y : ℝ ↦ (2 * (n : ℝ) + 1) * sphericalBesselFn n y -
      y * deriv (sphericalBesselFn n) y) = sphericalBesselFn (n + 1) :=
    funext fun y ↦ (sphericalBesselFn_succ n y).symm
  have hcomb : 2 * (n : ℝ) * deriv (sphericalBesselFn n) x -
      x * deriv (deriv (sphericalBesselFn n)) x = x * sphericalBesselFn n x := by
    rw [← hRHS.deriv, hEqFun, deriv_sphericalBesselFn_succ n x]
  linarith

/-- Second-order ODE for `PaperLib.Real.sphericalBesselFn n` on `ℝ \ {0}`:
`f_n''(x) - (2n / x) f_n'(x) + f_n(x) = 0`. -/
theorem deriv_deriv_sphericalBesselFn_sub (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (sphericalBesselFn n)) x - 2 * (n : ℝ) / x * deriv (sphericalBesselFn n) x +
      sphericalBesselFn n x = 0 := by
  have h := mul_deriv_deriv_sphericalBesselFn_sub n x
  field_simp [hx]
  linarith

/-- Closed form at `n = 1`: `PaperLib.Real.sphericalBesselFn 1 x = Real.sin x - x * Real.cos x`. -/
theorem sphericalBesselFn_one (x : ℝ) :
    sphericalBesselFn 1 x = _root_.Real.sin x - x * _root_.Real.cos x := by
  rw [sphericalBesselFn_succ 0 x, sphericalBesselFn_zero, deriv_sphericalBesselFn_zero]
  simp

/-- Closed form at `n = 2`:
`PaperLib.Real.sphericalBesselFn 2 x = (3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x`. -/
theorem sphericalBesselFn_two (x : ℝ) :
    sphericalBesselFn 2 x = (3 - x ^ 2) * _root_.Real.sin x - 3 * x * _root_.Real.cos x := by
  rw [sphericalBesselFn_succ 1 x, sphericalBesselFn_one, deriv_sphericalBesselFn_succ 0 x,
    sphericalBesselFn_zero]
  push_cast
  ring

private lemma iteratedDeriv_pow_mul_zero {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∀ j < k, iteratedDeriv j (fun x : ℝ ↦ x ^ k * g x) 0 = 0) ∧
      iteratedDeriv k (fun x : ℝ ↦ x ^ k * g x) 0 = (k ! : ℝ) * g 0 := by
  have hpow (j : ℕ) : ContDiffAt ℝ j (fun x : ℝ ↦ x ^ k) 0 :=
    ((contDiff_id.pow k).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hmul (j : ℕ) : iteratedDeriv j (fun x : ℝ ↦ x ^ k * g x) 0 =
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * iteratedDeriv i (fun x : ℝ ↦ x ^ k) 0 * iteratedDeriv (j - i) g 0 := by
    rw [iteratedDeriv_fun_mul (hpow j) (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [hmul j]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
    simp only [iteratedDeriv_fun_pow_zero, hik, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul]
  · rw [hmul k, Finset.sum_eq_single k
      (fun i _ hik ↦ by
        simp only [iteratedDeriv_fun_pow_zero, hik, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul])
      (fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk)]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_fun_pow_zero, ↓reduceIte,
      Nat.sub_self, iteratedDeriv_zero]

private lemma two_mul_add_one_factorial_eq (n : ℕ) :
    (2 * n + 1)! = 2 ^ n * n ! * (2 * n + 1)‼ := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.doubleFactorial_add_two]
    rw [ih, Nat.factorial_succ, pow_succ]
    ring

/-- Exact vanishing order at `0`: `PaperLib.Real.sphericalBesselFn n` has zero multiplicity at
least `2 * n + 1` at `0`. -/
theorem hasZeroMultiplicityAt_sphericalBesselFn_zero (n : ℕ) :
    HasZeroMultiplicityAt (sphericalBesselFn n) 0 (2 * n + 1) := by
  let g : ℝ → ℝ := fun x ↦ √π / 2 ^ (n + 1) * besselJOrderReduced ((n : ℝ) + 1 / 2) (x ^ 2)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.mul ((contDiff_besselJOrderReduced ((n : ℝ) + 1 / 2)).comp (contDiff_id.pow 2))
  have hfun : sphericalBesselFn n = fun x : ℝ ↦ x ^ (2 * n + 1) * g x := funext fun x ↦ by
    dsimp [g]; rw [sphericalBesselFn_def]; ring
  rw [hasZeroMultiplicityAt_def, hfun]
  exact (iteratedDeriv_pow_mul_zero hg).1

/-- Exact leading derivative at `0`:
`iteratedDeriv (2 * n + 1) (PaperLib.Real.sphericalBesselFn n) 0 = 2 ^ n * n !`. -/
theorem iteratedDeriv_two_mul_add_one_sphericalBesselFn_zero (n : ℕ) :
    iteratedDeriv (2 * n + 1) (sphericalBesselFn n) 0 = 2 ^ n * (n ! : ℝ) := by
  let g : ℝ → ℝ := fun x ↦ √π / 2 ^ (n + 1) * besselJOrderReduced ((n : ℝ) + 1 / 2) (x ^ 2)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.mul ((contDiff_besselJOrderReduced ((n : ℝ) + 1 / 2)).comp (contDiff_id.pow 2))
  have hfun : sphericalBesselFn n = fun x : ℝ ↦ x ^ (2 * n + 1) * g x := funext fun x ↦ by
    dsimp [g]; rw [sphericalBesselFn_def]; ring
  rw [hfun, (iteratedDeriv_pow_mul_zero hg).2]
  have hgam : Gamma ((n : ℝ) + 1 / 2 + 1) = ((2 * n + 1)‼ : ℝ) * √π / 2 ^ (n + 1) := by
    rw [show (n : ℝ) + 1 / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      Gamma_nat_add_half (n + 1), show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  have hdf : ((2 * n + 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (two_mul_add_one_doubleFactorial_pos n).ne'
  have hg0 : g 0 = ((2 * n + 1)‼ : ℝ)⁻¹ := by
    dsimp only [g]
    rw [zero_pow two_ne_zero, besselJOrderReduced_zero, hgam]
    have hsq : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    have h2n : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp [hsq, h2n, hdf]
  have hfac : ((2 * n + 1)! : ℝ) = 2 ^ n * (n ! : ℝ) * ((2 * n + 1)‼ : ℝ) := by
    exact_mod_cast two_mul_add_one_factorial_eq n
  rw [hg0, hfac]
  field_simp [hdf]

/-- Exact nonvanishing of the `(2 * n + 1)`-th derivative at `0`:
`iteratedDeriv (2 * n + 1) (PaperLib.Real.sphericalBesselFn n) 0 ≠ 0`. -/
theorem iteratedDeriv_two_mul_add_one_sphericalBesselFn_zero_ne_zero (n : ℕ) :
    iteratedDeriv (2 * n + 1) (sphericalBesselFn n) 0 ≠ 0 := by
  rw [iteratedDeriv_two_mul_add_one_sphericalBesselFn_zero]
  positivity

/-- Positive zero characterization of `PaperLib.Real.sphericalBesselFn n`: for `x > 0`,
`f_n(x) = 0 ↔ J_{n + 1 / 2}(x) = 0`. -/
theorem sphericalBesselFn_eq_zero_iff_besselJ {n : ℕ} {x : ℝ} (hx : 0 < x) :
    sphericalBesselFn n x = 0 ↔ besselJ ((n : ℝ) + 1 / 2) x = 0 := by
  rw [sphericalBesselFn_eq_mul_besselJ n hx.le, mul_eq_zero]
  have hpref : √(π / 2) * x ^ ((n : ℝ) + 1 / 2) ≠ 0 :=
    mul_ne_zero (sqrt_pos.mpr (div_pos pi_pos zero_lt_two)).ne'
      (rpow_pos_of_pos hx _).ne'
  exact or_iff_right hpref

/-- Positive critical-point characterization of `PaperLib.Real.sphericalBesselFn n` (`n ≥ 1`):
for `x > 0`, `f_n'(x) = 0 ↔ J_{n - 1 / 2}(x) = 0`. -/
theorem deriv_sphericalBesselFn_eq_zero_iff_besselJ {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    deriv (sphericalBesselFn n) x = 0 ↔ besselJ ((n : ℝ) - 1 / 2) x = 0 := by
  rw [deriv_sphericalBesselFn_of_one_le hn x, mul_eq_zero, or_iff_right hx.ne',
    sphericalBesselFn_eq_zero_iff_besselJ hx,
    show ((n - 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) - 1 / 2 by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring]

/-- Interlacing of spherical Bessel zeros and critical-point zeros for `n ≥ 1` and `m ≥ 1`:
`j_{n - 1 / 2, m} < j_{n + 1 / 2, m} < j_{n - 1 / 2, m + 1}`. -/
theorem besselJOrderZero_sub_half_lt_add_half {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    besselJOrderZero ((n : ℝ) - 1 / 2) m < besselJOrderZero ((n : ℝ) + 1 / 2) m ∧
      besselJOrderZero ((n : ℝ) + 1 / 2) m < besselJOrderZero ((n : ℝ) - 1 / 2) (m + 1) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h := besselJOrderZero_lt_add_one_lt_succ (ν := (n : ℝ) - 1 / 2) (by linarith) hm
  rwa [show (n : ℝ) - 1 / 2 + 1 = (n : ℝ) + 1 / 2 by ring] at h

/-- Positivity of `PaperLib.Real.sphericalBesselFn n` on `(0, j_{n + 1 / 2, 1})`. -/
theorem sphericalBesselFn_pos_of_lt_besselJOrderZero_one (n : ℕ) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < besselJOrderZero ((n : ℝ) + 1 / 2) 1) : 0 < sphericalBesselFn n x := by
  rw [sphericalBesselFn_eq_mul_besselJ n hx0.le]
  have hpref : 0 < √(π / 2) * x ^ ((n : ℝ) + 1 / 2) :=
    mul_pos (sqrt_pos.mpr (div_pos pi_pos zero_lt_two)) (rpow_pos_of_pos hx0 _)
  exact mul_pos hpref
    (besselJ_pos_of_lt_besselJOrderZero_one_aux (by linarith [n.cast_nonneg (α := ℝ)]) hx0 hx1)

/-- Positivity of `deriv (PaperLib.Real.sphericalBesselFn n)` (`n ≥ 1`) on
`(0, j_{n - 1 / 2, 1})`. -/
theorem deriv_sphericalBesselFn_pos_of_lt_besselJOrderZero_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < besselJOrderZero ((n : ℝ) - 1 / 2) 1) :
    0 < deriv (sphericalBesselFn n) x := by
  rw [deriv_sphericalBesselFn_of_one_le hn x]
  refine mul_pos hx0 (sphericalBesselFn_pos_of_lt_besselJOrderZero_one (n - 1) hx0 ?_)
  rwa [Nat.cast_sub hn, Nat.cast_one, show (n : ℝ) - 1 + 1 / 2 = (n : ℝ) - 1 / 2 by ring]

/-- Negativity of `deriv (PaperLib.Real.sphericalBesselFn n)` (`n ≥ 1`) on the open interval
`(j_{n - 1 / 2, 1}, j_{n + 1 / 2, 1})`. -/
theorem deriv_sphericalBesselFn_neg_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (besselJOrderZero ((n : ℝ) - 1 / 2) 1)
      (besselJOrderZero ((n : ℝ) + 1 / 2) 1)) :
    deriv (sphericalBesselFn n) x < 0 := by
  set ν : ℝ := (n : ℝ) - 1 / 2
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hν : -1 < ν := by dsimp [ν]; linarith
  have hz1 : 0 < besselJOrderZero ν 1 := besselJOrderZero_pos hν le_rfl
  have hx0 : 0 < x := hz1.trans hx.1
  have hint := besselJOrderZero_lt_add_one_lt_succ hν (m := 1) le_rfl
  rw [show ν + 1 = (n : ℝ) + 1 / 2 by dsimp [ν]; ring] at hint
  have hx_lt2 : x < besselJOrderZero ν 2 := hx.2.trans hint.2
  have hd_lt : deriv (besselJ ν) (besselJOrderZero ν 1) < 0 :=
    lt_of_le_of_ne
      (deriv_nonpos_of_eq_zero_of_pos_on_Ioo hz1
        (analyticAt_besselJ ν hz1).differentiableAt (besselJ_besselJOrderZero hν le_rfl)
        fun r hr ↦ besselJ_pos_of_lt_besselJOrderZero_one_aux hν hr.1 hr.2)
      (deriv_besselJ_besselJOrderZero_ne_zero hν le_rfl)
  have hslope : Tendsto (slope (besselJ ν) (besselJOrderZero ν 1)) (𝓝[>] (besselJOrderZero ν 1))
      (𝓝 (deriv (besselJ ν) (besselJOrderZero ν 1))) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp
      (analyticAt_besselJ ν hz1).differentiableAt.hasDerivAt).2
  have hneg_ev : ∀ᶠ y in 𝓝[>] (besselJOrderZero ν 1), besselJ ν y < 0 := by
    filter_upwards [self_mem_nhdsWithin, hslope.eventually (gt_mem_nhds hd_lt)] with y
      (hy : besselJOrderZero ν 1 < y) hsy
    rw [slope_def_field, besselJ_besselJOrderZero hν le_rfl, sub_zero] at hsy
    have hmul : besselJ ν y / (y - besselJOrderZero ν 1) * (y - besselJOrderZero ν 1) < 0 :=
      mul_neg_of_neg_of_pos hsy (sub_pos.mpr hy)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hy.ne')] at hmul
  have hIoo : ∀ᶠ y in 𝓝[>] (besselJOrderZero ν 1), y ∈ Ioo (besselJOrderZero ν 1) x :=
    Ioo_mem_nhdsGT hx.1
  obtain ⟨y, hy_Ioo, hy_neg⟩ := (hIoo.and hneg_ev).exists
  have hJ_neg : besselJ ν x < 0 := by
    by_contra! hx_nn
    have hcont : ContinuousOn (besselJ ν) (Icc y x) :=
      (contDiffOn_besselJ ν).continuousOn.mono fun _ ht ↦ (hz1.trans hy_Ioo.1).trans_le ht.1
    obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc hy_Ioo.2.le hcont ⟨hy_neg.le, hx_nn⟩
    have hc_gt : besselJOrderZero ν 1 < c := hy_Ioo.1.trans_le hc.1
    have hle2 : besselJOrderZero ν 2 ≤ c := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, besselJOrderZero_succ]
      exact csInf_le ⟨besselJOrderZero ν 1, fun _ hr ↦ hr.1.le⟩ ⟨hc_gt, hzc⟩
    linarith [hc.2]
  rw [deriv_sphericalBesselFn_of_one_le hn x, sphericalBesselFn_eq_mul_besselJ (n - 1) hx0.le]
  rw [Nat.cast_sub hn, Nat.cast_one, show (n : ℝ) - 1 + 1 / 2 = ν by dsimp [ν]; ring]
  have hpref : 0 < x * (√(π / 2) * x ^ ν) :=
    mul_pos hx0 (mul_pos (sqrt_pos.mpr (div_pos pi_pos zero_lt_two)) (rpow_pos_of_pos hx0 _))
  rw [show x * (√(π / 2) * x ^ ν * besselJ ν x) = (x * (√(π / 2) * x ^ ν)) * besselJ ν x by ring]
  exact mul_neg_of_pos_of_neg hpref hJ_neg

/-- Positivity of `deriv (PaperLib.Real.sphericalBesselFn n)` on `(0, j'_{n + 1 / 2, 1}]` for
every `n : ℕ`. -/
theorem deriv_sphericalBesselFn_pos_of_mem_Ioc (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (besselJDerivOrderZero ((n : ℝ) + 1 / 2) 1)) :
    0 < deriv (sphericalBesselFn n) x := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hν' : -1 < ν := by linarith
  have hx0 : 0 < x := hx.1
  have hev : (fun y ↦ √(π / 2) * (y ^ ν * besselJ ν y)) =ᶠ[𝓝 x] sphericalBesselFn n := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy
    rw [sphericalBesselFn_eq_mul_besselJ n hy.le]; ring
  have hd : HasDerivAt (sphericalBesselFn n)
      (√(π / 2) * (ν * x ^ (ν - 1) * besselJ ν x + x ^ ν * deriv (besselJ ν) x)) x :=
    (((hasDerivAt_rpow_const (Or.inl hx0.ne')).fun_mul
      (hasDerivAt_besselJ ν hx0).differentiableAt.hasDerivAt).const_mul
      (√(π / 2))).congr_of_eventuallyEq hev.symm
  have hJ_pos : 0 < besselJ ν x := besselJ_pos_of_lt_besselJOrderZero_one_aux hν' hx0
    (hx.2.trans_lt (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν))
  have hdJ_nn : 0 ≤ deriv (besselJ ν) x := by
    rcases hx.2.eq_or_lt with heq | hlt
    · rw [heq, deriv_besselJ_besselJDerivOrderZero hν' le_rfl]
    · exact (deriv_besselJ_pos_of_lt_besselJDerivOrderZero_one hν hx0 hlt).le
  rw [hd.deriv]
  have h1 : 0 < ν * x ^ (ν - 1) * besselJ ν x :=
    mul_pos (mul_pos hν (rpow_pos_of_pos hx0 _)) hJ_pos
  have h2 : 0 ≤ x ^ ν * deriv (besselJ ν) x := mul_nonneg (rpow_pos_of_pos hx0 _).le hdJ_nn
  exact mul_pos (sqrt_pos.mpr (div_pos pi_pos zero_lt_two)) (add_pos_of_pos_of_nonneg h1 h2)

/-- Strict monotonicity of `PaperLib.Real.sphericalBesselFn n` on `[0, j'_{n + 1 / 2, 1}]` for
every `n : ℕ`. -/
theorem strictMonoOn_sphericalBesselFn_Icc (n : ℕ) :
    StrictMonoOn (sphericalBesselFn n)
      (Set.Icc 0 (besselJDerivOrderZero ((n : ℝ) + 1 / 2) 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (contDiff_sphericalBesselFn n).continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_sphericalBesselFn_pos_of_mem_Ioc n ⟨hx.1, hx.2.le⟩

/-- For every `n ≥ 1`, `j'_{n + 1 / 2, 1} < j_{n - 1 / 2, 1}`. -/
theorem besselJDerivOrderZero_lt_besselJOrderZero_sub_half {n : ℕ} (hn : 1 ≤ n) :
    besselJDerivOrderZero ((n : ℝ) + 1 / 2) 1 < besselJOrderZero ((n : ℝ) - 1 / 2) 1 := by
  set a := besselJOrderZero ((n : ℝ) - 1 / 2) 1
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hν : -1 < (n : ℝ) - 1 / 2 := by linarith
  have ha_pos : 0 < a := besselJOrderZero_pos hν le_rfl
  have hda : deriv (sphericalBesselFn n) a = 0 :=
    (deriv_sphericalBesselFn_eq_zero_iff_besselJ hn ha_pos).mpr
      (besselJ_besselJOrderZero hν le_rfl)
  by_contra! hle
  have hpos := deriv_sphericalBesselFn_pos_of_mem_Ioc n ⟨ha_pos, hle⟩
  linarith

/-- At `n = 0`, `j'_{1 / 2, 1} < π / 2` (the first positive zero of `f_0' = cos`). -/
theorem besselJDerivOrderZero_half_lt_pi_div_two :
    besselJDerivOrderZero (1 / 2 : ℝ) 1 < _root_.Real.pi / 2 := by
  have hpi2_pos : 0 < _root_.Real.pi / 2 := div_pos _root_.Real.pi_pos zero_lt_two
  by_contra! hle
  have hpos := deriv_sphericalBesselFn_pos_of_mem_Ioc 0
    ⟨hpi2_pos, by simpa using hle⟩
  rw [deriv_sphericalBesselFn_zero, _root_.Real.cos_pi_div_two] at hpos
  exact lt_irrefl 0 hpos

end PaperLib.Real

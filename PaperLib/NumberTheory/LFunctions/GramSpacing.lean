/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Derivative Asymptotics and Gram Point Spacing for the Riemann–Siegel Theta Function

This module extends `PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.Basic`
(`RiemannSiegel.theta`, `PaperLib.RiemannSiegel.hasDerivAt_theta`,
`PaperLib.RiemannSiegel.deriv_theta_eq`, `PaperLib.RiemannSiegel.contDiff_theta`)
with an explicit uniform $O(t^{-2})$ Stirling derivative estimate on $(0, \infty)$ (`5 / t ^ 2`),
proves strict monotonicity of $\theta$ on $[20, \infty)$, constructs the canonical sequence
$\{t_\nu\}_{\nu=1}^\infty$ of Gram points (`RiemannSiegel.gramPoint`) solving
$\theta(t_\nu) = \pi\nu$ on $(20, \infty)$, and proves Titchmarsh's (1934) spacing asymptotic
$t_{\nu+1} - t_\nu = \frac{2\pi}{\ln t_\nu} + \frac{2\pi\ln(2\pi)}{\ln^2 t_\nu} +
O(\ln^{-3} t_\nu)$, all unconditionally under standard Lean axioms.

## Main declarations

- `RiemannSiegel.continuous_deriv_theta`: continuity of `deriv theta` on `ℝ`.
- `RiemannSiegel.abs_deriv_theta_sub_le`: explicit uniform estimate
  $\lvert \theta'(t) - \frac{1}{2}\ln\frac{t}{2\pi} \rvert \le \frac{5}{t^2}$ for $t > 0$.
- `RiemannSiegel.one_fourth_lt_deriv_theta_of_ge`, `RiemannSiegel.strictMonoOn_theta_Ici_twenty`:
  strict monotonicity $\theta'(t) > \frac{1}{4}$ on $[20, \infty)$.
- `RiemannSiegel.gramPoint`: canonical sequence $\{t_\nu\}_{\nu=1}^\infty$ with $t_\nu > 20$ and
  $\theta(t_\nu) = \pi\nu$, with uniqueness, strict monotonicity, and divergence to $+\infty$.
- `RiemannSiegel.gramPoint_succ_sub_isBigO_inv_log_cube` and
  `RiemannSiegel.gramPoint_succ_sub_isEquivalent_div_log`: Titchmarsh's Gram spacing asymptotic
  formula.

## Source correspondence

- E. C. Titchmarsh (1934), *On van der Corput's method and the zeta-function of Riemann (IV)*,
  Quart. J. Math. (Oxford) 5, 98–105, p. 102.

## References

* Jan Moser, *Jacob's ladders and wander from Hardy-Littlewood integral (1918) to the
  $ζ$-Platonic cube form of equivalent of the Fermat-Wiles theorem*, arXiv:2610.37723 (2026)
  (source licensed under CC BY 4.0).
-/

open Asymptotics Complex Filter Real Set Topology

namespace RiemannSiegel

public section

/-! ### 1. Continuity and Explicit Asymptotic Estimate for `deriv RiemannSiegel.theta` -/

/-- Continuity of `deriv theta` on `ℝ`. -/
theorem continuous_deriv_theta : Continuous (deriv theta) :=
  PaperLib.RiemannSiegel.contDiff_theta.continuous_deriv (by simp)

/-- Explicit uniform Stirling derivative bound for `RiemannSiegel.theta`:
for all $t > 0$, $\lvert \theta'(t) - \frac{1}{2}\ln\frac{t}{2\pi} \rvert \le \frac{5}{t^2}$. -/
theorem abs_deriv_theta_sub_le {t : ℝ} (ht : 0 < t) :
    |deriv theta t - (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi))| ≤ 5 / t ^ 2 := by
  let s : ℂ := (1 / 4 : ℂ) + ((t : ℂ) / 2) * I
  have hs_re : s.re = 1 / 4 := by simp [s]
  have hs_im : s.im = t / 2 := by simp [s]
  have harg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hs_re]))
    linarith
  have hdig := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (s := s) (δ := Real.pi / 2) (by positivity) harg
  have hsin : (1 / 2 : ℝ) ≤ 8 * Real.sin (Real.pi / 2 / 2) ^ 3 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    nlinarith [sq_nonneg (Real.sqrt 2)]
  have hs_ge : t / 2 ≤ ‖s‖ := by
    simpa [hs_im, abs_of_pos (half_pos ht)] using Complex.abs_im_le_norm s
  have hs_sq_ge : t ^ 2 / 4 ≤ ‖s‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ t / 2) hs_ge 2
    linarith
  have hdig_re : |(Complex.digamma s - Complex.log s + (2 * s)⁻¹).re| ≤ 8 / t ^ 2 := by
    have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le (half_pos ht) hs_ge
    calc
      |(Complex.digamma s - Complex.log s + (2 * s)⁻¹).re|
          ≤ ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / (8 * Real.sin (Real.pi / 2 / 2) ^ 3 * ‖s‖ ^ 2) := hdig
      _ ≤ 1 / ((1 / 2 : ℝ) * ‖s‖ ^ 2) := by gcongr
      _ = 2 / ‖s‖ ^ 2 := by ring
      _ ≤ 2 / (t ^ 2 / 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_sq_ge
      _ = 8 / t ^ 2 := by ring
  have hlog_re : (Complex.log s).re = Real.log ‖s‖ := Complex.log_re s
  have hlog_norm_err : |Real.log ‖s‖ - Real.log (t / 2)| ≤ 1 / (8 * t ^ 2) := by
    have hsq : ‖s‖ ^ 2 = (t / 2) ^ 2 * (1 + 1 / (4 * t ^ 2)) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]
      field_simp [ht.ne']
      ring
    have hdiff : Real.log ‖s‖ - Real.log (t / 2) = (1 / 2) * Real.log (1 + 1 / (4 * t ^ 2)) := by
      have h1 : Real.log (‖s‖ ^ 2) = 2 * Real.log ‖s‖ := by rw [Real.log_pow]; norm_num
      have h2 : Real.log ((t / 2) ^ 2 * (1 + 1 / (4 * t ^ 2))) =
          2 * Real.log (t / 2) + Real.log (1 + 1 / (4 * t ^ 2)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        norm_num
      rw [hsq] at h1
      linarith
    have hlog_nn : 0 ≤ Real.log (1 + 1 / (4 * t ^ 2)) :=
      Real.log_nonneg (by linarith [show 0 ≤ 1 / (4 * t ^ 2) by positivity])
    have hlog_le : Real.log (1 + 1 / (4 * t ^ 2)) ≤ 1 / (4 * t ^ 2) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (4 * t ^ 2) by positivity)]
    have hmul_eq : (1 / 2 : ℝ) * (1 / (4 * t ^ 2)) = 1 / (8 * t ^ 2) := by ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    linarith
  have hinv_re_err : |((2 * s)⁻¹).re| ≤ 1 / (2 * t ^ 2) := by
    have hre : (2 * s).re = 1 / 2 := by simp [s]; norm_num
    have him : (2 * s).im = t := by simp [s]; ring
    have hns : Complex.normSq (2 * s) = 1 / 4 + t ^ 2 := by
      rw [Complex.normSq_apply, hre, him]
      ring
    rw [Complex.inv_re, hre, hns, abs_of_nonneg (by positivity)]
    have hden : 0 < t ^ 2 := by positivity
    calc
      (1 / 2 : ℝ) / (1 / 4 + t ^ 2) ≤ (1 / 2 : ℝ) / t ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) hden (by linarith)
      _ = 1 / (2 * t ^ 2) := by ring
  have hlog_pi : Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
    rw [Real.log_div ht.ne' (by positivity), Real.log_mul two_ne_zero Real.pi_pos.ne',
      Real.log_div ht.ne' two_ne_zero]
    ring
  have hdecomp : deriv theta t - (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) =
      (1 / 2 : ℝ) * ((Complex.digamma s - Complex.log s + (2 * s)⁻¹).re +
        (Real.log ‖s‖ - Real.log (t / 2)) - ((2 * s)⁻¹).re) := by
    have hs_eq : (1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I = s := by
      simp only [s]
      push_cast
      ring
    rw [PaperLib.RiemannSiegel.deriv_theta_eq t, hs_eq, hlog_pi]
    have hcre : (Complex.digamma s - Complex.log s + (2 * s)⁻¹).re =
        (Complex.digamma s).re - Real.log ‖s‖ + ((2 * s)⁻¹).re := by
      simp [hlog_re]
    rw [hcre]
    simp only [s]
    ring
  rw [hdecomp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    (1 / 2 : ℝ) * |(Complex.digamma s - Complex.log s + (2 * s)⁻¹).re +
        (Real.log ‖s‖ - Real.log (t / 2)) - ((2 * s)⁻¹).re|
        ≤ (1 / 2 : ℝ) * (|(Complex.digamma s - Complex.log s + (2 * s)⁻¹).re| +
            |Real.log ‖s‖ - Real.log (t / 2)| + |((2 * s)⁻¹).re|) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (1 / 2 : ℝ) * (8 / t ^ 2 + 1 / (8 * t ^ 2) + 1 / (2 * t ^ 2)) := by
          gcongr
    _ = 69 / (16 * t ^ 2) := by ring
    _ ≤ 5 / t ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos ht]

/-- Uniform positivity of $\theta'(t)$ for $t \ge 20$: $\frac{1}{4} < \theta'(t)$. -/
theorem one_fourth_lt_deriv_theta_of_ge {t : ℝ} (ht : 20 ≤ t) :
    1 / 4 < deriv theta t := by
  have ht_pos : 0 < t := by linarith
  have hbd := (abs_le.mp (abs_deriv_theta_sub_le ht_pos)).1
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hexp : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hmul_lt : Real.exp 1 * (2 * Real.pi) < 20 := by
    have h1 : Real.exp 1 * (2 * Real.pi) < 2.72 * (2 * 3.15) :=
      mul_lt_mul'' hexp (by linarith) (Real.exp_pos 1).le (by positivity)
    linarith
  have hratio : Real.exp 1 < t / (2 * Real.pi) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hlog_gt1 : 1 < Real.log (t / (2 * Real.pi)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hratio
  have hsq : 400 ≤ t ^ 2 := by nlinarith
  have h5_le : 5 / t ^ 2 ≤ 1 / 80 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- Strict monotonicity of `RiemannSiegel.theta` on $[20, \infty)$. -/
theorem strictMonoOn_theta_Ici_twenty : StrictMonoOn theta (Set.Ici 20) :=
  strictMonoOn_of_deriv_pos (convex_Ici 20) continuous_theta.continuousOn
    fun _ hx ↦ by linarith [one_fourth_lt_deriv_theta_of_ge (mem_Ici.mp (interior_subset hx))]

/-- Upper bound $\theta(20) < \pi$ separating index $\nu \ge 1$ from $[0, 20]$. -/
theorem theta_twenty_lt_pi : theta 20 < Real.pi := by
  have hbd := (abs_le.mp (abs_theta_sub_asymp_le (t := 20) (by norm_num))).2
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hexp_gt : 2.71 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have harg_le : 20 / (2 * Real.pi * Real.exp 1) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlog_le : Real.log (20 / (2 * Real.pi * Real.exp 1)) ≤ 1 / 4 := by
    have h1 := Real.log_le_sub_one_of_pos
      (show 0 < 20 / (2 * Real.pi * Real.exp 1) by positivity)
    linarith
  linarith

/-! ### 2. Canonical Gram Point Sequence $\{t_\nu\}_{\nu=1}^\infty$ -/

/-- Existence and uniqueness of the $\nu$-th Gram point $t_\nu > 20$ solving
$\theta(t_\nu) = \pi\nu$ for every $\nu \ge 1$. -/
theorem existsUnique_gramPoint {ν : ℕ} (hν : 1 ≤ ν) :
    ∃! t : ℝ, 20 < t ∧ IsGramPoint ν t := by
  have hν_ge : Real.pi ≤ (ν : ℝ) * Real.pi := by
    have h1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    nlinarith [Real.pi_pos]
  have h20 : theta 20 < (ν : ℝ) * Real.pi := lt_of_lt_of_le theta_twenty_lt_pi hν_ge
  obtain ⟨B, hB⟩ :=
    eventually_atTop.mp (tendsto_theta_atTop.eventually_ge_atTop ((ν : ℝ) * Real.pi))
  let M : ℝ := max 21 B
  have hM_ge20 : 20 ≤ M := by linarith [le_max_left (21 : ℝ) B]
  have hM_geB : B ≤ M := le_max_right _ _
  have hθM : (ν : ℝ) * Real.pi ≤ theta M := hB M hM_geB
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hM_ge20 continuous_theta.continuousOn
    ⟨h20.le, hθM⟩
  have ht_gt : 20 < t := lt_of_le_of_ne ht_mem.1 fun heq ↦ by
    rw [← heq] at ht_eq
    linarith
  refine ⟨t, ⟨ht_gt, (isGramPoint_iff _ _).mpr ht_eq⟩, ?_⟩
  rintro u ⟨hu_gt, hu_gram⟩
  rw [isGramPoint_iff] at hu_gram
  exact strictMonoOn_theta_Ici_twenty.injOn hu_gt.le ht_gt.le (hu_gram.trans ht_eq.symm)

/-- The canonical $\nu$-th Gram point $t_\nu$ ($\nu \ge 1$) satisfying $t_\nu > 20$ and
$\theta(t_\nu) = \pi \nu$ (with default `0` for $\nu = 0$). -/
noncomputable def gramPoint (ν : ℕ) : ℝ :=
  if h : 1 ≤ ν then Classical.choose (existsUnique_gramPoint h).exists else 0

/-- Default value `gramPoint 0 = 0`. -/
@[simp]
theorem gramPoint_zero : gramPoint 0 = 0 := by
  simp [gramPoint]

/-- Every $\nu$-th Gram point ($\nu \ge 1$) satisfies $20 < t_\nu$. -/
theorem twenty_lt_gramPoint {ν : ℕ} (hν : 1 ≤ ν) : 20 < gramPoint ν := by
  have heq : gramPoint ν = Classical.choose (existsUnique_gramPoint hν).exists := by
    simp [gramPoint, hν]
  rw [heq]
  exact (Classical.choose_spec (existsUnique_gramPoint hν).exists).1

/-- Every $\nu$-th Gram point ($\nu \ge 1$) satisfies `IsGramPoint ν (gramPoint ν)`. -/
theorem isGramPoint_gramPoint {ν : ℕ} (hν : 1 ≤ ν) : IsGramPoint ν (gramPoint ν) := by
  have heq : gramPoint ν = Classical.choose (existsUnique_gramPoint hν).exists := by
    simp [gramPoint, hν]
  rw [heq]
  exact (Classical.choose_spec (existsUnique_gramPoint hν).exists).2

/-- Explicit value $\theta(t_\nu) = \nu \pi$ for every $\nu \ge 1$. -/
theorem theta_gramPoint {ν : ℕ} (hν : 1 ≤ ν) : theta (gramPoint ν) = (ν : ℝ) * Real.pi :=
  (isGramPoint_iff _ _).mp (isGramPoint_gramPoint hν)

/-- Uniqueness characterization: any $t \ge 20$ satisfying $\theta(t) = \nu \pi$ for $\nu \ge 1$
equals `gramPoint ν`. -/
theorem gramPoint_eq_of_eq {ν : ℕ} (hν : 1 ≤ ν) {t : ℝ} (ht : 20 ≤ t)
    (heq : theta t = (ν : ℝ) * Real.pi) :
    gramPoint ν = t :=
  strictMonoOn_theta_Ici_twenty.injOn (twenty_lt_gramPoint hν).le ht
    ((theta_gramPoint hν).trans heq.symm)

/-- Strict monotonicity of `gramPoint` on $[1, \infty)$. -/
theorem strictMonoOn_gramPoint : StrictMonoOn gramPoint (Set.Ici 1) := by
  intro a ha b hb hab
  have ha_ge : 20 ≤ gramPoint a := (twenty_lt_gramPoint ha).le
  have hb_ge : 20 ≤ gramPoint b := (twenty_lt_gramPoint hb).le
  have hθ : theta (gramPoint a) < theta (gramPoint b) := by
    rw [theta_gramPoint ha, theta_gramPoint hb]
    have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    exact mul_lt_mul_of_pos_right hab_r Real.pi_pos
  exact (strictMonoOn_theta_Ici_twenty.lt_iff_lt ha_ge hb_ge).mp hθ

/-- Divergence $t_\nu \to +\infty$ as $\nu \to \infty$. -/
theorem tendsto_gramPoint_atTop : Tendsto gramPoint atTop atTop := by
  refine (1 : DirichletCharacter ℂ 1).tendsto_atTop_of_isGramPoint
    (m := fun ν : ℕ ↦ (ν : ℤ)) ?_ ?_
  · exact tendsto_natCast_atTop_atTop
  · filter_upwards [eventually_ge_atTop 1] with ν hν
    exact (DirichletCharacter.isGramPoint_modOne_iff 1 ν (gramPoint ν)).mpr
      (isGramPoint_gramPoint hν)

/-- Interval localization of Gram points for every $T \ge 36$: setting
$\nu_0 = \lfloor \theta(T) / \pi \rfloor$, we have $1 \le \nu_0$ and
$t_{\nu_0} \le T < t_{\nu_0 + 1}$. -/
theorem gramPoint_floor_theta_interval {T : ℝ} (hT : 36 ≤ T) :
    1 ≤ ⌊theta T / Real.pi⌋₊ ∧
      gramPoint ⌊theta T / Real.pi⌋₊ ≤ T ∧
      T < gramPoint (⌊theta T / Real.pi⌋₊ + 1) := by
  have hT_pos : 0 < T := by linarith
  have h20 : 20 ≤ T := by linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hmul_le : 2 * (2 * Real.pi * Real.exp 1) ≤ 36 := by
    have h1 : 2 * (2 * Real.pi * Real.exp 1) < 2 * (2 * 3.15 * 2.72) := by
      gcongr
    linarith
  have hratio_ge : 2 ≤ T / (2 * Real.pi * Real.exp 1) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_ge : 1 / 2 ≤ Real.log (T / (2 * Real.pi * Real.exp 1)) :=
    hlog2.trans (Real.log_le_log (by norm_num) hratio_ge)
  have hst := (abs_le.mp (abs_theta_sub_asymp_le hT_pos)).1
  have h5_le : 5 / T ≤ 5 / 36 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT
  have htheta_ge_pi : Real.pi ≤ theta T := by
    have hmul : (T / 2) * (1 / 2 : ℝ) ≤ (T / 2) * Real.log (T / (2 * Real.pi * Real.exp 1)) :=
      mul_le_mul_of_nonneg_left hlog_ge (by linarith)
    nlinarith
  have hdiv_ge1 : 1 ≤ theta T / Real.pi := (one_le_div Real.pi_pos).mpr htheta_ge_pi
  have hν0 : 1 ≤ ⌊theta T / Real.pi⌋₊ := Nat.le_floor (by simpa using hdiv_ge1)
  have hν0_le : ((⌊theta T / Real.pi⌋₊ : ℕ) : ℝ) * Real.pi ≤ theta T := by
    have h1 := Nat.floor_le (by linarith : 0 ≤ theta T / Real.pi)
    exact (le_div_iff₀ Real.pi_pos).mp h1
  have htheta_lt : theta T < ((⌊theta T / Real.pi⌋₊ + 1 : ℕ) : ℝ) * Real.pi := by
    have h1 := Nat.lt_floor_add_one (theta T / Real.pi)
    rw [← Nat.cast_one, ← Nat.cast_add] at h1
    exact (div_lt_iff₀ Real.pi_pos).mp h1
  have h20_g0 : 20 ≤ gramPoint ⌊theta T / Real.pi⌋₊ := (twenty_lt_gramPoint hν0).le
  have h20_g1 : 20 ≤ gramPoint (⌊theta T / Real.pi⌋₊ + 1) :=
    (twenty_lt_gramPoint (by omega)).le
  refine ⟨hν0, ?_, ?_⟩
  · have h_le_θ : theta (gramPoint ⌊theta T / Real.pi⌋₊) ≤ theta T := by
      rw [theta_gramPoint hν0]
      exact hν0_le
    exact (strictMonoOn_theta_Ici_twenty.le_iff_le h20_g0 h20).mp h_le_θ
  · have h_lt_θ : theta T < theta (gramPoint (⌊theta T / Real.pi⌋₊ + 1)) := by
      rw [theta_gramPoint (by omega)]
      exact htheta_lt
    exact (strictMonoOn_theta_Ici_twenty.lt_iff_lt h20 h20_g1).mp h_lt_θ

/-! ### 3. Titchmarsh's (1934) Gram Spacing Asymptotic Formula -/

/-- **Titchmarsh's Gram spacing asymptotic**:
$t_{\nu+1} - t_\nu = \frac{2\pi}{\ln t_\nu} + \frac{2\pi\ln(2\pi)}{\ln^2 t_\nu} +
O\!\left(\frac{1}{\ln^3 t_\nu}\right)$ as $\nu \to \infty$.

Proved unconditionally under standard Lean axioms by applying the Mean Value Theorem to
$\theta(t_{\nu+1}) - \theta(t_\nu) = \pi$ together with `abs_deriv_theta_sub_le`. -/
theorem gramPoint_succ_sub_isBigO_inv_log_cube :
    (fun ν : ℕ ↦
      (gramPoint (ν + 1) - gramPoint ν) -
        (2 * Real.pi / Real.log (gramPoint ν) +
          2 * Real.pi * Real.log (2 * Real.pi) / Real.log (gramPoint ν) ^ 2)) =O[atTop]
      fun ν : ℕ ↦ 1 / Real.log (gramPoint ν) ^ 3 := by
  have ht_tend := tendsto_gramPoint_atTop
  have hlog_tend : Tendsto (fun ν : ℕ ↦ Real.log (gramPoint ν)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_tend
  have hlog_gt_4pi : ∀ᶠ ν : ℕ in atTop, 4 * Real.log (2 * Real.pi) + 4 ≤ Real.log (gramPoint ν) :=
    hlog_tend.eventually_ge_atTop (4 * Real.log (2 * Real.pi) + 4)
  have ht_ge_100 : ∀ᶠ ν : ℕ in atTop, 100 ≤ gramPoint ν :=
    ht_tend.eventually_ge_atTop 100
  have hlog_pos_2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  rw [isBigO_iff]
  let C : ℝ := 8 * Real.pi * Real.log (2 * Real.pi) ^ 2 + 80 * Real.pi ^ 2 + 40 * Real.pi
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ht_ge_100, hlog_gt_4pi] with ν hν ht100 hlog_big
  let t : ℝ := gramPoint ν
  let u : ℝ := gramPoint (ν + 1)
  have htu : t < u := strictMonoOn_gramPoint hν (by omega : 1 ≤ ν + 1) (Nat.lt_succ_self ν)
  have ht20 : 20 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have hlog_ge4 : 4 ≤ Real.log t := by linarith
  have hlog_pos : 0 < Real.log t := by linarith
  have hmvt : ∃ ξ ∈ Set.Ioo t u, deriv theta ξ * (u - t) = Real.pi := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope theta (deriv theta) htu
      continuous_theta.continuousOn fun x _ ↦
        (PaperLib.RiemannSiegel.hasDerivAt_theta x).differentiableAt.hasDerivAt
    refine ⟨ξ, hξ, ?_⟩
    have hθ_diff : theta u - theta t = Real.pi := by
      dsimp only [u, t]
      rw [theta_gramPoint (by omega), theta_gramPoint hν, Nat.cast_add, Nat.cast_one]
      ring
    have hne : u - t ≠ 0 := sub_ne_zero.mpr htu.ne'
    rw [hslope, hθ_diff]
    field_simp [hne]
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmvt
  have hξ_ge_t : t ≤ ξ := hξ_mem.1.le
  have hξ_ge20 : 20 ≤ ξ := ht20.trans hξ_ge_t
  have hξ_pos : 0 < ξ := ht_pos.trans_le hξ_ge_t
  have hderiv_ge : 1 / 4 < deriv theta ξ := one_fourth_lt_deriv_theta_of_ge hξ_ge20
  have hut_le : u - t ≤ 4 * Real.pi := by nlinarith
  have hξ_sub_le : ξ - t ≤ 4 * Real.pi := by linarith [hξ_mem.2]
  have hlog_diff : |Real.log (ξ / (2 * Real.pi)) - Real.log (t / (2 * Real.pi))| ≤
      4 * Real.pi / t := by
    have hdiv : Real.log (ξ / (2 * Real.pi)) - Real.log (t / (2 * Real.pi)) =
        Real.log (ξ / t) := by
      rw [Real.log_div hξ_pos.ne' (by positivity), Real.log_div ht_pos.ne' (by positivity),
        Real.log_div hξ_pos.ne' ht_pos.ne']
      ring
    have hlog_nn : 0 ≤ Real.log (ξ / t) := Real.log_nonneg ((one_le_div ht_pos).mpr hξ_ge_t)
    have hlog_le : Real.log (ξ / t) ≤ (ξ - t) / t := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hξ_pos ht_pos)
      rw [div_sub_one ht_pos.ne'] at h1
      exact h1
    rw [hdiv, abs_of_nonneg hlog_nn]
    exact hlog_le.trans (div_le_div_of_nonneg_right hξ_sub_le ht_pos.le)
  let e : ℝ := deriv theta ξ - (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi))
  have he_bound : |e| ≤ (5 + 2 * Real.pi) / t := by
    have h1 := abs_deriv_theta_sub_le hξ_pos
    have h5 : 5 / ξ ^ 2 ≤ 5 / t := by
      have hsq : t ≤ ξ ^ 2 := by nlinarith [ht100, hξ_ge_t]
      exact div_le_div_of_nonneg_left (by norm_num) ht_pos hsq
    have hhalf_eq : (1 / 2 : ℝ) * (4 * Real.pi / t) = 2 * Real.pi / t := by ring
    calc
      |e| ≤ |deriv theta ξ - (1 / 2 : ℝ) * Real.log (ξ / (2 * Real.pi))| +
            (1 / 2 : ℝ) * |Real.log (ξ / (2 * Real.pi)) - Real.log (t / (2 * Real.pi))| := by
          have hid : e = (deriv theta ξ - (1 / 2 : ℝ) * Real.log (ξ / (2 * Real.pi))) +
              (1 / 2 : ℝ) * (Real.log (ξ / (2 * Real.pi)) - Real.log (t / (2 * Real.pi))) := by
            dsimp only [e]; ring
          rw [hid]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 5 / ξ ^ 2 + (1 / 2 : ℝ) * (4 * Real.pi / t) := by
          linarith [h1, hlog_diff]
      _ ≤ 5 / t + 2 * Real.pi / t := by linarith
      _ = (5 + 2 * Real.pi) / t := by ring
  let η : ℝ := (Real.log (2 * Real.pi) - 2 * e) / Real.log t
  have hderiv_id : deriv theta ξ = ((1 / 2 : ℝ) * Real.log t) * (1 - η) := by
    have hsplit : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
      Real.log_div ht_pos.ne' (by positivity)
    have hne : Real.log t ≠ 0 := hlog_pos.ne'
    dsimp only [η, e]
    rw [hsplit]
    field_simp [hne]
    ring
  have h_abs_e_le : |2 * e| ≤ 1 := by
    have hpi4 : 2 * (5 + 2 * Real.pi) ≤ 100 := by linarith [Real.pi_lt_d2]
    rw [abs_mul, abs_two]
    calc
      2 * |e| ≤ 2 * ((5 + 2 * Real.pi) / t) := by linarith [he_bound]
      _ = 2 * (5 + 2 * Real.pi) / t := by ring
      _ ≤ 100 / 100 := div_le_div₀ (by positivity) hpi4 (by norm_num) ht100
      _ = 1 := by norm_num
  have hη_abs : |η| ≤ (Real.log (2 * Real.pi) + 1) / Real.log t := by
    dsimp only [η]
    rw [abs_div, abs_of_pos hlog_pos]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    calc
      |Real.log (2 * Real.pi) - 2 * e| ≤ |Real.log (2 * Real.pi)| + |2 * e| := abs_sub _ _
      _ = Real.log (2 * Real.pi) + |2 * e| := by rw [abs_of_nonneg hlog_pos_2pi]
      _ ≤ Real.log (2 * Real.pi) + 1 := add_le_add_right h_abs_e_le _
  have hη_half : |η| ≤ 1 / 2 := by
    refine hη_abs.trans ?_
    rw [div_le_iff₀ hlog_pos]
    linarith [hlog_big]
  have h1mη_ge : 1 / 2 ≤ 1 - η := by linarith [(abs_le.mp hη_half).2]
  have h1mη_ne : 1 - η ≠ 0 := by linarith
  have hut_eq : u - t = (2 * Real.pi / Real.log t) * (1 / (1 - η)) := by
    have hd_ne : deriv theta ξ ≠ 0 := (by linarith : 0 < deriv theta ξ).ne'
    have h1 : u - t = Real.pi / deriv theta ξ := by
      rw [← hξ_eq]
      field_simp [hd_ne]
    rw [h1, hderiv_id]
    field_simp [hlog_pos.ne', h1mη_ne]
  have hrem_id : (u - t) - (2 * Real.pi / Real.log t +
      2 * Real.pi * Real.log (2 * Real.pi) / Real.log t ^ 2) =
      (2 * Real.pi / Real.log t) * (η ^ 2 / (1 - η)) -
        4 * Real.pi * e / Real.log t ^ 2 := by
    have hrec : 1 / (1 - η) - (1 + η) = η ^ 2 / (1 - η) := by
      field_simp [h1mη_ne]
      ring
    have hsplit_main :
        (2 * Real.pi / Real.log t) * (1 + η) -
          (2 * Real.pi / Real.log t + 2 * Real.pi * Real.log (2 * Real.pi) / Real.log t ^ 2) =
          -(4 * Real.pi * e / Real.log t ^ 2) := by
      dsimp only [η]
      field_simp [hlog_pos.ne']
      ring
    rw [hut_eq]
    linear_combination (2 * Real.pi / Real.log t) * hrec + hsplit_main
  have hterm1 : |(2 * Real.pi / Real.log t) * (η ^ 2 / (1 - η))| ≤
      (4 * Real.pi * (Real.log (2 * Real.pi) + 1) ^ 2) / Real.log t ^ 3 := by
    have hη_sq : η ^ 2 ≤ ((Real.log (2 * Real.pi) + 1) / Real.log t) ^ 2 := by
      rw [← sq_abs η]
      exact pow_le_pow_left₀ (abs_nonneg η) hη_abs 2
    have hden_le : η ^ 2 / (1 - η) ≤ 2 * ((Real.log (2 * Real.pi) + 1) / Real.log t) ^ 2 := by
      calc
        η ^ 2 / (1 - η) ≤ η ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num) h1mη_ge
        _ = 2 * η ^ 2 := by ring
        _ ≤ 2 * ((Real.log (2 * Real.pi) + 1) / Real.log t) ^ 2 := by linarith
    rw [abs_mul, abs_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos hlog_pos, abs_of_nonneg (sq_nonneg η), abs_of_pos (by linarith : 0 < 1 - η)]
    calc
      (2 * Real.pi / Real.log t) * (η ^ 2 / (1 - η))
          ≤ (2 * Real.pi / Real.log t) *
              (2 * ((Real.log (2 * Real.pi) + 1) / Real.log t) ^ 2) := by
            gcongr
      _ = (4 * Real.pi * (Real.log (2 * Real.pi) + 1) ^ 2) / Real.log t ^ 3 := by ring
  have hlog_le_t : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hterm2 : |4 * Real.pi * e / Real.log t ^ 2| ≤
      (4 * Real.pi * (5 + 2 * Real.pi)) / Real.log t ^ 3 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_of_pos (sq_pos_of_pos hlog_pos)]
    calc
      4 * Real.pi * |e| / Real.log t ^ 2
          ≤ 4 * Real.pi * ((5 + 2 * Real.pi) / t) / Real.log t ^ 2 := by gcongr
      _ = 4 * Real.pi * (5 + 2 * Real.pi) / (t * Real.log t ^ 2) := by ring
      _ ≤ 4 * Real.pi * (5 + 2 * Real.pi) / (Real.log t * Real.log t ^ 2) := by
          gcongr
      _ = (4 * Real.pi * (5 + 2 * Real.pi)) / Real.log t ^ 3 := by ring
  have hconst_le : 4 * Real.pi * (Real.log (2 * Real.pi) + 1) ^ 2 +
      4 * Real.pi * (5 + 2 * Real.pi) ≤ C := by
    have h1 : (Real.log (2 * Real.pi) + 1) ^ 2 ≤ 2 * Real.log (2 * Real.pi) ^ 2 + 2 := by
      nlinarith [sq_nonneg (Real.log (2 * Real.pi) - 1)]
    have h2 : 4 * Real.pi * (Real.log (2 * Real.pi) + 1) ^ 2 ≤
        8 * Real.pi * Real.log (2 * Real.pi) ^ 2 + 8 * Real.pi := by
      nlinarith [Real.pi_pos]
    have _h3 : 4 * Real.pi * (5 + 2 * Real.pi) = 20 * Real.pi + 8 * Real.pi ^ 2 := by ring
    dsimp only [C]
    nlinarith [Real.pi_gt_three]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.log t ^ 3)]
  dsimp only [t, u] at hrem_id hterm1 hterm2
  rw [hrem_id]
  calc
    |(2 * Real.pi / Real.log (gramPoint ν)) * (η ^ 2 / (1 - η)) -
        4 * Real.pi * e / Real.log (gramPoint ν) ^ 2|
        ≤ |(2 * Real.pi / Real.log (gramPoint ν)) * (η ^ 2 / (1 - η))| +
            |4 * Real.pi * e / Real.log (gramPoint ν) ^ 2| := abs_sub _ _
    _ ≤ (4 * Real.pi * (Real.log (2 * Real.pi) + 1) ^ 2) / Real.log (gramPoint ν) ^ 3 +
          (4 * Real.pi * (5 + 2 * Real.pi)) / Real.log (gramPoint ν) ^ 3 :=
        add_le_add hterm1 hterm2
    _ = (4 * Real.pi * (Real.log (2 * Real.pi) + 1) ^ 2 +
          4 * Real.pi * (5 + 2 * Real.pi)) / Real.log (gramPoint ν) ^ 3 := by ring
    _ ≤ C / Real.log (gramPoint ν) ^ 3 :=
        div_le_div_of_nonneg_right hconst_le (pow_nonneg hlog_pos.le 3)
    _ = C * (1 / Real.log (gramPoint ν) ^ 3) := by ring

/-- First-order asymptotic spacing of Gram points:
$t_{\nu+1} - t_\nu \sim \frac{2\pi}{\ln t_\nu}$ as $\nu \to \infty$. -/
theorem gramPoint_succ_sub_isEquivalent_div_log :
    (fun ν : ℕ ↦ gramPoint (ν + 1) - gramPoint ν) ~[atTop]
      fun ν : ℕ ↦ 2 * Real.pi / Real.log (gramPoint ν) := by
  have hlog : Tendsto (fun ν : ℕ ↦ Real.log (gramPoint ν)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_gramPoint_atTop
  have h2 : (fun ν : ℕ ↦ 2 * Real.pi * Real.log (2 * Real.pi) / Real.log (gramPoint ν) ^ 2)
      =o[atTop] fun ν : ℕ ↦ 2 * Real.pi / Real.log (gramPoint ν) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [hlog.eventually_gt_atTop 0] with ν hν h0
      exact absurd h0 (div_ne_zero (by positivity) hν.ne')
    · have hinv : Tendsto (fun ν : ℕ ↦ Real.log (2 * Real.pi) / Real.log (gramPoint ν))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      refine hinv.congr' ?_
      filter_upwards [hlog.eventually_gt_atTop 0] with ν hν
      field_simp [Real.pi_pos.ne', hν.ne']
  have h3 : (fun ν : ℕ ↦ 1 / Real.log (gramPoint ν) ^ 3) =o[atTop]
      fun ν : ℕ ↦ 2 * Real.pi / Real.log (gramPoint ν) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [hlog.eventually_gt_atTop 0] with ν hν h0
      exact absurd h0 (div_ne_zero (by positivity) hν.ne')
    · have hinv : Tendsto (fun ν : ℕ ↦ (2 * Real.pi)⁻¹ / Real.log (gramPoint ν) ^ 2)
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog)
      refine hinv.congr' ?_
      filter_upwards [hlog.eventually_gt_atTop 0] with ν hν
      field_simp [Real.pi_pos.ne', hν.ne']
  have hrem := (gramPoint_succ_sub_isBigO_inv_log_cube.trans_isLittleO h3).add h2
  rw [Asymptotics.IsEquivalent]
  refine hrem.congr' (Eventually.of_forall fun ν ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  ring

end

end RiemannSiegel

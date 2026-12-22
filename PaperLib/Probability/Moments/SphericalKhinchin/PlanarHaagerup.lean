/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RadonTransform.BesselZero

import PaperLib.Probability.Moments.SphericalKhinchin.PlanarBessel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Planar Haagerup--Nazarov--Podkorytov Coordinate Functional

This module defines the planar Haagerup--Nazarov--Podkorytov coordinate functional
$\Phi(s) = s \int_0^\infty (1 - |J_0(u)|^{1 / s^2}) / u^2\,\mathrm{d}u$, establishes the
generalized Gaussian cosine-difference identity
$\int_0^\infty (1 - e^{-a u^2}) / u^2\,\mathrm{d}u = \sqrt{\pi a}$ for all $a \ge 0$ and its
specialization $s \int_0^\infty (1 - e^{-u^2 / (4 s^2)}) / u^2\,\mathrm{d}u = \sqrt{\pi} / 2$
at $a = 1 / (4 s^2)$ for $s > 0$, proves integrability of the Bessel integrand for all $s > 0$,
and establishes the sharp lower bound $\sqrt{\pi} / 2 \le \Phi(s)$ on $(0, 1 / \sqrt{2}]$ under
standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.planarHaagerupFun`: the planar Haagerup--Nazarov--Podkorytov
  coordinate functional $\Phi(s) = s \int_0^\infty (1 - |J_0(u)|^{1 / s^2}) / u^2\,\mathrm{d}u$.

## Main results

* `PaperLib.ProbabilityTheory.planarHaagerupFun_def`,
  `PaperLib.ProbabilityTheory.planarHaagerupFun_zero`,
  `PaperLib.ProbabilityTheory.planarHaagerupFun_neg`: unfolding formula and odd parity of $\Phi$.
* `PaperLib.ProbabilityTheory.integrableOn_one_sub_exp_neg_mul_sq`,
  `PaperLib.ProbabilityTheory.integral_Ioi_one_sub_exp_neg_mul_sq`: integrability and exact
  evaluation $\int_0^\infty (1 - e^{-a u^2}) / u^2\,\mathrm{d}u = \sqrt{\pi a}$ for $a \ge 0$.
* `PaperLib.ProbabilityTheory.integrableOn_one_sub_exp_neg_div_sq`,
  `PaperLib.ProbabilityTheory.integral_Ioi_one_sub_exp_neg_div_sq`: specialization at
  $a = 1 / (4 s^2)$ giving $s \int_0^\infty (1 - e^{-u^2 / (4 s^2)}) / u^2\,\mathrm{d}u =
  \sqrt{\pi} / 2$ for $s > 0$.
* `PaperLib.ProbabilityTheory.integrableOn_one_sub_abs_besselJ_zero_rpow_div_sq`: integrability of
  $u \mapsto (1 - |J_0(u)|^{1 / s^2}) / u^2$ on $(0, \infty)$ for $s > 0$.
* `PaperLib.ProbabilityTheory.sqrt_pi_div_two_le_planarHaagerupFun`: sharp lower bound
  $\sqrt{\pi} / 2 \le \Phi(s)$ for all $0 < s \le 1 / \sqrt{2}$.

## References

* Uffe Haagerup, *The best constants in the Khintchine inequality*, Studia Mathematica 70 (1981),
  no. 3, 231--283, `DOI: 10.4064/sm-70-3-231-283`.
* Fedor L. Nazarov and Anatoliy N. Podkorytov, *Ball, Haagerup, and Distribution Functions*, in
  *Complex Analysis, Operators, and Related Topics*, Operator Theory: Advances and Applications,
  vol. 113, Birkhäuser, 2000, pp. 247--267, `DOI: 10.1007/978-3-0348-8378-8_21`.
* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Definition and Basic Properties -/

/-- The **planar Haagerup--Nazarov--Podkorytov coordinate functional**
$\Phi(s) = s \int_0^\infty (1 - |J_0(u)|^{1 / s^2}) / u^2\,\mathrm{d}u$. -/
def planarHaagerupFun (s : ℝ) : ℝ :=
  s * ∫ u in Ioi (0 : ℝ), (1 - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2

/-- Unfolding formula for `planarHaagerupFun`. -/
theorem planarHaagerupFun_def (s : ℝ) :
    planarHaagerupFun s =
      s * ∫ u in Ioi (0 : ℝ), (1 - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2 := by
  rw [planarHaagerupFun]

/-- Value of `planarHaagerupFun` at `0`. -/
@[simp, grind =]
theorem planarHaagerupFun_zero : planarHaagerupFun 0 = 0 := by
  rw [planarHaagerupFun_def, zero_mul]

/-- Odd parity of `planarHaagerupFun`. -/
@[simp, grind =]
theorem planarHaagerupFun_neg (s : ℝ) : planarHaagerupFun (-s) = -planarHaagerupFun s := by
  simp only [planarHaagerupFun_def, neg_sq, neg_mul]

/-! ### 2. Gaussian Cosine-Difference Integral -/

private lemma one_sub_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) := by
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]

private lemma one_sub_exp_neg_le (t : ℝ) : 1 - Real.exp (-t) ≤ t := by
  linarith [Real.add_one_le_exp (-t)]

/-- For every $a \ge 0$, $u \mapsto (1 - \exp(-a u^2)) / u^2$ is integrable on $(0, \infty)$. -/
theorem integrableOn_one_sub_exp_neg_mul_sq {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-a * u ^ 2)) / u ^ 2) (Ioi 0) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, zero_div, integrableOn_zero]
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (1 - Real.exp (-a * u ^ 2)) / u ^ 2) (volume.restrict (Ioi 0)) :=
    ((measurable_const.sub (Real.continuous_exp.measurable.comp
      ((measurable_id.pow_const 2).const_mul (-a)))).div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  have hIoc : IntegrableOn
      (fun u : ℝ ↦ (1 - Real.exp (-a * u ^ 2)) / u ^ 2) (Ioc 0 1) := by
    refine Integrable.mono'
      (integrableOn_const (C := a) (hs := measure_Ioc_lt_top.ne))
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have harg : -a * u ^ 2 = -(a * u ^ 2) := by ring
    have hnn : 0 ≤ 1 - Real.exp (-a * u ^ 2) := by
      rw [harg]; exact one_sub_exp_neg_nonneg (by positivity)
    rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg u))]
    calc (1 - Real.exp (-a * u ^ 2)) / u ^ 2
        ≤ (a * u ^ 2) / u ^ 2 := by
          gcongr; rw [harg]; exact one_sub_exp_neg_le _
      _ = a := by field_simp [hu.left.ne']
  have hIoi : IntegrableOn
      (fun u : ℝ ↦ (1 - Real.exp (-a * u ^ 2)) / u ^ 2) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) zero_lt_one).mono'
      (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have harg : -a * u ^ 2 = -(a * u ^ 2) := by ring
    have hnn : 0 ≤ 1 - Real.exp (-a * u ^ 2) := by
      rw [harg]; exact one_sub_exp_neg_nonneg (by positivity)
    rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg u)),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast,
      ← one_div]
    have hle1 : 1 - Real.exp (-a * u ^ 2) ≤ 1 := by
      linarith [Real.exp_pos (-a * u ^ 2)]
    gcongr
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

private lemma integral_one_sub_exp_neg_mul_sq_Icc {a c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hcd : c ≤ d) :
    ∫ u in c..d, (1 - Real.exp (-a * u ^ 2)) / u ^ 2 =
      (1 - Real.exp (-a * c ^ 2)) / c - (1 - Real.exp (-a * d ^ 2)) / d +
        (2 * a) * ∫ u in c..d, Real.exp (-a * u ^ 2) := by
  have h0 : ∀ x ∈ uIcc c d, x ≠ 0 := fun x hx ↦ by rw [uIcc_of_le hcd] at hx; linarith [hx.left]
  have hu : ∀ x ∈ uIcc c d,
      HasDerivAt (fun u ↦ 1 - Real.exp (-a * u ^ 2))
        (2 * a * x * Real.exp (-a * x ^ 2)) x := fun x _ ↦ by
    have harg : HasDerivAt (fun u : ℝ ↦ -a * u ^ 2) (-2 * a * x) x := by
      exact ((hasDerivAt_pow 2 x).const_mul (-a)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u ^ 2))
        (Real.exp (-a * x ^ 2) * (-2 * a * x)) x :=
      harg.exp
    exact ((hasDerivAt_const x (1 : ℝ)).fun_sub hexp).congr_deriv (by ring)
  have hv : ∀ x ∈ uIcc c d, HasDerivAt (fun u ↦ -u⁻¹) (x ^ 2)⁻¹ x := fun x hx ↦ by
    simpa only [neg_neg] using (hasDerivAt_inv (h0 x hx)).fun_neg
  have hu' : IntervalIntegrable
      (fun u ↦ 2 * a * u * Real.exp (-a * u ^ 2)) volume c d :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hv' : IntervalIntegrable (fun u ↦ (u ^ 2)⁻¹) volume c d :=
    (continuousOn_inv₀.comp (continuous_pow 2).continuousOn fun x hx ↦
      pow_ne_zero 2 (h0 x hx)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp_rw [← div_eq_mul_inv] at hibp
  have hrem : ∫ u in c..d,
        (2 * a * u * Real.exp (-a * u ^ 2)) * (-u⁻¹) =
      -(2 * a) * ∫ u in c..d, Real.exp (-a * u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx0 := h0 x hx
    field_simp [hx0, ha.ne']
  rw [hrem] at hibp
  linear_combination hibp

private lemma tendsto_intervalIntegral_left_zero {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hint : IntegrableOn f (uIcc 0 R)) :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..R, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..R, f t)) :=
  (intervalIntegral.continuousOn_primitive_interval_left hint 0 left_mem_uIcc).tendsto.mono_left <|
    nhdsWithin_le_iff.mpr <| by
      rw [uIcc_of_le hR.le]; exact Filter.mem_of_superset (Ioo_mem_nhdsGT hR) Ioo_subset_Icc_self

/-- **Gaussian cosine-difference improper integral.** For every $a \ge 0$,
$\int_0^\infty (1 - \exp(-a u^2)) / u^2\,\mathrm{d}u = \sqrt{\pi a}$. -/
theorem integral_Ioi_one_sub_exp_neg_mul_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-a * u ^ 2)) / u ^ 2 = Real.sqrt (Real.pi * a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hint := integrableOn_one_sub_exp_neg_mul_sq ha.le
  have hlim_c : ∀ R : ℝ, 0 < R →
      ∫ u in (0 : ℝ)..R, (1 - Real.exp (-a * u ^ 2)) / u ^ 2 =
        -(1 - Real.exp (-a * R ^ 2)) / R +
          (2 * a) * ∫ u in (0 : ℝ)..R, Real.exp (-a * u ^ 2) := fun R hR ↦ by
    have hint_uIcc : IntegrableOn
        (fun u : ℝ ↦ (1 - Real.exp (-a * u ^ 2)) / u ^ 2) (uIcc 0 R) := by
      rw [uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hint.mono_set Ioc_subset_Ioi_self
    have hexp_uIcc : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) (uIcc 0 R) :=
      Continuous.integrableOn_Icc (by fun_prop)
    have hzero : Tendsto (fun c : ℝ ↦ (1 - Real.exp (-a * c ^ 2)) / c)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero'
        (f := fun c ↦ (1 - Real.exp (-a * c ^ 2)) / c)
        (g := fun c ↦ a * c) ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with c hc
        have harg : -a * c ^ 2 = -(a * c ^ 2) := by ring
        rw [harg]
        exact div_nonneg (one_sub_exp_neg_nonneg (by positivity)) (le_of_lt hc)
      · filter_upwards [self_mem_nhdsWithin] with c hc
        have hc' : (0 : ℝ) < c := hc
        have harg : -a * c ^ 2 = -(a * c ^ 2) := by ring
        calc (1 - Real.exp (-a * c ^ 2)) / c
            ≤ (a * c ^ 2) / c := by gcongr; rw [harg]; exact one_sub_exp_neg_le _
          _ = a * c := by field_simp [hc'.ne']
      · have ht : Tendsto (fun c : ℝ ↦ a * c) (𝓝 0) (𝓝 (a * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at ht
        exact ht.mono_left nhdsWithin_le_nhds
    have heq : (fun c : ℝ ↦ ∫ u in c..R, (1 - Real.exp (-a * u ^ 2)) / u ^ 2) =ᶠ[𝓝[>] 0]
        fun c : ℝ ↦ (1 - Real.exp (-a * c ^ 2)) / c -
          (1 - Real.exp (-a * R ^ 2)) / R +
          (2 * a) * ∫ u in c..R, Real.exp (-a * u ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT hR] with c hc
      exact integral_one_sub_exp_neg_mul_sq_Icc ha hc.left hc.right.le
    have huniq := tendsto_nhds_unique
      ((tendsto_intervalIntegral_left_zero hR hint_uIcc).congr' heq)
      ((hzero.sub tendsto_const_nhds).add
        ((tendsto_intervalIntegral_left_zero hR hexp_uIcc).const_mul (2 * a)))
    rwa [zero_sub, ← neg_div] at huniq
  have hbdry : Tendsto (fun R : ℝ ↦ -(1 - Real.exp (-a * R ^ 2)) / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R ↦ R⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have harg : -a * R ^ 2 = -(a * R ^ 2) := by ring
    have hnn : 0 ≤ 1 - Real.exp (-a * R ^ 2) := by
      rw [harg]; exact one_sub_exp_neg_nonneg (by positivity)
    have hle1 : 1 - Real.exp (-a * R ^ 2) ≤ 1 := by
      linarith [Real.exp_pos (-a * R ^ 2)]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hnn, abs_of_pos hR, div_eq_mul_inv]
    calc (1 - Real.exp (-a * R ^ 2)) * R⁻¹
        ≤ 1 * R⁻¹ := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = R⁻¹ := one_mul _
  have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have heqR : (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, (1 - Real.exp (-a * u ^ 2)) / u ^ 2)
      =ᶠ[atTop] fun R : ℝ ↦ -(1 - Real.exp (-a * R ^ 2)) / R +
        (2 * a) * ∫ u in (0 : ℝ)..R, Real.exp (-a * u ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using hlim_c R hR
  have hval : ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-a * u ^ 2)) / u ^ 2 =
      (2 * a) * ∫ u in Ioi (0 : ℝ), Real.exp (-a * u ^ 2) := by
    simpa only [zero_add] using tendsto_nhds_unique
      ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).congr' heqR)
      (hbdry.add ((intervalIntegral_tendsto_integral_Ioi 0 hexp_int tendsto_id).const_mul _))
  rw [hval, integral_gaussian_Ioi a]
  calc (2 * a) * (Real.sqrt (Real.pi / a) / 2)
      = a * Real.sqrt (Real.pi / a) := by ring
    _ = Real.sqrt (a ^ 2) * Real.sqrt (Real.pi / a) := by rw [Real.sqrt_sq ha.le]
    _ = Real.sqrt (a ^ 2 * (Real.pi / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
    _ = Real.sqrt (Real.pi * a) := by congr 1; field_simp [ha.ne']

/-- For every $s > 0$, $u \mapsto (1 - \exp(-u^2 / (4 s^2))) / u^2$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_one_sub_exp_neg_div_sq {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-(u ^ 2) / (4 * s ^ 2))) / u ^ 2) (Ioi 0) := by
  have hfun : (fun u : ℝ ↦ (1 - Real.exp (-(u ^ 2) / (4 * s ^ 2))) / u ^ 2) =
      fun u : ℝ ↦ (1 - Real.exp (-(1 / (4 * s ^ 2)) * u ^ 2)) / u ^ 2 := by
    funext u; congr 2; ring_nf
  rw [hfun]
  exact integrableOn_one_sub_exp_neg_mul_sq (by positivity)

/-- **Gaussian cosine-difference improper integral.** For every $s > 0$,
$s \int_0^\infty (1 - \exp(-u^2 / (4 s^2))) / u^2\,\mathrm{d}u = \sqrt{\pi} / 2$. -/
theorem integral_Ioi_one_sub_exp_neg_div_sq {s : ℝ} (hs : 0 < s) :
    s * ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(u ^ 2) / (4 * s ^ 2))) / u ^ 2 =
      Real.sqrt Real.pi / 2 := by
  have hfun : (fun u : ℝ ↦ (1 - Real.exp (-(u ^ 2) / (4 * s ^ 2))) / u ^ 2) =
      fun u : ℝ ↦ (1 - Real.exp (-(1 / (4 * s ^ 2)) * u ^ 2)) / u ^ 2 := by
    funext u; congr 2; ring_nf
  rw [hfun, integral_Ioi_one_sub_exp_neg_mul_sq (by positivity),
    show Real.pi * (1 / (4 * s ^ 2)) = Real.pi * (1 / (2 * s)) ^ 2 by ring,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]
  field_simp [hs.ne']

/-! ### 3. Integrability of the Planar Bessel Integrand -/

/-- For every $s > 0$, $u \mapsto (1 - |J_0(u)|^{1 / s^2}) / u^2$ is integrable on $(0, \infty)$. -/
theorem integrableOn_one_sub_abs_besselJ_zero_rpow_div_sq {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ (1 - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2) (Ioi 0) := by
  set p : ℝ := 1 / s ^ 2
  have hp : 0 < p := by positivity
  have hcont_J0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (1 - |Real.besselJ 0 u| ^ p) / u ^ 2)
      (volume.restrict (Ioi 0)) :=
    ((measurable_const.sub
      ((continuous_abs.comp hcont_J0).measurable.pow_const p)).div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  have hnn_num : ∀ u : ℝ, 0 ≤ 1 - |Real.besselJ 0 u| ^ p := fun u ↦ by
    have habs : |Real.besselJ 0 u| ≤ 1 := by simpa using Real.abs_besselJ_natCast_le_one 0 u
    have h1 : |Real.besselJ 0 u| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg _) habs hp.le
    linarith
  have hIoc : IntegrableOn (fun u : ℝ ↦ (1 - |Real.besselJ 0 u| ^ p) / u ^ 2) (Ioc 0 1) := by
    refine Integrable.mono'
      (integrableOn_const (C := p / 2) (hs := measure_Ioc_lt_top.ne))
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (div_nonneg (hnn_num u) (sq_nonneg u))]
    have hu0 : 0 ≤ u := hu.left.le
    have hu12 : u ≤ 12 / 5 := by linarith [hu.right]
    have hJ0_lo : 1 - u ^ 2 / 4 ≤ Real.besselJ 0 u := by
      have h := sum_le_besselJ_zero hu0 hu12 0
      simp only [Nat.reduceMul, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.factorial] at h
      linarith
    have ht_le : u ^ 2 / 4 ≤ 1 / 4 := by nlinarith [hu.left, hu.right]
    have hexp_le : Real.exp (-(u ^ 2 / 2)) ≤ 1 - u ^ 2 / 4 := by
      have hmul : 1 ≤ (1 - u ^ 2 / 4) * Real.exp (u ^ 2 / 2) := by
        have h1 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
          linarith [Real.add_one_le_exp (u ^ 2 / 2)]
        have h2 : 0 ≤ 1 - u ^ 2 / 4 := by linarith
        nlinarith [sq_nonneg u]
      rw [Real.exp_neg, ← one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr hmul
    have habs_ge : Real.exp (-(u ^ 2 / 2)) ≤ |Real.besselJ 0 u| :=
      hexp_le.trans (hJ0_lo.trans (le_abs_self _))
    have hrpow_ge : Real.exp (-(p * u ^ 2 / 2)) ≤ |Real.besselJ 0 u| ^ p := by
      calc Real.exp (-(p * u ^ 2 / 2))
          = Real.exp (-(u ^ 2 / 2) * p) := by congr 1; ring
        _ = (Real.exp (-(u ^ 2 / 2))) ^ p := Real.exp_mul _ _
        _ ≤ |Real.besselJ 0 u| ^ p := Real.rpow_le_rpow (Real.exp_pos _).le habs_ge hp.le
    have hnum_le : 1 - |Real.besselJ 0 u| ^ p ≤ p * u ^ 2 / 2 := by
      linarith [one_sub_exp_neg_le (p * u ^ 2 / 2)]
    calc (1 - |Real.besselJ 0 u| ^ p) / u ^ 2
        ≤ (p * u ^ 2 / 2) / u ^ 2 := by gcongr
      _ = p / 2 := by field_simp [hu.left.ne']
  have hIoi : IntegrableOn (fun u : ℝ ↦ (1 - |Real.besselJ 0 u| ^ p) / u ^ 2) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) zero_lt_one).mono'
      (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (div_nonneg (hnn_num u) (sq_nonneg u)),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast,
      ← one_div]
    have hle1 : 1 - |Real.besselJ 0 u| ^ p ≤ 1 := by
      linarith [Real.rpow_nonneg (abs_nonneg (Real.besselJ 0 u)) p]
    gcongr
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

/-! ### 4. Tail Integral Bound for $J_0(u)^2 / u^2$ on $(12/5, \infty)$ -/

private lemma integral_Ioi_inv_sq {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi c, (1 : ℝ) / u ^ 2 = c⁻¹ := by
  have heq : EqOn (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi c) :=
    fun u hu ↦ by
      have hu0 : 0 < u := hc.trans hu
      dsimp only
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast,
        one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hc]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

private lemma integral_sum_mul_pow_even {n : ℕ} (c : Fin n → ℝ) (R : ℝ) :
    ∫ u in (0 : ℝ)..R, ∑ i : Fin n, c i * u ^ (2 * i.val) =
      ∑ i : Fin n, c i * R ^ (2 * i.val + 1) / ((2 * i.val + 1 : ℕ) : ℝ) := by
  have hsum : ∀ s : Finset (Fin n),
      ∫ u in (0 : ℝ)..R, ∑ i ∈ s, c i * u ^ (2 * i.val) =
        ∑ i ∈ s, ∫ u in (0 : ℝ)..R, c i * u ^ (2 * i.val) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ih]
  rw [hsum Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
  push_cast
  ring

private lemma poly5_nonneg_of_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 12 / 5) :
    0 ≤ 1 - u ^ 2 / 4 + (u ^ 2 / 4) ^ 2 / 4 - (u ^ 2 / 4) ^ 3 / 36 +
        (u ^ 2 / 4) ^ 4 / 576 - (u ^ 2 / 4) ^ 5 / 14400 := by
  set y : ℝ := 36 / 25 - u ^ 2 / 4
  have hy : 0 ≤ y := by dsimp only [y]; nlinarith
  have h : 1 - u ^ 2 / 4 + (u ^ 2 / 4) ^ 2 / 4 - (u ^ 2 / 4) ^ 3 / 36 +
      (u ^ 2 / 4) ^ 4 / 576 - (u ^ 2 / 4) ^ 5 / 14400 =
      608149 / 244140625 + 846791 / 1953125 * y + 46727 / 312500 * y ^ 2 +
        1081 / 56250 * y ^ 3 + 89 / 72000 * y ^ 4 + 1 / 14400 * y ^ 5 := by
    dsimp only [y]; ring
  rw [h]; positivity

private lemma integral_Ioc_one_sub_sq_besselJ_zero_div_sq_le :
    ∫ u in Ioc (0 : ℝ) (12 / 5), (1 - Real.besselJ 0 u ^ 2) / u ^ 2 ≤ 879603 / 1000000 := by
  let c : Fin 10 → ℝ := ![1 / 2, -3 / 32, 5 / 576, -35 / 73728, 7 / 409600,
    -461 / 1061683200, 17 / 2123366400, -19 / 181193932800, 1 / 1087163596800,
    -1 / 217432719360000]
  let Q : ℝ → ℝ := fun u ↦ ∑ i : Fin 10, c i * u ^ (2 * i.val)
  have hmono : ∫ u in Ioc (0 : ℝ) (12 / 5), (1 - Real.besselJ 0 u ^ 2) / u ^ 2 ≤
      ∫ u in Ioc (0 : ℝ) (12 / 5), Q u := by
    refine setIntegral_mono_on
      (integrableOn_one_sub_sq_besselJ_zero_div_sq.mono_set Ioc_subset_Ioi_self)
      (Continuous.integrableOn_Ioc (by fun_prop)) measurableSet_Ioc fun u hu ↦ ?_
    set P : ℝ := 1 - u ^ 2 / 4 + (u ^ 2 / 4) ^ 2 / 4 - (u ^ 2 / 4) ^ 3 / 36 +
        (u ^ 2 / 4) ^ 4 / 576 - (u ^ 2 / 4) ^ 5 / 14400
    have hP0 : 0 ≤ P := poly5_nonneg_of_le hu.left.le hu.right
    have hPJ : P ≤ Real.besselJ 0 u := poly5_le_besselJ_zero hu.left.le hu.right
    have hsq : P ^ 2 ≤ Real.besselJ 0 u ^ 2 := by nlinarith
    have hpoly : 1 - P ^ 2 = u ^ 2 * Q u := by
      dsimp only [P, Q, c]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    calc (1 - Real.besselJ 0 u ^ 2) / u ^ 2
        ≤ (1 - P ^ 2) / u ^ 2 := by gcongr
      _ = Q u := by rw [hpoly]; field_simp [hu.left.ne']
  have hQ_int : ∫ u in Ioc (0 : ℝ) (12 / 5), Q u =
      ∑ i : Fin 10, c i * (12 / 5 : ℝ) ^ (2 * i.val + 1) / ((2 * i.val + 1 : ℕ) : ℝ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 12 / 5)]
    exact integral_sum_mul_pow_even c (12 / 5)
  refine hmono.trans ?_
  rw [hQ_int]
  simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

private lemma integrableOn_sq_besselJ_zero_div_sq_tail :
    IntegrableOn (fun u : ℝ ↦ Real.besselJ 0 u ^ 2 / u ^ 2) (Ioi (12 / 5 : ℝ)) := by
  have hcont_J0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 12 / 5) (by norm_num)
    (by norm_num)).mono'
    (((hcont_J0.measurable.pow_const 2).div
      (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := lt_trans (by norm_num) hu
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast,
    ← one_div]
  have habs : |Real.besselJ 0 u| ≤ 1 := by simpa using Real.abs_besselJ_natCast_le_one 0 u
  have hsq : Real.besselJ 0 u ^ 2 ≤ 1 := by nlinarith [abs_le.mp habs]
  gcongr

private lemma integral_Ioi_sq_besselJ_zero_div_sq_le :
    ∫ u in Ioi (12 / 5 : ℝ), Real.besselJ 0 u ^ 2 / u ^ 2 ≤ 2305 / 100000 := by
  have hsplit : ∫ u in Ioi (0 : ℝ), (1 - Real.besselJ 0 u ^ 2) / u ^ 2 =
      (∫ u in Ioc (0 : ℝ) (12 / 5), (1 - Real.besselJ 0 u ^ 2) / u ^ 2) +
        ∫ u in Ioi (12 / 5 : ℝ), (1 - Real.besselJ 0 u ^ 2) / u ^ 2 := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 12 / 5),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_one_sub_sq_besselJ_zero_div_sq.mono_set Ioc_subset_Ioi_self)
        (integrableOn_one_sub_sq_besselJ_zero_div_sq.mono_set
          (Ioi_subset_Ioi (by norm_num)))]
  have hinv_int : IntegrableOn (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) (Ioi (12 / 5 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 12 / 5) (by norm_num)
      (by norm_num)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := lt_trans (by norm_num) hu
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast,
      one_div]
  have htail_eq : ∫ u in Ioi (12 / 5 : ℝ), (1 - Real.besselJ 0 u ^ 2) / u ^ 2 =
      5 / 12 - ∫ u in Ioi (12 / 5 : ℝ), Real.besselJ 0 u ^ 2 / u ^ 2 := by
    have hfun : (fun u : ℝ ↦ (1 - Real.besselJ 0 u ^ 2) / u ^ 2) =
        fun u : ℝ ↦ (1 : ℝ) / u ^ 2 - Real.besselJ 0 u ^ 2 / u ^ 2 := by
      funext u; ring
    rw [hfun, integral_sub hinv_int integrableOn_sq_besselJ_zero_div_sq_tail,
      integral_Ioi_inv_sq (by norm_num : (0 : ℝ) < 12 / 5)]
    norm_num
  rw [integral_Ioi_one_sub_sq_besselJ_zero_div_sq, htail_eq] at hsplit
  have hpi : 4 / (3.1416 : ℝ) ≤ 4 / Real.pi := by
    gcongr; exact Real.pi_lt_d4.le
  linarith [integral_Ioc_one_sub_sq_besselJ_zero_div_sq_le]

/-! ### 5. Alternating Exponential Bounds and Lower Bounds on $(0, 12/5]$ -/

private def expNegPartialSum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-t) ^ k / (k.factorial : ℝ)

private lemma continuous_expNegPartialSum (m : ℕ) : Continuous (expNegPartialSum m) := by
  unfold expNegPartialSum
  fun_prop

private lemma hasDerivAt_expNegPartialSum (m : ℕ) (t : ℝ) :
    HasDerivAt (expNegPartialSum (m + 1)) (-expNegPartialSum m t) t := by
  have heq : expNegPartialSum (m + 1) =
      fun x : ℝ ↦ 1 + ∑ k ∈ Finset.range m, (-x) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    funext x
    simp [expNegPartialSum, Finset.sum_range_succ', add_comm]
  rw [heq]
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.range m, (-x) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (∑ k ∈ Finset.range m, -((-t) ^ k / (k.factorial : ℝ))) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow : HasDerivAt (fun x : ℝ ↦ (-x) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (-t) ^ k * (-1)) t := by
      simpa only [Nat.add_sub_cancel] using ((hasDerivAt_id' t).fun_neg).fun_pow (k + 1)
    have hdiv := hpow.div_const ((k + 1).factorial : ℝ)
    refine hdiv.congr_deriv ?_
    rw [Nat.factorial_succ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    field_simp [hk1, hkf]
  refine ((hasDerivAt_const t (1 : ℝ)).fun_add hsum).congr_deriv ?_
  simp [expNegPartialSum, Finset.sum_neg_distrib]

private lemma exp_neg_alternating_bounds (n : ℕ) :
    (∀ t ≥ 0, expNegPartialSum (2 * n) t ≤ Real.exp (-t)) ∧
      (∀ t ≥ 0, Real.exp (-t) ≤ expNegPartialSum (2 * n + 1) t) := by
  induction n with
  | zero =>
    refine ⟨fun t _ ↦ by simp [expNegPartialSum, (Real.exp_pos (-t)).le], fun t ht ↦ ?_⟩
    simpa [expNegPartialSum] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  | succ n ih =>
    have hlo : ∀ t ≥ 0, expNegPartialSum (2 * (n + 1)) t ≤ Real.exp (-t) := fun t ht ↦ by
      have hc : ContinuousOn (fun x ↦ Real.exp (-x) - expNegPartialSum (2 * n + 2) x) (Ici 0) :=
        ((Real.continuous_exp.comp continuous_neg).sub
          (continuous_expNegPartialSum (2 * n + 2))).continuousOn
      have hmono : MonotoneOn (fun x ↦ Real.exp (-x) - expNegPartialSum (2 * n + 2) x) (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc
          (f' := fun x ↦ expNegPartialSum (2 * n + 1) x - Real.exp (-x)) ?_ ?_
        · intro x _
          have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-x) * (-1)) x :=
            (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg
          exact (hexp.fun_sub (hasDerivAt_expNegPartialSum (2 * n + 1) x)).congr_deriv
            (by ring) |>.hasDerivWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          linarith [ih.right x hx.le]
      have h0 : Real.exp (-(0 : ℝ)) - expNegPartialSum (2 * n + 2) 0 = 0 := by
        simp [expNegPartialSum, Finset.sum_range_succ']
      have hge := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]
      linarith
    have hhi : ∀ t ≥ 0, Real.exp (-t) ≤ expNegPartialSum (2 * (n + 1) + 1) t := fun t ht ↦ by
      have hc : ContinuousOn
          (fun x ↦ Real.exp (-x) - expNegPartialSum (2 * (n + 1) + 1) x) (Ici 0) :=
        ((Real.continuous_exp.comp continuous_neg).sub
          (continuous_expNegPartialSum (2 * (n + 1) + 1))).continuousOn
      have hanti : AntitoneOn
          (fun x ↦ Real.exp (-x) - expNegPartialSum (2 * (n + 1) + 1) x) (Ici 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hc
          (f' := fun x ↦ expNegPartialSum (2 * (n + 1)) x - Real.exp (-x)) ?_ ?_
        · intro x _
          have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-x) * (-1)) x :=
            (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg
          exact (hexp.fun_sub (hasDerivAt_expNegPartialSum (2 * (n + 1)) x)).congr_deriv
            (by ring) |>.hasDerivWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          linarith [hlo x hx.le]
      have h0 : Real.exp (-(0 : ℝ)) - expNegPartialSum (2 * (n + 1) + 1) 0 = 0 := by
        simp [expNegPartialSum, Finset.sum_range_succ']
      have hle := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
      linarith
    exact ⟨hlo, hhi⟩

private lemma integrand_nonneg_on_Ioc {s u : ℝ} (hs : 0 < s) (hu0 : 0 < u) (hu : u ≤ 12 / 5) :
    0 ≤ (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2 := by
  have hpos : 0 < Real.besselJ 0 u := besselJ_zero_pos_of_le hu0.le hu
  have hle : |Real.besselJ 0 u| ≤ Real.exp (-(u ^ 2) / 4) := by
    rw [abs_of_pos hpos]
    exact besselJ_zero_le_exp_neg_sq_div_four hu0.le hu
  have hp : 0 ≤ 1 / s ^ 2 := by positivity
  have hrpow : |Real.besselJ 0 u| ^ (1 / s ^ 2) ≤ Real.exp (-(u ^ 2) / (4 * s ^ 2)) := by
    calc |Real.besselJ 0 u| ^ (1 / s ^ 2)
        ≤ (Real.exp (-(u ^ 2) / 4)) ^ (1 / s ^ 2) := Real.rpow_le_rpow (abs_nonneg _) hle hp
      _ = Real.exp (-(u ^ 2) / 4 * (1 / s ^ 2)) := (Real.exp_mul _ _).symm
      _ = Real.exp (-(u ^ 2) / (4 * s ^ 2)) := by congr 1; ring
  exact div_nonneg (sub_nonneg.mpr hrpow) (sq_nonneg u)

private lemma integrableOn_exp_sub_abs_besselJ_Ioc {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun u : ℝ ↦
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2)
      (Ioc 0 (12 / 5)) := by
  have hsub : IntegrableOn
      ((fun u : ℝ ↦ (1 - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2) -
        (fun u : ℝ ↦ (1 - Real.exp (-(u ^ 2) / (4 * s ^ 2))) / u ^ 2))
      (Ioc 0 (12 / 5)) :=
    ((integrableOn_one_sub_abs_besselJ_zero_rpow_div_sq hs).sub
      (integrableOn_one_sub_exp_neg_div_sq hs)).mono_set Ioc_subset_Ioi_self
  refine hsub.congr_fun (fun u _ ↦ ?_) measurableSet_Ioc
  dsimp only [Pi.sub_apply]
  ring

private lemma rpow_sub_ge_of_le {a b p K : ℝ} (hb0 : 0 < b) (hba : b ≤ a) (ha1 : a ≤ 1)
    (hp2 : 2 ≤ p) (hpK : p ≤ K) :
    a ^ (K - 2) * (a ^ 2 - b ^ 2) ≤ a ^ p - b ^ p := by
  have ha0 : 0 < a := hb0.trans_le hba
  have hba1 : b / a ≤ 1 := (div_le_one ha0).mpr hba
  have hratio : (b / a) ^ p ≤ (b / a) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hb0 ha0) hba1 hp2
  have hbp : b ^ p ≤ a ^ (p - 2) * b ^ 2 := by
    have h1 : b ^ p / a ^ p ≤ b ^ 2 / a ^ 2 := by
      simpa [Real.div_rpow hb0.le ha0.le, Real.rpow_two] using hratio
    have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha0 p
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha0
    have hmul : b ^ p * a ^ 2 ≤ b ^ 2 * a ^ p := (div_le_div_iff₀ hap ha2).mp h1
    have hsplit : a ^ p = a ^ (p - 2) * a ^ 2 := by
      rw [← Real.rpow_two a, ← Real.rpow_add ha0, sub_add_cancel]
    rw [hsplit] at hmul
    exact le_of_mul_le_mul_right (by linarith) ha2
  have hdiff_ge : a ^ (p - 2) * (a ^ 2 - b ^ 2) ≤ a ^ p - b ^ p := by
    have hsplit : a ^ p = a ^ (p - 2) * a ^ 2 := by
      rw [← Real.rpow_two a, ← Real.rpow_add ha0, sub_add_cancel]
    linarith [hbp, hsplit]
  have hapK : a ^ (K - 2) ≤ a ^ (p - 2) :=
    Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by linarith : p - 2 ≤ K - 2)
  have hsq_nn : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hapK hsq_nn).trans hdiff_ge

private lemma integral_Ioc_caseA_lower {s : ℝ} (hs0 : 0 < s) (hp2 : 2 ≤ 1 / s ^ 2)
    (hp52 : 1 / s ^ 2 ≤ 5 / 2) :
    (2 : ℝ) ^ (-(1 / s ^ 2 - 2)) * (2305 / 100000) ≤ ∫ u in Ioc (0 : ℝ) (12 / 5),
      (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2 := by
  set p : ℝ := 1 / s ^ 2
  have hint_diff := integrableOn_exp_sub_abs_besselJ_Ioc hs0
  have hrestrict : ∫ u in Ioc (0 : ℝ) 2,
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 ≤
      ∫ u in Ioc (0 : ℝ) (12 / 5),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    refine setIntegral_mono_set hint_diff ?_
      (Eventually.of_forall fun u hu ↦ ⟨hu.left, by linarith [hu.right]⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact integrand_nonneg_on_Ioc hs0 hu.left hu.right
  let c : Fin 8 → ℝ := ![0, 1 / 32, -13 / 768, 13 / 3072, -175 / 262144,
    2921 / 37748736, -15289 / 2113929216, -1 / 402653184]
  let Q : ℝ → ℝ := fun u ↦ ∑ i : Fin 8, c i * u ^ (2 * i.val)
  have hpoly_le : ∫ u in Ioc (0 : ℝ) 2, Q u ≤
      ∫ u in Ioc (0 : ℝ) 2,
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    refine setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
      (hint_diff.mono_set (Ioc_subset_Ioc_right (by norm_num))) measurableSet_Ioc fun u hu ↦ ?_
    have hu12 : u ≤ 12 / 5 := by linarith [hu.right]
    set a : ℝ := Real.exp (-(u ^ 2 / 4))
    set b : ℝ := (1 - u ^ 2 / 8) ^ 2
    have hb_eq : b = 1 - u ^ 2 / 4 + u ^ 4 / 64 := by dsimp only [b]; ring
    have hb0 : 0 < b := sq_pos_of_pos (by nlinarith [hu.left, hu.right])
    have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hba : b ≤ a := by
      have h4 := (exp_neg_alternating_bounds 2).left (u ^ 2 / 4) (by positivity)
      simp only [expNegPartialSum, Nat.reduceMul, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.factorial] at h4
      have hx : u ^ 2 / 4 ≤ 1 := by nlinarith [hu.left, hu.right]
      have hquad : 1 - u ^ 2 / 4 + u ^ 4 / 64 ≤
          1 - u ^ 2 / 4 + (u ^ 2 / 4) ^ 2 / 2 - (u ^ 2 / 4) ^ 3 / 6 := by
        nlinarith [sq_nonneg (u ^ 2 / 4)]
      linarith [hb_eq]
    have hJ0_le : |Real.besselJ 0 u| ≤ b := by
      rw [abs_of_pos (besselJ_zero_pos_of_le hu.left.le hu12), hb_eq]
      exact besselJ_zero_le_quad hu.left.le hu12
    have hap_eq : Real.exp (-(u ^ 2) / (4 * s ^ 2)) = a ^ p := by
      rw [← Real.exp_mul]; congr 1; dsimp only [p]; ring
    have hJ0p_le : |Real.besselJ 0 u| ^ p ≤ b ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hJ0_le (by linarith)
    have hstep1 : a ^ (5 / 2 - 2 : ℝ) * (a ^ 2 - b ^ 2) ≤
        Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p := by
      rw [hap_eq]
      exact (rpow_sub_ge_of_le hb0 hba ha1 hp2 hp52).trans (by linarith)
    have ha52 : a ^ (5 / 2 - 2 : ℝ) * a ^ 2 = Real.exp (-(5 * u ^ 2 / 8)) := by
      calc a ^ (5 / 2 - 2 : ℝ) * a ^ 2
          = a ^ (5 / 2 - 2 : ℝ) * a ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = a ^ ((5 / 2 - 2 : ℝ) + 2) := (Real.rpow_add (Real.exp_pos _) _ _).symm
        _ = a ^ (5 / 2 : ℝ) := by norm_num
        _ = Real.exp (-(u ^ 2 / 4) * (5 / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(5 * u ^ 2 / 8)) := by congr 1; ring
    have ha12 : a ^ (5 / 2 - 2 : ℝ) = Real.exp (-(u ^ 2 / 8)) := by
      calc a ^ (5 / 2 - 2 : ℝ)
          = a ^ (1 / 2 : ℝ) := by norm_num
        _ = Real.exp (-(u ^ 2 / 4) * (1 / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(u ^ 2 / 8)) := by congr 1; ring
    have hexp1 : expNegPartialSum 8 (5 * u ^ 2 / 8) ≤ Real.exp (-(5 * u ^ 2 / 8)) :=
      (exp_neg_alternating_bounds 4).left (5 * u ^ 2 / 8) (by positivity)
    have hexp2 : Real.exp (-(u ^ 2 / 8)) ≤ expNegPartialSum 5 (u ^ 2 / 8) :=
      (exp_neg_alternating_bounds 2).right (u ^ 2 / 8) (by positivity)
    have hstep2 : expNegPartialSum 8 (5 * u ^ 2 / 8) -
          expNegPartialSum 5 (u ^ 2 / 8) * (1 - u ^ 2 / 8) ^ 4 ≤
        a ^ (5 / 2 - 2 : ℝ) * (a ^ 2 - b ^ 2) := by
      have hmul : a ^ (5 / 2 - 2 : ℝ) * b ^ 2 ≤
          expNegPartialSum 5 (u ^ 2 / 8) * (1 - u ^ 2 / 8) ^ 4 := by
        rw [ha12, show b ^ 2 = (1 - u ^ 2 / 8) ^ 4 by dsimp only [b]; ring]
        exact mul_le_mul_of_nonneg_right hexp2 (by positivity)
      linarith [ha52]
    have hpoly_eq : expNegPartialSum 8 (5 * u ^ 2 / 8) -
          expNegPartialSum 5 (u ^ 2 / 8) * (1 - u ^ 2 / 8) ^ 4 =
        u ^ 2 * Q u := by
      dsimp only [expNegPartialSum, Q, c]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu.left
    rw [le_div_iff₀ hu2_pos, mul_comm, ← hpoly_eq]
    exact hstep2.trans hstep1
  have hQ_val : 745621 / 30750720 ≤ ∫ u in Ioc (0 : ℝ) 2, Q u := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      integral_sum_mul_pow_even c 2]
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  have hpow2 : (2 : ℝ) ^ (-(p - 2)) ≤ 1 := by
    calc (2 : ℝ) ^ (-(p - 2))
        ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have htail_bound : (2 : ℝ) ^ (-(p - 2)) * (2305 / 100000) ≤ 745621 / 30750720 := by
    calc (2 : ℝ) ^ (-(p - 2)) * (2305 / 100000)
        ≤ 1 * (2305 / 100000) := by gcongr
      _ ≤ 745621 / 30750720 := by norm_num
  exact htail_bound.trans (hQ_val.trans (hpoly_le.trans hrestrict))

private lemma integral_Ioc_caseB_lower {s : ℝ} (hs0 : 0 < s) (hp52 : 5 / 2 < 1 / s ^ 2)
    (hp3 : 1 / s ^ 2 ≤ 3) :
    (2 : ℝ) ^ (-(1 / s ^ 2 - 2)) * (2305 / 100000) ≤ ∫ u in Ioc (0 : ℝ) (12 / 5),
      (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2 := by
  set p : ℝ := 1 / s ^ 2
  have hp2 : 2 ≤ p := by linarith
  have hint_diff := integrableOn_exp_sub_abs_besselJ_Ioc hs0
  have hrestrict : ∫ u in Ioc (0 : ℝ) 2,
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 ≤
      ∫ u in Ioc (0 : ℝ) (12 / 5),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    refine setIntegral_mono_set hint_diff ?_
      (Eventually.of_forall fun u hu ↦ ⟨hu.left, by linarith [hu.right]⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact integrand_nonneg_on_Ioc hs0 hu.left hu.right
  let c : Fin 8 → ℝ := ![0, 1 / 32, -1 / 48, 27 / 4096, -331 / 245760, 401 / 1966080,
    -451 / 18350080, -1 / 25165824]
  let Q : ℝ → ℝ := fun u ↦ ∑ i : Fin 8, c i * u ^ (2 * i.val)
  have hpoly_le : ∫ u in Ioc (0 : ℝ) 2, Q u ≤
      ∫ u in Ioc (0 : ℝ) 2,
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    refine setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
      (hint_diff.mono_set (Ioc_subset_Ioc_right (by norm_num))) measurableSet_Ioc fun u hu ↦ ?_
    have hu12 : u ≤ 12 / 5 := by linarith [hu.right]
    set a : ℝ := Real.exp (-(u ^ 2 / 4))
    set b : ℝ := (1 - u ^ 2 / 8) ^ 2
    have hb_eq : b = 1 - u ^ 2 / 4 + u ^ 4 / 64 := by dsimp only [b]; ring
    have hb0 : 0 < b := sq_pos_of_pos (by nlinarith [hu.left, hu.right])
    have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hba : b ≤ a := by
      have h4 := (exp_neg_alternating_bounds 2).left (u ^ 2 / 4) (by positivity)
      simp only [expNegPartialSum, Nat.reduceMul, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.factorial] at h4
      have hx : u ^ 2 / 4 ≤ 1 := by nlinarith [hu.left, hu.right]
      have hquad : 1 - u ^ 2 / 4 + u ^ 4 / 64 ≤
          1 - u ^ 2 / 4 + (u ^ 2 / 4) ^ 2 / 2 - (u ^ 2 / 4) ^ 3 / 6 := by
        nlinarith [sq_nonneg (u ^ 2 / 4)]
      linarith [hb_eq]
    have hJ0_le : |Real.besselJ 0 u| ≤ b := by
      rw [abs_of_pos (besselJ_zero_pos_of_le hu.left.le hu12), hb_eq]
      exact besselJ_zero_le_quad hu.left.le hu12
    have hap_eq : Real.exp (-(u ^ 2) / (4 * s ^ 2)) = a ^ p := by
      rw [← Real.exp_mul]; congr 1; dsimp only [p]; ring
    have hJ0p_le : |Real.besselJ 0 u| ^ p ≤ b ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hJ0_le (by linarith)
    have hstep1 : a * (a ^ 2 - b ^ 2) ≤
        Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p := by
      rw [hap_eq]
      simpa only [show (3 - 2 : ℝ) = 1 by norm_num, Real.rpow_one] using
        (rpow_sub_ge_of_le hb0 hba ha1 hp2 hp3).trans (by linarith)
    have ha3 : a * a ^ 2 = Real.exp (-(3 * u ^ 2 / 4)) := by
      rw [show a * a ^ 2 = a * (a * a) by ring]
      dsimp only [a]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hexp1 : expNegPartialSum 8 (3 * u ^ 2 / 4) ≤ Real.exp (-(3 * u ^ 2 / 4)) :=
      (exp_neg_alternating_bounds 4).left (3 * u ^ 2 / 4) (by positivity)
    have hexp2 : a ≤ expNegPartialSum 5 (u ^ 2 / 4) :=
      (exp_neg_alternating_bounds 2).right (u ^ 2 / 4) (by positivity)
    have hstep2 : expNegPartialSum 8 (3 * u ^ 2 / 4) - expNegPartialSum 5 (u ^ 2 / 4) * b ^ 2 ≤
        a * (a ^ 2 - b ^ 2) := by
      have hmul : a * b ^ 2 ≤ expNegPartialSum 5 (u ^ 2 / 4) * b ^ 2 :=
        mul_le_mul_of_nonneg_right hexp2 (sq_nonneg b)
      linarith [ha3]
    have hpoly_eq : expNegPartialSum 8 (3 * u ^ 2 / 4) - expNegPartialSum 5 (u ^ 2 / 4) * b ^ 2 =
        u ^ 2 * Q u := by
      dsimp only [expNegPartialSum, b, Q, c]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu.left
    rw [le_div_iff₀ hu2_pos, mul_comm, ← hpoly_eq]
    exact hstep2.trans hstep1
  have hQ_val : 163 / 10000 ≤ ∫ u in Ioc (0 : ℝ) 2, Q u := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      integral_sum_mul_pow_even c 2]
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  have hpow2 : (2 : ℝ) ^ (-(p - 2)) ≤ (Real.sqrt 2)⁻¹ := by
    calc (2 : ℝ) ^ (-(p - 2))
        ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg (by norm_num) _
      _ = (Real.sqrt 2)⁻¹ := by rw [← Real.sqrt_eq_rpow]
  have htail_bound : (2 : ℝ) ^ (-(p - 2)) * (2305 / 100000) ≤ 163 / 10000 := by
    have hsqrt2 : 2305 / 1630 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h1 : (Real.sqrt 2)⁻¹ * (2305 / 100000) ≤ 163 / 10000 := by
      rw [inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    calc (2 : ℝ) ^ (-(p - 2)) * (2305 / 100000)
        ≤ (Real.sqrt 2)⁻¹ * (2305 / 100000) := by gcongr
      _ ≤ 163 / 10000 := h1
  exact htail_bound.trans (hQ_val.trans (hpoly_le.trans hrestrict))

private lemma two_rpow_neg_sub_two_le {p : ℝ} (hp : 3 < p) :
    (2 : ℝ) ^ (-(p - 2)) ≤ Real.sqrt 3 / (2 * Real.sqrt p) := by
  have hexp_neg1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have h := (exp_neg_alternating_bounds 2).left 1 zero_le_one
    simp only [expNegPartialSum, Nat.reduceMul, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.factorial] at h
    linarith
  have hexp1_le : Real.exp 1 ≤ 4 := by
    have h1 : Real.exp 1 ≤ 3 := by
      rw [Real.exp_neg] at hexp_neg1
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [mul_inv_cancel₀ hpos.ne']
    linarith
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1_le
  have hpow4 : p - 2 ≤ (4 : ℝ) ^ (p - 3) := by
    have hlin : p - 2 ≤ 1 + (p - 3) * Real.log 4 := by nlinarith
    have hexp_ge : 1 + (p - 3) * Real.log 4 ≤ Real.exp ((p - 3) * Real.log 4) := by
      linarith [Real.add_one_le_exp ((p - 3) * Real.log 4)]
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)] at hexp_ge
    linarith
  have h4p : 4 * p ≤ 3 * ((2 : ℝ) ^ (p - 2)) ^ 2 := by
    have h12 : 4 * p ≤ 12 * (4 : ℝ) ^ (p - 3) := by linarith
    have hpow_eq : (4 : ℝ) * (4 : ℝ) ^ (p - 3) = ((2 : ℝ) ^ (p - 2)) ^ 2 := by
      calc (4 : ℝ) * (4 : ℝ) ^ (p - 3)
          = (4 : ℝ) ^ (1 : ℝ) * (4 : ℝ) ^ (p - 3) := by rw [Real.rpow_one]
        _ = (4 : ℝ) ^ (1 + (p - 3)) := (Real.rpow_add (by norm_num) _ _).symm
        _ = (4 : ℝ) ^ (p - 2) := by congr 1; ring
        _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (p - 2) := by norm_num
        _ = (2 : ℝ) ^ ((2 : ℝ) * (p - 2)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = ((2 : ℝ) ^ (p - 2)) ^ (2 : ℝ) := by rw [mul_comm, Real.rpow_mul (by norm_num)]
        _ = ((2 : ℝ) ^ (p - 2)) ^ 2 := Real.rpow_two _
    linarith [h12, hpow_eq]
  have hsqrt : 2 * Real.sqrt p ≤ Real.sqrt 3 * (2 : ℝ) ^ (p - 2) := by
    have h := Real.sqrt_le_sqrt h4p
    rw [show (4 : ℝ) * p = 2 ^ 2 * p by ring, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq zero_le_two, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _)] at h
    exact h
  have hpos_rpow : 0 < (2 : ℝ) ^ (p - 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos_sqrt : 0 < 2 * Real.sqrt p := by positivity
  rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_le_div_iff₀ hpos_rpow hpos_sqrt]
  linarith

private lemma besselJ_zero_le_exp_quad {u : ℝ} (hu0 : 0 ≤ u) (hx : u ^ 2 / 4 ≤ 3 / 5) :
    0 < Real.besselJ 0 u ∧
      Real.besselJ 0 u ≤ Real.exp (-(u ^ 2 / 4 + 6 / 25 * (u ^ 2 / 4) ^ 2)) := by
  have hu12 : u ≤ 12 / 5 := by nlinarith
  have hpos : 0 < Real.besselJ 0 u := besselJ_zero_pos_of_le hu0 hu12
  refine ⟨hpos, ?_⟩
  have hquad := besselJ_zero_le_quad hu0 hu12
  set x : ℝ := u ^ 2 / 4
  have hx0 : 0 ≤ x := by positivity
  have hpoly : 1 - x + x ^ 2 / 4 ≤ expNegPartialSum 4 (x + 6 / 25 * x ^ 2) := by
    have hx2 : x ^ 2 ≤ (3 / 5) * x := by nlinarith
    have hx3 : x ^ 3 ≤ (9 / 25) * x := by nlinarith
    have hx4 : x ^ 4 ≤ (27 / 125) * x := by nlinarith
    have hrem : 0 ≤ 1 / 100 + 11 / 150 * x - 57 / 625 * x ^ 2 -
        18 / 625 * x ^ 3 - 36 / 15625 * x ^ 4 := by
      linarith
    have hdiff : expNegPartialSum 4 (x + 6 / 25 * x ^ 2) - (1 - x + x ^ 2 / 4) =
        x ^ 2 * (1 / 100 + 11 / 150 * x - 57 / 625 * x ^ 2 -
          18 / 625 * x ^ 3 - 36 / 15625 * x ^ 4) := by
      dsimp only [expNegPartialSum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      ring
    linarith [mul_nonneg (sq_nonneg x) hrem]
  have hexp : expNegPartialSum 4 (x + 6 / 25 * x ^ 2) ≤ Real.exp (-(x + 6 / 25 * x ^ 2)) :=
    (exp_neg_alternating_bounds 2).left (x + 6 / 25 * x ^ 2) (by positivity)
  calc Real.besselJ 0 u
      ≤ 1 - u ^ 2 / 4 + u ^ 4 / 64 := hquad
    _ = 1 - x + x ^ 2 / 4 := by dsimp only [x]; ring
    _ ≤ expNegPartialSum 4 (x + 6 / 25 * x ^ 2) := hpoly
    _ ≤ Real.exp (-(x + 6 / 25 * x ^ 2)) := hexp

private lemma integral_Ioc_caseC_slice {s a b : ℝ} (hs0 : 0 < s) (hp3 : 3 < 1 / s ^ 2)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 5 / 2) :
    Real.exp (-(b ^ 2 / 4)) * (1 - b ^ 4 / 400) * ((b ^ 3 - a ^ 3) / 200) /
        Real.sqrt (1 / s ^ 2) ≤
      ∫ u in Ioc (a / Real.sqrt (1 / s ^ 2)) (b / Real.sqrt (1 / s ^ 2)),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2 := by
  set p : ℝ := 1 / s ^ 2
  have hp_pos : 0 < p := by positivity
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hb_le12 : b / Real.sqrt p ≤ 12 / 5 := by
    have hsq : (b / Real.sqrt p) ^ 2 ≤ (12 / 5 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hp_pos.le, div_le_iff₀ hp_pos]
      nlinarith
    nlinarith [div_nonneg (ha0.trans hab) hsqrt_pos.le]
  have hint_slice : IntegrableOn
      (fun u : ℝ ↦ (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2)
      (Ioc (a / Real.sqrt p) (b / Real.sqrt p)) :=
    (integrableOn_exp_sub_abs_besselJ_Ioc hs0).mono_set
      (Ioc_subset_Ioc (by positivity) hb_le12)
  set C : ℝ := Real.exp (-(b ^ 2 / 4)) * (1 - b ^ 4 / 400) * ((3 / 200) * p)
  have hmono : ∫ u in Ioc (a / Real.sqrt p) (b / Real.sqrt p), C * u ^ 2 ≤
      ∫ u in Ioc (a / Real.sqrt p) (b / Real.sqrt p),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    refine setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop)) hint_slice
      measurableSet_Ioc fun u hu ↦ ?_
    have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu.left
    have hu_sq : u ^ 2 ≤ b ^ 2 / p := by
      have h := mul_self_le_mul_self hu0.le hu.right
      rw [← sq, ← sq, div_pow, Real.sq_sqrt hp_pos.le] at h
      exact h
    have hu_x : u ^ 2 / 4 ≤ 3 / 5 := by
      have h1 : p * u ^ 2 ≤ b ^ 2 := by linarith [(le_div_iff₀ hp_pos).mp hu_sq]
      have h2 : 3 * u ^ 2 ≤ p * u ^ 2 := by nlinarith [sq_nonneg u]
      have h3 : b ^ 2 ≤ 25 / 4 := by nlinarith
      linarith
    obtain ⟨hJ_pos, hJ_le⟩ := besselJ_zero_le_exp_quad hu0.le hu_x
    set t : ℝ := (3 / 200) * p * u ^ 4
    have ht0 : 0 ≤ t := by positivity
    have hJ0p : |Real.besselJ 0 u| ^ p ≤
        Real.exp (-(u ^ 2) / (4 * s ^ 2)) * Real.exp (-t) := by
      rw [abs_of_pos hJ_pos]
      calc (Real.besselJ 0 u) ^ p
          ≤ (Real.exp (-(u ^ 2 / 4 + 6 / 25 * (u ^ 2 / 4) ^ 2))) ^ p :=
            Real.rpow_le_rpow hJ_pos.le hJ_le hp_pos.le
        _ = Real.exp (-(u ^ 2 / 4 + 6 / 25 * (u ^ 2 / 4) ^ 2) * p) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(u ^ 2) / (4 * s ^ 2) + -t) := by congr 1; dsimp only [p, t]; ring
        _ = Real.exp (-(u ^ 2) / (4 * s ^ 2)) * Real.exp (-t) := Real.exp_add _ _
    have hexp_t : (1 - b ^ 4 / 400) * t ≤ 1 - Real.exp (-t) := by
      have h3 := (exp_neg_alternating_bounds 1).right t ht0
      simp only [expNegPartialSum, Nat.reduceMul, Nat.reduceAdd, Finset.sum_range_succ,
        Finset.sum_range_zero, Nat.factorial] at h3
      have hu4 : u ^ 4 ≤ b ^ 4 / p ^ 2 := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ ≤ (b ^ 2 / p) ^ 2 := pow_le_pow_left₀ (sq_nonneg u) hu_sq 2
          _ = b ^ 4 / p ^ 2 := by ring
      have ht_le : t / 2 ≤ b ^ 4 / 400 := by
        have h1 : t / 2 ≤ (3 / 400) * (b ^ 4 / p) := by
          dsimp only [t]
          have hmul : p * u ^ 4 ≤ p * (b ^ 4 / p ^ 2) := mul_le_mul_of_nonneg_left hu4 hp_pos.le
          have hdiv : p * (b ^ 4 / p ^ 2) = b ^ 4 / p := by field_simp [hp_pos.ne']
          linarith
        have hb4 : 0 ≤ b ^ 4 := by positivity
        have h2 : (3 / 400) * (b ^ 4 / p) ≤ b ^ 4 / 400 := by
          have hp_inv : b ^ 4 / p ≤ b ^ 4 / 3 := by gcongr
          linarith
        exact h1.trans h2
      have hone_sub : (1 - b ^ 4 / 400) * t ≤ (1 - t / 2) * t :=
        mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    have hexp_b : Real.exp (-(b ^ 2 / 4)) ≤ Real.exp (-(u ^ 2) / (4 * s ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : p * u ^ 2 ≤ b ^ 2 := by linarith [(le_div_iff₀ hp_pos).mp hu_sq]
      have h2 : -(u ^ 2) / (4 * s ^ 2) = -(p * u ^ 2 / 4) := by dsimp only [p]; ring
      linarith
    have hb4_nn : 0 ≤ 1 - b ^ 4 / 400 := by
      have hb2 : b ^ 2 ≤ 25 / 4 := by nlinarith
      have hb4 : b ^ 4 ≤ 625 / 16 := by nlinarith
      linarith
    have hnum : C * u ^ 2 * u ^ 2 ≤
        Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p := by
      have hprod : Real.exp (-(b ^ 2 / 4)) * ((1 - b ^ 4 / 400) * t) ≤
          Real.exp (-(u ^ 2) / (4 * s ^ 2)) * (1 - Real.exp (-t)) :=
        mul_le_mul hexp_b hexp_t (mul_nonneg hb4_nn ht0) (Real.exp_pos _).le
      have hC_eq : C * u ^ 2 * u ^ 2 = Real.exp (-(b ^ 2 / 4)) * ((1 - b ^ 4 / 400) * t) := by
        dsimp only [C, t]; ring
      linarith [hJ0p, hprod, hC_eq]
    rw [le_div_iff₀ (sq_pos_of_pos hu0)]
    exact hnum
  have hIoc_val : ∫ u in Ioc (a / Real.sqrt p) (b / Real.sqrt p), C * u ^ 2 =
      Real.exp (-(b ^ 2 / 4)) * (1 - b ^ 4 / 400) * ((b ^ 3 - a ^ 3) / 200) / Real.sqrt p := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le
        (div_le_div_of_nonneg_right hab hsqrt_pos.le), integral_pow]
    have hsq3 : Real.sqrt p ^ 3 = p * Real.sqrt p := by
      rw [pow_succ, Real.sq_sqrt hp_pos.le]
    dsimp only [C]
    rw [div_pow, div_pow, hsq3]
    field_simp [hsqrt_pos.ne', hp_pos.ne']
    ring
  exact hIoc_val.symm.le.trans hmono

private lemma integral_Ioc_caseC_lower {s : ℝ} (hs0 : 0 < s) (hp3 : 3 < 1 / s ^ 2) :
    (2 : ℝ) ^ (-(1 / s ^ 2 - 2)) * (2305 / 100000) ≤ ∫ u in Ioc (0 : ℝ) (12 / 5),
      (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2 := by
  set p : ℝ := 1 / s ^ 2
  have hp_pos : 0 < p := by positivity
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hint_diff := integrableOn_exp_sub_abs_besselJ_Ioc hs0
  have hb_le12 : (5 / 2 : ℝ) / Real.sqrt p ≤ 12 / 5 := by
    have hsq : ((5 / 2 : ℝ) / Real.sqrt p) ^ 2 ≤ (12 / 5 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hp_pos.le, div_le_iff₀ hp_pos]
      linarith
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) hsqrt_pos.le]
  have h35 : (3 / 2 : ℝ) / Real.sqrt p ≤ (5 / 2 : ℝ) / Real.sqrt p := by
    gcongr; norm_num
  have hrestrict : ∫ u in Ioc (0 : ℝ) ((5 / 2 : ℝ) / Real.sqrt p),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 ≤
      ∫ u in Ioc (0 : ℝ) (12 / 5),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    refine setIntegral_mono_set hint_diff ?_
      (Eventually.of_forall fun u hu ↦ ⟨hu.left, hu.right.trans hb_le12⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact integrand_nonneg_on_Ioc hs0 hu.left hu.right
  have hunion : ∫ u in Ioc (0 : ℝ) ((5 / 2 : ℝ) / Real.sqrt p),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 =
      (∫ u in Ioc ((0 : ℝ) / Real.sqrt p) ((3 / 2 : ℝ) / Real.sqrt p),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2) +
      ∫ u in Ioc ((3 / 2 : ℝ) / Real.sqrt p) ((5 / 2 : ℝ) / Real.sqrt p),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    rw [zero_div, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_diff.mono_set (Ioc_subset_Ioc_right (h35.trans hb_le12)))
        (hint_diff.mono_set (Ioc_subset_Ioc (by positivity) hb_le12)),
      Ioc_union_Ioc_eq_Ioc (by positivity) h35]
  have hs1 := integral_Ioc_caseC_slice hs0 hp3 (a := 0) (b := 3 / 2)
    le_rfl (by norm_num) (by norm_num)
  have hs2 := integral_Ioc_caseC_slice hs0 hp3 (a := 3 / 2) (b := 5 / 2)
    (by norm_num) (by norm_num) le_rfl
  have hexp9 : expNegPartialSum 6 (9 / 16) ≤ Real.exp (-((3 / 2 : ℝ) ^ 2 / 4)) := by
    rw [show (3 / 2 : ℝ) ^ 2 / 4 = 9 / 16 by norm_num]
    exact (exp_neg_alternating_bounds 3).left (9 / 16) (by norm_num)
  have hexp25 : expNegPartialSum 8 (25 / 16) ≤ Real.exp (-((5 / 2 : ℝ) ^ 2 / 4)) := by
    rw [show (5 / 2 : ℝ) ^ 2 / 4 = 25 / 16 by norm_num]
    exact (exp_neg_alternating_bounds 4).left (25 / 16) (by norm_num)
  have hc1 : expNegPartialSum 6 (9 / 16) * (1 - (3 / 2 : ℝ) ^ 4 / 400) *
        (((3 / 2 : ℝ) ^ 3 - 0 ^ 3) / 200) ≤
      Real.exp (-((3 / 2 : ℝ) ^ 2 / 4)) * (1 - (3 / 2 : ℝ) ^ 4 / 400) *
        (((3 / 2 : ℝ) ^ 3 - 0 ^ 3) / 200) := by
    gcongr
  have hc2 : expNegPartialSum 8 (25 / 16) * (1 - (5 / 2 : ℝ) ^ 4 / 400) *
        (((5 / 2 : ℝ) ^ 3 - (3 / 2 : ℝ) ^ 3) / 200) ≤
      Real.exp (-((5 / 2 : ℝ) ^ 2 / 4)) * (1 - (5 / 2 : ℝ) ^ 4 / 400) *
        (((5 / 2 : ℝ) ^ 3 - (3 / 2 : ℝ) ^ 3) / 200) := by
    gcongr
  have hsum_num : (21 / 1000 : ℝ) ≤
      expNegPartialSum 6 (9 / 16) * (1 - (3 / 2 : ℝ) ^ 4 / 400) *
        (((3 / 2 : ℝ) ^ 3 - 0 ^ 3) / 200) +
      expNegPartialSum 8 (25 / 16) * (1 - (5 / 2 : ℝ) ^ 4 / 400) *
        (((5 / 2 : ℝ) ^ 3 - (3 / 2 : ℝ) ^ 3) / 200) := by
    simp only [expNegPartialSum, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hslice_sum : (21 / 1000 : ℝ) / Real.sqrt p ≤
      ∫ u in Ioc (0 : ℝ) ((5 / 2 : ℝ) / Real.sqrt p),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    rw [hunion]
    have hdiv : (21 / 1000 : ℝ) / Real.sqrt p ≤
        Real.exp (-((3 / 2 : ℝ) ^ 2 / 4)) * (1 - (3 / 2 : ℝ) ^ 4 / 400) *
          (((3 / 2 : ℝ) ^ 3 - 0 ^ 3) / 200) / Real.sqrt p +
        Real.exp (-((5 / 2 : ℝ) ^ 2 / 4)) * (1 - (5 / 2 : ℝ) ^ 4 / 400) *
          (((5 / 2 : ℝ) ^ 3 - (3 / 2 : ℝ) ^ 3) / 200) / Real.sqrt p := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hsum_num.trans (add_le_add hc1 hc2)) hsqrt_pos.le
    exact hdiv.trans (add_le_add hs1 hs2)
  have htail_cmp : (2 : ℝ) ^ (-(p - 2)) * (2305 / 100000) ≤ (21 / 1000 : ℝ) / Real.sqrt p := by
    have hpow := two_rpow_neg_sub_two_le hp3
    have hsqrt3 : Real.sqrt 3 * (2305 / 100000) ≤ 42 / 1000 := by
      have h : Real.sqrt 3 ≤ (42 / 1000 : ℝ) / (2305 / 100000) :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    calc (2 : ℝ) ^ (-(p - 2)) * (2305 / 100000)
        ≤ (Real.sqrt 3 / (2 * Real.sqrt p)) * (2305 / 100000) := by gcongr
      _ = (Real.sqrt 3 * (2305 / 100000)) / (2 * Real.sqrt p) := by ring
      _ ≤ (42 / 1000 : ℝ) / (2 * Real.sqrt p) := by gcongr
      _ = (21 / 1000 : ℝ) / Real.sqrt p := by ring
  exact htail_cmp.trans (hslice_sum.trans hrestrict)

/-! ### 6. Sharp Lower Bound on $(0, 1 / \sqrt{2}]$ -/

private lemma rpow_two_neg_le {u : ℝ} {p : ℝ} (hu : 12 / 5 ≤ u) (hp : 2 ≤ p) :
    |Real.besselJ 0 u| ^ p ≤ (2 : ℝ) ^ (-(p - 2)) * Real.besselJ 0 u ^ 2 := by
  by_cases hJ : Real.besselJ 0 u = 0
  · rw [hJ, abs_zero, Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero]
  · have hpos : 0 < |Real.besselJ 0 u| := abs_pos.mpr hJ
    have hhalf : |Real.besselJ 0 u| ≤ 1 / 2 := abs_besselJ_zero_le_half hu
    have hsplit : |Real.besselJ 0 u| ^ p = |Real.besselJ 0 u| ^ (p - 2) * Real.besselJ 0 u ^ 2 := by
      rw [← sq_abs (Real.besselJ 0 u), ← Real.rpow_two |Real.besselJ 0 u|, ← Real.rpow_add hpos,
        sub_add_cancel]
    have hpow : |Real.besselJ 0 u| ^ (p - 2) ≤ (2 : ℝ) ^ (-(p - 2)) := by
      calc |Real.besselJ 0 u| ^ (p - 2)
          ≤ (1 / 2 : ℝ) ^ (p - 2) := Real.rpow_le_rpow hpos.le hhalf (by linarith)
        _ = (2⁻¹ : ℝ) ^ (p - 2) := by norm_num
        _ = (2 : ℝ) ^ (-(p - 2)) := by rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-- **Sharp lower bound for the planar Haagerup--Nazarov--Podkorytov coordinate functional.**
For every $s \in (0, 1 / \sqrt{2}]$, $\sqrt{\pi} / 2 \le \Phi(s)$. -/
theorem sqrt_pi_div_two_le_planarHaagerupFun {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1 / Real.sqrt 2) :
    Real.sqrt Real.pi / 2 ≤ planarHaagerupFun s := by
  set p : ℝ := 1 / s ^ 2
  have hs_sq_hi : s ^ 2 ≤ 1 / 2 := by
    have h := mul_self_le_mul_self hs0.le hs1
    rw [← sq, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h
  have hp2 : 2 ≤ p := by
    dsimp only [p]; rw [le_div_iff₀ (sq_pos_of_pos hs0)]; linarith
  have hint_bessel := integrableOn_one_sub_abs_besselJ_zero_rpow_div_sq hs0
  have hint_gauss := integrableOn_one_sub_exp_neg_div_sq hs0
  have hint_diff : IntegrableOn
      (fun u : ℝ ↦ (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2)
      (Ioi 0) := by
    refine (hint_bessel.sub hint_gauss).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply, p]
    ring
  have hPhi_eq : planarHaagerupFun s = Real.sqrt Real.pi / 2 +
      s * ∫ u in Ioi (0 : ℝ),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    rw [planarHaagerupFun_def, ← integral_Ioi_one_sub_exp_neg_div_sq hs0, ← mul_add,
      ← integral_add hint_gauss hint_diff]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  have hsplit : ∫ u in Ioi (0 : ℝ),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 =
      (∫ u in Ioc (0 : ℝ) (12 / 5),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2) +
      ∫ u in Ioi (12 / 5 : ℝ),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 12 / 5),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_diff.mono_set Ioc_subset_Ioi_self)
        (hint_diff.mono_set (Ioi_subset_Ioi (by norm_num)))]
  have htail_lb : -(2 : ℝ) ^ (-(p - 2)) * (2305 / 100000) ≤
      ∫ u in Ioi (12 / 5 : ℝ),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    have h1 : ∫ u in Ioi (12 / 5 : ℝ),
          (-(2 : ℝ) ^ (-(p - 2))) * (Real.besselJ 0 u ^ 2 / u ^ 2) ≤
        ∫ u in Ioi (12 / 5 : ℝ),
          (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
      refine setIntegral_mono_on (integrableOn_sq_besselJ_zero_div_sq_tail.const_mul _)
        (hint_diff.mono_set (Ioi_subset_Ioi (by norm_num))) measurableSet_Ioi fun u hu ↦ ?_
      have hpow := rpow_two_neg_le hu.le hp2
      have hexp_pos : 0 < Real.exp (-(u ^ 2) / (4 * s ^ 2)) := Real.exp_pos _
      rw [show (-(2 : ℝ) ^ (-(p - 2))) * (Real.besselJ 0 u ^ 2 / u ^ 2) =
        (-((2 : ℝ) ^ (-(p - 2)) * Real.besselJ 0 u ^ 2)) / u ^ 2 by ring]
      gcongr
      linarith
    rw [integral_const_mul] at h1
    have h2 : -(2 : ℝ) ^ (-(p - 2)) * (2305 / 100000) ≤
        -(2 : ℝ) ^ (-(p - 2)) * ∫ u in Ioi (12 / 5 : ℝ), Real.besselJ 0 u ^ 2 / u ^ 2 := by
      have hpos : 0 ≤ (2 : ℝ) ^ (-(p - 2)) := by positivity
      have hle := integral_Ioi_sq_besselJ_zero_div_sq_le
      nlinarith
    exact h2.trans h1
  have hIoc_lb : (2 : ℝ) ^ (-(p - 2)) * (2305 / 100000) ≤
      ∫ u in Ioc (0 : ℝ) (12 / 5),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    rcases lt_or_ge (3 : ℝ) p with hp3 | hp3
    · exact integral_Ioc_caseC_lower hs0 hp3
    · rcases lt_or_ge (5 / 2 : ℝ) p with hp52 | hp52
      · exact integral_Ioc_caseB_lower hs0 hp52 hp3
      · exact integral_Ioc_caseA_lower hs0 hp2 hp52
  rw [hPhi_eq, hsplit]
  have hsum_nn : 0 ≤ (∫ u in Ioc (0 : ℝ) (12 / 5),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2) +
      ∫ u in Ioi (12 / 5 : ℝ),
        (Real.exp (-(u ^ 2) / (4 * s ^ 2)) - |Real.besselJ 0 u| ^ p) / u ^ 2 := by
    linarith [htail_lb, hIoc_lb]
  linarith [mul_nonneg hs0.le hsum_nn]

private lemma planarHaagerupFun_witness :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / Real.sqrt 2 ∧ Real.sqrt Real.pi / 2 ≤ planarHaagerupFun s := by
  have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [one_div_le_one_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨1 / 2, hs0, hs1, sqrt_pi_div_two_le_planarHaagerupFun hs0 hs1⟩

end PaperLib.ProbabilityTheory

end

end

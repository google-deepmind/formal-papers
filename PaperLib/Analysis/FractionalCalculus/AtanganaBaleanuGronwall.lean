/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanu

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Atangana–Baleanu Integration by Parts, Kato Inequality, and Grönwall Theory

Establishes kernel positivity and differentiability bounds, scalar integration by parts for
`MeasureTheory.atanganaBaleanuCaputoDeriv` on `AbsolutelyContinuousOnInterval`, maximum and
minimum principles, the stepwise maximum lower bound, the fractional Kato inequality, the
sub-critical nonpositivity comparison principle, the Atangana–Baleanu Grönwall inequality, and
its critical-threshold sharpness counterexample at $L = B / (1 - \alpha)$. All results are
proved unconditionally under standard Lean axioms.

## Main results

* `MeasureTheory.mittagLefflerOne_abKernel_pos`,
  `MeasureTheory.mittagLefflerOne_abKernel_le_one`,
  `MeasureTheory.hasDerivAt_mittagLefflerOne_abKernel`,
  `MeasureTheory.deriv_mittagLefflerOne_abKernel_pos`,
  `MeasureTheory.absolutelyContinuousOnInterval_mittagLefflerOne_abKernel`: kernel bounds and
  absolute continuity of $s \mapsto E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}(x - s)^\alpha\bigr)$.
* `MeasureTheory.atanganaBaleanuCaputoDeriv_eq_sub_integral`,
  `MeasureTheory.atanganaBaleanuCaputoDeriv_nonneg_of_nonpos`,
  `MeasureTheory.atanganaBaleanuCaputoDeriv_nonpos_of_nonneg`,
  `MeasureTheory.atanganaBaleanuCaputoDeriv_nonneg_of_isMaxOn`,
  `MeasureTheory.atanganaBaleanuCaputoDeriv_nonpos_of_isMinOn`,
  `MeasureTheory.mul_mittagLefflerOne_le_atanganaBaleanuCaputoDeriv`,
  `MeasureTheory.atanganaBaleanuCaputoDeriv_abs_le`: scalar integration by parts, extremum
  principles, stepwise lower bound, and fractional Kato inequality.
* `MeasureTheory.nonpos_of_atanganaBaleanuCaputoDeriv_le_mul`,
  `MeasureTheory.le_mul_mittagLefflerOne_of_atanganaBaleanuCaputoDeriv_le`,
  `MeasureTheory.atanganaBaleanuCaputoDeriv_sub_sq_le_critical_mul`: sub-critical comparison,
  Atangana–Baleanu Grönwall inequality, and critical-threshold sharpness counterexample.

## References

* A. Atangana and D. Băleanu, *New fractional derivatives with nonlocal and non-singular kernel:
  Theory and application to heat transfer model*, Thermal Science **20** (2016), no. 2, 763–769,
  `doi:10.2298/tsci160111018a`.
* N. Aguila-Camacho, M. A. Duarte-Mermoud, and J. A. Gallegos, *Lyapunov functions for fractional
  order systems*, Commun. Nonlinear Sci. Numer. Simul. **19** (2014), no. 9, 2951–2957,
  `doi:10.1016/j.cnsns.2014.01.022`.
* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics,
  vol. 2004, Springer-Verlag, Berlin, 2010, `doi:10.1007/978-3-642-14574-2`.
* R. Gorenflo, A. A. Kilbas, F. Mainardi, and S. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer Monographs in Mathematics, Springer, Berlin, 2014,
  `doi:10.1007/978-3-662-43930-2`.
* Kishor D. Kucche, Sagar T. Sutar, *Analysis of Nonlinear Fractional Differential Equations
  Involving Atangana-Baleanu-Caputo Derivative*, arXiv:2007.09132 (2020) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Real Topology

namespace MeasureTheory

section ScalarIBPAndGronwall

private lemma uIcc_subset_uIcc_of_le_right {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    uIcc a b ⊆ uIcc a c := by
  rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]
  exact Icc_subset_Icc_right hbc

private lemma uIcc_subset_uIcc_of_le_left {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    uIcc b c ⊆ uIcc a c := by
  rw [uIcc_of_le hbc, uIcc_of_le (hab.trans hbc)]
  exact Icc_subset_Icc_left hab

/-- Strict positivity of $E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}(x - s)^\alpha\bigr)$ for
$0 < \alpha < 1$ and $s \le x$. -/
theorem mittagLefflerOne_abKernel_pos {α x s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsx : s ≤ x) :
    0 < Real.mittagLefflerOne α (-(α / (1 - α)) * (x - s) ^ α) := by
  rw [Real.mittagLefflerOne_def, neg_mul]
  exact Real.mittagLeffler_neg_pos hα0 hα1.le hα1.le
    (mul_nonneg (div_nonneg hα0.le (sub_pos.mpr hα1).le) (Real.rpow_nonneg (sub_nonneg.mpr hsx) _))

/-- Upper bound $E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}(x - s)^\alpha\bigr) \le 1$ for
$0 < \alpha < 1$ and $s \le x$. -/
theorem mittagLefflerOne_abKernel_le_one {α x s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsx : s ≤ x) :
    Real.mittagLefflerOne α (-(α / (1 - α)) * (x - s) ^ α) ≤ 1 := by
  rw [Real.mittagLefflerOne_def, neg_mul]
  simpa only [Real.Gamma_one, inv_one] using Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1.le hα1.le
    (mul_nonneg (div_nonneg hα0.le (sub_pos.mpr hα1).le) (Real.rpow_nonneg (sub_nonneg.mpr hsx) _))

/-- Derivative of $s \mapsto E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}(x - s)^\alpha\bigr)$ on
$(-\infty, x)$ for $\alpha > 0$. -/
theorem hasDerivAt_mittagLefflerOne_abKernel {α x s : ℝ} (hα : 0 < α) (hsx : s < x) :
    HasDerivAt
      (fun u : ℝ ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (x - u) ^ α))
      ((α / (1 - α)) * (x - s) ^ (α - 1) *
        Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α)) s :=
  ((Real.hasDerivAt_mittagLefflerOne_mul_rpow hα (-(α / (1 - α)))
    (sub_pos.mpr hsx)).comp s ((hasDerivAt_id' s).const_sub x)).congr_deriv (by ring)

private lemma ae_hasDerivAt_mittagLefflerOne_abKernel {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    ∀ᵐ s, s ∈ uIoc a x →
      HasDerivAt
        (fun u : ℝ ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (x - u) ^ α))
        ((α / (1 - α)) * (x - s) ^ (α - 1) *
          Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α)) s := by
  have hne : ∀ᵐ s : ℝ, s ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with s hsx hmem
  rw [uIoc_of_le hax] at hmem
  exact hasDerivAt_mittagLefflerOne_abKernel hα (lt_of_le_of_ne hmem.2 hsx)

/-- Strict positivity of the kernel derivative on $(-\infty, x)$ for $0 < \alpha < 1$. -/
theorem deriv_mittagLefflerOne_abKernel_pos {α x s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hsx : s < x) :
    0 < (α / (1 - α)) * (x - s) ^ (α - 1) *
      Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α) := by
  have hxs : 0 < x - s := sub_pos.mpr hsx
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hml : 0 < Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α) := by
    rw [neg_mul]
    exact Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl
      (mul_nonneg (div_nonneg hα0.le h1α.le) (Real.rpow_nonneg hxs.le _))
  exact mul_pos (mul_pos (div_pos hα0 h1α) (Real.rpow_pos_of_pos hxs _)) hml

private lemma intervalIntegrable_deriv_mittagLefflerOne_abKernel
    {α a b x : ℝ} (hα : 0 < α) (hab : a ≤ b) (hbx : b ≤ x) :
    IntervalIntegrable (fun s : ℝ ↦ (α / (1 - α)) * (x - s) ^ (α - 1) *
      Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α)) volume a b := by
  have hpow : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ (α - 1)) volume a b := by
    have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a) (r := α - 1)
      (by linarith)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ (α - 1)) volume a x := by
      simpa [sub_self] using (h0.comp_sub_left x).symm
    exact h1.mono_set (uIcc_subset_uIcc_of_le_right hab hbx)
  have hcont : ContinuousOn
      (fun s : ℝ ↦ (α / (1 - α)) * Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α))
      (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul ((Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr hα.le)))
  exact (hpow.continuousOn_mul hcont).congr fun s _ ↦ by ring

/-- For $\alpha > 0$ and $a \le x$, the AB Mittag-Leffler kernel is absolutely continuous on
$[a, x]$. -/
theorem absolutelyContinuousOnInterval_mittagLefflerOne_abKernel
    {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    AbsolutelyContinuousOnInterval
      (fun s : ℝ ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (x - s) ^ α)) a x := by
  have hcont : ContinuousOn
      (fun s : ℝ ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (x - s) ^ α)) (uIcc a x) := by
    rw [uIcc_of_le hax]
    exact (Real.contDiff_mittagLefflerOne hα).continuous.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr hα.le))
  refine hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
    (fun s hs ↦ ?_) (intervalIntegrable_deriv_mittagLefflerOne_abKernel hα hax le_rfl)
  rw [min_eq_left hax, max_eq_right hax, sdiff_empty] at hs
  exact hasDerivAt_mittagLefflerOne_abKernel hα hs.2

/-- **Scalar integration-by-parts formula** for `atanganaBaleanuCaputoDeriv` on an absolutely
continuous function $m : \mathbb{R} \to \mathbb{R}$ over $[a, x]$ ($\alpha > 0$, $a \le x$). -/
theorem atanganaBaleanuCaputoDeriv_eq_sub_integral {B α a x : ℝ} {m : ℝ → ℝ}
    (hα : 0 < α) (hax : a ≤ x) (hm : AbsolutelyContinuousOnInterval m a x) :
    atanganaBaleanuCaputoDeriv B α a m x = (B / (1 - α)) *
      (m x - Real.mittagLefflerOne α (-(α / (1 - α)) * (x - a) ^ α) * m a -
        ∫ s in a..x, ((α / (1 - α)) * (x - s) ^ (α - 1) *
          Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α)) * m s) := by
  rcases eq_or_lt_of_le hax with rfl | _
  · simp [Real.zero_rpow hα.ne']
  · have hmm' : ∀ᵐ s, s ∈ uIoc a x → HasDerivAt m (deriv m s) s := by
      filter_upwards [hm.ae_differentiableAt] with s hs hmem
      exact (hs (uIoc_subset_uIcc hmem)).hasDerivAt
    have hibp := (absolutelyContinuousOnInterval_mittagLefflerOne_abKernel hα
      hax).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hm
      (ae_hasDerivAt_mittagLefflerOne_abKernel hα hax) hmm'
    have hkx : Real.mittagLefflerOne α (-(α / (1 - α)) * (x - x) ^ α) = 1 := by
      simp [Real.zero_rpow hα.ne']
    rw [hkx, one_mul] at hibp
    rw [atanganaBaleanuCaputoDeriv_def, smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hax]
    congr 1

/-- Nonnegativity of `atanganaBaleanuCaputoDeriv` at a zero approached from below. -/
theorem atanganaBaleanuCaputoDeriv_nonneg_of_nonpos {B α a x : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hax : a < x)
    (hm : AbsolutelyContinuousOnInterval m a x) (hmx : m x = 0)
    (hms : ∀ s ∈ Ico a x, m s ≤ 0) :
    0 ≤ atanganaBaleanuCaputoDeriv B α a m x := by
  rw [atanganaBaleanuCaputoDeriv_eq_sub_integral hα0 hax.le hm, hmx]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hka := mittagLefflerOne_abKernel_pos hα0 hα1 hax.le (x := x) (s := a)
  have hma : m a ≤ 0 := hms a ⟨le_rfl, hax⟩
  have hint_le : ∫ s in a..x, ((α / (1 - α)) * (x - s) ^ (α - 1) *
      Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α)) * m s ≤ 0 := by
    rw [intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonpos measurableSet_Ioo fun s hs ↦
      mul_nonpos_of_nonneg_of_nonpos (deriv_mittagLefflerOne_abKernel_pos hα0 hα1 hs.2).le
        (hms s (Ioo_subset_Ico_self hs))
  refine mul_nonneg (div_pos hB h1α).le ?_
  nlinarith

/-- Nonpositivity of `atanganaBaleanuCaputoDeriv` at a zero approached from above. -/
theorem atanganaBaleanuCaputoDeriv_nonpos_of_nonneg {B α a x : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hax : a < x)
    (hm : AbsolutelyContinuousOnInterval m a x) (hmx : m x = 0)
    (hms : ∀ s ∈ Ico a x, 0 ≤ m s) :
    atanganaBaleanuCaputoDeriv B α a m x ≤ 0 := by
  have h := atanganaBaleanuCaputoDeriv_nonneg_of_nonpos (B := B) hα0 hα1 hB hax hm.neg
    (by simp [hmx]) (fun s hs ↦ neg_nonpos.mpr (hms s hs))
  rw [atanganaBaleanuCaputoDeriv_neg] at h
  exact neg_nonneg.mp h

/-- **Maximum principle for `atanganaBaleanuCaputoDeriv`**. -/
theorem atanganaBaleanuCaputoDeriv_nonneg_of_isMaxOn {B α a b x₀ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hm : AbsolutelyContinuousOnInterval m a b) (hx₀ : x₀ ∈ Icc a b)
    (hmax : IsMaxOn m (Icc a b) x₀) :
    0 ≤ atanganaBaleanuCaputoDeriv B α a m x₀ := by
  rcases eq_or_lt_of_le hx₀.1 with rfl | hax₀
  · simp
  · have hm' := (hm.mono (uIcc_subset_uIcc_of_le_right hax₀.le hx₀.2)).sub
      ((LipschitzWith.const (m x₀)).lipschitzOnWith.absolutelyContinuousOnInterval)
    rw [← atanganaBaleanuCaputoDeriv_sub_const B α a m (m x₀) x₀]
    exact atanganaBaleanuCaputoDeriv_nonneg_of_nonpos hα0 hα1 hB hax₀ hm' (sub_self _)
      fun s hs ↦ sub_nonpos.mpr (hmax ⟨hs.1, hs.2.le.trans hx₀.2⟩)

/-- **Minimum principle for `atanganaBaleanuCaputoDeriv`**. -/
theorem atanganaBaleanuCaputoDeriv_nonpos_of_isMinOn {B α a b x₀ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hm : AbsolutelyContinuousOnInterval m a b) (hx₀ : x₀ ∈ Icc a b)
    (hmin : IsMinOn m (Icc a b) x₀) :
    atanganaBaleanuCaputoDeriv B α a m x₀ ≤ 0 := by
  have h := atanganaBaleanuCaputoDeriv_nonneg_of_isMaxOn (B := B) hα0 hα1 hB hm.neg hx₀ hmin.neg
  rw [atanganaBaleanuCaputoDeriv_neg] at h
  exact neg_nonneg.mp h

/-- **Stepwise maximum lower bound**: if $m \le 0$ on $[a, t_0]$ and $m \le m(x)$ on $[t_0, x]$,
then $\frac{B}{1 - \alpha} E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}(x - t_0)^\alpha\bigr) m(x) \le
({}^{\mathrm{ABC}} D_{a^+}^\alpha m)(x)$. -/
theorem mul_mittagLefflerOne_le_atanganaBaleanuCaputoDeriv {B α a t₀ x : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hat₀ : a ≤ t₀) (ht₀x : t₀ ≤ x)
    (hm : AbsolutelyContinuousOnInterval m a x)
    (h_nonpos : ∀ s ∈ Icc a t₀, m s ≤ 0) (h_le : ∀ s ∈ Icc t₀ x, m s ≤ m x) :
    (B / (1 - α)) * Real.mittagLefflerOne α (-(α / (1 - α)) * (x - t₀) ^ α) * m x ≤
      atanganaBaleanuCaputoDeriv B α a m x := by
  have hax : a ≤ x := hat₀.trans ht₀x
  let k : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (x - s) ^ α)
  let k' : ℝ → ℝ := fun s ↦ (α / (1 - α)) * (x - s) ^ (α - 1) *
    Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α)
  rw [atanganaBaleanuCaputoDeriv_eq_sub_integral hα0 hax hm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hB (sub_pos.mpr hα1)).le
  have hk'_ax := intervalIntegrable_deriv_mittagLefflerOne_abKernel (x := x) hα0 hax le_rfl
  have hint_full : IntervalIntegrable (fun s ↦ k' s * m s) volume a x :=
    hk'_ax.mul_continuousOn hm.continuousOn
  have hsub1 : uIcc a t₀ ⊆ uIcc a x := uIcc_subset_uIcc_of_le_right hat₀ ht₀x
  have hsub2 : uIcc t₀ x ⊆ uIcc a x := uIcc_subset_uIcc_of_le_left hat₀ ht₀x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_full.mono_set hsub1)
    (hint_full.mono_set hsub2)]
  have hka_mul : k a * m a ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mittagLefflerOne_abKernel_pos hα0 hα1 hax).le
      (h_nonpos a ⟨le_rfl, hat₀⟩)
  have hi1 : ∫ s in a..t₀, k' s * m s ≤ 0 := by
    rw [intervalIntegral.integral_of_le hat₀, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonpos measurableSet_Ioo fun s hs ↦
      mul_nonpos_of_nonneg_of_nonpos
        (deriv_mittagLefflerOne_abKernel_pos hα0 hα1 (hs.2.trans_le ht₀x)).le
        (h_nonpos s (Ioo_subset_Icc_self hs))
  have hi2 : ∫ s in t₀..x, k' s * m s ≤ (1 - k t₀) * m x := by
    calc ∫ s in t₀..x, k' s * m s
        ≤ ∫ s in t₀..x, k' s * m x := by
          rw [intervalIntegral.integral_of_le ht₀x, intervalIntegral.integral_of_le ht₀x,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀x).mp (hint_full.mono_set hsub2))
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀x).mp
              ((hk'_ax.mono_set hsub2).mul_const (m x)))
            measurableSet_Ioo fun s hs ↦
              mul_le_mul_of_nonneg_left (h_le s (Ioo_subset_Icc_self hs))
                (deriv_mittagLefflerOne_abKernel_pos hα0 hα1 hs.2).le
      _ = (∫ s in t₀..x, k' s) * m x := intervalIntegral.integral_mul_const _ _
      _ = (1 - k t₀) * m x := by
          congr 1
          rw [(absolutelyContinuousOnInterval_mittagLefflerOne_abKernel hα0
            ht₀x).integral_eq_sub_of_ae_hasDerivAt
            (ae_hasDerivAt_mittagLefflerOne_abKernel hα0 ht₀x)]
          simp [k, Real.zero_rpow hα0.ne']
  change k t₀ * m x ≤ m x - k a * m a - ((∫ s in a..t₀, k' s * m s) + ∫ s in t₀..x, k' s * m s)
  linarith

private lemma atanganaBaleanuCaputoDeriv_abs_le_self_of_nonneg {B α a x : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hax : a ≤ x)
    (hm : AbsolutelyContinuousOnInterval m a x) (hmx : 0 ≤ m x) :
    atanganaBaleanuCaputoDeriv B α a (fun t ↦ |m t|) x ≤
      atanganaBaleanuCaputoDeriv B α a m x := by
  have hm_abs : AbsolutelyContinuousOnInterval (fun t ↦ |m t|) a x := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hm
  rw [atanganaBaleanuCaputoDeriv_eq_sub_integral hα0 hax hm_abs,
    atanganaBaleanuCaputoDeriv_eq_sub_integral hα0 hax hm, abs_of_nonneg hmx]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hB (sub_pos.mpr hα1)).le
  let k' : ℝ → ℝ := fun s ↦ (α / (1 - α)) * (x - s) ^ (α - 1) *
    Real.mittagLeffler α α (-(α / (1 - α)) * (x - s) ^ α)
  have hk' := intervalIntegrable_deriv_mittagLefflerOne_abKernel (x := x) hα0 hax le_rfl
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (m a))
    (mittagLefflerOne_abKernel_pos hα0 hα1 hax).le
  have h2 : ∫ s in a..x, k' s * m s ≤ ∫ s in a..x, k' s * |m s| := by
    rw [intervalIntegral.integral_of_le hax, intervalIntegral.integral_of_le hax,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp
        (hk'.mul_continuousOn hm.continuousOn))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp
        (hk'.mul_continuousOn hm_abs.continuousOn))
      measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonneg_left (le_abs_self (m s))
          (deriv_mittagLefflerOne_abKernel_pos hα0 hα1 hs.2).le
  change m x - Real.mittagLefflerOne α (-(α / (1 - α)) * (x - a) ^ α) * |m a| -
      (∫ s in a..x, k' s * |m s|) ≤
    m x - Real.mittagLefflerOne α (-(α / (1 - α)) * (x - a) ^ α) * m a -
      (∫ s in a..x, k' s * m s)
  linarith

/-- **Fractional Kato inequality** for `atanganaBaleanuCaputoDeriv`:
$({}^{\mathrm{ABC}} D_{a^+}^\alpha |m|)(x) \le |({}^{\mathrm{ABC}} D_{a^+}^\alpha m)(x)|$. -/
theorem atanganaBaleanuCaputoDeriv_abs_le {B α a b x : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hm : AbsolutelyContinuousOnInterval m a b) (hx : x ∈ Icc a b) :
    atanganaBaleanuCaputoDeriv B α a (fun t ↦ |m t|) x ≤
      |atanganaBaleanuCaputoDeriv B α a m x| := by
  have hm_ax : AbsolutelyContinuousOnInterval m a x :=
    hm.mono (uIcc_subset_uIcc_of_le_right hx.1 hx.2)
  rcases le_or_gt 0 (m x) with hmx | hmx
  · exact (atanganaBaleanuCaputoDeriv_abs_le_self_of_nonneg hα0 hα1 hB hx.1 hm_ax hmx).trans
      (le_abs_self _)
  · have hneg := atanganaBaleanuCaputoDeriv_abs_le_self_of_nonneg (B := B) hα0 hα1 hB hx.1
      hm_ax.neg (neg_nonneg.mpr hmx.le)
    simp only [Pi.neg_apply, abs_neg] at hneg
    rw [atanganaBaleanuCaputoDeriv_neg] at hneg
    exact hneg.trans (neg_le_abs _)

/-- **Sub-critical nonpositivity comparison principle**: if $0 < \alpha < 1$, $B > 0$,
$L < \frac{B}{1 - \alpha}$, $a \le b$, $m$ is absolutely continuous on $[a, b]$ with $m(a) \le 0$,
and $({}^{\mathrm{ABC}} D_{a^+}^\alpha m)(x) \le L m(x)$ wherever $m(x) > 0$, then $m \le 0$ on
$[a, b]$. -/
theorem nonpos_of_atanganaBaleanuCaputoDeriv_le_mul {B α L a b : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hL : L < B / (1 - α)) (hab : a ≤ b)
    (hm : AbsolutelyContinuousOnInterval m a b) (hma : m a ≤ 0)
    (hderiv : ∀ x ∈ Icc a b, 0 < m x → atanganaBaleanuCaputoDeriv B α a m x ≤ L * m x) :
    ∀ x ∈ Icc a b, m x ≤ 0 := by
  -- Step 1: Take the largest initial prefix `[a, t₀]` on which `m ≤ 0`.
  have hm_cont : ContinuousOn m (Icc a b) := by
    simpa only [uIcc_of_le hab] using hm.continuousOn
  let S : Set ℝ := {t ∈ Icc a b | ∀ s ∈ Icc a t, m s ≤ 0}
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, fun s hs ↦ by rw [le_antisymm hs.2 hs.1]; exact hma⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have hat₀ : a ≤ t₀ := le_csSup hS_bdd haS
  have ht₀b : t₀ ≤ b := csSup_le ⟨a, haS⟩ fun t ht ↦ ht.1.2
  have ht₀_val : m t₀ ≤ 0 := by
    rcases eq_or_lt_of_le hat₀ with hat₀_eq | hat₀_lt
    · rwa [← hat₀_eq]
    · have hmem_lt : Icc a b ∈ 𝓝[<] t₀ :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT hat₀_lt) fun u hu ↦ ⟨hu.1.le, hu.2.le.trans ht₀b⟩
      have htend : Tendsto m (𝓝[<] t₀) (𝓝 (m t₀)) :=
        (hm_cont.continuousWithinAt ⟨hat₀, ht₀b⟩).mono_of_mem_nhdsWithin hmem_lt
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hat₀_lt] with u hu
      obtain ⟨t, htS, hut⟩ := (lt_csSup_iff hS_bdd ⟨a, haS⟩).mp hu.2
      exact htS.2 u ⟨hu.1.le, hut.le⟩
  have ht₀_mem : ∀ s ∈ Icc a t₀, m s ≤ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact ht₀_val
    · obtain ⟨t, htS, hst⟩ := (lt_csSup_iff hS_bdd ⟨a, haS⟩).mp hlt
      exact htS.2 s ⟨hs.1, hst.le⟩
  rcases eq_or_lt_of_le ht₀b with h_eq | ht₀_lt
  · rwa [h_eq] at ht₀_mem
  · -- Step 2: If `t₀ < b`, contradict maximality via the stepwise lower bound near `t₀`.
    exfalso
    let φ : ℝ → ℝ := fun u ↦
      (B / (1 - α)) * Real.mittagLefflerOne α (-(α / (1 - α)) * u ^ α)
    have hφ_cont : Continuous φ :=
      continuous_const.mul ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)))
    have hφ0 : L < φ 0 := by
      simpa only [φ, Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero, mul_one] using hL
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hφ_cont.continuousAt.eventually (Ioi_mem_nhds hφ0))
    let t₁ : ℝ := min b (t₀ + δ / 2)
    have ht₀t₁ : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁b : t₁ ≤ b := min_le_left _ _
    have ht₁_not : t₁ ∉ S := fun h ↦ (le_csSup hS_bdd h).not_gt ht₀t₁
    have hex : ∃ s₁ ∈ Icc a t₁, 0 < m s₁ := by
      by_contra! hall
      exact ht₁_not ⟨⟨hat₀.trans ht₀t₁.le, ht₁b⟩, hall⟩
    obtain ⟨s₁, hs₁_mem, hs₁_pos⟩ := hex
    have hs₁_gt : t₀ < s₁ := by
      by_contra hle
      exact (ht₀_mem s₁ ⟨hs₁_mem.1, not_lt.mp hle⟩).not_gt hs₁_pos
    obtain ⟨x_star, hx_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨s₁, ⟨hs₁_gt.le, hs₁_mem.2⟩⟩ (hm_cont.mono (Icc_subset_Icc hat₀ ht₁b))
    have hmx_pos : 0 < m x_star := hs₁_pos.trans_le (hx_max ⟨hs₁_gt.le, hs₁_mem.2⟩)
    have hsub_ax : uIcc a x_star ⊆ uIcc a b :=
      uIcc_subset_uIcc_of_le_right (hat₀.trans hx_mem.1) (hx_mem.2.trans ht₁b)
    have hlow := mul_mittagLefflerOne_le_atanganaBaleanuCaputoDeriv (B := B) hα0 hα1 hB
      hat₀ hx_mem.1 (hm.mono hsub_ax) ht₀_mem fun s hs ↦ hx_max ⟨hs.1, hs.2.trans hx_mem.2⟩
    have hφ_gt : L < φ (x_star - t₀) :=
      hδ (y := x_star - t₀) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx_mem.1)]
        have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
        linarith [hx_mem.2])
    have hupp := hderiv x_star ⟨hat₀.trans hx_mem.1, hx_mem.2.trans ht₁b⟩ hmx_pos
    change φ (x_star - t₀) * m x_star ≤ atanganaBaleanuCaputoDeriv B α a m x_star at hlow
    nlinarith [mul_lt_mul_of_pos_right hφ_gt hmx_pos]

/-- **Atangana–Baleanu Grönwall inequality**: if $0 < \alpha < 1$, $B > 0$,
$0 \le L < \frac{B}{1 - \alpha}$, $a \le b$, $m$ is absolutely continuous on $[a, b]$ with
$0 \le m(a)$, and $({}^{\mathrm{ABC}} D_{a^+}^\alpha m)(x) \le L m(x)$ on $[a, b]$, then
$m(x) \le \frac{B}{B - (1 - \alpha) L} m(a)
E_\alpha\bigl(\frac{\alpha L}{B - (1 - \alpha) L}(x - a)^\alpha\bigr)$ on $[a, b]$. -/
theorem le_mul_mittagLefflerOne_of_atanganaBaleanuCaputoDeriv_le
    {B α L a b : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hL0 : 0 ≤ L) (hL : L < B / (1 - α)) (hab : a ≤ b)
    (hm : AbsolutelyContinuousOnInterval m a b) (hma : 0 ≤ m a)
    (hderiv : ∀ x ∈ Icc a b, atanganaBaleanuCaputoDeriv B α a m x ≤ L * m x) :
    ∀ x ∈ Icc a b, m x ≤ (B / (B - (1 - α) * L)) * m a *
      Real.mittagLefflerOne α ((α * L / (B - (1 - α) * L)) * (x - a) ^ α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hdenom : 0 < B - (1 - α) * L := by
    have := (lt_div_iff₀ h1α).mp hL
    linarith
  have hm_cont : ContinuousOn m (Icc a b) := by
    simpa only [uIcc_of_le hab] using hm.continuousOn
  have hD_cont := continuousOn_atanganaBaleanuCaputoDeriv_of_absolutelyContinuousOnInterval
    (B := B) hα0 hab hm
  let c : ℝ := (B / (B - (1 - α) * L)) * m a
  let w : ℝ := α * L / ((B - (1 - α) * L) * Real.Gamma α)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hc : 0 ≤ c := mul_nonneg (div_pos hB hdenom).le hma
  have hw : 0 ≤ w := div_nonneg (mul_nonneg hα0.le hL0) (mul_pos hdenom hGα).le
  -- Step 1: Apply the AB integral operator and left inversion to obtain a Volterra inequality.
  have hvolt : ∀ x ∈ Icc a b,
      m x ≤ c + (α * L / (B - (1 - α) * L)) * riemannLiouvilleIntegral α a m x := by
    intro x hx
    have hinv := atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv hα0 hα1 hB.ne' hx.1
      (hm.mono (uIcc_subset_uIcc_of_le_right hx.1 hx.2))
    have hmono := atanganaBaleanuIntegral_mono_on (B := B) hα0 hα1.le hB hx.1
      ((hD_cont.mono (Icc_subset_Icc_right hx.2)).riemannLiouvilleIntegrable hα0)
      (((hm_cont.mono (Icc_subset_Icc_right hx.2)).const_smul L).riemannLiouvilleIntegrable hα0)
      fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans hx.2⟩
    rw [hinv, atanganaBaleanuIntegral_const_smul, atanganaBaleanuIntegral_def] at hmono
    simp only [smul_eq_mul] at hmono
    have hmul_pos : 0 < B / (B - (1 - α) * L) := div_pos hB hdenom
    have hstep1 : ((B - (1 - α) * L) / B) * m x ≤
        m a + (α * L / B) * riemannLiouvilleIntegral α a m x := by
      have hid : m x - L * ((1 - α) / B * m x) = ((B - (1 - α) * L) / B) * m x := by
        field_simp [hB.ne']
      have hmul_split : L * ((1 - α) / B * m x + α / B * riemannLiouvilleIntegral α a m x) =
          L * ((1 - α) / B * m x) + (α * L / B) * riemannLiouvilleIntegral α a m x := by ring
      linarith
    calc m x = (B / (B - (1 - α) * L)) * (((B - (1 - α) * L) / B) * m x) := by
            field_simp [hB.ne', hdenom.ne']
      _ ≤ (B / (B - (1 - α) * L)) * (m a + (α * L / B) * riemannLiouvilleIntegral α a m x) :=
            mul_le_mul_of_nonneg_left hstep1 hmul_pos.le
      _ = c + (α * L / (B - (1 - α) * L)) * riemannLiouvilleIntegral α a m x := by
            dsimp [c]
            field_simp [hB.ne', hdenom.ne']
  -- Step 2: Shift to `[0, b - a]` and pass to the nonnegative part `u r := max (m (a + r)) 0`.
  let u : ℝ → ℝ := fun r ↦ max (m (a + r)) 0
  have hu_cont : ContinuousOn u (Icc 0 (b - a)) :=
    (hm_cont.comp (continuousOn_const.add continuousOn_id) fun r hr ↦
      ⟨by change a ≤ a + r; linarith [hr.1], by change a + r ≤ b; linarith [hr.2]⟩).sup
      continuousOn_const
  have hu_int : IntervalIntegrable u volume 0 (b - a) :=
    hu_cont.intervalIntegrable_of_Icc (sub_nonneg.mpr hab)
  have hstep_u : ∀ r ∈ Ioc 0 (b - a),
      u r ≤ c * r ^ ((1 : ℝ) - 1) + w * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s := by
    intro r hr
    rw [sub_self, Real.rpow_zero, mul_one]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s := by
      rw [intervalIntegral.integral_of_le hr.1.le]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (le_max_right _ _)
    refine max_le ?_ (add_nonneg hc (mul_nonneg hw hint_nn))
    have hxr : a + r ∈ Icc a b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hrl_eq : riemannLiouvilleIntegral α a m (a + r) =
        (Real.Gamma α)⁻¹ * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * m (a + s) := by
      rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [hr.1] : a ≤ a + r)]
      have hsh := intervalIntegral.integral_comp_add_left
        (fun t ↦ ((a + r - t) ^ (α - 1) / Real.Gamma α) • m t) a (a := 0) (b := r)
      simp only [add_zero] at hsh
      rw [← hsh, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smul_eq_mul, show a + r - (a + s) = r - s by ring]
      ring
    have hm_r_cont : ContinuousOn (fun s : ℝ ↦ m (a + s)) (uIcc 0 r) := by
      rw [uIcc_of_le hr.1.le]
      exact hm_cont.comp (continuousOn_const.add continuousOn_id) fun s hs ↦
        ⟨by change a ≤ a + s; linarith [hs.1], by change a + s ≤ b; linarith [hs.2, hr.2]⟩
    have hu_r_cont : ContinuousOn u (uIcc 0 r) := by
      rw [uIcc_of_le hr.1.le]
      exact hu_cont.mono (Icc_subset_Icc_right hr.2)
    have hpow_r : IntervalIntegrable (fun s : ℝ ↦ (r - s) ^ (α - 1)) volume 0 r := by
      simpa [sub_zero, sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (r := α - 1)
          (by linarith)).comp_sub_left r).symm
    have hint_le : ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * m (a + s) ≤
        ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s := by
      rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mp
          (hpow_r.mul_continuousOn hm_r_cont))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mp
          (hpow_r.mul_continuousOn hu_r_cont))
        measurableSet_Ioc fun s hs ↦
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    calc m (a + r)
        ≤ c + (α * L / (B - (1 - α) * L)) * riemannLiouvilleIntegral α a m (a + r) :=
          hvolt (a + r) hxr
      _ = c + w * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * m (a + s) := by
          rw [hrl_eq]
          dsimp [w]
          field_simp [hGα.ne']
      _ ≤ c + w * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s :=
          add_le_add_right (mul_le_mul_of_nonneg_left hint_le hw) c
  -- Step 3: Conclude by the weakly singular fractional Grönwall inequality.
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [sub_self, Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero, mul_one]
    have h1le : 1 ≤ B / (B - (1 - α) * L) :=
      (one_le_div hdenom).mpr (sub_le_self B (mul_nonneg h1α.le hL0))
    nlinarith
  · have hr_mem : x - a ∈ Ioc 0 (b - a) := ⟨sub_pos.mpr hax, sub_le_sub_right hx.2 a⟩
    have hgron := fractional_gronwall_rpow_mittagLeffler (g := fun _ ↦ w)
      hα0 zero_lt_one hc (fun _ _ ↦ le_max_right _ _) hu_int
      (fun _ _ ↦ hw) monotoneOn_const hstep_u hr_mem le_rfl
    rw [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero, mul_one,
      show w * Real.Gamma α = α * L / (B - (1 - α) * L) by dsimp [w]; field_simp [hGα.ne'],
      ← Real.mittagLefflerOne_def] at hgron
    have hmx_le : m x ≤ u (x - a) := by
      dsimp [u]
      rw [add_sub_cancel]
      exact le_max_left _ _
    exact hmx_le.trans hgron

/-- **Sharpness counterexample at the critical threshold $L = B / (1 - \alpha)$**. -/
theorem atanganaBaleanuCaputoDeriv_sub_sq_le_critical_mul {B α a b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hab : a < b) :
    let m : ℝ → ℝ := fun t ↦ (t - a) ^ 2
    AbsolutelyContinuousOnInterval m a b ∧ m a = 0 ∧
      (∀ x ∈ Icc a b, atanganaBaleanuCaputoDeriv B α a m x ≤ (B / (1 - α)) * m x) ∧ 0 < m b := by
  dsimp only
  have hm_cd : ContDiff ℝ 1 (fun t : ℝ ↦ (t - a) ^ 2) := by fun_prop
  have hm_ac := hm_cd.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := b)
  refine ⟨hm_ac, by ring, fun x hx ↦ ?_, sq_pos_of_pos (sub_pos.mpr hab)⟩
  rw [atanganaBaleanuCaputoDeriv_eq_sub_integral hα0 hx.1
    (hm_ac.mono (uIcc_subset_uIcc_of_le_right hx.1 hx.2))]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
  refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (div_pos hB (sub_pos.mpr hα1)).le
  rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (deriv_mittagLefflerOne_abKernel_pos hα0 hα1 hs.2).le (sq_nonneg _)

end ScalarIBPAndGronwall

end MeasureTheory

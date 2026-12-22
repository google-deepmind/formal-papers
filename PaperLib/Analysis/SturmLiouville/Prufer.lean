/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SturmLiouville.PruferCore

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.SturmLiouville.PruferComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Initial-Value Shooting and Sturm's Oscillation Theorem

This module establishes global $L^1$ Carathéodory initial-value shooting and Sturm's oscillation
theorem for regular Sturm–Liouville equations under separated boundary conditions.

## Main declarations

* `SturmLiouville.exists_slOdeSolOn_ivp`: shooting initial-value solver for $L^1$
  Sturm–Liouville equations `u'' = (q - λ) u`.
* `SturmLiouville.sturm_oscillation_ode`: Sturm's oscillation theorem showing that the `n`-th
  eigenfunction of an $L^2$-complete separated-boundary Sturm–Liouville problem has precisely `n`
  simple interior zeros in `(a, b)`.

## References

* Y. Sh. Ilyasov, N. F. Valeev, *On an inverse spectral problem and a generalized Sturm's nodal
  theorem for nonlinear boundary value problems*, arXiv:1809.00229 (2018) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace SturmLiouville

section ShootingAndOscillation

private def slOdeRhs (q : ℝ → ℝ) (lam : ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, (q t - lam) * z.1)

private def slOdeWeight (q : ℝ → ℝ) (lam : ℝ) (t : ℝ) : ℝ := 1 + |q t - lam|

private lemma isCaratheodoryLipschitzOn_slOdeRhs {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioo a b)) (lam : ℝ) :
    ODE.IsCaratheodoryLipschitzOn (slOdeRhs q lam) a b (slOdeWeight q lam) := by
  have hql_icc : IntegrableOn (fun t ↦ q t - lam) (Icc a b) :=
    ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hq).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine ⟨hab, (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hql_icc.abs,
    Eventually.of_forall fun _ ↦ by dsimp [slOdeWeight]; positivity,
    fun z ↦ aestronglyMeasurable_const.prodMk (hql_icc.aestronglyMeasurable.mul_const z.1),
    by simp only [slOdeRhs, Prod.snd_zero, Prod.fst_zero, mul_zero]; exact integrableOn_zero,
    Eventually.of_forall fun t z₁ z₂ ↦ ?_⟩
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs]; refine max_le ?_ ?_
  · calc |z₁.2 - z₂.2| ≤ 1 * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| := by simp
      _ ≤ (1 + |q t - lam|) * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| := by
          gcongr; linarith [abs_nonneg (q t - lam)]
  · calc |(q t - lam) * z₁.1 - (q t - lam) * z₂.1| = |q t - lam| * |z₁.1 - z₂.1| := by
          rw [← mul_sub, abs_mul]
      _ ≤ |q t - lam| * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      _ ≤ (1 + |q t - lam|) * max |z₁.1 - z₂.1| |z₁.2 - z₂.2| := by gcongr; linarith

private noncomputable abbrev slShootingPair {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioo a b)) (lam y₀ y₀' : ℝ) : ℝ → ℝ × ℝ :=
  (isCaratheodoryLipschitzOn_slOdeRhs hab hq lam).forwardSol (y₀, y₀')

private lemma slShootingPair_initial {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioo a b)) (lam y₀ y₀' : ℝ) :
    slShootingPair hab hq lam y₀ y₀' a = (y₀, y₀') :=
  (isCaratheodoryLipschitzOn_slOdeRhs hab hq lam).forwardSol_initial (y₀, y₀')

private lemma isSlOdeSolOn_slShootingPair {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioo a b)) (lam y₀ y₀' : ℝ) :
    IsSlOdeSolOn q lam (fun t ↦ (slShootingPair hab hq lam y₀ y₀' t).1)
      (fun t ↦ (slShootingPair hab hq lam y₀ y₀' t).2) a b := by
  have hf := isCaratheodoryLipschitzOn_slOdeRhs hab hq lam
  have hZ_cont : ContinuousOn (slShootingPair hab hq lam y₀ y₀') (Icc a b) :=
    hf.continuousOn_forwardSol (y₀, y₀')
  have hZ_eq := hf.forwardSol_eq_add_intervalIntegral (y₀, y₀')
  have hZ_comp := hf.integrableOn_comp hZ_cont
  have hu_int : ∀ t ∈ Icc a b, (slShootingPair hab hq lam y₀ y₀' t).1 =
      y₀ + ∫ s in a..t, (slShootingPair hab hq lam y₀ y₀' s).2 := fun t ht ↦ by
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hZ_comp.mono_set (Icc_subset_Icc_right ht.2))
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint
    have hzt := congrArg Prod.fst (hZ_eq t ht)
    simp only [ContinuousLinearMap.coe_fst', slOdeRhs] at hfst; simp only [Prod.fst_add] at hzt
    dsimp only [slOdeRhs] at hzt; linarith
  let g : ℝ → ℝ := fun s ↦ (slShootingPair hab hq lam y₀ y₀' (projIcc a b hab s)).2
  have hg_cont : Continuous g := (continuous_snd.comp_continuousOn hZ_cont).comp_continuous
    (continuous_subtypeVal.comp (continuous_projIcc (a := a) (b := b) (h := hab)))
    fun s ↦ (projIcc a b hab s).property
  refine ⟨continuous_fst.comp_continuousOn hZ_cont, continuous_snd.comp_continuousOn hZ_cont, hq,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hprim := (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_add y₀
    have heq : Set.EqOn (fun t ↦ (slShootingPair hab hq lam y₀ y₀' t).1)
        (fun r ↦ y₀ + ∫ s in a..r, g s) (Icc a b) := fun r hr ↦ by
      dsimp only; rw [hu_int r hr]; congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by
        simp only [g, projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) hr hs)]
    rw [show g t = (slShootingPair hab hq lam y₀ y₀' t).2 by
      simp only [g, projIcc_of_mem hab ht]] at hprim
    exact hprim.hasDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_of_eqOn heq) (heq ht)
  · have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hZ_comp.mono_set (Icc_subset_Icc_right ht.2))
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint
    have hzt := congrArg Prod.snd (hZ_eq t ht)
    have hza : (slShootingPair hab hq lam y₀ y₀' a).2 = y₀' :=
      congrArg Prod.snd (slShootingPair_initial hab hq lam y₀ y₀')
    simp only [ContinuousLinearMap.coe_snd', slOdeRhs] at hsnd; simp only [Prod.snd_add] at hzt
    dsimp only [slOdeRhs] at hzt; linarith

/-- Shooting initial-value solver for $L^1$ Sturm–Liouville equations: for any `a ≤ b`,
`q ∈ L^1(a, b)`, spectral parameter `lam`, and initial data `(y₀, y₀')`, there exists an
`IsSlOdeSolOn` solution pair `(u, u')` with `u a = y₀` and `u' a = y₀'`. -/
theorem exists_slOdeSolOn_ivp {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : MeasureTheory.IntegrableOn q (Set.Ioo a b) MeasureTheory.volume) (lam y₀ y₀' : ℝ) :
    ∃ u u' : ℝ → ℝ, IsSlOdeSolOn q lam u u' a b ∧ u a = y₀ ∧ u' a = y₀' :=
  ⟨fun t ↦ (slShootingPair hab hq lam y₀ y₀' t).1, fun t ↦ (slShootingPair hab hq lam y₀ y₀' t).2,
    isSlOdeSolOn_slShootingPair hab hq lam y₀ y₀',
    congrArg Prod.fst (slShootingPair_initial hab hq lam y₀ y₀'),
    congrArg Prod.snd (slShootingPair_initial hab hq lam y₀ y₀')⟩

private noncomputable abbrev shoot {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioo a b)) (μ α₀ t : ℝ) : ℝ × ℝ :=
  slShootingPair hab hq μ (Real.sin α₀) (Real.cos α₀) t

private lemma shoot_ne_zero {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioo a b)) (μ α₀ : ℝ) :
    ∀ t ∈ Icc a b, (shoot hab hq μ α₀ t).1 ^ 2 + (shoot hab hq μ α₀ t).2 ^ 2 ≠ 0 := by
  refine sq_add_sq_ne_zero_of_isSlOdeSolOn hab
    (isSlOdeSolOn_slShootingPair hab hq μ (Real.sin α₀) (Real.cos α₀))
    (left_mem_Icc.mpr hab) ?_
  have h0 := slShootingPair_initial hab hq μ (Real.sin α₀) (Real.cos α₀)
  rw [congrArg Prod.fst h0, congrArg Prod.snd h0, Real.sin_sq_add_cos_sq]; exact one_ne_zero

private lemma shoot_polar_initial {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioo a b)) (μ α₀ : ℝ) :
    (shoot hab hq μ α₀ a).2 =
      pruferRadius (fun t ↦ (shoot hab hq μ α₀ t).1)
        (fun t ↦ (shoot hab hq μ α₀ t).2) a * Real.cos α₀ ∧
    (shoot hab hq μ α₀ a).1 =
      pruferRadius (fun t ↦ (shoot hab hq μ α₀ t).1)
        (fun t ↦ (shoot hab hq μ α₀ t).2) a * Real.sin α₀ := by
  have h0 := slShootingPair_initial hab hq μ (Real.sin α₀) (Real.cos α₀)
  rw [pruferRadius_apply, congrArg Prod.fst h0, congrArg Prod.snd h0,
    Real.sin_sq_add_cos_sq, Real.sqrt_one, one_mul, one_mul]; exact ⟨rfl, rfl⟩

private lemma shoot_norm_le {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioo a b)) (α₀ μ₀ μ : ℝ) (hμ : |μ - μ₀| ≤ 1) :
    ∀ t ∈ Icc a b, ‖shoot hab hq μ α₀ t‖ ≤ Real.exp (∫ s in a..b, (2 + |q s - μ₀|)) := by
  let k₀ : ℝ → ℝ := fun s ↦ 2 + |q s - μ₀|
  have hk₀_int : IntegrableOn k₀ (Icc a b) := (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
    (((integrableOn_Icc_iff_integrableOn_Ioo).mpr hq).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).abs
  have hf := isCaratheodoryLipschitzOn_slOdeRhs hab hq μ
  have hcont := hf.continuousOn_forwardSol (Real.sin α₀, Real.cos α₀)
  have hcomp := hf.integrableOn_comp hcont
  have hkZ := integrableOn_mul_continuousOn_Icc hk₀_int hcont.norm
  have hgr : ∀ r ∈ Icc a b, ‖hf.forwardSol (Real.sin α₀, Real.cos α₀) r‖ ≤
      1 + ∫ s in a..r, k₀ s * ‖hf.forwardSol (Real.sin α₀, Real.cos α₀) s‖ := fun r hr ↦ by
    have hreq := hf.forwardSol_eq_add_intervalIntegral (Real.sin α₀, Real.cos α₀) r hr
    have hinit : ‖(Real.sin α₀, Real.cos α₀)‖ ≤ 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (Real.abs_sin_le_one α₀) (Real.abs_cos_le_one α₀)
    have hpt : ∀ s, ‖slOdeRhs q μ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s)‖ ≤
        k₀ s * ‖hf.forwardSol (Real.sin α₀, Real.cos α₀) s‖ := fun s ↦ by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hq_le : |q s - μ| ≤ k₀ s := by
        have htri := abs_add_le (q s - μ₀) (μ₀ - μ)
        rw [sub_add_sub_cancel, abs_sub_comm μ₀ μ] at htri; dsimp only [k₀]; linarith
      refine max_le ?_ ?_
      · calc |(hf.forwardSol (Real.sin α₀, Real.cos α₀) s).2| ≤
              1 * max |(hf.forwardSol (Real.sin α₀, Real.cos α₀) s).1|
                |(hf.forwardSol (Real.sin α₀, Real.cos α₀) s).2| := by simp
          _ ≤ k₀ s * _ := by gcongr; dsimp only [k₀]; linarith [abs_nonneg (q s - μ₀)]
      · rw [show (slOdeRhs q μ s _).2 = (q s - μ) * _ from rfl, abs_mul]
        exact mul_le_mul hq_le (le_max_left _ _) (abs_nonneg _) (by dsimp only [k₀]; positivity)
    calc ‖hf.forwardSol (Real.sin α₀, Real.cos α₀) r‖
      _ = ‖(Real.sin α₀, Real.cos α₀) +
            ∫ s in a..r, slOdeRhs q μ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s)‖ := by
          rw [← hreq]
      _ ≤ 1 + ∫ s in a..r, ‖slOdeRhs q μ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s)‖ :=
          (norm_add_le _ _).trans
            (add_le_add hinit (intervalIntegral.norm_integral_le_integral_norm hr.1))
      _ ≤ 1 + ∫ s in a..r, k₀ s * ‖hf.forwardSol (Real.sin α₀, Real.cos α₀) s‖ := by
          gcongr; exact intervalIntegral.integral_mono_on hr.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
              (hcomp.mono_set (Icc_subset_Icc_right hr.2))).norm
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
              (hkZ.mono_set (Icc_subset_Icc_right hr.2))) fun s _ ↦ hpt s
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hcont.norm hk₀_int
    (Eventually.of_forall fun _ ↦ by dsimp only [k₀]; positivity) hgr
  intro t ht; have h1 := hres t ht; rw [one_mul] at h1
  exact h1.trans (Real.exp_le_exp.mpr (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ ↦ by dsimp only [k₀]; positivity)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk₀_int)))

private lemma continuous_slShootingAngle {q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hq : IntegrableOn q (Ioo a b)) (α₀ : ℝ) :
    Continuous (fun μ ↦ pruferAngle q μ
      (fun t ↦ (shoot hab.le hq μ α₀ t).1) (fun t ↦ (shoot hab.le hq μ α₀ t).2) a α₀ b) := by
  rw [continuous_iff_continuousAt]; intro μ₀
  let Z : ℝ → ℝ → ℝ × ℝ := fun μ ↦ shoot hab.le hq μ α₀
  let y : ℝ → ℝ → ℝ := fun μ t ↦ (Z μ t).1; let y' : ℝ → ℝ → ℝ := fun μ t ↦ (Z μ t).2
  have hne := fun μ ↦ shoot_ne_zero hab.le hq μ α₀
  let k₀ : ℝ → ℝ := fun s ↦ 2 + |q s - μ₀|
  have hk₀_int : IntegrableOn k₀ (Icc a b) := (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
    (((integrableOn_Icc_iff_integrableOn_Ioo).mpr hq).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).abs
  set M_Z : ℝ := Real.exp (∫ s in a..b, k₀ s)
  set C_L : ℝ := M_Z * (b - a) * Real.exp (∫ s in a..b, slOdeWeight q μ₀ s)
  have hZ_lip : ∀ μ, |μ - μ₀| ≤ 1 → ∀ t ∈ Icc a b, ‖Z μ₀ t - Z μ t‖ ≤ C_L * |μ - μ₀| := by
    intro μ hμ t ht
    have hf₀ := isCaratheodoryLipschitzOn_slOdeRhs hab.le hq μ₀
    have hf := isCaratheodoryLipschitzOn_slOdeRhs hab.le hq μ
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₀
      (hf₀.continuousOn_forwardSol (Real.sin α₀, Real.cos α₀))
      (hf.continuousOn_forwardSol (Real.sin α₀, Real.cos α₀))
      (hf.integrableOn_comp (hf.continuousOn_forwardSol (Real.sin α₀, Real.cos α₀)))
      (fun r hr ↦ by
        rw [hf₀.forwardSol_initial]; exact hf₀.forwardSol_eq_add_intervalIntegral _ r hr)
      (fun r hr ↦ by
        rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral _ r hr) t ht
    have hinit0 : ‖hf₀.forwardSol (Real.sin α₀, Real.cos α₀) a -
        hf.forwardSol (Real.sin α₀, Real.cos α₀) a‖ = 0 := by
      rw [hf₀.forwardSol_initial, hf.forwardSol_initial, sub_self, norm_zero]
    have hrem : (∫ s in a..t, ‖slOdeRhs q μ₀ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s) -
        slOdeRhs q μ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s)‖) ≤
        |μ - μ₀| * M_Z * (b - a) := by
      have hint_le : (∫ s in a..t,
          ‖slOdeRhs q μ₀ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s) -
            slOdeRhs q μ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s)‖) ≤
          ∫ _ in a..t, |μ - μ₀| * M_Z := by
        have hint1 : IntegrableOn (fun s ↦
            ‖slOdeRhs q μ₀ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s) -
              slOdeRhs q μ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s)‖) (Icc a b) :=
          ((hf₀.integrableOn_comp (hf.continuousOn_forwardSol _)).sub
            (hf.integrableOn_comp (hf.continuousOn_forwardSol _))).norm
        refine intervalIntegral.integral_mono_on ht.1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hint1.mono_set (Icc_subset_Icc_right ht.2))) intervalIntegrable_const fun s hs ↦ ?_
        have hdiff : slOdeRhs q μ₀ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s) -
            slOdeRhs q μ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s) =
            (0, (μ - μ₀) * (hf.forwardSol (Real.sin α₀, Real.cos α₀) s).1) := by
          ext <;> simp [slOdeRhs]; ring
        rw [hdiff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_mul,
          max_eq_right (by positivity)]
        have hz := shoot_norm_le hab.le hq α₀ μ₀ μ hμ s ⟨hs.1, hs.2.trans ht.2⟩
        rw [Prod.norm_def, Real.norm_eq_abs] at hz
        exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hz) (abs_nonneg _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      exact hint_le.trans <| calc (t - a) * (|μ - μ₀| * M_Z)
        _ ≤ (b - a) * (|μ - μ₀| * M_Z) :=
            mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
        _ = |μ - μ₀| * M_Z * (b - a) := by ring
    have hexp_le := Real.exp_le_exp.mpr (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ by dsimp only [slOdeWeight]; positivity)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hf₀.integrableOn_bound))
    rw [hinit0, zero_add] at hbound
    calc ‖Z μ₀ t - Z μ t‖
      _ ≤ (∫ s in a..t, ‖slOdeRhs q μ₀ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s) -
            slOdeRhs q μ s (hf.forwardSol (Real.sin α₀, Real.cos α₀) s)‖) *
            Real.exp (∫ s in a..t, slOdeWeight q μ₀ s) := hbound
      _ ≤ (|μ - μ₀| * M_Z * (b - a)) * Real.exp (∫ s in a..b, slOdeWeight q μ₀ s) :=
          mul_le_mul hrem hexp_le (Real.exp_pos _).le (by positivity)
      _ = C_L * |μ - μ₀| := by dsimp only [C_L]; ring
  let g : ℝ → ℝ → ℝ := fun μ s ↦
    y' μ s ^ 2 / (y μ s ^ 2 + y' μ s ^ 2) + (μ - q s) * y μ s ^ 2 / (y μ s ^ 2 + y' μ s ^ 2)
  have hg_tend : ∀ᵐ s ∂volume.restrict (Ioc a b), Tendsto (fun μ ↦ g μ s) (𝓝 μ₀) (𝓝 (g μ₀ s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsab := Ioc_subset_Icc_self hs
    have hZ_tend : Tendsto (fun μ ↦ Z μ s) (𝓝 μ₀) (𝓝 (Z μ₀ s)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.ball_mem_nhds μ₀
        (lt_min zero_lt_one (div_pos hε (by positivity : 0 < C_L + 1)))] with μ hμ
      rw [Metric.mem_ball, Real.dist_eq] at hμ; rw [dist_comm, dist_eq_norm]
      calc ‖Z μ₀ s - Z μ s‖ ≤ C_L * |μ - μ₀| := hZ_lip μ (hμ.trans_le (min_le_left _ _)).le s hsab
        _ ≤ (C_L + 1) * |μ - μ₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (C_L + 1) * (ε / (C_L + 1)) :=
            mul_lt_mul_of_pos_left (hμ.trans_le (min_le_right _ _)) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    have hy_tend := continuous_fst.continuousAt.tendsto.comp hZ_tend
    have hy'_tend := continuous_snd.continuousAt.tendsto.comp hZ_tend
    have hden_ne := hne μ₀ s hsab
    exact ((hy'_tend.pow 2).div ((hy_tend.pow 2).add (hy'_tend.pow 2)) hden_ne).add
      ((((continuous_id.tendsto μ₀).sub tendsto_const_nhds).mul (hy_tend.pow 2)).div
        ((hy_tend.pow 2).add (hy'_tend.pow 2)) hden_ne)
  have hg_meas : ∀ᶠ μ in 𝓝 μ₀, AEStronglyMeasurable (g μ) (volume.restrict (Ioc a b)) :=
    Eventually.of_forall fun μ ↦ by
      obtain ⟨hf1, hf2⟩ := prufer_integrand_parts_integrableOn
        (isSlOdeSolOn_slShootingPair hab.le hq μ (Real.sin α₀) (Real.cos α₀)) (hne μ)
      exact ((hf1.add hf2).mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  have hg_dom : ∀ᶠ μ in 𝓝 μ₀, ∀ᵐ s ∂volume.restrict (Ioc a b), ‖g μ s‖ ≤ k₀ s := by
    filter_upwards [Metric.closedBall_mem_nhds μ₀ zero_lt_one] with μ hμ
    rw [Metric.mem_closedBall, Real.dist_eq] at hμ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsab := Ioc_subset_Icc_self hs
    have hden_pos := lt_of_le_of_ne (by positivity : 0 ≤ y μ s ^ 2 + y' μ s ^ 2) (hne μ s hsab).symm
    have hq1 : y' μ s ^ 2 / (y μ s ^ 2 + y' μ s ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg (y μ s)]) hden_pos.le
    have hq2 : y μ s ^ 2 / (y μ s ^ 2 + y' μ s ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg (y' μ s)]) hden_pos.le
    rw [Real.norm_eq_abs]
    calc |g μ s|
      _ ≤ |y' μ s ^ 2 / (y μ s ^ 2 + y' μ s ^ 2)| +
            |(μ - q s) * (y μ s ^ 2 / (y μ s ^ 2 + y' μ s ^ 2))| := by
          simpa only [g, mul_div_assoc] using abs_add_le _ _
      _ ≤ 1 + |μ - q s| * 1 := by
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le), abs_mul,
            abs_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le)]
          exact add_le_add hq1 (mul_le_mul_of_nonneg_left hq2 (abs_nonneg _))
      _ ≤ 2 + |q s - μ₀| := by
          have htri := abs_add_le (μ - μ₀) (μ₀ - q s)
          rw [sub_add_sub_cancel, abs_sub_comm μ₀ (q s)] at htri; linarith
  have htend_int := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    k₀ hg_meas hg_dom (hk₀_int.mono_set Ioc_subset_Icc_self) hg_tend
  simp_rw [← intervalIntegral.integral_of_le hab.le] at htend_int
  exact tendsto_const_nhds.add htend_int

private lemma exists_Icc_subinterval_of_lt_le {f : ℝ → ℝ} {u v c₁ c₂ : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hc₁₂ : c₁ < c₂)
    (hfu : f u < c₁) (hfv : c₂ ≤ f v) :
    ∃ s₁ s₂ : ℝ, u ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ v ∧ f s₁ = c₁ ∧ f s₂ = c₂ ∧
      ∀ s ∈ Icc s₁ s₂, c₁ ≤ f s ∧ f s ≤ c₂ := by
  have hS₂ : IsCompact {t ∈ Icc u v | c₂ ≤ f t} := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun _ ht ↦ ht.1
  obtain ⟨s₂, hs₂_mem, hs₂_min⟩ := hS₂.exists_isMinOn ⟨v, ⟨huv, le_rfl⟩, hfv⟩
    continuous_id.continuousOn
  have hus₂ : u < s₂ := lt_of_le_of_ne hs₂_mem.1.1 fun h ↦ by linarith [h ▸ hs₂_mem.2]
  have hfs₂ : f s₂ = c₂ := by
    by_contra! hne2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf s₂ hs₂_mem.1)
      (f s₂ - c₂) (sub_pos.mpr (lt_of_le_of_ne hs₂_mem.2 hne2.symm))
    set t : ℝ := max u (s₂ - δ / 2); have ht_lt : t < s₂ := max_lt hus₂ (by linarith)
    have ht_mem : t ∈ Icc u v := ⟨le_max_left _ _, ht_lt.le.trans hs₂_mem.1.2⟩
    have hft := hδ ht_mem (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt)]
      linarith [le_max_right u (s₂ - δ / 2)])
    rw [Real.dist_eq, abs_lt] at hft
    exact absurd (hs₂_min ⟨ht_mem, by linarith⟩) (not_le.mpr ht_lt)
  have hS₁ : IsCompact {t ∈ Icc u s₂ | f t ≤ c₁} := isCompact_Icc.of_isClosed_subset
    ((hf.mono (Icc_subset_Icc_right hs₂_mem.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) fun _ ht ↦ ht.1
  obtain ⟨s₁, hs₁_mem, hs₁_max⟩ := hS₁.exists_isMaxOn ⟨u, ⟨le_rfl, hus₂.le⟩, hfu.le⟩
    continuous_id.continuousOn
  have hs₁s₂ : s₁ < s₂ := lt_of_le_of_ne hs₁_mem.1.2 fun h ↦ by linarith [h ▸ hs₁_mem.2]
  have hfs₁ : f s₁ = c₁ := by
    by_contra! hne1
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hf s₁ ⟨hs₁_mem.1.1, hs₁_mem.1.2.trans hs₂_mem.1.2⟩) (c₁ - f s₁)
      (sub_pos.mpr (lt_of_le_of_ne hs₁_mem.2 hne1))
    set t : ℝ := min s₂ (s₁ + δ / 2); have ht_gt : s₁ < t := lt_min hs₁s₂ (by linarith)
    have ht_mem : t ∈ Icc u v := ⟨hs₁_mem.1.1.trans ht_gt.le, (min_le_left _ _).trans hs₂_mem.1.2⟩
    have hft := hδ ht_mem (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]; linarith [min_le_right s₂ (s₁ + δ / 2)])
    rw [Real.dist_eq, abs_lt] at hft
    exact absurd (hs₁_max ⟨⟨ht_mem.1, min_le_left _ _⟩, by linarith⟩) (not_le.mpr ht_gt)
  refine ⟨s₁, s₂, hs₁_mem.1.1, hs₁s₂, hs₂_mem.1.2, hfs₁, hfs₂, fun s hs ↦ ⟨?_, ?_⟩⟩
  · by_contra! hlt
    have heq : s = s₁ := le_antisymm (hs₁_max ⟨⟨hs₁_mem.1.1.trans hs.1, hs.2⟩, hlt.le⟩) hs.1
    rw [heq] at hlt; linarith [hfs₁]
  · by_contra! hgt
    have heq : s = s₂ :=
      le_antisymm hs.2 (hs₂_min ⟨⟨hs₁_mem.1.1.trans hs.1, hs.2.trans hs₂_mem.1.2⟩, hgt.le⟩)
    rw [heq] at hgt; linarith [hfs₂]

private lemma prufer_integrand_neg_le (x qv μ : ℝ) :
    Real.cos x ^ 2 + (μ - qv) * Real.sin x ^ 2 ≤ 1 + |qv| + μ * Real.sin x ^ 2 := by
  have h3 : -qv * Real.sin x ^ 2 ≤ |qv| := by
    calc -qv * Real.sin x ^ 2 ≤ |-qv * Real.sin x ^ 2| := le_abs_self _
      _ = |qv| * Real.sin x ^ 2 := by rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (Real.sin x))]
      _ ≤ |qv| * 1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (abs_nonneg _)
      _ = |qv| := mul_one _
  linarith [Real.cos_sq_le_one x]

private lemma slShootingAngle_sub_lt_of_mem_Icc {q : ℝ → ℝ} {a b α₀ c₁ c₂ η B : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Ioo a b)) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₂ : c₂ < Real.pi) (hη : 0 < η) :
    ∃ μ₀ ≤ 0, ∀ μ ≤ μ₀, ∀ s₁ s₂ : ℝ, s₁ ∈ Icc a b → s₂ ∈ Icc a b → η ≤ s₂ - s₁ →
      (∀ s ∈ Icc s₁ s₂,
        c₁ ≤ pruferAngle q μ
          (fun t ↦ (shoot hab.le hq μ α₀ t).1) (fun t ↦ (shoot hab.le hq μ α₀ t).2) a α₀ s ∧
        pruferAngle q μ
          (fun t ↦ (shoot hab.le hq μ α₀ t).1) (fun t ↦ (shoot hab.le hq μ α₀ t).2) a α₀ s ≤ c₂) →
      pruferAngle q μ
        (fun t ↦ (shoot hab.le hq μ α₀ t).1) (fun t ↦ (shoot hab.le hq μ α₀ t).2) a α₀ s₂ -
      pruferAngle q μ
        (fun t ↦ (shoot hab.le hq μ α₀ t).1) (fun t ↦ (shoot hab.le hq μ α₀ t).2) a α₀ s₁ < B := by
  let θ : ℝ → ℝ → ℝ := fun μ t ↦
    pruferAngle q μ (fun s ↦ (shoot hab.le hq μ α₀ s).1) (fun s ↦ (shoot hab.le hq μ α₀ s).2) a α₀ t
  have hsol := fun μ ↦ isSlOdeSolOn_slShootingPair hab.le hq μ (Real.sin α₀) (Real.cos α₀)
  have hne := fun μ ↦ shoot_ne_zero hab.le hq μ α₀
  have ha_cos := fun μ ↦ (shoot_polar_initial hab.le hq μ α₀).1
  have ha_sin := fun μ ↦ (shoot_polar_initial hab.le hq μ α₀).2
  have hq1_int : IntegrableOn (fun s ↦ 1 + |q s|) (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hq).abs
  obtain ⟨x_min, hx_min, hx_le⟩ := isCompact_Icc.exists_isMinOn ⟨c₁, left_mem_Icc.mpr hc₁₂⟩
    (Real.continuous_sin.pow 2).continuousOn
  set s_min : ℝ := Real.sin x_min ^ 2
  have hs_min : 0 < s_min := sq_pos_iff.mpr
    (Real.sin_pos_of_pos_of_lt_pi (hc₁.trans_le hx_min.1) (hx_min.2.trans_lt hc₂)).ne'
  set Q : ℝ := ∫ s in a..b, (1 + |q s|)
  refine ⟨min 0 ((B - Q - 1) / (s_min * η)), min_le_left _ _, fun μ hμ s₁ s₂ hs₁ hs₂ hlen hmem ↦ ?_⟩
  have hμ0 := hμ.trans (min_le_left _ _); have hμ1 := hμ.trans (min_le_right _ _)
  have hs₁₂ : s₁ ≤ s₂ := by linarith
  change θ μ s₂ - θ μ s₁ < B
  rw [prufer_angle_sub_eq_integral hab.le (hsol μ) (hne μ) (ha_cos μ) (ha_sin μ) hs₁ hs₂]
  have hint_le : (∫ s in s₁..s₂, (Real.cos (θ μ s) ^ 2 + (μ - q s) * Real.sin (θ μ s) ^ 2)) ≤
      ∫ s in s₁..s₂, (1 + |q s| + μ * s_min) := by
    refine intervalIntegral.integral_mono_on hs₁₂
      (intervalIntegrable_of_integrableOn_Icc
        (prufer_trig_integrableOn (lam := μ) hq
          (continuousOn_pruferAngle (θ₀ := α₀) hab.le (hsol μ) (hne μ))) hs₁ hs₂)
      ((intervalIntegrable_of_integrableOn_Icc hq1_int hs₁ hs₂).add intervalIntegrable_const)
      fun s hs ↦ ?_
    have hμ_sin : μ * Real.sin (θ μ s) ^ 2 ≤ μ * s_min :=
      mul_le_mul_of_nonpos_left (hx_le (hmem s hs)) hμ0
    linarith [prufer_integrand_neg_le (θ μ s) (q s) μ]
  rw [intervalIntegral.integral_add
    (intervalIntegrable_of_integrableOn_Icc hq1_int hs₁ hs₂) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hQ_le := intervalIntegral.integral_mono_interval hs₁.1 hs₁₂ hs₂.2
    (Eventually.of_forall fun _ ↦ by positivity)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hq1_int)
  have hμ_prod : (s₂ - s₁) * (μ * s_min) ≤ η * (μ * s_min) := by
    have := mul_nonpos_of_nonpos_of_nonneg hμ0 hs_min.le; nlinarith
  have hμ_eta : η * (μ * s_min) ≤ B - Q - 1 := by
    have hpos := mul_pos hs_min hη; have hmul := mul_le_mul_of_nonneg_right hμ1 hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
  linarith

private lemma exists_slShootingAngle_lt {q : ℝ → ℝ} {a b α₀ β₀ : ℝ} (hab : a < b)
    (hq : IntegrableOn q (Ioo a b)) (hα₀ : α₀ ∈ Ico 0 Real.pi) (hβ₀ : β₀ ∈ Ioc 0 Real.pi) :
    ∃ μ : ℝ, pruferAngle q μ
      (fun t ↦ (shoot hab.le hq μ α₀ t).1) (fun t ↦ (shoot hab.le hq μ α₀ t).2) a α₀ b < β₀ := by
  let θ : ℝ → ℝ → ℝ := fun μ t ↦
    pruferAngle q μ (fun s ↦ (shoot hab.le hq μ α₀ s).1) (fun s ↦ (shoot hab.le hq μ α₀ s).2) a α₀ t
  have hsol := fun μ ↦ isSlOdeSolOn_slShootingPair hab.le hq μ (Real.sin α₀) (Real.cos α₀)
  have hne := fun μ ↦ shoot_ne_zero hab.le hq μ α₀
  have ha_cos := fun μ ↦ (shoot_polar_initial hab.le hq μ α₀).1
  have ha_sin := fun μ ↦ (shoot_polar_initial hab.le hq μ α₀).2
  have hq1_int : IntegrableOn (fun s ↦ 1 + |q s|) (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hq).abs
  let J : ℝ → ℝ := fun t ↦ ∫ s in a..t, (1 + |q s|)
  have hJ_cont : ContinuousOn J (Icc a b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab.le ▸ hq1_int)
    rwa [uIcc_of_le hab.le] at hp
  have hJ_unif := isCompact_Icc.uniformContinuousOn_of_continuous hJ_cont
  have hθ_upper : ∀ μ ≤ 0, ∀ t₁ t₂, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
      θ μ t₂ - θ μ t₁ ≤ J t₂ - J t₁ := by
    intro μ hμ t₁ t₂ ht₁ ht₂ h12
    rw [prufer_angle_sub_eq_integral hab.le (hsol μ) (hne μ) (ha_cos μ) (ha_sin μ) ht₁ ht₂]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc hq1_int (left_mem_Icc.mpr hab.le) ht₁)
      (intervalIntegrable_of_integrableOn_Icc hq1_int ht₁ ht₂)
    rw [show J t₂ - J t₁ = ∫ s in t₁..t₂, (1 + |q s|) from by dsimp only [J]; linarith]
    refine intervalIntegral.integral_mono_on h12
      (intervalIntegrable_of_integrableOn_Icc
        (prufer_trig_integrableOn (lam := μ) hq
          (continuousOn_pruferAngle (θ₀ := α₀) hab.le (hsol μ) (hne μ))) ht₁ ht₂)
      (intervalIntegrable_of_integrableOn_Icc hq1_int ht₁ ht₂) fun s _ ↦ ?_
    have h2 : μ * Real.sin (θ μ s) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ (sq_nonneg _)
    linarith [prufer_integrand_neg_le (θ μ s) (q s) μ]
  set β₁ : ℝ := if β₀ < Real.pi then β₀ else (α₀ + Real.pi) / 2
  have hβ₁_pos : 0 < β₁ := by dsimp only [β₁]; split_ifs <;> linarith [hβ₀.1, hα₀.1, Real.pi_pos]
  have hβ₁_pi : β₁ < Real.pi := by dsimp only [β₁]; split_ifs with hlt <;> linarith [hα₀.2]
  have hβ₁_le : β₁ ≤ β₀ := by
    dsimp only [β₁]; split_ifs with hlt
    · exact le_rfl
    · have hpi : β₀ = Real.pi := le_antisymm hβ₀.2 (not_lt.mp hlt); linarith [hα₀.2]
  set δ₀ : ℝ := β₁ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hβ₁_pos; have hδ₀_lt : δ₀ < β₁ := half_lt_self hβ₁_pos
  set M₀ : ℝ := (max α₀ β₁ + Real.pi) / 2
  have hmax_pi : max α₀ β₁ < Real.pi := max_lt hα₀.2 hβ₁_pi
  have hα₀_M₀ : α₀ < M₀ := by dsimp [M₀]; linarith [le_max_left α₀ β₁]
  have hβ₁_M₀ : β₁ < M₀ := by dsimp [M₀]; linarith [le_max_right α₀ β₁]
  have hM₀_pi : M₀ < Real.pi := by dsimp [M₀]; linarith
  set M₁ : ℝ := (α₀ + M₀) / 2; have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith [hα₀.1]
  have hα₀_M₁ : α₀ < M₁ := by dsimp [M₁]; linarith
  have hM₁_M₀ : M₁ < M₀ := by dsimp [M₁]; linarith
  obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
    Metric.uniformContinuousOn_iff.mp hJ_unif (M₀ - M₁) (sub_pos.mpr hM₁_M₀)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ :=
    Metric.uniformContinuousOn_iff.mp hJ_unif (β₁ - δ₀) (sub_pos.mpr hδ₀_lt)
  obtain ⟨μ₁, hμ₁_le, hμ₁⟩ := slShootingAngle_sub_lt_of_mem_Icc (α₀ := α₀) hab hq hM₁_pos
    hM₁_M₀.le hM₀_pi hη₁_pos (B := M₀ - M₁)
  set η : ℝ := min (b - a) η₂
  obtain ⟨μ₂, hμ₂_le, hμ₂⟩ := slShootingAngle_sub_lt_of_mem_Icc (α₀ := α₀) hab hq hδ₀_pos
    (hδ₀_lt.le.trans hβ₁_M₀.le) hM₀_pi (lt_min (sub_pos.mpr hab) hη₂_pos) (B := -Real.pi)
  refine ⟨min μ₁ μ₂, ?_⟩; set μ : ℝ := min μ₁ μ₂
  have hμ_le_μ₁ := min_le_left μ₁ μ₂; have hμ_le_μ₂ := min_le_right μ₁ μ₂
  have hμ_nonpos := hμ_le_μ₁.trans hμ₁_le
  have h_lt_M₀ : ∀ t ∈ Icc a b, θ μ t < M₀ := fun t ht ↦ by
    by_contra! hge
    obtain ⟨s₁, s₂, has₁, hs₁₂, hs₂t, hfs₁, hfs₂, hmem⟩ := exists_Icc_subinterval_of_lt_le
      ht.1 ((continuousOn_pruferAngle (θ₀ := α₀) hab.le (hsol μ) (hne μ)).mono
        (Icc_subset_Icc_right ht.2)) hM₁_M₀ (by simpa [θ] using hα₀_M₁) hge
    have hs₁ab : s₁ ∈ Icc a b := ⟨has₁, hs₁₂.le.trans (hs₂t.trans ht.2)⟩
    have hs₂ab : s₂ ∈ Icc a b := ⟨has₁.trans hs₁₂.le, hs₂t.trans ht.2⟩
    have hlen : η₁ ≤ s₂ - s₁ := by
      by_contra! hshort
      have hJdiff := hη₁ s₁ hs₁ab s₂ hs₂ab
        (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs₁₂)]; exact hshort)
      rw [Real.dist_eq, abs_lt] at hJdiff; linarith [hθ_upper μ hμ_nonpos s₁ s₂ hs₁ab hs₂ab hs₁₂.le]
    exact absurd (hμ₁ μ hμ_le_μ₁ s₁ s₂ hs₁ab hs₂ab hlen hmem) (not_lt.mpr (by linarith))
  suffices hlt1 : θ μ b < β₁ from hlt1.trans_le hβ₁_le
  by_contra! hβ₁_le_b
  by_cases hall_ge : ∀ t ∈ Icc a b, δ₀ ≤ θ μ t
  · have hbad := hμ₂ μ hμ_le_μ₂ a b (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
      (min_le_left _ _) (fun s hs ↦ ⟨hall_ge s hs, (h_lt_M₀ s hs).le⟩)
    have hθa_eq : θ μ a = α₀ := by simp [θ]
    linarith [hα₀.2, hβ₁_pos]
  · push Not at hall_ge; obtain ⟨t, ht, ht_lt⟩ := hall_ge
    obtain ⟨s₁, s₂, hts₁, hs₁₂, hs₂b, hfs₁, hfs₂, hmem⟩ := exists_Icc_subinterval_of_lt_le
      ht.2 ((continuousOn_pruferAngle (θ₀ := α₀) hab.le (hsol μ) (hne μ)).mono
        (Icc_subset_Icc_left ht.1)) hδ₀_lt ht_lt hβ₁_le_b
    change θ μ s₁ = δ₀ at hfs₁; change θ μ s₂ = β₁ at hfs₂
    have hs₁ab : s₁ ∈ Icc a b := ⟨ht.1.trans hts₁, hs₁₂.le.trans hs₂b⟩
    have hs₂ab : s₂ ∈ Icc a b := ⟨ht.1.trans (hts₁.trans hs₁₂.le), hs₂b⟩
    have hlen : η ≤ s₂ - s₁ := (min_le_right (b - a) η₂).trans <| by
      by_contra! hshort
      have hJdiff := hη₂ s₁ hs₁ab s₂ hs₂ab
        (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs₁₂)]; exact hshort)
      rw [Real.dist_eq, abs_lt] at hJdiff; linarith [hθ_upper μ hμ_nonpos s₁ s₂ hs₁ab hs₂ab hs₁₂.le]
    have hbad := hμ₂ μ hμ_le_μ₂ s₁ s₂ hs₁ab hs₂ab hlen
      (fun s hs ↦ ⟨(hmem s hs).1, (hmem s hs).2.trans hβ₁_M₀.le⟩)
    linarith [Real.pi_pos, hδ₀_lt]

private lemma integral_mul_eq_zero_of_isSlOdeSolOn_bc {q : ℝ → ℝ} {lam μ a b α β : ℝ}
    (hab : a < b) {u u' w w' : ℝ → ℝ}
    (hu : IsSlOdeSolOn q lam u u' a b) (hw : IsSlOdeSolOn q μ w w' a b) (hne : lam ≠ μ)
    (hua : u a * Real.cos α + u' a * Real.sin α = 0)
    (hub : u b * Real.cos β + u' b * Real.sin β = 0)
    (hwa : w a * Real.cos α + w' a * Real.sin α = 0)
    (hwb : w b * Real.cos β + w' b * Real.sin β = 0) : ∫ x in a..b, u x * w x = 0 := by
  have hu_ac := isSlOdeSolOn_ac_u hab.le hu; have hu'_ac := isSlOdeSolOn_ac_u' hab.le hu
  have hw_ac := isSlOdeSolOn_ac_u hab.le hw; have hw'_ac := isSlOdeSolOn_ac_u' hab.le hw
  let W : ℝ → ℝ := fun t ↦ u t * w' t - u' t * w t
  have huw_int := (integrableOn_mul_continuousOn_Icc hu.1.integrableOn_Icc hw.1).const_mul (lam - μ)
  have hW_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt W ((lam - μ) * (u t * w t)) t := by
    filter_upwards [hu_ac.2, hu'_ac.2, hw_ac.2, hw'_ac.2] with t hdu hdu' hdw hdw'
    exact ((hdu.mul hdw').sub (hdu'.mul hdw)).congr_deriv (by ring)
  have hW_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le huw_int).mp ⟨(hu_ac.1.mul hw'_ac.1).sub (hu'_ac.1.mul hw_ac.1), hW_deriv⟩
      b (right_mem_Icc.mpr hab.le)
  change W b = W a + ∫ s in a..b, (lam - μ) * (u s * w s) at hW_eq; dsimp only [W] at hW_eq
  rw [wronskian_eq_zero_of_bc hua hwa, wronskian_eq_zero_of_bc hub hwb, zero_add,
    intervalIntegral.integral_const_mul] at hW_eq
  exact (mul_eq_zero.mp hW_eq.symm).resolve_left (sub_ne_zero.mpr hne)

/-- **Sturm's oscillation theorem.** For an $L^1$ Sturm–Liouville problem on `[a, b]` with
separated boundary conditions and an $L^2$-complete sequence of eigenpairs `(λₙ, uₙ)` with
strictly increasing eigenvalues `λ₀ < λ₁ < ⋯`, the `n`-th eigenfunction `uₙ` has precisely `n`
simple zeros in `(a, b)`. -/
theorem sturm_oscillation_ode {a b α β : ℝ} (hab : a < b) {q : ℝ → ℝ}
    {lam : ℕ → ℝ} {u u' : ℕ → ℝ → ℝ}
    (hsol : ∀ n, IsSlOdeSolOn q (lam n) (u n) (u' n) a b)
    (hne : ∀ n, ∀ t ∈ Set.Icc a b, u n t ^ 2 + u' n t ^ 2 ≠ 0)
    (hbc : ∀ n, u n a * Real.cos α + u' n a * Real.sin α = 0 ∧
      u n b * Real.cos β + u' n b * Real.sin β = 0)
    (hmono : StrictMono lam)
    (hcomp : ∀ (μ : ℝ) (w w' : ℝ → ℝ),
      IsSlOdeSolOn q μ w w' a b →
      w a * Real.cos α + w' a * Real.sin α = 0 →
      w b * Real.cos β + w' b * Real.sin β = 0 →
      (∀ n, ∫ x in a..b, u n x * w x = 0) →
      Set.EqOn w 0 (Set.Icc a b)) :
    ∀ n : ℕ, HasExactRoots (u n) a b n := by
  have hq : IntegrableOn q (Ioo a b) := (hsol 0).2.2.1
  set kα : ℤ := Int.ceil (α / Real.pi); set α₀ : ℝ := (kα : ℝ) * Real.pi - α
  have hα₀_mem : α₀ ∈ Ico 0 Real.pi := by
    have h1 := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil (α / Real.pi))
    have h2 : (kα : ℝ) * Real.pi < α + Real.pi := by
      have hlt := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (α / Real.pi)) Real.pi_pos
      rw [add_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at hlt
      change (kα : ℝ) * Real.pi < α + 1 * Real.pi at hlt; linarith
    exact ⟨by linarith, by linarith⟩
  set kβ : ℤ := Int.floor (β / Real.pi) + 1; set β₀ : ℝ := (kβ : ℝ) * Real.pi - β
  have hβ₀_mem : β₀ ∈ Ioc 0 Real.pi := by
    have h1 : (kβ : ℝ) - 1 ≤ β / Real.pi := by push_cast [kβ]; linarith [Int.floor_le (β / Real.pi)]
    have h2 : β / Real.pi < (kβ : ℝ) := by push_cast [kβ]; exact Int.lt_floor_add_one (β / Real.pi)
    exact ⟨by linarith [(div_lt_iff₀ Real.pi_pos).mp h2],
      by linarith [(le_div_iff₀ Real.pi_pos).mp h1]⟩
  let Z : ℝ → ℝ → ℝ × ℝ := fun μ ↦ shoot hab.le hq μ α₀
  let y : ℝ → ℝ → ℝ := fun μ t ↦ (Z μ t).1; let y' : ℝ → ℝ → ℝ := fun μ t ↦ (Z μ t).2
  let Θ : ℝ → ℝ := fun μ ↦ pruferAngle q μ (y μ) (y' μ) a α₀ b
  have hsol_y := fun μ ↦ isSlOdeSolOn_slShootingPair hab.le hq μ (Real.sin α₀) (Real.cos α₀)
  have hne_y := fun μ ↦ shoot_ne_zero hab.le hq μ α₀
  have hy_init : ∀ μ, y μ a = Real.sin α₀ ∧ y' μ a = Real.cos α₀ := fun μ ↦ by
    have h0 := slShootingPair_initial hab.le hq μ (Real.sin α₀) (Real.cos α₀)
    exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  have ha_cos := fun μ ↦ (shoot_polar_initial hab.le hq μ α₀).1
  have ha_sin := fun μ ↦ (shoot_polar_initial hab.le hq μ α₀).2
  have hy_bc_a : ∀ μ, y μ a * Real.cos α + y' μ a * Real.sin α = 0 := fun μ ↦ by
    rw [(hy_init μ).1, (hy_init μ).2, ← Real.sin_add]
    rw [show α₀ + α = (kα : ℝ) * Real.pi by dsimp only [α₀]; ring, Real.sin_int_mul_pi]
  have hy_bc_b_iff : ∀ μ, y μ b * Real.cos β + y' μ b * Real.sin β = 0 ↔
      ∃ m : ℕ, Θ μ = (m : ℝ) * Real.pi + β₀ := by
    intro μ
    obtain ⟨hy'b, hyb, _⟩ := pruferAngle_polar_eq hab.le (hsol_y μ) (hne_y μ) (ha_cos μ)
      (ha_sin μ) b (right_mem_Icc.mpr hab.le)
    set r := pruferRadius (y μ) (y' μ) b
    change y' μ b = r * Real.cos (Θ μ) at hy'b; change y μ b = r * Real.sin (Θ μ) at hyb
    have hr_pos : 0 < r :=
      pruferRadius_pos (by simpa [y, y'] using hne_y μ b (right_mem_Icc.mpr hab.le))
    have hβ_eq : β = (kβ : ℝ) * Real.pi - β₀ := by dsimp only [β₀]; ring
    have hcos_β : Real.cos β = Real.cos ((kβ : ℝ) * Real.pi) * Real.cos β₀ := by
      rw [hβ_eq, Real.cos_sub, Real.sin_int_mul_pi, zero_mul, add_zero]
    have hsin_β : Real.sin β = -Real.cos ((kβ : ℝ) * Real.pi) * Real.sin β₀ := by
      rw [hβ_eq, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub]; ring
    have hprod_eq : y μ b * Real.cos β + y' μ b * Real.sin β =
        r * Real.cos ((kβ : ℝ) * Real.pi) * Real.sin (Θ μ - β₀) := by
      rw [hyb, hy'b, hcos_β, hsin_β, Real.sin_sub (Θ μ) β₀]; ring
    have hcos_ne : Real.cos ((kβ : ℝ) * Real.pi) ≠ 0 := fun h0 ↦ by
      have hsq := Real.sin_sq_add_cos_sq ((kβ : ℝ) * Real.pi)
      rw [Real.sin_int_mul_pi, h0] at hsq; norm_num at hsq
    rw [hprod_eq, mul_eq_zero, mul_eq_zero, or_iff_right hr_pos.ne', or_iff_right hcos_ne,
      Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hΘ_pos : 0 < Θ μ := by
        have hθ_cont := continuousOn_pruferAngle (θ₀ := α₀) hab.le (hsol_y μ) (hne_y μ)
        have hθ_deriv : ∀ t ∈ Icc a b, Real.sin (pruferAngle q μ (y μ) (y' μ) a α₀ t) = 0 →
            HasDerivWithinAt (pruferAngle q μ (y μ) (y' μ) a α₀) 1 (Icc a b) t :=
          fun t ht hsin ↦ hasDerivWithinAt_pruferAngle_of_sin_eq_zero hab (hsol_y μ) (hne_y μ)
            (ha_cos μ) (ha_sin μ) ht hsin
        have ha0' : (0 : ℤ) * Real.pi ≤ pruferAngle q μ (y μ) (y' μ) a α₀ a := by
          rw [Int.cast_zero, zero_mul, pruferAngle_self]; exact hα₀_mem.1
        have hgt := angle_gt_int_mul_pi hθ_cont hθ_deriv (left_mem_Ico.mpr hab) 0 ha0'
          b (right_mem_Ioc.mpr hab)
        simpa only [Int.cast_zero, zero_mul] using hgt
      have hk_nn : 0 ≤ k := by
        by_contra! hlt; have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        linarith [show Θ μ ≤ 0 by nlinarith [hβ₀_mem.2, Real.pi_pos]]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk_nn).symm⟩
      push_cast at hk; exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩; exact ⟨(m : ℤ), by push_cast; linarith⟩
  have h_eig_exists : ∀ n : ℕ, ∃ m : ℕ, Θ (lam n) = (m : ℝ) * Real.pi + β₀ ∧
      HasExactRoots (u n) a b m := by
    intro n
    obtain ⟨c, hcu, hcu'⟩ := eq_smul_of_isSlOdeSolOn_leftBC hab (hsol n) (hsol_y (lam n))
      (hbc n).1 (hy_bc_a (lam n)) (hne_y (lam n) a (left_mem_Icc.mpr hab.le))
    have hc_ne : c ≠ 0 := by
      rintro rfl
      have hua := hcu (left_mem_Icc.mpr hab.le); have hu'a := hcu' (left_mem_Icc.mpr hab.le)
      simp only [zero_mul] at hua hu'a
      exact hne n a (left_mem_Icc.mpr hab.le) (by rw [hua, hu'a]; norm_num)
    have hyb_bc : y (lam n) b * Real.cos β + y' (lam n) b * Real.sin β = 0 := by
      have hub := (hbc n).2
      rw [hcu (right_mem_Icc.mpr hab.le), hcu' (right_mem_Icc.mpr hab.le)] at hub
      exact (mul_eq_zero.mp (by linarith :
        c * (y (lam n) b * Real.cos β + y' (lam n) b * Real.sin β) = 0)).resolve_left hc_ne
    obtain ⟨m, hm⟩ := (hy_bc_b_iff (lam n)).mp hyb_bc
    have hy_roots := hasExactRoots_of_pruferAngle_bounds hab (hsol_y (lam n)) (hne_y (lam n))
      (ha_cos (lam n)) (ha_sin (lam n)) (by simpa using hα₀_mem)
      ⟨by linarith [hβ₀_mem.1], by linarith [hβ₀_mem.2]⟩
    exact ⟨m, hm, (hy_roots.const_mul hc_ne).congr_of_eqOn
      (fun x hx ↦ (hcu (Ioo_subset_Icc_self hx)).symm)⟩
  choose m hm_eq hm_roots using h_eig_exists
  have hΘ_mono : StrictMono Θ := fun μ₁ μ₂ hμ ↦
    pruferAngle_lt_of_open hab (hsol_y μ₁) (hsol_y μ₂) (hne_y μ₁) (hne_y μ₂)
      (ha_cos μ₁) (ha_sin μ₁) (ha_cos μ₂) (ha_sin μ₂) (by simp)
      (Eventually.of_forall fun _ ↦ sub_le_sub_right hμ.le _) hab Subset.rfl
      (Eventually.of_forall fun _ ↦ sub_lt_sub_right hμ _)
  have hm_mono : StrictMono m := fun n₁ n₂ hn ↦ by
    have hlt := hΘ_mono (hmono hn); rw [hm_eq n₁, hm_eq n₂] at hlt
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith : (m n₁ : ℝ) * Real.pi < (m n₂ : ℝ) * Real.pi) Real.pi_pos.le
  have hΘ_cont : Continuous Θ := continuous_slShootingAngle hab hq α₀
  have h_complete : ∀ (μ : ℝ) (k : ℕ), Θ μ = (k : ℝ) * Real.pi + β₀ → ∃ n : ℕ, lam n = μ := by
    intro μ k hΘμ; by_contra! hnot
    have hwb := (hy_bc_b_iff μ).mpr ⟨k, hΘμ⟩
    have hy_zero := hcomp μ (y μ) (y' μ) (hsol_y μ) (hy_bc_a μ) hwb fun n ↦
      integral_mul_eq_zero_of_isSlOdeSolOn_bc hab (hsol n) (hsol_y μ) (hnot n)
        (hbc n).1 (hbc n).2 (hy_bc_a μ) hwb
    have hya0 : y μ a = 0 := hy_zero (left_mem_Icc.mpr hab.le)
    have hux := uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le)
    have hy'a0 : y' μ a = 0 :=
      (((hsol_y μ).2.2.2.1 a (left_mem_Icc.mpr hab.le)).derivWithin hux).symm.trans
        (((hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr_of_eventuallyEq
          (eventuallyEq_nhdsWithin_of_eqOn hy_zero) hya0).derivWithin hux)
    exact hne_y μ a (left_mem_Icc.mpr hab.le)
      (by change y μ a ^ 2 + y' μ a ^ 2 = 0; rw [hya0, hy'a0]; norm_num)
  have hm_eq_id : ∀ n : ℕ, m n = n := by
    intro n; induction n with
    | zero =>
      by_contra! hne0
      have hm0_r : (1 : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
      have hlt_lam0 : β₀ < Θ (lam 0) := by rw [hm_eq 0]; nlinarith [Real.pi_pos]
      obtain ⟨μ₀, hμ₀⟩ := exists_slShootingAngle_lt hab hq hα₀_mem hβ₀_mem
      have hμ₀_lt : μ₀ < lam 0 := by
        by_contra! hge; rcases hge.eq_or_lt with rfl | hgt
        · linarith
        · linarith [hΘ_mono hgt]
      obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Ioo hμ₀_lt.le hΘ_cont.continuousOn
        ⟨hμ₀, hlt_lam0⟩
      obtain ⟨k, rfl⟩ := h_complete μ 0 (by simpa using hμ_eq)
      linarith [hmono.monotone (Nat.zero_le k), hμ_mem.2]
    | succ n ih =>
      have hge : n + 1 ≤ m (n + 1) := by
        have := hm_mono (Nat.lt_succ_self n); change m n < m (n + 1) at this; omega
      refine le_antisymm ?_ hge; by_contra! hgt
      have h1 : Θ (lam n) < ((n + 1 : ℕ) : ℝ) * Real.pi + β₀ := by
        rw [hm_eq n, ih]; push_cast; linarith [Real.pi_pos]
      have h2 : ((n + 1 : ℕ) : ℝ) * Real.pi + β₀ < Θ (lam (n + 1)) := by
        rw [hm_eq (n + 1)]
        have hm_r : ((n + 2 : ℕ) : ℝ) ≤ (m (n + 1) : ℝ) :=
          by exact_mod_cast (hgt : n + 2 ≤ m (n + 1))
        push_cast at hm_r ⊢; nlinarith [Real.pi_pos]
      obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Ioo (hmono (Nat.lt_succ_self n)).le
        hΘ_cont.continuousOn ⟨h1, h2⟩
      obtain ⟨k, rfl⟩ := h_complete μ (n + 1) hμ_eq
      have hnk1 := hmono.lt_iff_lt.mp hμ_mem.1; have hnk2 := hmono.lt_iff_lt.mp hμ_mem.2; omega
  intro n; simpa only [hm_eq_id n] using hm_roots n

end ShootingAndOscillation

end SturmLiouville

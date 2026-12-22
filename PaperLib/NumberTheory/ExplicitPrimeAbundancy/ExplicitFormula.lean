/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PerronKernel

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StechkinZeroFree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Argument.Principle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Smoothed Explicit Formula for Chebyshev's `ψ(x)`

This module shifts the vertical contour `Re s = 2` of the three-fold boxcar Perron integral
from `PerronKernel` to `Re s = -1`, picks up the residues at `s = 1`, `s = 0`, and all nontrivial
zeros `ρ`, and derives an unconditional, completely explicit upper bound for `Chebyshev.psi x / x`.

## Main Results

* `Complex.explicit_formula_psi_upper` — for `x ≥ exp 10` and `0 < η ≤ 1 / 50`,
  `Chebyshev.psi x / x ≤ ((e^η - 1) / η)^3 + ∑' i, ‖x^{ρ_i - 1} / ρ_i * boxcarKernel η ρ_i‖ +
    12 / x + 30 * (log (2 / η) + 2)^2 / x^2`.
-/

open Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Complex

/-! ### 1. Residues and Contour Shift for the Explicit Formula -/

private lemma ne_neg_two_mul_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ∀ n : ℕ, z ≠ -(2 * n) := by
  intro n hn
  have hre : z.re = -(2 * (n : ℝ)) := by simpa using congrArg Complex.re hn
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma analyticAt_riemannZeta_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ riemannZeta z := by
  have hd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
    fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
  exact hd.analyticAt (isOpen_ne.mem_nhds hz)

private lemma residue_mul_neg_logDeriv_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) :
    TauCeti.Contour.residue (fun s ↦ g s * (-logDeriv riemannZeta s)) 1 = g 1 := by
  have hne_xi : TauCeti.LFunctions.zetaEntireCompletion 1 ≠ 0 :=
    TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re (by norm_num)
  have hG1 : Gammaℝ 1 ≠ 0 :=
    Gammaℝ_ne_zero_of_ne_neg_two_mul (ne_neg_two_mul_of_re_pos (by simp))
  let h : ℂ → ℂ := fun z ↦ TauCeti.LFunctions.zetaEntireCompletion z / (z * Gammaℝ z)
  have hh_an : AnalyticAt ℂ h 1 := by
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.re} := fun z hz ↦ by
      have hnp := ne_neg_two_mul_of_re_pos hz
      have hz0 : z ≠ 0 := by simpa using hnp 0
      exact ((TauCeti.LFunctions.differentiable_zetaEntireCompletion z).div
        (differentiableAt_id.mul (differentiableAt_Gammaℝ_of_ne_neg_two_mul hnp))
        (mul_ne_zero hz0 (Gammaℝ_ne_zero_of_ne_neg_two_mul hnp))).differentiableWithinAt
    exact hd.analyticAt (hU.mem_nhds (by simp))
  have hh_ne : h 1 ≠ 0 := div_ne_zero hne_xi (mul_ne_zero one_ne_zero hG1)
  have hlogh_an : AnalyticAt ℂ (logDeriv h) 1 :=
    AnalyticAt.logDeriv hh_an hh_ne
  have hgerm : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
      -logDeriv riemannZeta z = (z - 1)⁻¹ - logDeriv h z := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (by simp)),
      mem_nhdsWithin_of_mem_nhds (hh_an.continuousAt.eventually_ne hh_ne),
      mem_nhdsWithin_of_mem_nhds (hh_an.eventually_analyticAt),
      self_mem_nhdsWithin] with z hz_re hz_hne hz_han hz1
    have hfeq : riemannZeta =ᶠ[𝓝 z] fun w ↦ (w - 1)⁻¹ * h w := by
      filter_upwards [hopen.mem_nhds hz_re, isOpen_ne.mem_nhds hz1] with w hw_re hw1
      have hwnp := ne_neg_two_mul_of_re_pos hw_re
      have hw0 : w ≠ 0 := by simpa using hwnp 0
      have hwG : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_ne_neg_two_mul hwnp
      have hξ := zetaEntireCompletion_eq_mul_riemannZeta hwnp hw1
      simp only [h]
      rw [hξ]
      field_simp [sub_ne_zero.mpr hw1, hw0, hwG]
    rw [(logDeriv_congr_nhds hfeq).eq_of_nhds,
      logDeriv_fun_mul (f := fun w : ℂ ↦ (w - 1)⁻¹) (g := h) z
        (inv_ne_zero (sub_ne_zero.mpr hz1)) hz_hne
        ((differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hz1)) hz_han.differentiableAt]
    have hinv : logDeriv (fun w : ℂ ↦ (w - 1)⁻¹) z = -(z - 1)⁻¹ := by
      have hd : HasDerivAt (fun w : ℂ ↦ (w - 1)⁻¹) (-((z - 1) ^ 2)⁻¹) z := by
        simpa [neg_div, one_div] using ((hasDerivAt_id z).sub_const 1).fun_inv (sub_ne_zero.mpr hz1)
      rw [logDeriv_apply, hd.deriv]
      field_simp [sub_ne_zero.mpr hz1]
    rw [hinv]; ring
  have hlim : Tendsto (fun z ↦ (z - 1) * (g z * (-logDeriv riemannZeta z))) (𝓝[≠] 1) (𝓝 (g 1)) := by
    have htarget : Tendsto (fun z ↦ g z - (z - 1) * g z * logDeriv h z) (𝓝[≠] 1) (𝓝 (g 1)) := by
      have h0 : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] 1) (𝓝 0) := by
        simpa using ((continuous_sub_right (1 : ℂ)).tendsto 1).mono_left nhdsWithin_le_nhds
      have hg_t : Tendsto g (𝓝[≠] (1 : ℂ)) (𝓝 (g 1)) :=
        hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlh_t : Tendsto (logDeriv h) (𝓝[≠] (1 : ℂ)) (𝓝 (logDeriv h 1)) :=
        hlogh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hg_t.sub ((h0.mul hg_t).mul hlh_t)
    refine htarget.congr' ?_
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz hz1
    rw [hz]
    field_simp [sub_ne_zero.mpr hz1]
  have hmero : MeromorphicAt (fun z ↦ g z * (-logDeriv riemannZeta z)) 1 := by
    have h1 : MeromorphicAt (fun z ↦ (z - 1)⁻¹ - logDeriv h z) 1 :=
      (TauCeti.Contour.meromorphicAt_sub_inv 1).sub hlogh_an.meromorphicAt
    exact (hg.meromorphicAt.mul h1).congr (by
      filter_upwards [hgerm] with z hz
      simp only [Pi.mul_apply, hz])
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim

private lemma residue_mul_neg_logDeriv_zetaZero {g : ℂ → ℂ} (ρ : ZetaZeroSupport)
    (hg : AnalyticAt ℂ g (ρ : ℂ)) :
    TauCeti.Contour.residue (fun s ↦ g s * (-logDeriv riemannZeta s)) (ρ : ℂ) =
      -(zetaZeroMult ρ : ℂ) * g (ρ : ℂ) := by
  have hstrip := zetaZeroVal_mem_criticalStrip ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
  simp only [zetaZeroVal_def] at hstrip
  have hρ0 : (ρ : ℂ) ≠ 0 := by intro h; rw [h, zero_re] at hstrip; linarith [hstrip.1]
  have hρ1 : (ρ : ℂ) ≠ 1 := by intro h; rw [h, one_re] at hstrip; linarith [hstrip.2.1]
  have hξ_an := TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt (ρ : ℂ)
  have hξ_univ : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion univ :=
    fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have hne_top : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) ≠ ⊤ :=
    hξ_univ.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2)
      (mem_univ _) (by
        rw [(hξ_univ 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr
          (TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re (s := 2) (by norm_num))]
        simp)
  have hord : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) =
      ((zetaZeroMult ρ : ℤ) : WithTop ℤ) := by
    rw [intCast_zetaZeroMult ρ, hξ_univ.meromorphicOn.divisor_apply (mem_univ _),
      hξ_an.meromorphicOrderAt_eq]
    have hcast : (analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ)).map
        (Nat.cast : ℕ → ℤ) =
        ((analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) : ℤ) : WithTop ℤ) := by
      rw [analyticOrderNatAt, ← ENat.natCast_toNat hne_top]; simp
    rw [hcast, WithTop.untop₀_coe]
  obtain ⟨q, hq_an, hq_ne, hq_germ⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart hξ_an.meromorphicAt hord
  let p : ℂ → ℂ := fun z ↦ z * (z - 1) * Gammaℝ z
  have hp_an : AnalyticAt ℂ p (ρ : ℂ) := by
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ p {z : ℂ | 0 < z.re} := fun z hz ↦
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (differentiableAt_Gammaℝ_of_ne_neg_two_mul
          (ne_neg_two_mul_of_re_pos hz))).differentiableWithinAt
    exact hd.analyticAt (hU.mem_nhds hstrip.1)
  have hp_ne : p (ρ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1))
      (Gammaℝ_ne_zero_of_ne_neg_two_mul (ne_neg_two_mul_of_re_pos hstrip.1))
  have hlogp_an : AnalyticAt ℂ (logDeriv p) (ρ : ℂ) :=
    AnalyticAt.logDeriv hp_an hp_ne
  have hlogq_an : AnalyticAt ℂ (logDeriv q) (ρ : ℂ) :=
    AnalyticAt.logDeriv hq_an hq_ne
  have hgerm : ∀ᶠ z in 𝓝[≠] (ρ : ℂ),
      -logDeriv riemannZeta z = -((zetaZeroMult ρ : ℂ) * (z - (ρ : ℂ))⁻¹) +
        (logDeriv p z - logDeriv q z) := by
    have hU : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    have hξ_ne_near : ∀ᶠ z in 𝓝[≠] (ρ : ℂ),
        TauCeti.LFunctions.zetaEntireCompletion z ≠ 0 := by
      obtain ⟨g', hg'_an, hg'_ne, hg'_eq⟩ := hξ_an.analyticOrderAt_ne_top.mp hne_top
      filter_upwards [mem_nhdsWithin_of_mem_nhds hg'_eq,
        mem_nhdsWithin_of_mem_nhds (hg'_an.continuousAt.eventually_ne hg'_ne),
        self_mem_nhdsWithin] with z hzeq hzne hzρ
      rw [hzeq, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hzρ)) hzne
    filter_upwards [hq_germ, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ⟨hstrip.1, hρ1⟩),
      mem_nhdsWithin_of_mem_nhds (hp_an.continuousAt.eventually_ne hp_ne),
      mem_nhdsWithin_of_mem_nhds hp_an.eventually_analyticAt, hξ_ne_near]
      with z hz_q hzU hz_pne hz_pan hz_ξne
    have hnp := ne_neg_two_mul_of_re_pos hzU.1
    have hζz : riemannZeta z ≠ 0 := fun h0 ↦
      hz_ξne (by rw [zetaEntireCompletion_eq_mul_riemannZeta hnp hzU.2, h0, mul_zero])
    have hfeq : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 z] fun w ↦ p w * riemannZeta w := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      exact zetaEntireCompletion_eq_mul_riemannZeta (ne_neg_two_mul_of_re_pos hw.1) hw.2
    have hld := (logDeriv_congr_nhds hfeq).eq_of_nhds
    rw [logDeriv_fun_mul z hz_pne hζz hz_pan.differentiableAt
      (differentiableAt_riemannZeta hzU.2)] at hld
    rw [hz_q] at hld
    push_cast at hld
    linear_combination hld
  have hlim : Tendsto (fun z ↦ (z - (ρ : ℂ)) * (g z * (-logDeriv riemannZeta z)))
      (𝓝[≠] (ρ : ℂ)) (𝓝 (-(zetaZeroMult ρ : ℂ) * g (ρ : ℂ))) := by
    have htarget : Tendsto (fun z ↦
        -(zetaZeroMult ρ : ℂ) * g z + (z - (ρ : ℂ)) * g z * (logDeriv p z - logDeriv q z))
        (𝓝[≠] (ρ : ℂ)) (𝓝 (-(zetaZeroMult ρ : ℂ) * g (ρ : ℂ))) := by
      have h0 : Tendsto (fun z : ℂ ↦ z - (ρ : ℂ)) (𝓝[≠] (ρ : ℂ)) (𝓝 0) := by
        simpa using ((continuous_sub_right (ρ : ℂ)).tendsto (ρ : ℂ)).mono_left nhdsWithin_le_nhds
      have hg_t : Tendsto g (𝓝[≠] (ρ : ℂ)) (𝓝 (g (ρ : ℂ))) :=
        hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlp_t : Tendsto (logDeriv p) (𝓝[≠] (ρ : ℂ)) (𝓝 (logDeriv p (ρ : ℂ))) :=
        hlogp_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlq_t : Tendsto (logDeriv q) (𝓝[≠] (ρ : ℂ)) (𝓝 (logDeriv q (ρ : ℂ))) :=
        hlogq_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hg_t.const_mul (-(zetaZeroMult ρ : ℂ))).add
        ((h0.mul hg_t).mul (hlp_t.sub hlq_t))
    refine htarget.congr' ?_
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz hzρ
    rw [hz]
    field_simp [sub_ne_zero.mpr hzρ]
  have hmero : MeromorphicAt (fun z ↦ g z * (-logDeriv riemannZeta z)) (ρ : ℂ) := by
    have h1 : MeromorphicAt (fun z ↦ -(zetaZeroMult ρ : ℂ) * (z - (ρ : ℂ))⁻¹ +
        (logDeriv p z - logDeriv q z)) (ρ : ℂ) :=
      (analyticAt_const.meromorphicAt.mul (TauCeti.Contour.meromorphicAt_sub_inv (ρ : ℂ))).add
        (hlogp_an.sub hlogq_an).meromorphicAt
    exact (hg.meromorphicAt.mul h1).congr (by
      filter_upwards [hgerm] with z hz
      simp only [Pi.mul_apply, hz, neg_mul])
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim

private lemma residue_explicit_zero {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    TauCeti.Contour.residue (fun s : ℂ ↦
        (x : ℂ) ^ s / s * boxcarKernel η s * (-logDeriv riemannZeta s)) 0 =
      -logDeriv riemannZeta 0 := by
  let h : ℂ → ℂ := fun s ↦
    Complex.exp ((Real.log x : ℂ) * s) * boxcarKernel η s * (-logDeriv riemannZeta s)
  have hζ_an : AnalyticAt ℂ riemannZeta 0 := by
    have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hd.analyticAt (isOpen_ne.mem_nhds zero_ne_one)
  have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hh_an : AnalyticAt ℂ h 0 :=
    (((by fun_prop : Differentiable ℂ
        (fun s : ℂ ↦ Complex.exp ((Real.log x : ℂ) * s))).analyticAt 0).mul
      ((differentiable_boxcarKernel hη).analyticAt 0)).mul
      (AnalyticAt.logDeriv hζ_an hζ0).neg
  have hfeq : (fun s : ℂ ↦ (x : ℂ) ^ s / s * boxcarKernel η s * (-logDeriv riemannZeta s)) =
      fun s : ℂ ↦ h s / (s - 0) ^ (0 + 1) := by
    funext s
    simp only [h, sub_zero, zero_add, pow_one,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le]
    ring
  rw [hfeq, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hh_an 0]
  simp [h]

private lemma rect_explicit_formula {x η T : ℝ} (hx : 1 ≤ x) (hη : 0 < η) (hT : 10 ≤ T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    let F : ℂ → ℂ := fun s ↦
      (x : ℂ) ^ s / s * boxcarKernel η s * (-logDeriv riemannZeta s)
    (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (-T : ℂ) * I)) -
    (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (T : ℂ) * I)) +
    I • (∫ y in (-T)..T, F ((2 : ℂ) + (y : ℂ) * I)) -
    I • (∫ y in (-T)..T, F ((-1 : ℂ) + (y : ℂ) * I)) =
    2 * (Real.pi : ℂ) * I * (
      (x : ℂ) * boxcarKernel η 1 + (-logDeriv riemannZeta 0) -
      ∑ i ∈ (finite_zetaZeroIdx_im_mem_Icc (-T) T).toFinset,
        (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)) := by
  intro F
  have hx0 : 0 < x := by linarith
  have havoid_neg : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ -T := by
    intro i hi
    exact havoid (zetaZeroConj i) (by simp [zetaZeroVal_zetaZeroConj, hi])
  let a : ℂ := (-1 : ℂ) + (-T : ℂ) * I
  let b : ℂ := (2 : ℂ) + (T : ℂ) * I
  have ha_re : a.re = -1 := by simp [a]
  have ha_im : a.im = -T := by simp [a]
  have hb_re : b.re = 2 := by simp [b]
  have hb_im : b.im = T := by simp [b]
  let F_idx := (finite_zetaZeroIdx_im_mem_Icc (-T) T).toFinset
  let P : Finset ZetaZeroSupport := F_idx.image Sigma.fst
  let U : Set ℂ := {s : ℂ | -3 / 2 < s.re ∧ s.re < 5 / 2 ∧ -(T + 1) < s.im ∧ s.im < T + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hab_re : a.re ≤ b.re := by rw [ha_re, hb_re]; norm_num
  have hab_im : a.im ≤ b.im := by rw [ha_im, hb_im]; linarith
  have hRU : Rectangle a b ⊆ U := by
    intro s hs
    rw [Rectangle, mem_reProdIm, uIcc_of_le hab_re, uIcc_of_le hab_im,
      ha_re, hb_re, ha_im, hb_im] at hs
    exact ⟨by linarith [hs.1.1], by linarith [hs.1.2], by linarith [hs.2.1], by linarith [hs.2.2]⟩
  let F_big := (finite_zetaZeroIdx_im_mem_Icc (-(T + 1)) (T + 1)).toFinset
  let P_big : Finset ZetaZeroSupport := F_big.image Sigma.fst
  let S_big : Finset ℂ := insert 0 (insert 1 (P_big.image Subtype.val))
  have hF_diff : DifferentiableOn ℂ F (U \ (S_big : Set ℂ)) := by
    intro s ⟨hsU, hsS⟩
    have hs0 : s ≠ 0 := fun h ↦ hsS (by simp [S_big, h])
    have hs1 : s ≠ 1 := fun h ↦ hsS (by simp [S_big, h])
    have hζ : riemannZeta s ≠ 0 := by
      intro hζ0
      have hre_pos : 0 < s.re := by
        by_contra hle; push Not at hle
        have hnp : ∀ n : ℕ, s ≠ -(2 * n) := by
          intro n hn
          cases n with
          | zero => exact hs0 (by simpa using hn)
          | succ m =>
            have hre : s.re = -(2 * ((m : ℝ) + 1)) := by simpa using congrArg Complex.re hn
            linarith [hsU.1, Nat.cast_nonneg (α := ℝ) m]
        exact riemannZeta_ne_zero_of_re_le_zero hle hnp hζ0
      have hre_lt1 : s.re < 1 := by
        by_contra hge; push Not at hge
        exact riemannZeta_ne_zero_of_one_le_re hge hζ0
      have hξ0 : TauCeti.LFunctions.zetaEntireCompletion s = 0 :=
        TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff.mpr ⟨hζ0, hre_pos⟩
      let ρ : ZetaZeroSupport := ⟨s, (divisor_zetaEntireCompletion_ne_zero_iff s).mpr hξ0⟩
      let i : ZetaZeroIdx := ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
      have hi : i ∈ F_big := by
        simp only [F_big, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc, zetaZeroVal_def, i, ρ]
        exact ⟨hsU.2.2.1.le, hsU.2.2.2.le⟩
      exact hsS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨ρ, Finset.mem_image.mpr ⟨i, hi, rfl⟩, rfl⟩))))
    have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ w) s := by
      have hfun : (fun w : ℂ ↦ (x : ℂ) ^ w) = fun w ↦ Complex.exp ((Real.log x : ℂ) * w) := by
        funext w
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
          ← Complex.ofReal_log hx0.le]
      rw [hfun]; fun_prop
    have hζ_an : AnalyticAt ℂ riemannZeta s := by
      have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
        fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
      exact hd.analyticAt (isOpen_ne.mem_nhds hs1)
    have hld := (AnalyticAt.logDeriv hζ_an hζ).differentiableAt.neg
    exact (((hcpow.div differentiableAt_id hs0).mul (differentiable_boxcarKernel hη s)).mul
      hld).differentiableWithinAt
  have hfr_off_big : ∀ s ∈ frontier (Rectangle a b), s ∉ S_big := by
    intro s hs hsS
    have hrect := (isClosed_rectangle a b).frontier_subset hs
    rw [Rectangle, mem_reProdIm, uIcc_of_le hab_re, uIcc_of_le hab_im,
      ha_re, hb_re, ha_im, hb_im] at hrect
    have hnot_int : s ∉ interior (Rectangle a b) :=
      disjoint_right.1 disjoint_interior_frontier hs
    rw [interior_rectangle hab_re hab_im, mem_reProdIm, ha_re, hb_re, ha_im, hb_im] at hnot_int
    simp only [S_big, Finset.mem_insert, Finset.mem_image] at hsS
    rcases hsS with rfl | rfl | ⟨ρ, hρ, rfl⟩
    · exact hnot_int ⟨⟨by simp, by simp⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    · exact hnot_int ⟨⟨by simp, by simp⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    · rcases Finset.mem_image.mp hρ with ⟨i, _, rfl⟩
      have hstrip := zetaZeroVal_mem_criticalStrip i
      simp only [zetaZeroVal_def] at hstrip
      have hne_top : (i.1 : ℂ).im ≠ T := by simpa [zetaZeroVal_def] using havoid i
      have hne_bot : (i.1 : ℂ).im ≠ -T := by simpa [zetaZeroVal_def] using havoid_neg i
      exact hnot_int ⟨⟨by linarith [hstrip.1], by linarith [hstrip.2.1]⟩,
        ⟨lt_of_le_of_ne hrect.2.1 hne_bot.symm, lt_of_le_of_ne hrect.2.2 hne_top⟩⟩
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous (f := F) (S := S_big)
    (U := U) hU_open hF_diff (isPiecewiseC1On_rectBoundary a b).absolutelyContinuousOnInterval
    (fun t _ ↦ hRU (rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ht ↦ hfr_off_big _ (rectBoundary_mem_frontier t) (Finset.mem_coe.mp ht))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  have hcont_fr : ContinuousOn F (frontier (Rectangle a b)) :=
    fun s hs ↦ (hF_diff.differentiableAt
      ((hU_open.sdiff S_big.finite_toSet.isClosed).mem_nhds
        ⟨hRU ((isClosed_rectangle a b).frontier_subset hs),
          fun h ↦ hfr_off_big s hs (Finset.mem_coe.mp h)⟩)).continuousAt.continuousWithinAt
  have hsplit := Complex.integral_rectBoundary (z := a) (w := b) hcont_fr
  rw [ha_re, ha_im, hb_re, hb_im] at hsplit
  rw [hsplit] at hres
  -- Evaluate the residue sum over `S_big`!
  have h0_not_big : (0 : ℂ) ∉ P_big.image Subtype.val := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro ρ _ h0
    have hstrip := zetaZeroVal_mem_criticalStrip ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
    simp only [zetaZeroVal_def] at hstrip; rw [h0, zero_re] at hstrip; linarith [hstrip.1]
  have h1_not_big : (1 : ℂ) ∉ P_big.image Subtype.val := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro ρ _ h1
    have hstrip := zetaZeroVal_mem_criticalStrip ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
    simp only [zetaZeroVal_def] at hstrip; rw [h1, one_re] at hstrip; linarith [hstrip.2.1]
  have hsum_eval : ∑ s ∈ S_big, TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 s *
        TauCeti.Contour.residue F s =
      (x : ℂ) * boxcarKernel η 1 + (-logDeriv riemannZeta 0) -
        ∑ i ∈ F_idx,
          (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i) := by
    have h0_not1 : (0 : ℂ) ∉ insert 1 (P_big.image Subtype.val) := by
      simp [zero_ne_one, h0_not_big]
    rw [Finset.sum_insert h0_not1, Finset.sum_insert h1_not_big]
    have hw0 : TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [mem_reProdIm, ha_re, hb_re, ha_im, hb_im]
        exact ⟨⟨by simp, by simp⟩, ⟨by simp; linarith, by simp; linarith⟩⟩)
    have hw1 : TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [mem_reProdIm, ha_re, hb_re, ha_im, hb_im]
        exact ⟨⟨by simp, by simp⟩, ⟨by simp; linarith, by simp; linarith⟩⟩)
    have hr0 : TauCeti.Contour.residue F 0 = -logDeriv riemannZeta 0 :=
      residue_explicit_zero hx0 hη
    let g : ℂ → ℂ := fun w ↦ (x : ℂ) ^ w / w * boxcarKernel η w
    have hg_an : ∀ w : ℂ, w ≠ 0 → AnalyticAt ℂ g w := by
      intro w hw0
      have hcpow : Differentiable ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) := by
        have hfun : (fun z : ℂ ↦ (x : ℂ) ^ z) = fun z ↦ Complex.exp ((Real.log x : ℂ) * z) := by
          funext z
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
            ← Complex.ofReal_log hx0.le]
        rw [hfun]; fun_prop
      exact ((hcpow.analyticAt w).div analyticAt_id hw0).mul
        ((differentiable_boxcarKernel hη).analyticAt w)
    have hr1 : TauCeti.Contour.residue F 1 = (x : ℂ) * boxcarKernel η 1 := by
      have h1 := residue_mul_neg_logDeriv_one (hg_an 1 one_ne_zero)
      simpa [F, g] using h1
    rw [hw0, hw1, one_mul, one_mul, hr0, hr1,
      Finset.sum_image (fun ρ₁ _ ρ₂ _ h ↦ Subtype.ext h)]
    have hP_sub : P ⊆ P_big := by
      intro ρ hρ
      rcases Finset.mem_image.mp hρ with ⟨i, hi, rfl⟩
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      simp only [F_idx, F_big, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc] at hi ⊢
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hsum_zeros : ∑ ρ ∈ P_big,
          TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 (ρ : ℂ) *
            TauCeti.Contour.residue F (ρ : ℂ) =
        - ∑ i ∈ F_idx,
            (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i) := by
      have hterm : ∀ ρ ∈ P_big,
          TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 (ρ : ℂ) *
            TauCeti.Contour.residue F (ρ : ℂ) =
          if ρ ∈ P then -(zetaZeroMult ρ : ℂ) * g (ρ : ℂ) else 0 := by
        intro ρ hρ_big
        have hstrip := zetaZeroVal_mem_criticalStrip ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
        simp only [zetaZeroVal_def] at hstrip
        have hρ0 : (ρ : ℂ) ≠ 0 := by intro h; rw [h, zero_re] at hstrip; linarith [hstrip.1]
        by_cases hρP : ρ ∈ P
        · simp only [hρP, ↓reduceIte]
          rcases Finset.mem_image.mp hρP with ⟨i, hi, rfl⟩
          simp only [F_idx, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc, zetaZeroVal_def] at hi
          have hne_top : (i.1 : ℂ).im ≠ T := by simpa [zetaZeroVal_def] using havoid i
          have hne_bot : (i.1 : ℂ).im ≠ -T := by simpa [zetaZeroVal_def] using havoid_neg i
          have hwρ : TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 (i.1 : ℂ) = 1 :=
            TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
              rw [mem_reProdIm, ha_re, hb_re, ha_im, hb_im]
              exact ⟨⟨by linarith [hstrip.1], by linarith [hstrip.2.1]⟩,
                ⟨lt_of_le_of_ne hi.1 hne_bot.symm, lt_of_le_of_ne hi.2 hne_top⟩⟩)
          rw [hwρ, one_mul]
          exact residue_mul_neg_logDeriv_zetaZero i.1 (hg_an (i.1 : ℂ) hρ0)
        · simp only [hρP, ↓reduceIte]
          have hnot_rect : (ρ : ℂ) ∉ Rectangle a b := by
            intro hmem
            rw [Rectangle, mem_reProdIm, uIcc_of_le hab_re, uIcc_of_le hab_im,
              ha_re, hb_re, ha_im, hb_im] at hmem
            let i : ZetaZeroIdx := ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
            have hi : i ∈ F_idx := by
              simp only [F_idx, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc, zetaZeroVal_def, i]
              exact hmem.2
            exact hρP (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot_rect, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hP_sub]
      have hFidx_eq : F_idx = P.sigma (fun ρ ↦ (Finset.univ : Finset (Fin (zetaZeroMult ρ)))) := by
        ext ⟨ρ, k⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, and_true, P, Finset.mem_image]
        constructor
        · intro h; exact ⟨⟨ρ, k⟩, h, rfl⟩
        · rintro ⟨⟨ρ', k'⟩, h, rfl⟩
          simpa only [F_idx, Finite.mem_toFinset, Set.mem_ofPred_eq, zetaZeroVal_def] using h
      rw [hFidx_eq, Finset.sum_sigma, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp [g, zetaZeroVal_def]
    rw [hsum_zeros]; ring
  simp only [smul_eq_mul] at hres ⊢
  rw [hsum_eval] at hres
  simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] using hres

/-! ### 6. Passage to the Limit `T → ∞` and Left-Line Integral Bound -/

private lemma summable_explicit_zero_term {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    Summable (fun i : ZetaZeroIdx ↦
      (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)) := by
  have hx0 : 0 < x := by linarith
  have hsum4 := summable_zetaZeroVal_norm_rpow (p := 4) (by norm_num)
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (hsum4.mul_left (x * ((Real.exp η + 1) / η) ^ 3))
  have hstrip := zetaZeroVal_mem_criticalStrip i
  have hi0 : zetaZeroVal i ≠ 0 := by
    intro h; rw [h, zero_re] at hstrip; linarith [hstrip.1]
  have hker := norm_boxcarKernel_le_div hη hi0
  have hexp_le : Real.exp (η * (zetaZeroVal i).re) ≤ Real.exp η :=
    Real.exp_le_exp.mpr (by nlinarith [hstrip.2.1])
  have hx_le : x ^ (zetaZeroVal i).re ≤ x := by
    calc x ^ (zetaZeroVal i).re ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx hstrip.2.1.le
      _ = x := Real.rpow_one x
  have hpos_n : 0 < ‖zetaZeroVal i‖ := norm_pos_iff.mpr hi0
  rw [norm_mul, norm_div, norm_cpow_ofReal_pos hx0]
  calc x ^ (zetaZeroVal i).re / ‖zetaZeroVal i‖ * ‖boxcarKernel η (zetaZeroVal i)‖
      ≤ x / ‖zetaZeroVal i‖ * ((Real.exp η + 1) / (η * ‖zetaZeroVal i‖)) ^ 3 := by
        refine mul_le_mul (div_le_div_of_nonneg_right hx_le hpos_n.le)
          (hker.trans (pow_le_pow_left₀ (by positivity) (by gcongr) 3))
          (norm_nonneg _) (by positivity)
    _ = x * ((Real.exp η + 1) / η) ^ 3 * ‖zetaZeroVal i‖ ^ (-(4 : ℝ)) := by
        rw [Real.rpow_neg hpos_n.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        field_simp [hpos_n.ne', hη.ne']

private lemma tendsto_sum_explicit_zeros {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η)
    {Tseq : ℕ → ℝ} (hT : Tendsto Tseq atTop atTop) :
    Tendsto (fun k : ℕ ↦
        ∑ i ∈ (finite_zetaZeroIdx_im_mem_Icc (-(Tseq k)) (Tseq k)).toFinset,
          (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i))
      atTop
      (𝓝 (∑' i : ZetaZeroIdx,
        (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i))) := by
  have hhas := (summable_explicit_zero_term hx hη).hasSum
  rw [HasSum] at hhas
  refine hhas.comp ?_
  change Tendsto _ atTop atTop
  rw [Filter.tendsto_atTop]
  intro s
  have hbd : ∃ M : ℝ, ∀ i ∈ s, |(zetaZeroVal i).im| ≤ M := by
    by_cases hs : s.Nonempty
    · refine ⟨s.sup' hs (fun i ↦ |(zetaZeroVal i).im|), fun i hi ↦
        Finset.le_sup' (fun j ↦ |(zetaZeroVal j).im|) hi⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs; exact ⟨0, by simp⟩
  obtain ⟨M, hM⟩ := hbd
  filter_upwards [hT.eventually (eventually_ge_atTop M)] with k hk
  intro i hi
  simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc]
  exact abs_le.mp ((hM i hi).trans hk)

private lemma integrable_explicit_left_line {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    Integrable (fun t : ℝ ↦
      (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))) := by
  have hx0 : 0 < x := by linarith
  have hcont : Continuous (fun t : ℝ ↦
      (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))) := by
    have hpow : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) := by
      have hfun : (fun t : ℝ ↦ (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ Complex.exp ((Real.log x : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) := by
        funext t
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
          ← Complex.ofReal_log hx0.le]
      rw [hfun]; fun_prop
    have hker : Continuous (fun t : ℝ ↦ boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I)) :=
      (differentiable_boxcarKernel hη).continuous.comp (by fun_prop)
    have hld : Continuous (fun t : ℝ ↦ -logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      set s : ℂ := (-1 : ℂ) + (t : ℂ) * I
      have hs1 : s ≠ 1 := by
        intro h; have hre : (-1 : ℝ) = 1 := by simpa [s] using congrArg Complex.re h
        norm_num at hre
      have hζs : riemannZeta s ≠ 0 :=
        riemannZeta_ne_zero_of_neg_one_le_re_le_zero (by simp [s]) (by simp [s])
      have hζ_an : AnalyticAt ℂ riemannZeta s := analyticAt_riemannZeta_of_ne_one hs1
      have hc : ContinuousAt (fun z ↦ -logDeriv riemannZeta z) s :=
        (AnalyticAt.logDeriv hζ_an hζs).continuousAt.neg
      have hline : ContinuousAt (fun y : ℝ ↦ (-1 : ℂ) + (y : ℂ) * I) t :=
        (by fun_prop : Continuous (fun y : ℝ ↦ (-1 : ℂ) + (y : ℂ) * I)).continuousAt
      exact ContinuousAt.comp (g := fun z ↦ -logDeriv riemannZeta z)
        (f := fun y : ℝ ↦ (-1 : ℂ) + (y : ℂ) * I) hc hline
    exact ((hpow.div (by fun_prop) fun t ↦ by
      intro h; have := congrArg Complex.re h; simp at this).mul hker).mul hld
  set C : ℝ := x⁻¹ * ((2 / η) ^ 3 * 20)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := (-1 : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hs_re : s.re = -1 := by simp [s]
  have hnsq : ‖s‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
  have h1s : 1 ≤ ‖s‖ := by
    have : 1 ≤ ‖s‖ ^ 2 := by rw [hnsq]; nlinarith [sq_nonneg t]
    nlinarith [norm_nonneg s]
  have hker := norm_boxcarKernel_le_div hη hs0
  have hexp_le : Real.exp (η * s.re) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hs_re]; linarith)
  have hker' : ‖boxcarKernel η s‖ ≤ (2 / η) ^ 3 / ‖s‖ ^ 3 := by
    calc ‖boxcarKernel η s‖ ≤ ((Real.exp (η * s.re) + 1) / (η * ‖s‖)) ^ 3 := hker
      _ ≤ ((1 + 1) / (η * ‖s‖)) ^ 3 := by gcongr
      _ = (2 / η) ^ 3 / ‖s‖ ^ 3 := by ring
  have hld := norm_neg_logDeriv_riemannZeta_neg_one_le t
  have hlog_le : 16 + Real.log (|t| + 2) ≤ 20 * ‖s‖ ^ 2 := by
    have hlog1 : Real.log (|t| + 2) ≤ |t| + 1 := by
      have := Real.log_le_sub_one_of_pos (by linarith [abs_nonneg t] : 0 < |t| + 2); linarith
    have habs_le : |t| ≤ ‖s‖ := by
      have := Complex.abs_im_le_norm s; simpa [s] using this
    nlinarith [sq_nonneg (‖s‖ - 1)]
  have hld' : ‖-logDeriv riemannZeta s‖ ≤ 20 * ‖s‖ ^ 2 := hld.trans hlog_le
  rw [norm_mul, norm_mul, norm_div, norm_cpow_ofReal_pos hx0, hs_re, Real.rpow_neg_one]
  calc x⁻¹ / ‖s‖ * ‖boxcarKernel η s‖ * ‖-logDeriv riemannZeta s‖
      ≤ x⁻¹ / ‖s‖ * ((2 / η) ^ 3 / ‖s‖ ^ 3) * (20 * ‖s‖ ^ 2) := by
        gcongr
    _ = C * (1 + t ^ 2)⁻¹ := by
        simp only [C]
        rw [← hnsq]
        field_simp [norm_ne_zero_iff.mpr hs0]

private lemma integrable_explicit_right_line {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    Integrable (fun t : ℝ ↦
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((2 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I))) := by
  have hx0 : 0 < x := by linarith
  have hcont : Continuous (fun t : ℝ ↦
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((2 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I))) := by
    have hpow : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) := by
      have hfun : (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ Complex.exp ((Real.log x : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) := by
        funext t
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
          ← Complex.ofReal_log hx0.le]
      rw [hfun]; fun_prop
    have hker : Continuous (fun t : ℝ ↦ boxcarKernel η ((2 : ℂ) + (t : ℂ) * I)) :=
      (differentiable_boxcarKernel hη).continuous.comp (by fun_prop)
    have hld : Continuous (fun t : ℝ ↦ -logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      set s : ℂ := (2 : ℂ) + (t : ℂ) * I
      have hs1 : s ≠ 1 := by
        intro h; have hre : (2 : ℝ) = 1 := by simpa [s] using congrArg Complex.re h
        norm_num at hre
      have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s])
      have hζ_an : AnalyticAt ℂ riemannZeta s := analyticAt_riemannZeta_of_ne_one hs1
      have hc : ContinuousAt (fun z ↦ -logDeriv riemannZeta z) s :=
        (AnalyticAt.logDeriv hζ_an hζs).continuousAt.neg
      have hline : ContinuousAt (fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I) t :=
        (by fun_prop : Continuous (fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I)).continuousAt
      exact ContinuousAt.comp (g := fun z ↦ -logDeriv riemannZeta z)
        (f := fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I) hc hline
    exact ((hpow.div (by fun_prop) fun t ↦ by
      intro h; have := congrArg Complex.re h; simp at this).mul hker).mul hld
  set C : ℝ := x ^ 2 * ((Real.exp (2 * η) + 1) / η) ^ 3
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hs_re : s.re = 2 := by simp [s]
  have hnsq : ‖s‖ ^ 2 = 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
  have h4 : 1 + t ^ 2 ≤ ‖s‖ ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hnsq]; nlinarith [sq_nonneg t]
  have hld : ‖-logDeriv riemannZeta s‖ ≤ 1 := by
    have h1 := norm_neg_logDeriv_riemannZeta_le_of_two_le_re (s := s) (by simp [s])
    have h2 := re_neg_logDeriv_riemannZeta_lt_inv_sub_one (σ := 2) (by norm_num) (by norm_num)
    rw [Complex.neg_re] at h1
    norm_num at h2; linarith
  have hker := norm_boxcarKernel_le_div hη hs0
  rw [hs_re] at hker
  rw [norm_mul, norm_mul, norm_div, norm_cpow_ofReal_pos hx0, hs_re, Real.rpow_two]
  calc x ^ 2 / ‖s‖ * ‖boxcarKernel η s‖ * ‖-logDeriv riemannZeta s‖
      ≤ x ^ 2 / ‖s‖ * ((Real.exp (η * 2) + 1) / (η * ‖s‖)) ^ 3 * 1 := by gcongr
    _ = C * (‖s‖ ^ 4)⁻¹ := by
        simp only [C]; rw [mul_comm η 2]; field_simp [norm_ne_zero_iff.mpr hs0, hη.ne']
    _ ≤ C * (1 + t ^ 2)⁻¹ := by gcongr

private lemma norm_left_line_integral_le {x η : ℝ} (hx : 1 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1 / 50) :
    ‖(2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))‖ ≤
      30 * (Real.log (2 / η) + 2) ^ 2 / x := by
  have hx0 : 0 < x := by linarith
  set A : ℝ := 2 / η
  have hA100 : 100 ≤ A := by
    simp only [A]; rw [le_div_iff₀ hη0]; linarith
  set u : ℝ := Real.log A
  have hu_pos : 0 < u := Real.log_pos (by linarith)
  -- Piecewise integrable majorant `g(t)` on `ℝ`:
  -- `|t| ≤ 1`: `18`
  -- `1 < |t| ≤ A`: `(17 + u) / |t|`
  -- `A < |t|`: `(17 + u) * A^3 / |t|^4 + A^2 / |t|^3`
  let g : ℝ → ℝ := fun t ↦
    if |t| ≤ 1 then 18
    else if |t| ≤ A then (17 + u) / |t|
    else (17 + u) * A ^ 3 / |t| ^ 4 + A ^ 2 / |t| ^ 3
  have hpt_bd : ∀ t : ℝ,
      ‖(x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))‖ ≤ x⁻¹ * g t := by
    intro t
    set s : ℂ := (-1 : ℂ) + (t : ℂ) * I
    have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
    have hs_re : s.re = -1 := by simp [s]
    have h1s : 1 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s; rw [hs_re, abs_neg, abs_one] at this; exact this
    have hts : |t| ≤ ‖s‖ := by
      have := Complex.abs_im_le_norm s; simpa [s] using this
    have hker1 : ‖boxcarKernel η s‖ ≤ 1 := by
      have h := norm_boxcarKernel_le_exp hη0 s
      rw [hs_re, max_eq_left (by nlinarith)] at h
      simpa using h
    have hld := norm_neg_logDeriv_riemannZeta_neg_one_le t
    rw [norm_mul, norm_mul, norm_div, norm_cpow_ofReal_pos hx0, hs_re, Real.rpow_neg_one]
    have hfactor : x⁻¹ / ‖s‖ * ‖boxcarKernel η s‖ * ‖-logDeriv riemannZeta s‖ =
        x⁻¹ * (‖boxcarKernel η s‖ * ‖-logDeriv riemannZeta s‖ / ‖s‖) := by ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hlog_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    dsimp only [g]
    split_ifs with h1 h2
    · have hlog3 : Real.log (|t| + 2) ≤ 2 := by
        have h1' : |t| + 2 ≤ 3 := by linarith
        have h2' : (3 : ℝ) ≤ Real.exp 2 := by
          have he := Real.exp_one_gt_d9
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        exact (Real.log_le_iff_le_exp (by linarith [abs_nonneg t])).mpr (h1'.trans h2')
      calc ‖boxcarKernel η s‖ * ‖-logDeriv riemannZeta s‖ / ‖s‖
          ≤ 1 * (16 + Real.log (|t| + 2)) / 1 :=
            div_le_div₀ (by linarith) (mul_le_mul hker1 hld (norm_nonneg _) zero_le_one)
              zero_lt_one h1s
        _ ≤ 18 := by linarith
    · push Not at h1
      have hlogA : Real.log (|t| + 2) ≤ 1 + u := by
        have hle : |t| + 2 ≤ Real.exp 1 * A := by
          have he := Real.exp_one_gt_d9; nlinarith
        calc Real.log (|t| + 2) ≤ Real.log (Real.exp 1 * A) :=
              Real.log_le_log (by linarith) hle
          _ = 1 + u := by rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
      calc ‖boxcarKernel η s‖ * ‖-logDeriv riemannZeta s‖ / ‖s‖
          ≤ 1 * (16 + Real.log (|t| + 2)) / |t| :=
            div_le_div₀ (by linarith) (mul_le_mul hker1 hld (norm_nonneg _) zero_le_one)
              (by linarith) hts
        _ ≤ (17 + u) / |t| := by gcongr; linarith
    · push Not at h1 h2
      have hker_dec : ‖boxcarKernel η s‖ ≤ A ^ 3 / |t| ^ 3 := by
        have hk := norm_boxcarKernel_le_div hη0 hs0
        have hexp1 : Real.exp (η * s.re) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hs_re]; linarith)
        calc ‖boxcarKernel η s‖ ≤ ((Real.exp (η * s.re) + 1) / (η * ‖s‖)) ^ 3 := hk
          _ ≤ ((1 + 1) / (η * |t|)) ^ 3 := by
              refine pow_le_pow_left₀ (by positivity) ?_ 3
              exact div_le_div₀ (by norm_num) (by linarith) (by positivity)
                (mul_le_mul_of_nonneg_left hts hη0.le)
          _ = A ^ 3 / |t| ^ 3 := by
              simp only [A]; field_simp [hη0.ne', (by linarith : |t| ≠ 0)]; ring
      have hlog_big : Real.log (|t| + 2) ≤ 1 + u + |t| / A := by
        have h2t : |t| + 2 ≤ Real.exp 1 * |t| := by
          have he := Real.exp_one_gt_d9; nlinarith
        have hlt : Real.log (|t| / A) ≤ |t| / A := by
          have := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < |t| / A)
          linarith
        calc Real.log (|t| + 2) ≤ Real.log (Real.exp 1 * |t|) :=
              Real.log_le_log (by linarith) h2t
          _ = 1 + Real.log |t| := by
              rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
          _ = 1 + u + Real.log (|t| / A) := by
              rw [Real.log_div (by linarith) (by linarith)]; ring
          _ ≤ 1 + u + |t| / A := by linarith
      calc ‖boxcarKernel η s‖ * ‖-logDeriv riemannZeta s‖ / ‖s‖
          ≤ (A ^ 3 / |t| ^ 3) * (16 + (1 + u + |t| / A)) / |t| :=
            div_le_div₀ (by positivity)
              (mul_le_mul hker_dec (by linarith) (norm_nonneg _) (by positivity))
              (by linarith) hts
        _ = (17 + u) * A ^ 3 / |t| ^ 4 + A ^ 2 / |t| ^ 3 := by
            field_simp [show |t| ≠ 0 by linarith, show A ≠ 0 by linarith]; ring
  -- Integrate `g` on `[-R, R]` for any `R ≥ A` and send `R → ∞`!
  have hbd_int : ∀ R : ℝ, A ≤ R →
      ‖∫ t in (-R)..R, (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))‖ ≤
      2 * x⁻¹ * (18 + (17 + u) * u + (17 + u) / 3 + 1 / 2) := by
    intro R hR
    set hF : ℝ → ℂ := fun t ↦
      (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))
    have hFi : Integrable hF := integrable_explicit_left_line hx hη0
    have hsplit_piece : ∀ {c d : ℝ} (hcd : c ≤ d) {M : ℝ → ℝ},
        IntervalIntegrable M volume c d →
        (∀ t ∈ Icc c d, ‖hF t‖ ≤ M t) →
        ‖∫ t in c..d, hF t‖ ≤ ∫ t in c..d, M t := by
      intro c d hcd M hMi hle
      calc ‖∫ t in c..d, hF t‖
          ≤ ∫ t in c..d, ‖hF t‖ := intervalIntegral.norm_integral_le_integral_norm hcd
        _ ≤ ∫ t in c..d, M t :=
            intervalIntegral.integral_mono_on hcd (hFi.intervalIntegrable.norm) hMi hle
    have h1 : ‖∫ t in (-1 : ℝ)..1, hF t‖ ≤ 2 * x⁻¹ * 18 := by
      have hle : ∀ t ∈ Icc (-1 : ℝ) 1, ‖hF t‖ ≤ x⁻¹ * 18 := fun t ht ↦ by
        have h := hpt_bd t
        have habs : |t| ≤ 1 := abs_le.mpr ht
        simp only [g, habs, ↓reduceIte] at h
        exact h
      calc ‖∫ t in (-1 : ℝ)..1, hF t‖
          ≤ ∫ _t in (-1 : ℝ)..1, x⁻¹ * 18 :=
            hsplit_piece (by norm_num) intervalIntegrable_const hle
        _ = 2 * x⁻¹ * 18 := by rw [intervalIntegral.integral_const]; simp; ring
    have hpt_bd_sym : ∀ (sign : ℝ), |sign| = 1 → ∀ t : ℝ, ‖hF (sign * t)‖ ≤ x⁻¹ * g t := by
      intro sign hsign t
      have h : ‖hF (sign * t)‖ ≤ x⁻¹ * g (sign * t) := hpt_bd (sign * t)
      have habs : |sign * t| = |t| := by rw [abs_mul, hsign, one_mul]
      have hgeq : g (sign * t) = g t := by simp only [g, habs]
      rwa [hgeq] at h
    have h2_any : ∀ (G : ℝ → ℂ), Integrable G → (∀ t : ℝ, ‖G t‖ ≤ x⁻¹ * g t) →
        ‖∫ t in (1 : ℝ)..A, G t‖ ≤ x⁻¹ * ((17 + u) * u) := by
      intro G hGi hGbd
      have hle : ∀ t ∈ Icc (1 : ℝ) A, ‖G t‖ ≤ x⁻¹ * (17 + u) * t⁻¹ := fun t ht ↦ by
        have hpos : 0 < t := by linarith [ht.1]
        have habs : |t| = t := abs_of_pos hpos
        by_cases ht1 : t = 1
        · subst ht1
          have := hGbd 1
          simp only [g, abs_one, le_refl, ↓reduceIte] at this
          have h17 : 18 ≤ 17 + u := by
            have : 1 ≤ u := by
              have he : Real.exp 1 ≤ A := by have := Real.exp_one_lt_d9; linarith
              exact (Real.le_log_iff_exp_le (by linarith)).mpr he
            linarith
          calc ‖G 1‖ ≤ x⁻¹ * 18 := this
            _ ≤ x⁻¹ * (17 + u) * (1 : ℝ)⁻¹ := by simp only [inv_one, mul_one]; gcongr
        · have hgt1 : ¬ (|t| ≤ 1) := by
            rw [habs]; push Not; exact lt_of_le_of_ne ht.1 (Ne.symm ht1)
          have hleA : |t| ≤ A := by rw [habs]; exact ht.2
          have h := hGbd t
          simp only [g, hgt1, hleA, ↓reduceIte] at h
          rw [habs] at h
          simpa only [div_eq_mul_inv, mul_assoc] using h
      have hint : IntervalIntegrable (fun t : ℝ ↦ x⁻¹ * (17 + u) * t⁻¹) volume 1 A :=
        (intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; simp only [id_eq]; linarith [ht.1])
          continuousOn_id).const_mul _
      calc ‖∫ t in (1 : ℝ)..A, G t‖
          ≤ ∫ t in (1 : ℝ)..A, ‖G t‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (1 : ℝ)..A, x⁻¹ * (17 + u) * t⁻¹ :=
            intervalIntegral.integral_mono_on (by linarith) hGi.intervalIntegrable.norm hint hle
        _ = x⁻¹ * (17 + u) * ∫ t in (1 : ℝ)..A, t⁻¹ := intervalIntegral.integral_const_mul _ _
        _ = x⁻¹ * ((17 + u) * u) := by
            rw [integral_inv_of_pos zero_lt_one (by linarith), div_one]; ring
    have h3_any : ∀ (G : ℝ → ℂ), Integrable G → (∀ t : ℝ, ‖G t‖ ≤ x⁻¹ * g t) →
        ‖∫ t in A..R, G t‖ ≤ x⁻¹ * ((17 + u) / 3 + 1 / 2) := by
      intro G hGi hGbd
      let M3 : ℝ → ℝ := fun t ↦ x⁻¹ * ((17 + u) * A ^ 3 * t ^ (-(4 : ℝ)) + A ^ 2 * t ^ (-(3 : ℝ)))
      have hle : ∀ t ∈ Icc A R, ‖G t‖ ≤ M3 t := fun t ht ↦ by
        have hpos : 0 < t := by linarith [ht.1]
        have habs : |t| = t := abs_of_pos hpos
        have hpow4 : t ^ (-(4 : ℝ)) = (t ^ 4)⁻¹ := by
          rw [Real.rpow_neg hpos.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        have hpow3 : t ^ (-(3 : ℝ)) = (t ^ 3)⁻¹ := by
          rw [Real.rpow_neg hpos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        by_cases htA : t = A
        · subst htA
          have h := hGbd A
          have hA_abs : |A| = A := abs_of_pos (by linarith)
          have hgt1 : ¬ (|A| ≤ 1) := by rw [hA_abs]; linarith
          have hleA : |A| ≤ A := by rw [hA_abs]
          simp only [g, hgt1, hleA, ↓reduceIte] at h
          rw [hA_abs] at h
          refine h.trans ?_
          simp only [M3, hpow4, hpow3]
          have hleA' : (17 + u) / A ≤ (17 + u) * A ^ 3 * (A ^ 4)⁻¹ + A ^ 2 * (A ^ 3)⁻¹ := by
            have h1 : (17 + u) * A ^ 3 * (A ^ 4)⁻¹ = (17 + u) / A := by
              field_simp [show A ≠ 0 by linarith]
            rw [h1]; linarith [show 0 ≤ A ^ 2 * (A ^ 3)⁻¹ by positivity]
          exact mul_le_mul_of_nonneg_left hleA' (by positivity)
        · have hgt1 : ¬ (|t| ≤ 1) := by rw [habs]; linarith [ht.1]
          have hgtA : ¬ (|t| ≤ A) := by
            rw [habs]; push Not; exact lt_of_le_of_ne ht.1 (Ne.symm htA)
          have h := hGbd t
          simp only [g, hgt1, hgtA, ↓reduceIte] at h
          rw [habs] at h
          simpa only [M3, hpow4, hpow3, div_eq_mul_inv] using h
      have hc : ContinuousOn M3 (uIcc A R) := by
        intro t ht
        rw [uIcc_of_le hR] at ht
        have hne : t ≠ 0 := by linarith [ht.1]
        exact (continuousAt_const.mul ((continuousAt_const.mul
          (Real.continuousAt_rpow_const t _ (Or.inl hne))).add (continuousAt_const.mul
          (Real.continuousAt_rpow_const t _ (Or.inl hne))))).continuousWithinAt
      have hG : ∀ t ∈ uIcc A R,
          HasDerivAt (fun y : ℝ ↦ x⁻¹ * (-((17 + u) * A ^ 3 / 3) * y ^ (-(3 : ℝ)) -
            (A ^ 2 / 2) * y ^ (-(2 : ℝ)))) (M3 t) t := by
        intro t ht
        rw [uIcc_of_le hR] at ht
        have hne : t ≠ 0 := by linarith [ht.1]
        have d1 := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ)) (Or.inl hne)).const_mul
          (-((17 + u) * A ^ 3 / 3))
        have d2 := (Real.hasDerivAt_rpow_const (p := -(2 : ℝ)) (Or.inl hne)).const_mul (A ^ 2 / 2)
        have d3 := (d1.fun_sub d2).const_mul x⁻¹
        refine d3.congr_deriv ?_
        simp only [M3]
        rw [show -(3 : ℝ) - 1 = -(4 : ℝ) by norm_num, show -(2 : ℝ) - 1 = -(3 : ℝ) by norm_num]
        ring
      calc ‖∫ t in A..R, G t‖
          ≤ ∫ t in A..R, ‖G t‖ := intervalIntegral.norm_integral_le_integral_norm hR
        _ ≤ ∫ t in A..R, M3 t :=
            intervalIntegral.integral_mono_on hR
              hGi.intervalIntegrable.norm hc.intervalIntegrable hle
        _ = x⁻¹ * (-((17 + u) * A ^ 3 / 3) * R ^ (-(3 : ℝ)) - (A ^ 2 / 2) * R ^ (-(2 : ℝ))) -
            x⁻¹ * (-((17 + u) * A ^ 3 / 3) * A ^ (-(3 : ℝ)) - (A ^ 2 / 2) * A ^ (-(2 : ℝ))) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hG hc.intervalIntegrable
        _ ≤ x⁻¹ * (((17 + u) * A ^ 3 / 3) * A ^ (-(3 : ℝ)) + (A ^ 2 / 2) * A ^ (-(2 : ℝ))) := by
            have hRpos : 0 < R := by linarith
            have h1' : 0 ≤ ((17 + u) * A ^ 3 / 3) * R ^ (-(3 : ℝ)) := by positivity
            have h2' : 0 ≤ (A ^ 2 / 2) * R ^ (-(2 : ℝ)) := by positivity
            have hx_nn : 0 ≤ x⁻¹ := by positivity
            nlinarith
        _ = x⁻¹ * ((17 + u) / 3 + 1 / 2) := by
            have hApos : 0 < A := by linarith
            rw [Real.rpow_neg hApos.le, Real.rpow_neg hApos.le,
              show (3 : ℝ) = (3 : ℕ) by norm_num, show (2 : ℝ) = (2 : ℕ) by norm_num,
              Real.rpow_natCast, Real.rpow_natCast]
            field_simp [hApos.ne']
    have hFneg_int : Integrable (fun t : ℝ ↦ hF (-t)) := hFi.comp_neg
    have hFneg_bd : ∀ t : ℝ, ‖hF (-t)‖ ≤ x⁻¹ * g t := fun t ↦ by
      simpa using hpt_bd_sym (-1) (by norm_num) t
    have h2 : ‖∫ t in (1 : ℝ)..A, hF t‖ ≤ x⁻¹ * ((17 + u) * u) := h2_any hF hFi hpt_bd
    have h2' : ‖∫ t in (-A)..(-1 : ℝ), hF t‖ ≤ x⁻¹ * ((17 + u) * u) := by
      have heq := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := A) (f := hF)
      rw [← heq]
      exact h2_any (fun t ↦ hF (-t)) hFneg_int hFneg_bd
    have h3 : ‖∫ t in A..R, hF t‖ ≤ x⁻¹ * ((17 + u) / 3 + 1 / 2) := h3_any hF hFi hpt_bd
    have h3' : ‖∫ t in (-R)..(-A), hF t‖ ≤ x⁻¹ * ((17 + u) / 3 + 1 / 2) := by
      have heq := intervalIntegral.integral_comp_neg (a := A) (b := R) (f := hF)
      rw [← heq]
      exact h3_any (fun t ↦ hF (-t)) hFneg_int hFneg_bd
    have hsum_int : ∫ t in (-R)..R, hF t =
        (∫ t in (-R)..(-A), hF t) + (∫ t in (-A)..(-1 : ℝ), hF t) +
        (∫ t in (-1 : ℝ)..1, hF t) + (∫ t in (1 : ℝ)..A, hF t) + (∫ t in A..R, hF t) := by
      have hi : ∀ c d : ℝ, IntervalIntegrable hF volume c d := fun _ _ ↦ hFi.intervalIntegrable
      rw [intervalIntegral.integral_add_adjacent_intervals (hi (-R) (-A)) (hi (-A) (-1)),
        intervalIntegral.integral_add_adjacent_intervals (hi (-R) (-1)) (hi (-1) 1),
        intervalIntegral.integral_add_adjacent_intervals (hi (-R) 1) (hi 1 A),
        intervalIntegral.integral_add_adjacent_intervals (hi (-R) A) (hi A R)]
    rw [hsum_int]
    calc ‖(∫ t in (-R)..(-A), hF t) + (∫ t in (-A)..(-1 : ℝ), hF t) +
            (∫ t in (-1 : ℝ)..1, hF t) + (∫ t in (1 : ℝ)..A, hF t) + (∫ t in A..R, hF t)‖
        ≤ ‖∫ t in (-R)..(-A), hF t‖ + ‖∫ t in (-A)..(-1 : ℝ), hF t‖ +
            ‖∫ t in (-1 : ℝ)..1, hF t‖ + ‖∫ t in (1 : ℝ)..A, hF t‖ + ‖∫ t in A..R, hF t‖ := by
          refine (norm_add_le _ _).trans ?_; gcongr
          refine (norm_add_le _ _).trans ?_; gcongr
          refine (norm_add_le _ _).trans ?_; gcongr
          exact norm_add_le _ _
      _ ≤ 2 * x⁻¹ * (18 + (17 + u) * u + (17 + u) / 3 + 1 / 2) := by linarith
  have hlim : Tendsto (fun R : ℝ ↦
      ‖∫ t in (-R)..R, (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))‖) atTop
      (𝓝 ‖∫ t : ℝ, (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))‖) :=
    (intervalIntegral_tendsto_integral (integrable_explicit_left_line hx hη0)
      tendsto_neg_atTop_atBot tendsto_id).norm
  have hfull : ‖∫ t : ℝ, (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))‖ ≤
      2 * x⁻¹ * (18 + (17 + u) * u + (17 + u) / 3 + 1 / 2) :=
    le_of_tendsto hlim (by filter_upwards [eventually_ge_atTop A] with R hR; exact hbd_int R hR)
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hquad : (18 + (17 + u) * u + (17 + u) / 3 + 1 / 2) ≤ 30 * (u + 2) ^ 2 * 3 := by
    nlinarith [sq_nonneg u]
  calc (2 * Real.pi)⁻¹ *
        ‖∫ t : ℝ, (x : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I) *
          boxcarKernel η ((-1 : ℂ) + (t : ℂ) * I) *
          (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I))‖
      ≤ (2 * Real.pi)⁻¹ * (2 * x⁻¹ * (18 + (17 + u) * u + (17 + u) / 3 + 1 / 2)) := by gcongr
    _ = (18 + (17 + u) * u + (17 + u) / 3 + 1 / 2) / (Real.pi * x) := by
        field_simp [Real.pi_ne_zero, hx0.ne']
    _ ≤ (30 * (u + 2) ^ 2 * 3) / (3 * x) :=
        div_le_div₀ (by positivity) hquad (by positivity) (mul_le_mul_of_nonneg_right hpi3 hx0.le)
    _ = 30 * (u + 2) ^ 2 / x := by ring

public section

/-- Unconditional smoothed explicit upper bound for Chebyshev's `ψ(x) / x` valid for all
`x ≥ exp 10` and `0 < η ≤ 1 / 50`. -/
theorem explicit_formula_psi_upper {x η : ℝ} (hx : Real.exp 10 ≤ x)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 50) :
    Chebyshev.psi x / x ≤
      ((Real.exp η - 1) / η) ^ 3 +
      (∑' i : ZetaZeroIdx,
        ‖(x : ℂ) ^ (zetaZeroVal i - 1) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖) +
      12 / x + 30 * (Real.log (2 / η) + 2) ^ 2 / x ^ 2 := by
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hx0 : 0 < x := by linarith
  let F : ℂ → ℂ := fun s ↦ (x : ℂ) ^ s / s * boxcarKernel η s * (-logDeriv riemannZeta s)
  obtain ⟨C, hC_pos, hhoriz⟩ := exists_horizontal_neg_logDeriv_riemannZeta_bound
  have hex : ∀ k : ℕ, ∃ T' ∈ Icc ((k : ℝ) + 10) ((k : ℝ) + 11),
      (∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T') ∧
      ∀ σ ∈ Icc (-1 : ℝ) 2,
        ‖-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ C * (Real.log T') ^ 2 := by
    intro k
    simpa [add_assoc, show (10 : ℝ) + 1 = 11 by norm_num] using
      hhoriz ((k : ℝ) + 10) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  choose Tseq hT_mem hT_avoid hT_bd using hex
  have hT_ge10 : ∀ k : ℕ, 10 ≤ Tseq k := fun k ↦ by
    linarith [(hT_mem k).1, Nat.cast_nonneg (α := ℝ) k]
  have hT_tendsto : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hT_mem k).1)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hhoriz_lim : ∀ sign : ℝ, sign = 1 ∨ sign = -1 → Tendsto (fun k : ℕ ↦
      ∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((sign * Tseq k : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro sign hsign
    set B : ℝ := 3 * x ^ 2 * ((Real.exp (2 * η) + 1) / η) ^ 3 * C
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ B / (Tseq k) ^ 2) ?_ ?_
    · refine Filter.Eventually.of_forall fun k ↦ ?_
      have hTk : 10 ≤ Tseq k := hT_ge10 k
      have habs_sign : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
      have hbd : ∀ σ ∈ uIoc (-1 : ℝ) 2,
          ‖F ((σ : ℂ) + ((sign * Tseq k : ℝ) : ℂ) * I)‖ ≤
            x ^ 2 * ((Real.exp (2 * η) + 1) / η) ^ 3 * C / (Tseq k) ^ 2 := by
        intro σ hσ
        rw [uIoc_of_le (by norm_num)] at hσ
        set s : ℂ := (σ : ℂ) + ((sign * Tseq k : ℝ) : ℂ) * I
        have hs_im : |s.im| = Tseq k := by
          simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add, abs_mul, habs_sign, one_mul,
            abs_of_pos (by linarith : 0 < Tseq k)]
        have hs0 : s ≠ 0 := by intro h; rw [h, zero_im, abs_zero] at hs_im; linarith
        have hs_re : s.re = σ := by simp [s]
        have hs_ge : Tseq k ≤ ‖s‖ := by rw [← hs_im]; exact Complex.abs_im_le_norm s
        have hx_le : x ^ σ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hσ.2
        have hker := norm_boxcarKernel_le_div hη0 hs0
        rw [hs_re] at hker
        have hexp_le : Real.exp (η * σ) ≤ Real.exp (2 * η) :=
          Real.exp_le_exp.mpr (by nlinarith [hσ.2])
        have hld : ‖-logDeriv riemannZeta s‖ ≤ C * (Real.log (Tseq k)) ^ 2 := by
          rcases hsign with rfl | rfl
          · simpa [s] using hT_bd k σ ⟨hσ.1.le, hσ.2⟩
          · have hconj_eq : s = conj ((σ : ℂ) + (Tseq k : ℂ) * I) := by
              apply Complex.ext <;> simp [s]
            have htop_ne1 : (σ : ℂ) + (Tseq k : ℂ) * I ≠ 1 := by
              intro h; have := congrArg Complex.im h; simp at this; linarith
            rw [hconj_eq, norm_neg_logDeriv_riemannZeta_conj htop_ne1]
            exact hT_bd k σ ⟨hσ.1.le, hσ.2⟩
        have hlog_le : (Real.log (Tseq k)) ^ 2 ≤ (Tseq k) ^ 2 := by
          have h1 : 0 ≤ Real.log (Tseq k) := Real.log_nonneg (by linarith)
          have h2 : Real.log (Tseq k) ≤ Tseq k := by
            have := Real.log_le_sub_one_of_pos (by linarith : 0 < Tseq k); linarith
          nlinarith
        rw [norm_mul, norm_mul, norm_div, norm_cpow_ofReal_pos hx0, hs_re]
        rw [Real.rpow_two] at hx_le
        calc x ^ σ / ‖s‖ * ‖boxcarKernel η s‖ * ‖-logDeriv riemannZeta s‖
            ≤ x ^ 2 / Tseq k * ((Real.exp (2 * η) + 1) / (η * Tseq k)) ^ 3 *
                (C * (Tseq k) ^ 2) := by
              refine mul_le_mul (mul_le_mul
                (div_le_div₀ (by positivity) hx_le (by linarith) hs_ge)
                (hker.trans (pow_le_pow_left₀ (by positivity)
                  (div_le_div₀ (by positivity) (by linarith) (by positivity)
                    (mul_le_mul_of_nonneg_left hs_ge hη0.le)) 3))
                (norm_nonneg _) (by positivity))
                (hld.trans (mul_le_mul_of_nonneg_left hlog_le hC_pos.le))
                (norm_nonneg _) (by positivity)
          _ = x ^ 2 * ((Real.exp (2 * η) + 1) / η) ^ 3 * C / (Tseq k) ^ 2 := by
              field_simp [show Tseq k ≠ 0 by linarith, hη0.ne']
      calc ‖∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((sign * Tseq k : ℝ) : ℂ) * I)‖
          ≤ (x ^ 2 * ((Real.exp (2 * η) + 1) / η) ^ 3 * C / (Tseq k) ^ 2) * |(2 : ℝ) - (-1)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = B / (Tseq k) ^ 2 := by norm_num [B]; ring
    · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hT_tendsto)
  have hhoriz_lim_top : Tendsto (fun k : ℕ ↦
      ∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (Tseq k : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz_lim 1 (Or.inl rfl)
  have hhoriz_lim_bot : Tendsto (fun k : ℕ ↦
      ∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (-(Tseq k) : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz_lim (-1) (Or.inr rfl)
  have hright_lim := intervalIntegral_tendsto_integral (integrable_explicit_right_line hx1 hη0)
    (tendsto_neg_atTop_atBot.comp hT_tendsto) hT_tendsto
  have hleft_lim := intervalIntegral_tendsto_integral (integrable_explicit_left_line hx1 hη0)
    (tendsto_neg_atTop_atBot.comp hT_tendsto) hT_tendsto
  have hzero_lim := tendsto_sum_explicit_zeros hx1 hη0 hT_tendsto
  have hlhs_lim : Tendsto (fun k : ℕ ↦
      (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (-(Tseq k) : ℂ) * I)) -
      (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (Tseq k : ℂ) * I)) +
      I • (∫ y in (-(Tseq k))..(Tseq k), F ((2 : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (-(Tseq k))..(Tseq k), F ((-1 : ℂ) + (y : ℂ) * I))) atTop
      (𝓝 (I • (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)))) := by
    have h := ((hhoriz_lim_bot.sub hhoriz_lim_top).add (hright_lim.const_smul I)).sub
      (hleft_lim.const_smul I)
    simp only [sub_self, zero_add] at h
    exact h
  have hrhs_lim : Tendsto (fun k : ℕ ↦
      (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (-(Tseq k) : ℂ) * I)) -
      (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (Tseq k : ℂ) * I)) +
      I • (∫ y in (-(Tseq k))..(Tseq k), F ((2 : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (-(Tseq k))..(Tseq k), F ((-1 : ℂ) + (y : ℂ) * I))) atTop
      (𝓝 (2 * (Real.pi : ℂ) * I * (
        (x : ℂ) * boxcarKernel η 1 + (-logDeriv riemannZeta 0) -
        ∑' i : ZetaZeroIdx,
          (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)))) := by
    have h1 : Tendsto (fun k : ℕ ↦
        2 * (Real.pi : ℂ) * I * (
          (x : ℂ) * boxcarKernel η 1 + (-logDeriv riemannZeta 0) -
          ∑ i ∈ (finite_zetaZeroIdx_im_mem_Icc (-(Tseq k)) (Tseq k)).toFinset,
            (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i))) atTop
        (𝓝 (2 * (Real.pi : ℂ) * I * (
          (x : ℂ) * boxcarKernel η 1 + (-logDeriv riemannZeta 0) -
          ∑' i : ZetaZeroIdx,
            (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)))) :=
      ((tendsto_const_nhds.sub hzero_lim).const_mul _)
    exact h1.congr fun k ↦ (rect_explicit_formula hx1 hη0 (hT_ge10 k) (hT_avoid k)).symm
  have hfull_eq := tendsto_nhds_unique hlhs_lim hrhs_lim
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hdiv_eq : (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I)) =
      (x : ℂ) * boxcarKernel η 1 + (-logDeriv riemannZeta 0) -
        (∑' i : ZetaZeroIdx,
          (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)) +
        (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) := by
    simp only [smul_eq_mul] at hfull_eq
    have hcancel : (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) =
        2 * (Real.pi : ℂ) * (
          (x : ℂ) * boxcarKernel η 1 + (-logDeriv riemannZeta 0) -
          ∑' i : ZetaZeroIdx,
            (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination hfull_eq
    have hmul := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ))⁻¹ * z) hcancel
    simp only [mul_sub, inv_mul_cancel_left₀ h2pi_ne] at hmul
    linear_combination hmul
  rw [← tsum_perronWeight3_eq_vertical_integral hx1 hη0] at hdiv_eq
  have hre_eq := congrArg Complex.re hdiv_eq
  simp only [Complex.ofReal_re, add_re, sub_re] at hre_eq
  have hmain_re : ((x : ℂ) * boxcarKernel η 1).re = x * ((Real.exp η - 1) / η) ^ 3 := by
    rw [boxcarKernel_one, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hzero_re :
      -(∑' i : ZetaZeroIdx,
        (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)).re ≤
      ∑' i : ZetaZeroIdx,
        ‖(x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖ := by
    calc -(∑' i : ZetaZeroIdx,
            (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)).re
        ≤ |(∑' i : ZetaZeroIdx,
            (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)).re| :=
          neg_le_abs _
      _ ≤ ‖∑' i : ZetaZeroIdx,
            (x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑' i : ZetaZeroIdx,
            ‖(x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖ :=
          norm_tsum_le_tsum_norm (summable_explicit_zero_term hx1 hη0).norm
  have hpole0_re : (-logDeriv riemannZeta 0).re ≤ 12 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans norm_neg_logDeriv_riemannZeta_zero_le)
  have hleft_re : ((2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)).re ≤
      30 * (Real.log (2 / η) + 2) ^ 2 / x :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (norm_left_line_integral_le hx1 hη0 hη1))
  have hpsi_le : Chebyshev.psi x ≤
      x * ((Real.exp η - 1) / η) ^ 3 +
      (∑' i : ZetaZeroIdx,
        ‖(x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖) +
      12 + 30 * (Real.log (2 / η) + 2) ^ 2 / x := by
    have h1 := psi_le_tsum_perronWeight3 hx1 hη0
    linarith [hre_eq, hmain_re, hzero_re, hpole0_re, hleft_re]
  have hdiv_tsum : (∑' i : ZetaZeroIdx,
        ‖(x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖) / x =
      ∑' i : ZetaZeroIdx,
        ‖(x : ℂ) ^ (zetaZeroVal i - 1) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖ := by
    rw [div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    rw [norm_mul, norm_div, norm_mul, norm_div,
      norm_cpow_ofReal_pos hx0, norm_cpow_ofReal_pos hx0, sub_re, one_re,
      Real.rpow_sub hx0, Real.rpow_one]
    ring
  calc Chebyshev.psi x / x
      ≤ (x * ((Real.exp η - 1) / η) ^ 3 +
          (∑' i : ZetaZeroIdx,
            ‖(x : ℂ) ^ (zetaZeroVal i) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖) +
          12 + 30 * (Real.log (2 / η) + 2) ^ 2 / x) / x :=
        div_le_div_of_nonneg_right hpsi_le hx0.le
    _ = ((Real.exp η - 1) / η) ^ 3 +
          (∑' i : ZetaZeroIdx,
            ‖(x : ℂ) ^ (zetaZeroVal i - 1) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖) +
          12 / x + 30 * (Real.log (2 / η) + 2) ^ 2 / x ^ 2 := by
        rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hx0.ne', hdiv_tsum, div_div, ← sq x]

end

end Complex

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Left Half-Plane Estimates and Zero Orders of `riemannZeta`

This module proves nonvanishing and trivial-zero classification for `riemannZeta` in the left
half-plane `Re s ≤ 0`, meromorphic orders at `1`, trivial zeros, and nontrivial zeros, the
logarithmic-derivative residue identity, the `O(log(‖z‖ + 4))` bound for `-logDeriv riemannZeta`
on half-integer left lines and away from the real axis, and integrability of
`(1 + Real.log (1 + |t|)) / (1 + t ^ 2)`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ArithmeticFunction

namespace PaperLib.LSeries

/-- Nonvanishing of `riemannZeta` on `-2 < Re s ≤ 0`. -/
theorem zeta_ne_zero_of_neg_two_lt_re_le_zero {s : ℂ}
    (hlo : (-2 : ℝ) < s.re) (hhi : s.re ≤ 0) : riemannZeta s ≠ 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [riemannZeta_zero]; norm_num
  have h1s_re : 1 ≤ (1 - s).re := by simp only [sub_re, one_re]; linarith
  have h1s_ne0 : 1 - s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [sub_re, one_re, zero_re] at this; linarith
  have hΛ1s : completedRiemannZeta (1 - s) ≠ 0 := fun h0 ↦ by
    have hdef := riemannZeta_def_of_ne_zero h1s_ne0
    rw [h0, zero_div] at hdef
    exact riemannZeta_ne_zero_of_one_le_re h1s_re hdef
  have hΛs : completedRiemannZeta s ≠ 0 := by rwa [completedRiemannZeta_one_sub] at hΛ1s
  have hΓs : Complex.Gammaℝ s ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero fun m hm ↦ ?_)
    · rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    · have hre := congrArg Complex.re hm
      simp only [div_ofNat_re, neg_re, natCast_re] at hre
      have hm_eq : m = 0 := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · rfl
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
          linarith
      subst hm_eq
      simp only [Nat.cast_zero, neg_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at hm
      exact hs0 hm
  rw [riemannZeta_def_of_ne_zero hs0]
  exact div_ne_zero hΛs hΓs

/-- Zero classification of `riemannZeta` on `Re s ≤ 0`: zeros are exactly `-2(k + 1)` (`k : ℕ`). -/
theorem zeta_eq_zero_iff_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ k : ℕ, s = -(2 * ((k + 1 : ℕ) : ℂ)) := by
  constructor
  · intro hζ
    have hre2 : s.re ≤ -2 := by
      by_contra hlt; push Not at hlt
      exact zeta_ne_zero_of_neg_two_lt_re_le_zero hlt hs hζ
    set w : ℂ := 1 - s
    have hw_re : 3 ≤ w.re := by simp only [w, sub_re, one_re]; linarith
    have hfe := riemannZeta_one_sub
      (fun n h ↦ by
        have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun h ↦ by have := congrArg Complex.re h; simp only [one_re] at this; linarith)
    rw [show 1 - w = s by simp [w]] at hfe; rw [hfe] at hζ
    have hpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) = 0 := by
      by_contra hnz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow)
        (Complex.Gamma_ne_zero_of_re_pos (by linarith))) hnz)
        (riemannZeta_ne_zero_of_one_le_re (by linarith)) hζ
    obtain ⟨m, hm⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hw_eq : w = 2 * (m : ℂ) + 1 :=
      mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by linear_combination 2 * hm)
    have hm_re : 3 ≤ 2 * (m : ℝ) + 1 := by
      have := congrArg Complex.re hw_eq
      simp only [add_re, mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im, mul_zero, sub_zero,
        one_re] at this; linarith
    lift (m - 1) to ℕ using (by exact_mod_cast (by linarith : (0 : ℝ) ≤ (m : ℝ) - 1)) with k hk
    refine ⟨k, ?_⟩
    have hm_coe : (m : ℂ) = (k : ℂ) + 1 := by exact_mod_cast (by omega : m = (k : ℤ) + 1)
    rw [show s = 1 - w by simp [w], hw_eq, hm_coe]; push_cast; ring
  · rintro ⟨k, rfl⟩
    simpa [Nat.cast_add, Nat.cast_one] using riemannZeta_neg_two_mul_nat_add_one k

/-- Residue of `h * (-logDeriv f)` at a point `z₀` where `h` is analytic and `f` has
meromorphic order `n`. -/
theorem residue_mul_neg_logDeriv {f h : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (hn : meromorphicOrderAt f z₀ = (n : WithTop ℤ))
    (hh : AnalyticAt ℂ h z₀) :
    TauCeti.Contour.residue (fun z ↦ h z * (-logDeriv f z)) z₀ = -(n : ℂ) * h z₀ := by
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart hf hn
  have hlogg : AnalyticAt ℂ (logDeriv g) z₀ := AnalyticAt.logDeriv hg_an hg_ne
  have hmero_ld : MeromorphicAt (logDeriv f) z₀ :=
    (((analyticAt_const (v := (n : ℂ))).meromorphicAt.mul
      (TauCeti.Contour.meromorphicAt_sub_inv z₀)).add hlogg.meromorphicAt).congr hgerm.symm
  have hmero : MeromorphicAt (fun z ↦ h z * (-logDeriv f z)) z₀ :=
    hh.meromorphicAt.mul hmero_ld.neg
  have htend : Tendsto (fun z : ℂ ↦ (z - z₀) * (h z * (-logDeriv f z))) (𝓝[≠] z₀)
      (𝓝 (-(n : ℂ) * h z₀)) := by
    have hcont : ContinuousAt
        (fun z : ℂ ↦ -(n : ℂ) * h z - (z - z₀) * h z * logDeriv g z) z₀ :=
      ((continuousAt_const.mul hh.continuousAt).sub
        (((continuousAt_id.sub continuousAt_const).mul hh.continuousAt).mul hlogg.continuousAt))
    have hlim : Tendsto (fun z : ℂ ↦ -(n : ℂ) * h z - (z - z₀) * h z * logDeriv g z) (𝓝[≠] z₀)
        (𝓝 (-(n : ℂ) * h z₀)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz hzne
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    rw [hz]; field_simp [hsub]; ring
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend

private lemma meromorphicOrderAt_eq_zero_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hnez : f z ≠ 0) :
    meromorphicOrderAt f z = (0 : WithTop ℤ) := by
  rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.mpr hnez]; rfl

private lemma analyticAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  have hd : DifferentiableOn ℂ Gammaℝ {z : ℂ | 0 < z.re} := fun z (hz : 0 < z.re) ↦ by
    rw [show Gammaℝ = fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from
      funext Complex.Gammaℝ_def]
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2)) z :=
      ((hasDerivAt_id z).neg.div_const 2).const_cpow
        (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)) |>.differentiableAt
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) z :=
      (Complex.differentiableAt_Gamma (z / 2) fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [div_ofNat_re, neg_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp z ((differentiableAt_id).div_const 2)
    exact (h1.mul h2).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

/-- The meromorphic order of `riemannZeta` at `s = 1` is `-1`. -/
theorem meromorphicOrderAt_riemannZeta_at_one :
    meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)]
      completedRiemannZeta * (fun z : ℂ ↦ (Gammaℝ z)⁻¹) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with z hz
    simp only [Pi.mul_apply, riemannZeta_def_of_ne_zero hz, div_eq_mul_inv]
  have hG1_ne : Gammaℝ (1 : ℂ) ≠ 0 := by rw [Gammaℝ_one]; exact one_ne_zero
  have hGinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (Gammaℝ z)⁻¹) 1 :=
    (analyticAt_Gammaℝ_of_re_pos (by simp)).inv hG1_ne
  rw [meromorphicOrderAt_congr hgerm,
    meromorphicOrderAt_mul (TauCeti.meromorphic_completedRiemannZeta 1) hGinv_an.meromorphicAt,
    TauCeti.meromorphicOrderAt_completedRiemannZeta_one,
    meromorphicOrderAt_eq_zero_of_analyticAt hGinv_an (inv_ne_zero hG1_ne), add_zero]

/-- The meromorphic order of `riemannZeta` at every trivial zero `-(2 * (k + 1))` is `1`. -/
theorem meromorphicOrderAt_riemannZeta_neg_two_mul_nat_add_one (k : ℕ) :
    meromorphicOrderAt riemannZeta (-(2 * ((k + 1 : ℕ) : ℂ))) = (1 : WithTop ℤ) := by
  set s₀ : ℂ := -(2 * ((k + 1 : ℕ) : ℂ))
  set w₀ : ℂ := 1 - s₀
  have hs₀_re : s₀.re ≤ -2 := by dsimp only [s₀]; rw [neg_re, mul_re]; norm_num
  have hw₀_re : 3 ≤ w₀.re := by simp only [w₀, sub_re, one_re]; linarith
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ by have := congrArg Complex.re h; rw [one_re] at this; linarith
  let g : ℂ → ℂ := fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * riemannZeta w
  have h2pi_ne : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hw₀_not_neg : ∀ n : ℕ, w₀ ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg_diff : DifferentiableAt ℂ g w₀ :=
    (((differentiableAt_const 2).mul ((hasDerivAt_id w₀).neg.const_cpow
      (Or.inl h2pi_ne)).differentiableAt).mul (Complex.differentiableAt_Gamma w₀ hw₀_not_neg)).mul
      (differentiableAt_riemannZeta fun h ↦ by
        have := congrArg Complex.re h; rw [one_re] at this; linarith)
  have hg_ne : g w₀ ≠ 0 := by
    have hpow : (2 * (Real.pi : ℂ)) ^ (-w₀) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2pi_ne]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow)
      (Complex.Gamma_ne_zero hw₀_not_neg)) (riemannZeta_ne_zero_of_one_le_re (by linarith))
  have hcos₀ : Complex.cos ((Real.pi : ℂ) * w₀ / 2) = 0 :=
    Complex.cos_eq_zero_iff.mpr ⟨(k : ℤ) + 1, by dsimp only [w₀, s₀]; push_cast; ring⟩
  have hsin₀ : Complex.sin ((Real.pi : ℂ) * w₀ / 2) ≠ 0 := fun h0 ↦ by
    have hsq := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * w₀ / 2)
    rw [h0, hcos₀] at hsq; norm_num at hsq
  have hev : riemannZeta =ᶠ[𝓝 s₀]
      fun z : ℂ ↦ g (1 - z) * Complex.cos ((Real.pi : ℂ) * (1 - z) / 2) := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show s₀.re < -1 by linarith)] with z (hz : z.re < -1)
    have hfe := riemannZeta_one_sub (s := 1 - z)
      (fun n h ↦ by
        have hre := congrArg Complex.re h
        rw [sub_re, one_re, neg_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun h ↦ by have hre := congrArg Complex.re h; rw [sub_re, one_re] at hre; linarith)
    rw [show 1 - (1 - z) = z by ring] at hfe; rw [hfe]; dsimp only [g]; ring
  have hsub_hd : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) s₀ := by
    simpa using (hasDerivAt_id s₀).const_sub (1 : ℂ)
  have hcos_hd : HasDerivAt (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * (1 - z) / 2))
      (Complex.sin ((Real.pi : ℂ) * w₀ / 2) * ((Real.pi : ℂ) / 2)) s₀ := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * (1 - z) / 2)
        (-((Real.pi : ℂ) / 2)) s₀ := by
      convert (hsub_hd.const_mul (Real.pi : ℂ)).div_const 2 using 1; ring
    convert hlin.ccos using 1; rw [show (1 - s₀) = w₀ from rfl]; ring
  have hprod_hd : HasDerivAt (fun z : ℂ ↦ g (1 - z) * Complex.cos ((Real.pi : ℂ) * (1 - z) / 2))
      (g w₀ * (Complex.sin ((Real.pi : ℂ) * w₀ / 2) * ((Real.pi : ℂ) / 2))) s₀ := by
    have h1 := (hg_diff.hasDerivAt.comp s₀ hsub_hd).fun_mul hcos_hd
    dsimp only [Function.comp_def] at h1
    simpa only [show (1 - s₀) = w₀ from rfl, hcos₀, mul_zero, zero_add] using h1
  have hderiv_ζ_ne : deriv riemannZeta s₀ ≠ 0 := by
    rw [hev.deriv_eq, hprod_hd.deriv]
    exact mul_ne_zero hg_ne (mul_ne_zero hsin₀
      (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero))
  have hζ₀ : riemannZeta s₀ = 0 := (zeta_eq_zero_iff_of_re_nonpos (by linarith)).mpr ⟨k, rfl⟩
  have hζ_an : AnalyticAt ℂ riemannZeta s₀ := analyticOn_riemannZeta s₀ hs₀_ne1
  have hord := hζ_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hζ₀ hderiv_ζ_ne
  rw [hζ_an.meromorphicOrderAt_eq, hord]; rfl

/-- The meromorphic order of `riemannZeta` at a nontrivial zero `ρ` equals
`Complex.zetaZeroMult ρ`. -/
theorem meromorphicOrderAt_riemannZeta_zetaZeroSupport (ρ : Complex.ZetaZeroSupport) :
    meromorphicOrderAt riemannZeta (ρ : ℂ) = ((Complex.zetaZeroMult ρ : ℤ) : WithTop ℤ) := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  obtain ⟨h0, h1, _⟩ := Complex.zetaZeroVal_mem_criticalStrip i₀
  rw [Complex.zetaZeroVal_def] at h0 h1
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h0; exact lt_irrefl _ h0
  have hρ1 : (ρ : ℂ) ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at h1; exact lt_irrefl _ h1
  set P : ℂ → ℂ := fun z ↦ z * (z - 1) * Gammaℝ z
  have hP_an : AnalyticAt ℂ P (ρ : ℂ) :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul (analyticAt_Gammaℝ_of_re_pos h0)
  have hP_ne : P (ρ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) (Complex.Gammaℝ_ne_zero_of_re_pos h0)
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hgerm : ξ =ᶠ[𝓝[≠] (ρ : ℂ)] P * riemannZeta := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds ⟨h0, h1⟩)] with z ⟨hz0, hz1⟩
    have hz0' : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz0; exact lt_irrefl _ hz0
    have hz1' : z ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hz1; exact lt_irrefl _ hz1
    have hGz : Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hz0
    simp only [ξ, P, Pi.mul_apply, TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0' hz1',
      riemannZeta_def_of_ne_zero hz0']
    field_simp [hGz]
  have hξ_ord_eq : meromorphicOrderAt ξ (ρ : ℂ) = meromorphicOrderAt riemannZeta (ρ : ℂ) := by
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hP_an.meromorphicAt (TauCeti.meromorphic_riemannZeta (ρ : ℂ)),
      meromorphicOrderAt_eq_zero_of_analyticAt hP_an hP_ne, zero_add]
  have hdiv : ((Complex.zetaZeroMult ρ : ℤ) : WithTop ℤ) =
      (MeromorphicOn.divisor ξ Set.univ (ρ : ℂ) : WithTop ℤ) := by
    rw [Complex.intCast_zetaZeroMult ρ]
  have han_on : AnalyticOnNhd ℂ ξ Set.univ := fun z _ ↦
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have hdiv_apply := han_on.meromorphicOn.divisor_apply (Set.mem_univ (ρ : ℂ))
  have hne_top : meromorphicOrderAt ξ (ρ : ℂ) ≠ ⊤ := fun htop ↦ by
    have h0' : MeromorphicOn.divisor ξ Set.univ (ρ : ℂ) = 0 := by
      rw [hdiv_apply, htop]; rfl
    have hpos := Complex.zetaZeroMult_pos ρ
    rw [← Complex.intCast_zetaZeroMult ρ] at h0'
    omega
  rw [← hξ_ord_eq]
  cases ho : meromorphicOrderAt ξ (ρ : ℂ) with
  | top => exact (hne_top ho).elim
  | coe m =>
    have hcast : (m : ℤ) = MeromorphicOn.divisor ξ Set.univ (ρ : ℂ) := by
      rw [hdiv_apply, ho]; rfl
    rw [← hcast] at hdiv
    exact hdiv.symm

private lemma norm_tan_add_mul_I_eq_one_of_three_pi_div_four (y : ℝ) :
    ‖Complex.tan ((3 * Real.pi / 4 : ℝ) + (y : ℂ) * I)‖ = 1 := by
  set z : ℂ := (3 * Real.pi / 4 : ℝ) + (y : ℂ) * I
  have hs : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin_sq : ‖Complex.sin z‖ ^ 2 = (1 / 2 : ℝ) + (Real.sinh y) ^ 2 := by
    have hsin : Complex.sin z =
        (Real.sin (3 * Real.pi / 4) * Real.cosh y : ℝ) +
          (Real.cos (3 * Real.pi / 4) * Real.sinh y : ℝ) * I := by
      rw [show z = ((3 * Real.pi / 4 : ℝ) : ℂ) + (y : ℂ) * I from rfl,
        Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      push_cast; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hsin]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    rw [hs, hc]; nlinarith [Real.cosh_sq y, hsq2]
  have hcos_sq : ‖Complex.cos z‖ ^ 2 = (1 / 2 : ℝ) + (Real.sinh y) ^ 2 := by
    have hcos : Complex.cos z =
        (Real.cos (3 * Real.pi / 4) * Real.cosh y : ℝ) +
          (-(Real.sin (3 * Real.pi / 4) * Real.sinh y) : ℝ) * I := by
      rw [show z = ((3 * Real.pi / 4 : ℝ) : ℂ) + (y : ℂ) * I from rfl,
        Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      push_cast; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hcos]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    rw [hs, hc]; nlinarith [Real.cosh_sq y, hsq2]
  have hcos_ne : Complex.cos z ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hcos_sq; nlinarith [sq_nonneg (Real.sinh y)]
  rw [Complex.tan_eq_sin_div_cos, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hcos_ne)]
  nlinarith [norm_nonneg (Complex.sin z), norm_nonneg (Complex.cos z)]

private lemma norm_tan_le_two_of_one_le_abs_im {z : ℂ} (hz : 1 ≤ |z.im|) :
    ‖Complex.tan z‖ ≤ 2 := by
  set a : ℝ := z.re; set b : ℝ := z.im
  have hz_eq : z = (a : ℂ) + (b : ℂ) * I := (Complex.re_add_im z).symm
  have hsin_sq : ‖Complex.sin z‖ ^ 2 ≤ (Real.cosh b) ^ 2 := by
    have hsin : Complex.sin z =
        (Real.sin a * Real.cosh b : ℝ) + (Real.cos a * Real.sinh b : ℝ) * I := by
      rw [hz_eq, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      push_cast; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hsin]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a)]
  have hcos_sq : (Real.sinh b) ^ 2 ≤ ‖Complex.cos z‖ ^ 2 := by
    have hcos : Complex.cos z =
        (Real.cos a * Real.cosh b : ℝ) + (-(Real.sin a * Real.sinh b) : ℝ) * I := by
      rw [hz_eq, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      push_cast; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hcos]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a)]
  have h2_eq : |Real.sinh b| = Real.sinh |b| := by
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb)]
    · rw [abs_of_neg hb, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hb.le), Real.sinh_neg]
  have hsinh_pos : 0 < |Real.sinh b| := by
    rw [h2_eq, Real.sinh_eq]
    have hexp_lt : Real.exp (-|b|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp_gt : 1 < Real.exp |b| := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have hcosh_le : Real.cosh b ≤ 2 * |Real.sinh b| := by
    rw [← Real.cosh_abs b, h2_eq, Real.cosh_eq, Real.sinh_eq]
    have hexp : 3 ≤ Real.exp (2 * |b|) := by
      have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hge : Real.exp 2 ≤ Real.exp (2 * |b|) := Real.exp_le_exp.mpr (by linarith)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hexp_pos : 0 < Real.exp |b| := Real.exp_pos |b|
    have hmul : 3 * Real.exp (-|b|) ≤ Real.exp |b| := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      calc (3 : ℝ) ≤ Real.exp (2 * |b|) := hexp
        _ = Real.exp |b| * Real.exp |b| := by rw [← Real.exp_add, two_mul]
    linarith
  have hcos_ne : Complex.cos z ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hcos_sq
    have : 0 < (Real.sinh b) ^ 2 := sq_pos_iff.mpr (abs_pos.mp hsinh_pos)
    linarith
  rw [Complex.tan_eq_sin_div_cos, norm_div, div_le_iff₀ (norm_pos_iff.mpr hcos_ne)]
  have hsin_le : ‖Complex.sin z‖ ≤ Real.cosh b := by
    nlinarith [Real.cosh_pos b, norm_nonneg (Complex.sin z)]
  have hsinh_le_cos : |Real.sinh b| ≤ ‖Complex.cos z‖ := by
    rw [← sq_abs (Real.sinh b)] at hcos_sq
    nlinarith [norm_nonneg (Complex.cos z), abs_nonneg (Real.sinh b)]
  linarith

/-- Logarithmic bound for `-logDeriv riemannZeta` in the left half-plane `Re z ≤ -1 / 2`
either away from the real axis (`2 ≤ |z.im|`) or on half-integer odd vertical lines
`Re z = -(2M + 1/2)`. -/
theorem exists_norm_neg_logDeriv_left_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ z : ℂ, z.re ≤ -1 / 2 →
      (2 ≤ |z.im| ∨ ∃ M : ℕ, z.re = -(2 * (M : ℝ) + 1 / 2)) →
      ‖-logDeriv riemannZeta z‖ ≤ C₀ * Real.log (‖z‖ + 4) := by
  have hsumm54 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set C_dir : ℝ := 4 * ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹
  have hC_dir_nn : 0 ≤ C_dir := mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
  set C_abs : ℝ := C_dir + 2 + (5 + Real.pi) + Real.pi
  refine ⟨C_abs / Real.log 2 + 1, by positivity, fun z hz_re hz_cond ↦ ?_⟩
  set w : ℂ := 1 - z
  have hw_re : (3 / 2 : ℝ) ≤ w.re := by simp only [w, sub_re, one_re]; linarith
  have hw_int : ∀ n : ℤ, w ≠ n := fun n hn ↦ by
    rcases hz_cond with him | ⟨M, hre⟩
    · have := congrArg Complex.im hn
      simp only [w, sub_im, one_im, zero_sub, intCast_im] at this
      have : |z.im| = 0 := by rw [neg_eq_zero.mp this, abs_zero]
      linarith
    · have h1 := congrArg Complex.re hn
      simp only [w, sub_re, one_re, hre, intCast_re] at h1
      have h2z : 2 * n = 4 * (M : ℤ) + 3 := by
        exact_mod_cast (by linarith : (2 * n : ℝ) = 4 * M + 3)
      omega
  have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hfe := logDeriv_riemannZeta_one_sub hw_int hζw
  have heq : -logDeriv riemannZeta z =
      logDeriv riemannZeta w - Complex.log (2 * (Real.pi : ℂ)) + Complex.digamma w -
        ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2) := by
    rw [show z = 1 - w by simp [w]]; linear_combination -hfe
  have hterm1 : ‖logDeriv riemannZeta w‖ ≤ C_dir := by
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (by linarith : 1 < w.re)
    rw [logDeriv_apply, show deriv riemannZeta w / riemannZeta w =
        -LSeries (fun n ↦ (Λ n : ℂ)) w by rw [hL]; ring, norm_neg, LSeries]
    have hterm_le : ∀ n : ℕ,
        ‖LSeries.term (fun k ↦ (Λ k : ℂ)) w n‖ ≤ 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · rw [LSeries.norm_term_eq]
        simp only [hn, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hn0 : (0 : ℝ) < n := by linarith
        have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
        have hlog_le : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 4 : ℝ))
          rw [Real.log_rpow hn0] at h1; linarith
        have hpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ w.re :=
          Real.rpow_le_rpow_of_exponent_le hn1 hw_re
        calc Λ n / (n : ℝ) ^ w.re
            ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ) :=
              div_le_div₀ (by positivity) (hΛ.trans hlog_le) (by positivity) hpow_le
          _ = 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
              rw [mul_div_assoc, ← Real.rpow_sub hn0,
                show (1 / 4 : ℝ) - 3 / 2 = -(5 / 4 : ℝ) by norm_num, Real.rpow_neg hn0.le]
    have hsumm_norm : Summable (fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (Λ k : ℂ)) w n‖) :=
      (hsumm54.mul_left 4).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
    refine (hsumm_norm.tsum_le_tsum hterm_le (hsumm54.mul_left 4)).trans_eq ?_
    rw [tsum_mul_left]
  have hterm2 : ‖Complex.log (2 * (Real.pi : ℂ))‖ ≤ 2 := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log hpos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    have : 2 * Real.pi ≤ Real.exp 2 := by
      have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.pi_lt_d2]
    exact (Real.log_le_iff_le_exp hpos).mpr this
  have hterm3 : ‖Complex.digamma w‖ ≤ Real.log (‖z‖ + 4) + (5 + Real.pi) := by
    have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
      have := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ w.re); linarith
    have hdig := Complex.norm_digamma_sub_log_le_of_abs_arg_le
      (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg
    rw [Real.cos_pi_div_two] at hdig
    have hw_ge : (3 / 2 : ℝ) ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
    have hdig_sub : ‖Complex.digamma w - Complex.log w‖ ≤ 5 := by
      refine hdig.trans ?_
      have h1 : (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖w‖ = 5 / ‖w‖ := by norm_num
      rw [h1, div_le_iff₀ (by linarith)]; linarith
    have hw_le : ‖w‖ ≤ ‖z‖ + 4 := (norm_sub_le (1 : ℂ) z).trans (by rw [norm_one]; linarith)
    have hlogw : ‖Complex.log w‖ ≤ Real.log (‖z‖ + 4) + Real.pi := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
      rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))] at h1
      have h2 := Real.log_le_log (by linarith) hw_le
      linarith [Complex.abs_arg_le_pi w]
    calc ‖Complex.digamma w‖ = ‖(Complex.digamma w - Complex.log w) + Complex.log w‖ := by ring_nf
      _ ≤ ‖Complex.digamma w - Complex.log w‖ + ‖Complex.log w‖ := norm_add_le _ _
      _ ≤ Real.log (‖z‖ + 4) + (5 + Real.pi) := by linarith
  have hterm4 : ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤ Real.pi := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_two]
    have htan : ‖Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤ 2 := by
      rcases hz_cond with him | ⟨M, hre⟩
      · refine norm_tan_le_two_of_one_le_abs_im ?_
        have him_eq : ((Real.pi : ℂ) * w / 2).im = Real.pi / 2 * (-z.im) := by
          simp only [w, sub_im, one_im, zero_sub, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
            div_ofNat_im]; ring
        rw [him_eq, abs_mul, abs_of_pos (half_pos Real.pi_pos), abs_neg]
        nlinarith [Real.two_le_pi]
      · have hweq : w = ((2 * (M : ℝ) + 3 / 2 : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * I :=
          Complex.ext (by simp [w, hre]; ring) (by simp [w])
        have hu : (Real.pi : ℂ) * w / 2 =
            (((3 * Real.pi / 4 : ℝ) : ℂ) + ((-Real.pi * z.im / 2 : ℝ) : ℂ) * I) +
              (M : ℤ) * Real.pi := by rw [hweq]; push_cast; ring
        rw [hu, Complex.tan_add_int_mul_pi, norm_tan_add_mul_I_eq_one_of_three_pi_div_four]
        norm_num
    nlinarith [Real.pi_pos]
  rw [heq]
  have htri : ‖logDeriv riemannZeta w - Complex.log (2 * (Real.pi : ℂ)) + Complex.digamma w -
      ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤
      ‖logDeriv riemannZeta w‖ + ‖Complex.log (2 * (Real.pi : ℂ))‖ + ‖Complex.digamma w‖ +
        ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2)‖ := by
    calc ‖logDeriv riemannZeta w - Complex.log (2 * (Real.pi : ℂ)) + Complex.digamma w -
          ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2)‖
        ≤ ‖logDeriv riemannZeta w - Complex.log (2 * (Real.pi : ℂ)) + Complex.digamma w‖ +
          ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2)‖ := norm_sub_le _ _
      _ ≤ (‖logDeriv riemannZeta w - Complex.log (2 * (Real.pi : ℂ))‖ + ‖Complex.digamma w‖) +
          ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖logDeriv riemannZeta w‖ + ‖Complex.log (2 * (Real.pi : ℂ))‖ + ‖Complex.digamma w‖ +
          ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2)‖ := by
          gcongr; exact norm_sub_le _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (‖z‖ + 4) :=
    Real.log_le_log zero_lt_two (by linarith [norm_nonneg z])
  have hmul : C_abs ≤ (C_abs / Real.log 2) * Real.log (‖z‖ + 4) :=
    ((mul_one C_abs).symm.trans_le (mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlog_ge)
      (by dsimp only [C_abs]; positivity))).trans_eq (by ring)
  dsimp only [C_abs] at hmul ⊢
  linarith

private lemma deriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    deriv riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (deriv riemannZeta s) := by
  have hd : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs).hasDerivAt
  have hd_conj :
      HasDerivAt riemannZeta (starRingEnd ℂ (deriv riemannZeta s)) (starRingEnd ℂ s) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
    have hconj_t : Tendsto (fun t : ℂ ↦ starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
          (by simp)) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simpa using ht
    have h1 : Tendsto (fun t : ℂ ↦ (starRingEnd ℂ t)⁻¹ *
        (riemannZeta (s + starRingEnd ℂ t) - riemannZeta s))
        (𝓝[≠] 0) (𝓝 (deriv riemannZeta s)) := by
      simpa [Function.comp_def, smul_eq_mul] using hd.comp hconj_t
    refine ((Complex.continuous_conj.tendsto _).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [smul_eq_mul, ← riemannZeta_conj]
  exact hd_conj.deriv

/-- Conjugation symmetry `‖-logDeriv riemannZeta (conj s)‖ = ‖-logDeriv riemannZeta s‖`
for `s ≠ 1`. -/
theorem norm_neg_logDeriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    ‖-logDeriv riemannZeta (starRingEnd ℂ s)‖ = ‖-logDeriv riemannZeta s‖ := by
  rw [norm_neg, norm_neg, logDeriv_apply, logDeriv_apply, deriv_riemannZeta_conj hs,
    riemannZeta_conj, ← map_div₀, Complex.norm_conj]

/-- Integrability of `t ↦ (1 + Real.log (1 + |t|)) / (1 + t ^ 2)` on `ℝ`. -/
theorem integrable_one_add_log_div_one_add_sq :
    Integrable (fun t : ℝ ↦ (1 + Real.log (1 + |t|)) / (1 + t ^ 2)) := by
  have hcont_num : Continuous (fun t : ℝ ↦ 1 + Real.log (1 + |t|)) :=
    continuous_const.add (Continuous.log (by fun_prop) fun t ↦ by linarith [abs_nonneg t])
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 + Real.log (1 + |t|)) / (1 + t ^ 2)) volume :=
    (hcont_num.div (by fun_prop) fun t ↦ by positivity).aestronglyMeasurable
  have hrpow_int : Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) :=
      Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (by positivity)
    have hIoi : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).mono'
        hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hpos : 0 < t := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      calc (1 + t ^ 2) ^ (-(3 / 4 : ℝ))
          ≤ (t ^ 2) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos) (by linarith) (by norm_num)
        _ = t ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul hpos.le]; norm_num
    have hIio : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Iio (-1)) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre_int := (hmp.integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIoi
      have heq : (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) ∘ Neg.neg =
          fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by ext t; simp
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 1 = Set.Iio (-1) := by
        ext t; simp [lt_neg]
      rwa [heq, hpre] at hpre_int
    have hIcc : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Icc (-1) 1) :=
      hcont.continuousOn.integrableOn_compact isCompact_Icc
    have huniv : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 = Set.univ := by
      ext t
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
      rcases lt_or_ge t (-1) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt t 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    rw [← integrableOn_univ, ← huniv]
    exact (hIio.union hIcc).union hIoi
  refine (hrpow_int.const_mul 4).mono' hmeas (.of_forall fun t ↦ ?_)
  have h1t : 0 ≤ 1 + |t| := by positivity
  have hlog : Real.log (1 + |t|) ≤ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div h1t (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  have hsq : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
  have hsqrt : (1 + |t|) ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt ((1 + |t|) ^ 2) = 1 + |t| := Real.sqrt_sq h1t
    have h2 : 1 + |t| ≤ Real.sqrt 2 * Real.sqrt (1 + t ^ 2) := by
      rw [← h1, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hsq
    have h3 : Real.sqrt (1 + |t|) ≤ Real.sqrt (Real.sqrt 2 * Real.sqrt (1 + t ^ 2)) :=
      Real.sqrt_le_sqrt h2
    have h2_le : Real.sqrt 2 ≤ 9 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h4 : Real.sqrt (Real.sqrt 2) ≤ (3 / 2 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have h5 : Real.sqrt (Real.sqrt (1 + t ^ 2)) = (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
    rw [Real.sqrt_mul (Real.sqrt_nonneg 2), h5] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have hr1 : 1 ≤ (1 + t ^ 2) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [sq_nonneg t]) (by norm_num)
  have hnum : 1 + Real.log (1 + |t|) ≤ 4 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by linarith
  have hden : (1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2) = (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    conv_lhs => rhs; rw [← Real.rpow_one (1 + t ^ 2)]
    rw [← Real.rpow_sub hpos]; norm_num
  rw [Real.norm_of_nonneg (div_nonneg (add_nonneg zero_le_one
    (Real.log_nonneg (by linarith [abs_nonneg t]))) (by positivity))]
  calc (1 + Real.log (1 + |t|)) / (1 + t ^ 2)
      ≤ (4 * (1 + t ^ 2) ^ (1 / 4 : ℝ)) / (1 + t ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 4 * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by rw [mul_div_assoc, hden]

end PaperLib.LSeries

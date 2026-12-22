/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RuijsenaarsMacdonald.HirotaTheta

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Theta Quasi-Periodic Zero-Counting and Shifted Theta Factorials

This module proves the theta quasi-periodic zero-counting theorem
(`UpperHalfPlane.eq_zero_of_quasiPeriodic_of_vanishes`) and develops the $\delta$-shifted theta
factorial `RuijsenaarsMacdonald.thetaShiftFac` used in the Kajihara--Noumi multiple elliptic
hypergeometric
duality theorem.

## Main declarations

* `UpperHalfPlane.eq_zero_of_quasiPeriodic_of_vanishes`: an entire function satisfying
  $F(z + 1) = \varepsilon F(z)$ ($\varepsilon^2 = 1$) and
  $F(z + \tau) = c_0 e^{-2\pi i d z} F(z)$ ($c_0 \ne 0$) that vanishes at $d + 1$ points pairwise
  inequivalent modulo $\mathbb{Z}\tau + \mathbb{Z}$ vanishes identically on $\mathbb{C}$.
* `UpperHalfPlane.exists_quasiPeriodic_vanishes_on_fin_ne_zero`: sharpness witness showing that
  $d$ zeros do not force vanishing when $\tau = i$ and $d = 1$.
* `RuijsenaarsMacdonald.thetaShiftFac`: the $\delta$-shifted theta factorial
  $[z]_k = \prod_{m=0}^{k-1} f(z + m\delta)$, with `thetaShiftFac_def`, `thetaShiftFac_zero`,
  `thetaShiftFac_one`, `thetaShiftFac_succ`, `thetaShiftFac_succ'`, and
  `thetaShiftFac_ne_zero_iff`.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators PeriodPair Real UpperHalfPlane

/-! ### 1. Theta quasi-periodic zero-counting theorem -/

namespace UpperHalfPlane

private lemma differentiable_jacobiOddTheta_sub (τ : ℍ) (q : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ τ.jacobiOddTheta (z - q)) :=
  (differentiable_jacobiOddTheta τ).comp (differentiable_id.sub_const q)

private lemma deriv_jacobiOddTheta_ne_zero_of_mem_lattice (τ : ℍ) {l : ℂ}
    (hl : l ∈ τ.periodPair.lattice) : deriv τ.jacobiOddTheta l ≠ 0 := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one]
  set E : ℂ → ℂ := fun w ↦
    (-1 : ℂ) ^ (m + n) * Complex.exp (-π * Complex.I * (m : ℂ) ^ 2 * τ -
      2 * π * Complex.I * (m : ℂ) * w)
  have hE_diff : Differentiable ℂ E := by
    refine (differentiable_const _).mul (Complex.differentiable_exp.comp ?_)
    fun_prop
  have hlhs : HasDerivAt (fun w : ℂ ↦ τ.jacobiOddTheta (w + ((m : ℂ) * τ + n)))
      (deriv τ.jacobiOddTheta ((m : ℂ) * τ + n)) 0 := by
    convert (differentiable_jacobiOddTheta τ ((m : ℂ) * τ + n)).hasDerivAt.comp_of_eq (0 : ℂ)
      ((hasDerivAt_id' (0 : ℂ)).add_const ((m : ℂ) * τ + n)) (by simp) using 1
    · rfl
    · simp
  have hrhs : HasDerivAt (fun w : ℂ ↦ E w * τ.jacobiOddTheta w)
      (E 0 * deriv τ.jacobiOddTheta 0) 0 := by
    convert (hE_diff 0).hasDerivAt.fun_mul (differentiable_jacobiOddTheta τ 0).hasDerivAt using 1
    simp [jacobiOddTheta_zero]
  have heq : deriv τ.jacobiOddTheta ((m : ℂ) * τ + n) = E 0 * deriv τ.jacobiOddTheta 0 :=
    hlhs.unique (hrhs.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simpa only [E, add_assoc] using jacobiOddTheta_add_int_mul_tau_add_int τ w m n))
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
    (deriv_jacobiOddTheta_zero_ne_zero τ)

private lemma eq_zero_of_quasiPeriodic_negWeight (τ : ℍ) {H : ℂ → ℂ}
    (hH : Differentiable ℂ H) (hH2 : ∀ z : ℂ, H (z + 2) = H z)
    {c₁ : ℂ} (hc₁ : c₁ ≠ 0)
    (hHτ : ∀ z : ℂ, H (z + τ) = c₁ * Complex.exp (2 * π * Complex.I * z) * H z) :
    ∀ z : ℂ, H z = 0 := by
  let a : ℤ → ℂ := fun m ↦
    (1 / 2 : ℂ) * ∫ t : ℝ in (0 : ℝ)..2,
      H (t : ℂ) * Complex.exp (-π * Complex.I * (m : ℂ) * (t : ℂ))
  have ha_rec (m : ℤ) :
      a m = c₁ * Complex.exp (-π * Complex.I * (m : ℂ) * τ) * a (m - 2) := by
    let g : ℂ → ℂ := fun z ↦ H z * Complex.exp (-π * Complex.I * (m : ℂ) * z)
    have hg_diff : Differentiable ℂ g :=
      hH.mul (Complex.differentiable_exp.comp (differentiable_id.const_mul _))
    have hg_per : ∀ z : ℂ, g (z + 2) = g z := fun z ↦ by
      have hexp : Complex.exp (-π * Complex.I * (m : ℂ) * (z + 2)) =
          Complex.exp (-π * Complex.I * (m : ℂ) * z) := by
        rw [show -π * Complex.I * (m : ℂ) * (z + 2) =
            -π * Complex.I * (m : ℂ) * z + ((-m : ℤ) : ℂ) * (2 * π * Complex.I) by
          push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only [g, hH2 z, hexp]
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0
      (2 + (τ.im : ℂ) * Complex.I) hg_diff.differentiableOn
    have h0re : (0 : ℂ).re = 0 := rfl
    have h0im : (0 : ℂ).im = 0 := rfl
    have h2re : ((2 : ℂ) + (τ.im : ℂ) * Complex.I).re = 2 := by simp
    have hτim : ((2 : ℂ) + (τ.im : ℂ) * Complex.I).im = τ.im := by simp
    rw [h0re, h0im, h2re, hτim] at hrect
    have hvert : (∫ y : ℝ in (0 : ℝ)..τ.im, g ((2 : ℝ) + y * Complex.I)) =
        ∫ y : ℝ in (0 : ℝ)..τ.im, g ((0 : ℝ) + y * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_ofNat]
      simpa [add_comm (2 : ℂ)] using hg_per ((y : ℂ) * Complex.I)
    rw [hvert, add_sub_cancel_right] at hrect
    have hbot_eq_top : (∫ x : ℝ in (0 : ℝ)..2, g (x : ℂ)) =
        ∫ x : ℝ in (0 : ℝ)..2, g ((x : ℂ) + (τ.im : ℂ) * Complex.I) := by
      have h0 := sub_eq_zero.mp hrect
      simpa using h0
    let φ : ℝ → ℂ := fun x ↦ g ((x : ℂ) + (τ.im : ℂ) * Complex.I)
    have hφ_per : Function.Periodic φ 2 := fun x ↦ by
      simp only [φ, Complex.ofReal_add, Complex.ofReal_ofNat]
      rw [show (x : ℂ) + 2 + (τ.im : ℂ) * Complex.I =
        ((x : ℂ) + (τ.im : ℂ) * Complex.I) + 2 by ring]
      exact hg_per _
    have htop_shift : (∫ x : ℝ in (0 : ℝ)..2, φ x) = ∫ x : ℝ in (0 : ℝ)..2, g ((x : ℂ) + τ) := by
      have h1 := hφ_per.intervalIntegral_add_eq 0 τ.re
      rw [zero_add] at h1
      rw [h1, show (τ.re : ℝ) = 0 + τ.re by ring,
        show (0 + τ.re) + 2 = 2 + τ.re by ring,
        ← intervalIntegral.integral_comp_add_right φ τ.re]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [φ, Complex.ofReal_add]
      congr 1
      have hτre : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I := (Complex.re_add_im τ).symm
      rw [hτre]; ring
    have hτ_eq : (∫ x : ℝ in (0 : ℝ)..2, g ((x : ℂ) + τ)) =
        c₁ * Complex.exp (-π * Complex.I * (m : ℂ) * τ) *
          ∫ x : ℝ in (0 : ℝ)..2,
            H (x : ℂ) * Complex.exp (-π * Complex.I * ((m - 2 : ℤ) : ℂ) * (x : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [g, hHτ (x : ℂ)]
      have hexp : Complex.exp (2 * π * Complex.I * (x : ℂ)) *
          Complex.exp (-π * Complex.I * (m : ℂ) * ((x : ℂ) + τ)) =
          Complex.exp (-π * Complex.I * (m : ℂ) * τ) *
            Complex.exp (-π * Complex.I * ((m - 2 : ℤ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      linear_combination (c₁ * H (x : ℂ)) * hexp
    have hbot' : (∫ x : ℝ in (0 : ℝ)..2, H (x : ℂ) *
        Complex.exp (-π * Complex.I * (m : ℂ) * (x : ℂ))) =
        ∫ x : ℝ in (0 : ℝ)..2, g (x : ℂ) := rfl
    dsimp only [a]
    rw [hbot', hbot_eq_top, htop_shift, hτ_eq]
    ring
  have ha_bdd : ∃ B : ℝ, ∀ m : ℤ, ‖a m‖ ≤ B := by
    refine ⟨(1 / 2 : ℝ) * ∫ t : ℝ in (0 : ℝ)..2, ‖H (t : ℂ)‖, fun m ↦ ?_⟩
    dsimp only [a]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖∫ t : ℝ in (0 : ℝ)..2,
            H (t : ℂ) * Complex.exp (-π * Complex.I * (m : ℂ) * (t : ℂ))‖
        ≤ ∫ t : ℝ in (0 : ℝ)..2,
            ‖H (t : ℂ) * Complex.exp (-π * Complex.I * (m : ℂ) * (t : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ t : ℝ in (0 : ℝ)..2, ‖H (t : ℂ)‖ := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          have hre : (-π * Complex.I * (m : ℂ) * (t : ℂ)).re = 0 := by
            norm_cast
            simp [Complex.mul_re, Complex.I_re, Complex.I_im]
          rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have ha_zero : ∀ m : ℤ, a m = 0 := by
    intro n
    by_contra hn
    obtain ⟨B, hB⟩ := ha_bdd
    let u : ℕ → ℝ := fun k ↦ ‖a (n + 2 * (k : ℤ))‖
    have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ by
      induction k with
      | zero => simpa [u] using norm_pos_iff.mpr hn
      | succ k ih =>
        have hstep := ha_rec (n + 2 * ((k + 1 : ℕ) : ℤ))
        have hsub : n + 2 * ((k + 1 : ℕ) : ℤ) - 2 = n + 2 * (k : ℤ) := by push_cast; ring
        rw [hsub] at hstep
        simp only [u, hstep, norm_mul, Complex.norm_exp]
        exact mul_pos (mul_pos (norm_pos_iff.mpr hc₁) (Real.exp_pos _)) ih
    have hre_exp (k : ℕ) : (-π * Complex.I * ((n + 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * τ).re =
        π * ((n : ℝ) + 2 * ((k : ℝ) + 1)) * τ.im := by
      have hcast : ((n + 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) =
          (((n : ℝ) + 2 * ((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, show -π * Complex.I * (((n : ℝ) + 2 * ((k : ℝ) + 1) : ℝ) : ℂ) * τ =
          (((-π * ((n : ℝ) + 2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) * τ by push_cast; ring]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    have hK_tend : Tendsto (fun k : ℕ ↦
        ‖c₁‖ * Real.exp (π * ((n : ℝ) + 2 * ((k : ℝ) + 1)) * τ.im)) atTop atTop := by
      refine Tendsto.const_mul_atTop (norm_pos_iff.mpr hc₁) ?_
      refine Real.tendsto_exp_atTop.comp ?_
      have hlin : (fun k : ℕ ↦ π * ((n : ℝ) + 2 * ((k : ℝ) + 1)) * τ.im) =
          fun k : ℕ ↦ (2 * π * τ.im) * (k : ℝ) + π * ((n : ℝ) + 2) * τ.im := by
        ext k; ring
      rw [hlin]
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop
        (by positivity : 0 < 2 * π * τ.im)).atTop_add tendsto_const_nhds
    obtain ⟨K, hK⟩ := (hK_tend.eventually_ge_atTop 2).exists_forall_of_atTop
    have hgrow : ∀ j : ℕ, (2 : ℝ) ^ j * u K ≤ u (K + j) := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := ha_rec (n + 2 * ((K + j + 1 : ℕ) : ℤ))
        have hsub : n + 2 * ((K + j + 1 : ℕ) : ℤ) - 2 = n + 2 * ((K + j : ℕ) : ℤ) := by
          push_cast; ring
        rw [hsub] at hstep
        have hu_rec : u (K + j + 1) =
            (‖c₁‖ * Real.exp (π * ((n : ℝ) + 2 * (((K + j : ℕ) : ℝ) + 1)) * τ.im)) *
              u (K + j) := by
          simp only [u, ← hre_exp (K + j), hstep, norm_mul, Complex.norm_exp]
        rw [← add_assoc, hu_rec]
        calc (2 : ℝ) ^ (j + 1) * u K = 2 * ((2 : ℝ) ^ j * u K) := by ring
          _ ≤ 2 * u (K + j) := by gcongr
          _ ≤ (‖c₁‖ * Real.exp (π * ((n : ℝ) + 2 * (((K + j : ℕ) : ℝ) + 1)) * τ.im)) *
                u (K + j) := by
              gcongr; exact hK (K + j) (Nat.le_add_right K j)
    have hpow_tend : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j * u K) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const (hu_pos K)
    obtain ⟨j, hj⟩ := (hpow_tend.eventually_gt_atTop B).exists
    linarith [hgrow j, hB (n + 2 * ((K + j : ℕ) : ℤ))]
  have hT : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let hR : ℝ → ℂ := fun t ↦ H (t : ℂ)
  have hR_cont : Continuous hR := hH.continuous.comp Complex.continuous_ofReal
  have hR_per : hR 0 = hR 2 := by
    simpa [hR] using (hH2 0).symm
  let Fcircle : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc 2 0 hR, AddCircle.liftIoc_zero_continuous hR_per hR_cont.continuousOn⟩
  have hcoeff : AddCircle.fourierCoeff Fcircle = 0 := by
    ext m
    change AddCircle.fourierCoeff (AddCircle.liftIoc (2 : ℝ) 0 hR) m = 0
    rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral]
    have hcoeff_eq : ((1 / ((0 + (2 : ℝ)) - 0) : ℝ) •
        ∫ x in (0 : ℝ)..0 + 2,
          AddCircle.fourier (-m) (x : AddCircle ((0 + (2 : ℝ)) - 0)) • hR x) = a m := by
      simp only [zero_add, sub_zero, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      congr 1
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [AddCircle.fourier_coe_apply]
      have hexp : Complex.exp (2 * π * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / 2) =
          Complex.exp (-π * Complex.I * (m : ℂ) * (x : ℂ)) := by
        congr 1; push_cast; ring
      have hdiv : ((0 + (2 : ℝ) - 0 : ℝ) : ℂ) = 2 := by norm_num
      rw [hdiv, hexp, mul_comm]
    rw [hcoeff_eq, ha_zero m]
  have hFcircle_zero : ∀ x : ℝ, x ∈ Set.Ioc (0 : ℝ) 2 → H (x : ℂ) = 0 := fun x hx ↦ by
    have hs := AddCircle.hasSum_fourier_series_apply_of_summable
      (by rw [hcoeff]; exact summable_zero) (x : AddCircle (2 : ℝ))
    simp only [hcoeff, Pi.zero_apply, zero_smul] at hs
    have hval : Fcircle (x : AddCircle (2 : ℝ)) = 0 := hs.unique hasSum_zero
    change AddCircle.liftIoc (2 : ℝ) 0 hR (x : AddCircle (2 : ℝ)) = 0 at hval
    rwa [AddCircle.liftIoc_zero_coe_apply hx] at hval
  have han : AnalyticOnNhd ℂ H Set.univ := fun z _ ↦ hH.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), H z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h1V, hVU⟩ := hU
    obtain ⟨r, hr_pos, hrV⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let ε : ℝ := min r (1 / 2)
    have hε_pos : 0 < ε := lt_min hr_pos (by norm_num)
    have hε_le_r : ε ≤ r := min_le_left _ _
    have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
    let x : ℝ := 1 + ε / 2
    have hx_eq : x = 1 + ε / 2 := rfl
    have hx_mem : (x : ℂ) ∈ V ∩ {(1 : ℂ)}ᶜ := by
      refine ⟨hrV ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show (x : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by
          simp [x]]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re, Complex.one_re, x] at hre
        linarith
    have hx_Ioc : x ∈ Set.Ioc (0 : ℝ) 2 := by
      exact ⟨by linarith [hx_eq], by linarith [hx_eq]⟩
    exact ⟨(x : ℂ), hVU hx_mem, hFcircle_zero x hx_Ioc⟩
  intro z
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 1) hfreq (Set.mem_univ z)

/-- **Theta quasi-periodic zero-counting theorem**: an entire function
$F : \mathbb{C} \to \mathbb{C}$ satisfying $F(z + 1) = \varepsilon F(z)$ with
$\varepsilon^2 = 1$ and $F(z + \tau) = c_0 e^{-2\pi i d z} F(z)$ with $c_0 \neq 0$ that
vanishes at $d + 1$ points pairwise inequivalent modulo $\mathbb{Z}\tau + \mathbb{Z}$
vanishes identically on $\mathbb{C}$. -/
theorem eq_zero_of_quasiPeriodic_of_vanishes (τ : ℍ) {d : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {ε c₀ : ℂ} (hε : ε ^ 2 = 1)
    (hper₁ : ∀ z : ℂ, F (z + 1) = ε * F z) (hc₀ : c₀ ≠ 0)
    (hperτ : ∀ z : ℂ,
      F (z + τ) = c₀ * Complex.exp (-2 * π * Complex.I * (d : ℂ) * z) * F z)
    (hq : ∃ q : Fin (d + 1) → ℂ,
      (∀ j, F (q j) = 0) ∧ (∀ j k, j ≠ k → q j - q k ∉ τ.periodPair.lattice)) :
    ∀ z : ℂ, F z = 0 := by
  classical
  obtain ⟨q, hq_zero, hq_sep⟩ := hq
  set L := τ.periodPair
  have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hε; exact zero_ne_one hε
  have hF_lat : ∀ l ∈ L.lattice, ∀ z : ℂ, F z = 0 → F (z + l) = 0 := by
    have hstep₁ : ∀ (n : ℤ) (z : ℂ), F (z + n) = 0 ↔ F z = 0 := fun n z ↦ by
      induction n using Int.induction_on generalizing z with
      | zero => simp
      | succ k ih =>
        rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) = (z + ((k : ℤ) : ℂ)) + 1 by push_cast; ring,
          hper₁, mul_eq_zero, or_iff_right hε_ne]
        exact ih z
      | pred k ih =>
        have h := hper₁ (z + ((-k - 1 : ℤ) : ℂ))
        rw [show z + ((-k - 1 : ℤ) : ℂ) + 1 = z + ((-k : ℤ) : ℂ) by push_cast; ring] at h
        rw [← ih z, h, mul_eq_zero, or_iff_right hε_ne]
    have hstepτ : ∀ (m : ℤ) (z : ℂ), F (z + (m : ℂ) * τ) = 0 ↔ F z = 0 := fun m z ↦ by
      induction m using Int.induction_on generalizing z with
      | zero => simp
      | succ k ih =>
        rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) * τ = (z + ((k : ℤ) : ℂ) * τ) + τ by
          push_cast; ring, hperτ, mul_eq_zero,
          or_iff_right (mul_ne_zero hc₀ (Complex.exp_ne_zero _))]
        exact ih z
      | pred k ih =>
        have h := hperτ (z + ((-k - 1 : ℤ) : ℂ) * τ)
        rw [show z + ((-k - 1 : ℤ) : ℂ) * τ + τ = z + ((-k : ℤ) : ℂ) * τ by push_cast; ring] at h
        rw [← ih z, h, mul_eq_zero, or_iff_right (mul_ne_zero hc₀ (Complex.exp_ne_zero _))]
    intro l hl z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
    simp only [L, periodPair_ω₁, periodPair_ω₂, mul_one]
    rw [← add_assoc, hstep₁, hstepτ]
    exact hz
  let G : ℂ → ℂ := fun z ↦ ∏ j : Fin (d + 1), τ.jacobiOddTheta (z - q j)
  have hG_diff : Differentiable ℂ G :=
    Differentiable.fun_finsetProd fun j _ ↦ differentiable_jacobiOddTheta_sub τ (q j)
  let S : Fin (d + 1) → Set ℂ := fun j ↦ {z : ℂ | z - q j ∈ L.lattice}
  let Sall : Set ℂ := ⋃ j : Fin (d + 1), S j
  have hS_closed : ∀ j, IsClosed (S j) := fun j ↦
    L.isClosed_lattice.preimage (continuous_id.sub continuous_const)
  have hSall_closed : IsClosed Sall := isClosed_iUnion_of_finite hS_closed
  have hSall_count : Sall.Countable := Set.countable_iUnion fun j ↦ by
    have h : S j = (fun l ↦ l + q j) '' (L.lattice : Set ℂ) := by
      ext z
      simp only [S, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
      exact ⟨fun hz ↦ ⟨z - q j, hz, sub_add_cancel z (q j)⟩,
        fun ⟨l, hl, hzl⟩ ↦ by simpa [← hzl] using hl⟩
    rw [h]
    exact L.countable_lattice.image _
  have hS_disj : ∀ j k, j ≠ k → Disjoint (S j) (S k) := fun j k hjk ↦
    Set.disjoint_left.mpr fun z hzj hzk ↦ hq_sep j k hjk <| by
      have hsub : (z - q k) - (z - q j) ∈ L.lattice := L.lattice.sub_mem hzk hzj
      simpa [show (z - q k) - (z - q j) = q j - q k by ring] using hsub
  have hG_ne : ∀ z ∉ Sall, G z ≠ 0 := fun z hz ↦ by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    rw [ne_eq, jacobiOddTheta_eq_zero_iff]
    exact fun hmem ↦ hz (Set.mem_iUnion.mpr ⟨j, hmem⟩)
  let H : ℂ → ℂ := fun z ↦ if z ∈ Sall then deriv F z / deriv G z else F z / G z
  have hH_diff : Differentiable ℂ H := fun z₀ ↦ by
    by_cases hz₀ : z₀ ∈ Sall
    · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hz₀
      have hFz₀ : F z₀ = 0 := by
        rw [← sub_add_cancel z₀ (q j₀), add_comm]
        exact hF_lat (z₀ - q j₀) hj₀ (q j₀) (hq_zero j₀)
      have hGz₀ : G z₀ = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        exact (jacobiOddTheta_eq_zero_iff τ _).mpr hj₀
      let θ₀ : ℂ → ℂ := fun z ↦ τ.jacobiOddTheta (z - q j₀)
      let P₀ : ℂ → ℂ := fun z ↦ ∏ j ∈ Finset.univ.erase j₀, τ.jacobiOddTheta (z - q j)
      have hG_eq : G = fun z ↦ θ₀ z * P₀ z := funext fun z ↦
        (Finset.mul_prod_erase Finset.univ (fun j ↦ τ.jacobiOddTheta (z - q j))
          (Finset.mem_univ j₀)).symm
      have hθ₀_z₀ : θ₀ z₀ = 0 := (jacobiOddTheta_eq_zero_iff τ _).mpr hj₀
      have hdθ₀ : HasDerivAt θ₀ (deriv τ.jacobiOddTheta (z₀ - q j₀)) z₀ := by
        simpa only [Function.comp_def, mul_one] using
          (differentiable_jacobiOddTheta τ (z₀ - q j₀)).hasDerivAt.comp z₀
            ((hasDerivAt_id' z₀).sub_const (q j₀))
      have hP₀_diff : DifferentiableAt ℂ P₀ z₀ :=
        DifferentiableAt.fun_finsetProd fun j _ ↦ differentiable_jacobiOddTheta_sub τ (q j) z₀
      have hP₀_ne : P₀ z₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        rw [ne_eq, jacobiOddTheta_eq_zero_iff]
        exact fun hmem ↦ Set.disjoint_left.mp
          (hS_disj j₀ j (Finset.ne_of_mem_erase hj).symm) hj₀ hmem
      have hdG : HasDerivAt G (deriv τ.jacobiOddTheta (z₀ - q j₀) * P₀ z₀) z₀ := by
        have hm := hdθ₀.fun_mul hP₀_diff.hasDerivAt
        rw [hθ₀_z₀, zero_mul, add_zero] at hm
        simpa only [hG_eq] using hm
      have hdG_val : deriv G z₀ = deriv τ.jacobiOddTheta (z₀ - q j₀) * P₀ z₀ := hdG.deriv
      have hdG_ne : deriv G z₀ ≠ 0 := by
        rw [hdG_val]
        exact mul_ne_zero (deriv_jacobiOddTheta_ne_zero_of_mem_lattice τ hj₀) hP₀_ne
      have hev_notS : ∀ᶠ z in 𝓝[≠] z₀, z ∉ Sall := by
        have hevj : ∀ j : Fin (d + 1), ∀ᶠ z in 𝓝[≠] z₀, z ∉ S j := fun j ↦ by
          by_cases hj : j = j₀
          · subst hj
            have hlim : Tendsto (fun z : ℂ ↦ z - q j) (𝓝[≠] z₀) (𝓝[≠] (z₀ - q j)) := by
              refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
              · exact ((continuous_id.sub continuous_const).tendsto z₀).mono_left
                  nhdsWithin_le_nhds
              · exact eventually_nhdsWithin_of_forall fun z hz ↦ by
                  simpa [sub_eq_zero, sub_eq_sub_iff_sub_eq_sub] using sub_ne_zero.mpr hz
            exact hlim.eventually (L.eventually_notMem_lattice (z₀ - q j))
          · have hz_not : z₀ ∉ S j := Set.disjoint_left.mp (hS_disj j₀ j (Ne.symm hj)) hj₀
            exact nhdsWithin_le_nhds ((hS_closed j).isOpen_compl.mem_nhds hz_not)
        filter_upwards [Filter.eventually_all.mpr hevj] with z hz
        simpa [Sall, Set.mem_iUnion] using hz
      refine TauCeti.differentiableAt_of_eventuallyEq_div (c := deriv F z₀ / deriv G z₀)
        (hF.analyticAt z₀) (hG_diff.analyticAt z₀) hFz₀ hGz₀ ?_ (hG_diff z₀).hasDerivAt
        hdG_ne (by simp [H, hz₀]) ?_
      · rw [div_mul_cancel₀ _ hdG_ne]; exact (hF z₀).hasDerivAt
      · filter_upwards [hev_notS] with z hz; simp [H, hz]
    · refine ((hF z₀).div (hG_diff z₀) (hG_ne z₀ hz₀)).congr_of_eventuallyEq ?_
      filter_upwards [hSall_closed.isOpen_compl.mem_nhds hz₀] with z hz
      simp [H, show z ∉ Sall from hz]
  have hSall_add : ∀ l ∈ L.lattice, ∀ z : ℂ, z + l ∈ Sall ↔ z ∈ Sall := fun l hl z ↦ by
    simp only [Sall, Set.mem_iUnion, S, Set.mem_ofPred_eq, add_sub_right_comm,
      L.lattice.add_mem_iff_left hl]
  have hH_per₁ : ∀ z : ℂ, H (z + 1) = (ε * (-1 : ℂ) ^ (d + 1)) * H z := fun z ↦ by
    have hcont1 : Continuous fun w : ℂ ↦ H (w + 1) :=
      hH_diff.continuous.comp (continuous_id.add continuous_const)
    have hcont2 : Continuous fun w : ℂ ↦ (ε * (-1 : ℂ) ^ (d + 1)) * H w :=
      continuous_const.mul hH_diff.continuous
    refine congrFun (hcont1.ext_on (hSall_count.dense_compl ℂ) hcont2 fun w hw ↦ ?_) z
    have hw_not : w ∉ Sall := hw
    have hw1 : w + 1 ∉ Sall := (hSall_add 1 τ.one_mem_lattice_periodPair w).not.mpr hw_not
    have hG1 : G (w + 1) = (-1 : ℂ) ^ (d + 1) * G w := by
      simp only [G, show ∀ j, w + 1 - q j = (w - q j) + 1 by intro j; ring,
        jacobiOddTheta_add_one, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    simp only [H, hw_not, hw1, ↓reduceIte, hper₁ w, hG1]
    have hpow : (-1 : ℂ) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hGw : G w ≠ 0 := hG_ne w hw_not
    have hm1 : ((-1 : ℂ) ^ (d + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp [hpow, hGw]
    rw [hm1, mul_one]
  have hH_per2 : ∀ z : ℂ, H (z + 2) = H z := fun z ↦ by
    rw [show z + 2 = (z + 1) + 1 by ring, hH_per₁ (z + 1), hH_per₁ z, ← mul_assoc]
    have hsq : (ε * (-1 : ℂ) ^ (d + 1)) * (ε * (-1 : ℂ) ^ (d + 1)) = 1 := by
      have hm1 : ((-1 : ℂ) ^ (d + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc (ε * (-1 : ℂ) ^ (d + 1)) * (ε * (-1 : ℂ) ^ (d + 1))
          = ε ^ 2 * ((-1 : ℂ) ^ (d + 1)) ^ 2 := by ring
        _ = 1 := by rw [hε, hm1, one_mul]
    rw [hsq, one_mul]
  let K : ℂ := ∏ j : Fin (d + 1), (-Complex.exp (-π * Complex.I * τ + 2 * π * Complex.I * q j))
  have hK_ne : K ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    neg_ne_zero.mpr (Complex.exp_ne_zero _)
  let c₁ : ℂ := c₀ / K
  have hc₁ : c₁ ≠ 0 := div_ne_zero hc₀ hK_ne
  have hH_perτ : ∀ z : ℂ, H (z + τ) = c₁ * Complex.exp (2 * π * Complex.I * z) * H z := fun z ↦ by
    have hcont1 : Continuous fun w : ℂ ↦ H (w + τ) :=
      hH_diff.continuous.comp (continuous_id.add continuous_const)
    have hcont2 : Continuous fun w : ℂ ↦ c₁ * Complex.exp (2 * π * Complex.I * w) * H w :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul hH_diff.continuous
    refine congrFun (hcont1.ext_on (hSall_count.dense_compl ℂ) hcont2 fun w hw ↦ ?_) z
    have hw_not : w ∉ Sall := hw
    have hwτ : w + τ ∉ Sall := (hSall_add τ τ.coe_mem_lattice_periodPair w).not.mpr hw_not
    have hGτ : G (w + τ) =
        K * Complex.exp (-2 * π * Complex.I * ((d : ℂ) + 1) * w) * G w := by
      have hfac (j : Fin (d + 1)) : τ.jacobiOddTheta (w + τ - q j) =
          (-Complex.exp (-π * Complex.I * τ + 2 * π * Complex.I * q j)) *
            (Complex.exp (-2 * π * Complex.I * w) * τ.jacobiOddTheta (w - q j)) := by
        rw [show w + τ - q j = (w - q j) + τ by ring, jacobiOddTheta_add_tau]
        have hexp : -Complex.exp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (w - q j)) =
            (-Complex.exp (-π * Complex.I * (τ : ℂ) + 2 * π * Complex.I * q j)) *
              Complex.exp (-2 * π * Complex.I * w) := by
          symm
          rw [neg_mul, ← Complex.exp_add]
          congr 2; ring
        rw [hexp]; ring
      simp only [G, hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← Complex.exp_natCast_mul]
      have hexp' : ((d + 1 : ℕ) : ℂ) * (-2 * π * Complex.I * w) =
          -2 * π * Complex.I * ((d : ℂ) + 1) * w := by push_cast; ring
      rw [hexp']; ring
    simp only [H, hw_not, hwτ, ↓reduceIte, hperτ w, hGτ]
    have hexp_d : Complex.exp (-2 * π * Complex.I * (d : ℂ) * w) /
        Complex.exp (-2 * π * Complex.I * ((d : ℂ) + 1) * w) =
        Complex.exp (2 * π * Complex.I * w) := by
      rw [← Complex.exp_sub]; congr 1; ring
    have hE1 : Complex.exp (-2 * π * Complex.I * ((d : ℂ) + 1) * w) ≠ 0 := Complex.exp_ne_zero _
    have hGw : G w ≠ 0 := hG_ne w hw_not
    dsimp only [c₁]
    rw [← hexp_d]
    field_simp [hK_ne, hE1, hGw]
  have hH_zero : ∀ z : ℂ, H z = 0 :=
    eq_zero_of_quasiPeriodic_negWeight τ hH_diff hH_per2 hc₁ hH_perτ
  have hF_off : ∀ z ∉ Sall, F z = 0 := fun z hz ↦ by
    have hz0 := hH_zero z
    simp only [H, hz, ↓reduceIte] at hz0
    exact (div_eq_zero_iff.mp hz0).resolve_right (hG_ne z hz)
  exact congrFun (hF.continuous.ext_on (hSall_count.dense_compl ℂ) continuous_const hF_off)

/-- Sharpness witness for `UpperHalfPlane.eq_zero_of_quasiPeriodic_of_vanishes`: for $\tau = i$ and
$d = 1$, $\vartheta(i, z)$ satisfies all quasi-periodicity hypotheses and vanishes at $d = 1$ point
($z = 0$), yet is not identically zero. -/
theorem exists_quasiPeriodic_vanishes_on_fin_ne_zero :
    ∃ (F : ℂ → ℂ) (ε c₀ : ℂ),
      Differentiable ℂ F ∧ ε ^ 2 = 1 ∧ (∀ z, F (z + 1) = ε * F z) ∧
        c₀ ≠ 0 ∧
        (∀ z, F (z + UpperHalfPlane.I) =
          c₀ * Complex.exp (-2 * π * Complex.I * ((1 : ℕ) : ℂ) * z) * F z) ∧
        (∃ q : Fin 1 → ℂ, (∀ j, F (q j) = 0) ∧
          (∀ j k, j ≠ k → q j - q k ∉ UpperHalfPlane.I.periodPair.lattice)) ∧
        (∃ z : ℂ, F z ≠ 0) := by
  refine ⟨UpperHalfPlane.I.jacobiOddTheta, -1, -Complex.exp (-π * Complex.I * Complex.I),
    differentiable_jacobiOddTheta UpperHalfPlane.I, by norm_num,
    fun z ↦ ?_,
    neg_ne_zero.mpr (Complex.exp_ne_zero _), fun z ↦ ?_,
    ⟨fun _ ↦ 0, fun _ ↦ jacobiOddTheta_zero _,
      fun j k hjk ↦ (hjk (Subsingleton.elim j k)).elim⟩,
    ⟨1 / 2, fun h0 ↦ ?_⟩⟩
  · rw [jacobiOddTheta_add_one, neg_one_mul]
  · rw [jacobiOddTheta_add_tau UpperHalfPlane.I z]
    have hexp : -Complex.exp (-π * Complex.I * (UpperHalfPlane.I : ℂ) - 2 * π * Complex.I * z) =
        -Complex.exp (-π * Complex.I * Complex.I) *
          Complex.exp (-2 * π * Complex.I * ((1 : ℕ) : ℂ) * z) := by
      symm
      rw [neg_mul, ← Complex.exp_add]
      congr 2; simp; ring
    rw [hexp]
  · rw [jacobiOddTheta_eq_zero_iff] at h0
    exact UpperHalfPlane.I.periodPair.ω₂_div_two_notMem_lattice (by simpa using h0)

end UpperHalfPlane

/-! ### 2. Shifted theta factorials -/

namespace RuijsenaarsMacdonald

section ThetaShiftFac

variable {K : Type*} [CommRing K]

/-- The $\delta$-shifted theta factorial $[z]_k = \prod_{m=0}^{k-1} f(z + m\delta)$ for
a function $f : K \to K$ and $k \in \mathbb{N}$. -/
def thetaShiftFac (f : K → K) (z δ : K) (k : ℕ) : K :=
  ∏ m ∈ Finset.range k, f (z + (m : K) * δ)

/-- Definitional expansion of `thetaShiftFac`. -/
theorem thetaShiftFac_def (f : K → K) (z δ : K) (k : ℕ) :
    thetaShiftFac f z δ k = ∏ m ∈ Finset.range k, f (z + (m : K) * δ) :=
  rfl

@[simp, grind =]
theorem thetaShiftFac_zero (f : K → K) (z δ : K) :
    thetaShiftFac f z δ 0 = 1 := by
  simp [thetaShiftFac_def]

@[simp, grind =]
theorem thetaShiftFac_one (f : K → K) (z δ : K) :
    thetaShiftFac f z δ 1 = f z := by
  simp [thetaShiftFac_def]

/-- Right-step recurrence $[z]_{k+1} = [z]_k \cdot f(z + k\delta)$. -/
theorem thetaShiftFac_succ (f : K → K) (z δ : K) (k : ℕ) :
    thetaShiftFac f z δ (k + 1) = thetaShiftFac f z δ k * f (z + (k : K) * δ) := by
  simp [thetaShiftFac_def, Finset.prod_range_succ]

/-- Left-step recurrence $[z]_{k+1} = f(z) \cdot [z + \delta]_k$. -/
theorem thetaShiftFac_succ' (f : K → K) (z δ : K) (k : ℕ) :
    thetaShiftFac f z δ (k + 1) = f z * thetaShiftFac f (z + δ) δ k := by
  simp only [thetaShiftFac_def, Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    push_cast
    rw [add_assoc, add_mul, one_mul, add_comm ((m : K) * δ) δ]

/-- Nonvanishing criterion for `thetaShiftFac` over an integral domain. -/
theorem thetaShiftFac_ne_zero_iff [IsDomain K] {f : K → K} {z δ : K} {k : ℕ} :
    thetaShiftFac f z δ k ≠ 0 ↔ ∀ m < k, f (z + (m : K) * δ) ≠ 0 := by
  simp [thetaShiftFac_def, Finset.prod_ne_zero_iff]

end ThetaShiftFac

end RuijsenaarsMacdonald

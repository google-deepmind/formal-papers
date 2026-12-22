/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
import PaperLib.NumberTheory.LSeries.ChebyshevPsi1
import PaperLib.NumberTheory.LSeries.LittlewoodGaussian
import PaperLib.NumberTheory.LSeries.MellinLandau
import PaperLib.NumberTheory.LSeries.ZetaMellinIdentities
import PaperLib.NumberTheory.RiemannHypothesis.Generalized

/-!
# Littlewood's Oscillation Theorem for Chebyshev's $\theta(x)$

This module proves Littlewood's $\Omega_{\pm}(\sqrt{x}\log\log\log x)$ oscillation theorem for
Chebyshev's prime-counting function $\theta(x) = \sum_{p \le x} \log p$, deduced from Ingham's
integrated explicit formula `PaperLib.LSeries.chebyshev_psi1_explicit_formula` together with
unconditional Mellin–Landau continuation (for `¬ RiemannHypothesis`) and Gaussian smoothing plus
simultaneous Dirichlet approximation (for `RiemannHypothesis`).

## Main declarations

- `PaperLib.ArithmeticFunction.littlewood_theta_oscillation`: there exists $c > 0$ such that for
  every $X_0 \in \mathbb{R}$, both $\theta(x_1) - x_1 > c \sqrt{x_1}\log\log\log x_1$ and
  $\theta(x_2) - x_2 < -c \sqrt{x_2}\log\log\log x_2$ occur for some $x_1, x_2 \ge \max(X_0, 27)$.

## References

- J. E. Littlewood (1914), *Sur la distribution des nombres premiers*, C. R. Acad. Sci. Paris 158,
  1869–1872.
- G. H. Hardy and J. E. Littlewood (1916), *Contributions to the theory of the Riemann
  zeta-function and the theory of the distribution of primes*, Acta Math. 41, 119–196.
- A. E. Ingham (1932), *The Distribution of Prime Numbers*, Cambridge Tracts in Mathematics and
  Mathematical Physics 30, Cambridge University Press, Chapter V, Theorem 34.
- H. L. Montgomery and R. C. Vaughan (2006), *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Chapter 15,
  Theorem 15.11, DOI `10.1017/cbo9780511618314`.
-/

public section

open Complex Filter Finset MeasureTheory Metric Set Topology
open scoped Real

namespace PaperLib.ArithmeticFunction

open PaperLib.LSeries

/-! ### 1. The `¬ RiemannHypothesis` Branch (Unconditional Mellin–Landau Proof) -/

private lemma exists_off_line_zero_of_not_rh (hNRH : ¬ RiemannHypothesis) :
    ∃ ρ₀ : ℂ, 1 / 2 < ρ₀.re ∧ ρ₀.re < 1 ∧ riemannZeta₁ ρ₀ = 0 := by
  have hnot := mt riemannHypothesis_iff_strip.mpr hNRH
  push Not at hnot
  obtain ⟨ρ, hρ_pos, hρ_lt1, hζρ, hρ_ne_half⟩ := hnot
  rcases lt_or_gt_of_ne hρ_ne_half with hlt | hgt
  · set ρ₀ : ℂ := 1 - ρ
    have hre1 : 1 / 2 < ρ₀.re := by simp only [ρ₀, sub_re, one_re]; linarith
    have hre2 : ρ₀.re < 1 := by simp only [ρ₀, sub_re, one_re]; linarith
    have hρ_ne0 : ρ ≠ 0 := fun h ↦ by simp [h] at hρ_pos
    have hρ_ne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ_lt1
    have hρ₀_ne0 : ρ₀ ≠ 0 := fun h ↦ by simp [h] at hre1; linarith
    have hρ₀_ne1 : ρ₀ ≠ 1 := fun h ↦ by simp [h] at hre2
    have hξρ : completedRiemannZeta ρ = 0 := by
      have h := riemannZeta_def_of_ne_zero hρ_ne0
      rw [hζρ] at h
      have hΓ : Complex.Gammaℝ ρ ≠ 0 :=
        Complex.Gammaℝ_ne_zero_of_re_pos hρ_pos
      exact (div_eq_zero_iff.mp h.symm).resolve_right hΓ
    have hξρ₀ : completedRiemannZeta ρ₀ = 0 := by
      rw [completedRiemannZeta_one_sub]; exact hξρ
    have hζρ₀ : riemannZeta ρ₀ = 0 := by
      rw [riemannZeta_def_of_ne_zero hρ₀_ne0, hξρ₀, zero_div]
    rw [riemannZeta_eq_inv_sub_mul hρ₀_ne1] at hζρ₀
    exact ⟨ρ₀, hre1, hre2,
      (mul_eq_zero.mp hζρ₀).resolve_left (inv_ne_zero (sub_ne_zero.mpr hρ₀_ne1))⟩
  · have hρ_ne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ_lt1
    rw [riemannZeta_eq_inv_sub_mul hρ_ne1] at hζρ
    exact ⟨ρ, hgt, hρ_lt1,
      (mul_eq_zero.mp hζρ).resolve_left (inv_ne_zero (sub_ne_zero.mpr hρ_ne1))⟩

private lemma false_of_first_order_pole_identity {f G : ℂ → ℂ} {ρ₀ c : ℂ}
    (hf : Differentiable ℂ f) (hc : c ≠ 0) (hfρ₀ : f ρ₀ = 0)
    (hf_not_zero : ¬ ∀ᶠ s in 𝓝 ρ₀, f s = 0) (hG_cont : ContinuousAt G ρ₀)
    (hid : ∀ᶠ s in 𝓝 ρ₀, s * f s * G s = c * (deriv f s + f s)) : False := by
  have hf_an : AnalyticAt ℂ f ρ₀ := hf.analyticAt ρ₀
  obtain ⟨m, g, hg_an, hg_ne, hfeq_ev⟩ :=
    (hf_an.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hf_not_zero
  have hfeq : ∀ᶠ s in 𝓝 ρ₀, f s = (s - ρ₀) ^ m * g s := by
    filter_upwards [hfeq_ev] with s hs
    simpa [smul_eq_mul] using hs
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have h0 := hfeq.self_of_nhds
    rw [hm_eq, pow_zero, one_mul] at h0
    exact hg_ne (h0.symm.trans hfρ₀)
  obtain ⟨r, hr, hg_on⟩ := Metric.mem_nhds_iff.mp hg_an.eventually_analyticAt
  have hderiv1 : ∀ᶠ s in 𝓝 ρ₀,
      deriv f s = (m : ℂ) * (s - ρ₀) ^ (m - 1) * g s + (s - ρ₀) ^ m * deriv g s := by
    filter_upwards [hfeq.eventually_nhds,
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with s hfs hs
    have hgs : DifferentiableAt ℂ g s := (hg_on hs).differentiableAt
    have hpow : HasDerivAt (fun w : ℂ ↦ (w - ρ₀) ^ m)
        ((m : ℂ) * (s - ρ₀) ^ (m - 1)) s := by
      have h := ((hasDerivAt_id' s).sub_const ρ₀).fun_pow m
      simpa using h
    have hmul := hpow.fun_mul hgs.hasDerivAt
    have hfs_eq : f =ᶠ[𝓝 s] fun z ↦ (z - ρ₀) ^ m * g z := hfs
    rw [hfs_eq.deriv_eq, hmul.deriv]
  have hlim_lhs : Tendsto (fun s : ℂ ↦ s * f s * G s / (s - ρ₀) ^ (m - 1)) (𝓝[≠] ρ₀) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ s * (s - ρ₀) * g s * G s) ρ₀ := by
      have h1 : ContinuousAt g ρ₀ := hg_an.continuousAt
      fun_prop
    have h0 : Tendsto (fun s : ℂ ↦ s * (s - ρ₀) * g s * G s) (𝓝[≠] ρ₀) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [hfeq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hfs hs_ne
    have hu : s - ρ₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    have hpow_m : (s - ρ₀) ^ m = (s - ρ₀) ^ (m - 1) * (s - ρ₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    rw [hfs, hpow_m]
    have hup : (s - ρ₀) ^ (m - 1) ≠ 0 := pow_ne_zero _ hu
    field_simp [hup]
  have hlim_rhs : Tendsto (fun s : ℂ ↦ s * f s * G s / (s - ρ₀) ^ (m - 1))
      (𝓝[≠] ρ₀) (𝓝 (c * (m : ℂ) * g ρ₀)) := by
    have hcont : ContinuousAt
        (fun s : ℂ ↦ c * ((m : ℂ) * g s + (s - ρ₀) * (deriv g s + g s))) ρ₀ := by
      have h1 : ContinuousAt g ρ₀ := hg_an.continuousAt
      have h2 : ContinuousAt (deriv g) ρ₀ := hg_an.deriv.continuousAt
      fun_prop
    have hlim : Tendsto
        (fun s : ℂ ↦ c * ((m : ℂ) * g s + (s - ρ₀) * (deriv g s + g s)))
        (𝓝[≠] ρ₀) (𝓝 (c * (m : ℂ) * g ρ₀)) := by
      have hlim' : Tendsto
          (fun s : ℂ ↦ c * ((m : ℂ) * g s + (s - ρ₀) * (deriv g s + g s)))
          (𝓝[≠] ρ₀)
          (𝓝 (c * ((m : ℂ) * g ρ₀ + (ρ₀ - ρ₀) * (deriv g ρ₀ + g ρ₀)))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa [mul_assoc] using hlim'
    refine hlim.congr' ?_
    filter_upwards [hid.filter_mono nhdsWithin_le_nhds, hfeq.filter_mono nhdsWithin_le_nhds,
      hderiv1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hsid hfs hd1 hs_ne
    have hu : s - ρ₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    have hup : (s - ρ₀) ^ (m - 1) ≠ 0 := pow_ne_zero _ hu
    have hpow_m : (s - ρ₀) ^ m = (s - ρ₀) ^ (m - 1) * (s - ρ₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    rw [hsid, hd1, hfs, hpow_m]
    field_simp [hup]
    ring
  have hzero : (0 : ℂ) = c * (m : ℂ) * g ρ₀ := tendsto_nhds_unique hlim_lhs hlim_rhs
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hc hm_ne) hg_ne hzero.symm

private lemma not_eventually_sign_psi_le_rpow_of_not_rh (hNRH : ¬ RiemannHypothesis)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ b : ℝ, 1 / 2 < b ∧ b < 1 ∧
      ∀ C₁ : ℝ, 0 < C₁ → ∀ X₁ : ℝ, 2 ≤ X₁ →
        ¬ ∀ t : ℝ, X₁ ≤ t → sgn * (Chebyshev.psi t - t) ≤ C₁ * t ^ b := by
  obtain ⟨ρ₀, hρ₀_half, hρ₀_lt1, hζ₁ρ₀⟩ := exists_off_line_zero_of_not_rh hNRH
  set b : ℝ := (1 / 2 + ρ₀.re) / 2
  have hb_half : 1 / 2 < b := by dsimp only [b]; linarith
  have hb_pos : 0 < b := by linarith
  have hb_lt_ρ₀ : b < ρ₀.re := by dsimp only [b]; linarith
  have hb_lt1 : b < 1 := by linarith
  refine ⟨b, hb_half, hb_lt1, fun C₁ hC₁ X₁ hX₁ hbound ↦ ?_⟩
  have hX₁_pos : 0 < X₁ := by linarith
  have hX₁_1 : 1 ≤ X₁ := by linarith
  set h : ℝ → ℝ := fun t ↦ C₁ * t ^ (b - 1) - sgn * ((Chebyshev.psi t - t) / t)
  have hh_nn : ∀ t ∈ Set.Ioi X₁, 0 ≤ h t := by
    intro t ht
    have htX : X₁ ≤ t := (Set.mem_Ioi.mp ht).le
    have ht0 : 0 < t := hX₁_pos.trans_le htX
    have h1 := hbound t htX
    have hpow : t ^ (b - 1) = t ^ b / t := by
      rw [Real.rpow_sub ht0, Real.rpow_one]
    dsimp only [h]
    rw [hpow, ← mul_div_assoc, sub_nonneg, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 ht0.le
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi X₁)) := by
    have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ C₁ * t ^ (b - 1))
        (volume.restrict (Set.Ioi X₁)) :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (hX₁_pos.trans (Set.mem_Ioi.mp ht)).ne')).aestronglyMeasurable measurableSet_Ioi
    have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ sgn * ((Chebyshev.psi t - t) / t))
        (volume.restrict (Set.Ioi X₁)) :=
      (measurable_const.mul ((Chebyshev.psi_mono.measurable.sub measurable_id).div
        measurable_id)).aestronglyMeasurable
    exact hm1.sub hm2
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hh_bdd : ∀ t ∈ Set.Ioi X₁, |h t| ≤ C₁ + (Real.log 4 + 5) := by
    intro t ht
    have ht1 : 1 ≤ t := hX₁_1.trans (Set.mem_Ioi.mp ht).le
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have h1 : |C₁ * t ^ (b - 1)| ≤ C₁ := by
      rw [abs_of_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_right hC₁.le (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith))
    have h2 : |sgn * ((Chebyshev.psi t - t) / t)| ≤ Real.log 4 + 5 := by
      rw [abs_mul, hsgn_abs, one_mul, abs_div, abs_of_pos ht0, div_le_iff₀ ht0, abs_le]
      have hnn := Chebyshev.psi_nonneg t
      have hle := Chebyshev.psi_le_const_mul_self ht0.le
      have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      constructor <;> nlinarith
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hint1 : ∀ σ : ℝ, 1 < σ → IntegrableOn (fun t : ℝ ↦ h t * t ^ (-σ)) (Set.Ioi X₁) := by
    intro σ hσ
    set M : ℝ := C₁ + (Real.log 4 + 5)
    have hM_nn : 0 ≤ M := by
      have : 0 < Real.log 4 := Real.log_pos (by norm_num)
      linarith
    refine ((integrableOn_Ioi_rpow_of_lt (a := -σ) (by linarith) hX₁_pos).const_mul M).mono' ?_ ?_
    · exact hh_meas.mul ((continuousOn_id.rpow_const fun t ht ↦
        Or.inl (hX₁_pos.trans (Set.mem_Ioi.mp ht)).ne').aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hX₁_pos.trans (Set.mem_Ioi.mp ht)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      exact mul_le_mul_of_nonneg_right (hh_bdd t ht) (Real.rpow_nonneg ht0.le _)
  set I : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-z)
  set E : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioc (1 : ℝ) X₁,
    (((Chebyshev.psi t - t) / t : ℝ) : ℂ) * (t : ℂ) ^ (-z)
  have hE_entire : Differentiable ℂ E := by
    intro z
    have hg_meas : AEStronglyMeasurable (fun t : ℝ ↦ (Chebyshev.psi t - t) / t)
        (volume.restrict (Set.Ioc 1 X₁)) :=
      ((Chebyshev.psi_mono.measurable.sub measurable_id).div measurable_id).aestronglyMeasurable
    have hg_bdd : ∀ t ∈ Set.Ioc (1 : ℝ) X₁, |(Chebyshev.psi t - t) / t| ≤ Real.log 4 + 5 := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans (Set.mem_Ioc.mp ht).1
      rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0, abs_le]
      have hnn := Chebyshev.psi_nonneg t
      have hle := Chebyshev.psi_le_const_mul_self ht0.le
      have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      constructor <;> nlinarith
    exact (hasDerivAt_integral_Ioc_mul_cpow_neg hX₁_1
      (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]) hg_meas hg_bdd z).differentiableAt
  set F : ℂ → ℂ := fun z ↦
    (C₁ : ℂ) * (X₁ : ℂ) ^ ((b : ℂ) - z) / (z - (b : ℂ)) +
      (sgn : ℂ) * (z⁻¹ * zetaOneLogDeriv z + z⁻¹ + E z)
  have hI_eq_F : ∀ z : ℂ, 1 < z.re → I z = F z := by
    intro z hz
    have hpow_int : (∫ t in Set.Ioi X₁, ((C₁ * t ^ (b - 1) : ℝ) : ℂ) * (t : ℂ) ^ (-z)) =
        (C₁ : ℂ) * (X₁ : ℂ) ^ ((b : ℂ) - z) / (z - (b : ℂ)) := by
      have hcongr : (∫ t in Set.Ioi X₁, ((C₁ * t ^ (b - 1) : ℝ) : ℂ) * (t : ℂ) ^ (-z)) =
          (C₁ : ℂ) * ∫ t in Set.Ioi X₁, (t : ℂ) ^ ((b : ℂ) - 1 - z) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 < t := hX₁_pos.trans (Set.mem_Ioi.mp ht)
        push_cast
        rw [Complex.ofReal_cpow ht0.le, mul_assoc,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
        congr 2; push_cast; ring
      rw [hcongr, integral_Ioi_cpow_of_lt (by simp; linarith) hX₁_pos]
      have hsub2 : (b : ℂ) - 1 - z + 1 = (b : ℂ) - z := by ring
      rw [hsub2, show (b : ℂ) - z = -(z - (b : ℂ)) by ring]
      field_simp [show z - (b : ℂ) ≠ 0 by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith]
    have hpsi_Ioi1 : IntegrableOn
        (fun t : ℝ ↦ (((Chebyshev.psi t - t) / t : ℝ) : ℂ) * (t : ℂ) ^ (-z)) (Set.Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (a := -z.re) (by linarith) zero_lt_one).const_mul
        (Real.log 4 + 5)).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          ((Chebyshev.psi_mono.measurable.sub measurable_id).div
            measurable_id)).aestronglyMeasurable).mul
          ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
            Or.inl (by simpa using (zero_lt_one.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
            measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans (Set.mem_Ioi.mp ht)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re, abs_div, abs_of_pos ht0]
        have habs : |Chebyshev.psi t - t| / t ≤ Real.log 4 + 5 := by
          rw [div_le_iff₀ ht0, abs_le]
          have hnn := Chebyshev.psi_nonneg t
          have hle := Chebyshev.psi_le_const_mul_self ht0.le
          have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
          constructor <;> nlinarith
        exact mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg ht0.le _)
    have hpsi_split : (∫ t in Set.Ioi X₁,
        (((Chebyshev.psi t - t) / t : ℝ) : ℂ) * (t : ℂ) ^ (-z)) =
        -(z⁻¹ * zetaOneLogDeriv z + z⁻¹) - E z := by
      have hunion : Set.Ioc (1 : ℝ) X₁ ∪ Set.Ioi X₁ = Set.Ioi (1 : ℝ) :=
        Set.Ioc_union_Ioi_eq_Ioi hX₁_1
      have hdisj : Disjoint (Set.Ioc (1 : ℝ) X₁) (Set.Ioi X₁) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1.2 ht2
      have hadd := setIntegral_union hdisj measurableSet_Ioi
        (hpsi_Ioi1.mono_set (Set.Ioc_subset_Ioi_self))
        (hpsi_Ioi1.mono_set (Set.Ioi_subset_Ioi hX₁_1))
      rw [hunion] at hadd
      have h1 : (∫ t in Set.Ioi (1 : ℝ),
          (((Chebyshev.psi t - t) / t : ℝ) : ℂ) * (t : ℂ) ^ (-z)) =
          -(z⁻¹ * zetaOneLogDeriv z + z⁻¹) := by
        rw [← integral_Ioi_psi_sub_id_mul_cpow hz]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 < t := zero_lt_one.trans (Set.mem_Ioi.mp ht)
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        have hpow : (t : ℂ) ^ (-(z + 1)) = (t : ℂ)⁻¹ * (t : ℂ) ^ (-z) := by
          rw [show -(z + 1) = (-1 : ℂ) + (-z) by ring, Complex.cpow_add _ _ ht_ne,
            Complex.cpow_neg_one]
        rw [hpow]
        push_cast
        ring
      rw [h1] at hadd
      dsimp only [E]
      linear_combination -hadd
    have hint_pow : IntegrableOn
        (fun t : ℝ ↦ ((C₁ * t ^ (b - 1) : ℝ) : ℂ) * (t : ℂ) ^ (-z)) (Set.Ioi X₁) := by
      have h : IntegrableOn (fun t : ℝ ↦ (C₁ : ℂ) * (t : ℂ) ^ ((b : ℂ) - 1 - z)) (Set.Ioi X₁) :=
        (integrableOn_Ioi_cpow_of_lt (a := (b : ℂ) - 1 - z)
          (by simp; linarith) hX₁_pos).const_mul (C₁ : ℂ)
      refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht0 : 0 < t := hX₁_pos.trans (Set.mem_Ioi.mp ht)
      push_cast
      rw [Complex.ofReal_cpow ht0.le, mul_assoc,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      congr 2; push_cast; ring
    have hint_psiX : IntegrableOn
        (fun t : ℝ ↦ (sgn : ℂ) * ((((Chebyshev.psi t - t) / t : ℝ) : ℂ) * (t : ℂ) ^ (-z)))
        (Set.Ioi X₁) :=
      (hpsi_Ioi1.mono_set (Set.Ioi_subset_Ioi hX₁_1)).const_mul (sgn : ℂ)
    have hcongr_I : I z =
        (∫ t in Set.Ioi X₁, ((C₁ * t ^ (b - 1) : ℝ) : ℂ) * (t : ℂ) ^ (-z)) -
          ∫ t in Set.Ioi X₁,
            (sgn : ℂ) * ((((Chebyshev.psi t - t) / t : ℝ) : ℂ) * (t : ℂ) ^ (-z)) := by
      rw [← integral_sub hint_pow hint_psiX]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [h]
      push_cast
      ring
    rw [hcongr_I, hpow_int, integral_const_mul, hpsi_split]
    dsimp only [F]
    ring
  obtain ⟨ε, hε, hζ₁_ne⟩ := exists_eps_riemannZeta₁_ne_zero_on_rect hb_pos
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | b < z.re ∧ z.re < 2 ∧ |z.im| < ε} := by
    intro z hz
    have hzb_ne : z - (b : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith [hz.1]
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz; linarith [hz.1]
    have hζ1 : riemannZeta₁ z ≠ 0 := hζ₁_ne z hz.1 hz.2.1 hz.2.2
    have h1 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (C₁ : ℂ) * (X₁ : ℂ) ^ ((b : ℂ) - w) / (w - (b : ℂ))) z := by
      have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (X₁ : ℂ) ^ ((b : ℂ) - w)) z :=
        ((differentiableAt_const (b : ℂ)).sub differentiableAt_id).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hX₁_pos.ne'))
      exact (hcpow.const_mul (C₁ : ℂ)).div (differentiableAt_id.sub (differentiableAt_const _))
        hzb_ne
    have hW : DifferentiableAt ℂ zetaOneLogDeriv z :=
      (differentiable_riemannZeta₁.deriv z).div (differentiable_riemannZeta₁ z) hζ1
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ w⁻¹ * zetaOneLogDeriv w + w⁻¹ + E w) z :=
      (((differentiableAt_id.inv hz0).mul hW).add (differentiableAt_id.inv hz0)).add (hE_entire z)
    exact (h1.add (h2.const_mul (sgn : ℂ))).differentiableWithinAt
  have hI_diff : DifferentiableOn ℂ I {z : ℂ | b < z.re} :=
    (integrableOn_and_differentiableOn_mellin_of_nonneg hX₁_1 hε hh_meas hh_nn hint1 hF_diff
      (fun z hz1 hz2 him ↦ (hI_eq_F z hz1).symm)).2
  set G : ℂ → ℂ := fun z ↦
    I z - (C₁ : ℂ) * (X₁ : ℂ) ^ ((b : ℂ) - z) / (z - (b : ℂ)) - (sgn : ℂ) * E z
  have hU_open : IsOpen {z : ℂ | b < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected {z : ℂ | b < z.re} := (convex_halfSpace_re_gt b).isPreconnected
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | b < z.re} := by
    intro z hz
    have hz' : b < z.re := hz
    have hzb_ne : z - (b : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (X₁ : ℂ) ^ ((b : ℂ) - w)) z :=
      ((differentiableAt_const (b : ℂ)).sub differentiableAt_id).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hX₁_pos.ne'))
    have h1 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (C₁ : ℂ) * (X₁ : ℂ) ^ ((b : ℂ) - w) / (w - (b : ℂ))) z :=
      (hcpow.const_mul (C₁ : ℂ)).div (differentiableAt_id.sub (differentiableAt_const _)) hzb_ne
    exact ((hI_diff z hz).sub h1.differentiableWithinAt).sub
      ((hE_entire z).const_mul (sgn : ℂ)).differentiableWithinAt
  set LHS : ℂ → ℂ := fun z ↦ z * riemannZeta₁ z * G z
  set RHS : ℂ → ℂ := fun z ↦ (sgn : ℂ) * (deriv riemannZeta₁ z + riemannZeta₁ z)
  have hLHS_an : AnalyticOnNhd ℂ LHS {z : ℂ | b < z.re} :=
    ((differentiableOn_id.mul differentiable_riemannZeta₁.differentiableOn).mul
      hG_diff).analyticOnNhd hU_open
  have hRHS_an : AnalyticOnNhd ℂ RHS {z : ℂ | b < z.re} :=
    ((differentiable_riemannZeta₁.deriv.differentiableOn.add
      differentiable_riemannZeta₁.differentiableOn).const_mul (sgn : ℂ)).analyticOnNhd hU_open
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → LHS z = RHS z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz; linarith
    have hz1 : z ≠ 1 := fun h0 ↦ by simp [h0] at hz
    have hζ1_ne : riemannZeta₁ z ≠ 0 := by
      have hne := riemannZeta_ne_zero_of_one_le_re hz.le
      rw [riemannZeta_eq_inv_sub_mul hz1] at hne
      exact right_ne_zero_of_mul hne
    have hGz : G z = (sgn : ℂ) * (z⁻¹ * zetaOneLogDeriv z + z⁻¹) := by
      dsimp only [G]
      rw [hI_eq_F z hz]
      dsimp only [F]
      ring
    dsimp only [LHS, RHS]
    rw [hGz, zetaOneLogDeriv_def]
    field_simp [hz0, hζ1_ne]
  have h2_mem : (2 : ℂ) ∈ {z : ℂ | b < z.re} := by simp; linarith
  have hev_2 : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact heq_gt1 z hz
  have heq_U : Set.EqOn LHS RHS {z : ℂ | b < z.re} :=
    hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hU_conn h2_mem hev_2
  have hf_not_zero : ¬ ∀ᶠ s in 𝓝 ρ₀, riemannZeta₁ s = 0 := by
    intro hzero
    have heq0 : Set.EqOn riemannZeta₁ (fun _ ↦ 0) Set.univ :=
      (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd
        isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ (Set.mem_univ ρ₀) hzero
    have h1 := heq0 (Set.mem_univ (1 : ℂ))
    simp at h1
  have hsgn_ne : (sgn : ℂ) ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  exact false_of_first_order_pole_identity differentiable_riemannZeta₁ hsgn_ne hζ₁ρ₀ hf_not_zero
    (hG_diff.differentiableAt (hU_open.mem_nhds hb_lt_ρ₀)).continuousAt
    (by
      filter_upwards [hU_open.mem_nhds hb_lt_ρ₀] with z hz
      exact heq_U hz)

private lemma littlewood_theta_oscillation_of_not_rh (hNRH : ¬ RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℝ,
      (∃ x₁ : ℝ, max X₀ 27 ≤ x₁ ∧
        c * Real.sqrt x₁ * Real.log (Real.log (Real.log x₁)) <
          Chebyshev.theta x₁ - x₁) ∧
      (∃ x₂ : ℝ, max X₀ 27 ≤ x₂ ∧
        Chebyshev.theta x₂ - x₂ <
          -(c * Real.sqrt x₂ * Real.log (Real.log (Real.log x₂)))) := by
  refine ⟨1, one_pos, fun X₀ ↦ ?_⟩
  have hdir : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∃ x : ℝ, max X₀ 27 ≤ x ∧
        Real.sqrt x * Real.log (Real.log (Real.log x)) < sgn * (Chebyshev.theta x - x) := by
    intro sgn hsgn
    by_contra hno
    push Not at hno
    obtain ⟨b, hb_half, _, hcontra⟩ := not_eventually_sign_psi_le_rpow_of_not_rh hNRH sgn hsgn
    set δ : ℝ := b - 1 / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set X₁ : ℝ := max (max X₀ 27) 100
    have hX₁_ge : max X₀ 27 ≤ X₁ := le_max_left _ _
    have hX₁_100 : 100 ≤ X₁ := le_max_right _ _
    refine hcontra (1 / δ + (Real.log 4 + 6)) (by positivity) X₁ (by linarith) fun t ht ↦ ?_
    have ht_ge : max X₀ 27 ≤ t := hX₁_ge.trans ht
    have ht2 : 2 ≤ t := by linarith
    have ht0 : 0 < t := by linarith
    have h1 := hno t ht_ge
    have hdiff := psi_sub_theta_le ht2
    have htheta_le := theta_le_psi t
    have hlll_le : Real.log (Real.log (Real.log t)) ≤ t ^ δ / δ := by
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hlogt_gt1 : 1 < Real.log t := by
        have : Real.exp 1 < t := by linarith [Real.exp_one_lt_d9]
        rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) ht0]
      have hll_pos : 0 < Real.log (Real.log t) := Real.log_pos hlogt_gt1
      have h1 : Real.log (Real.log (Real.log t)) ≤ Real.log (Real.log t) :=
        (Real.log_le_sub_one_of_pos hll_pos).trans (by linarith)
      have h2 : Real.log (Real.log t) ≤ Real.log t :=
        (Real.log_le_sub_one_of_pos hlogt_pos).trans (by linarith)
      have h3 : δ * Real.log t ≤ Real.exp (δ * Real.log t) := by
        linarith [Real.add_one_le_exp (δ * Real.log t)]
      rw [mul_comm, ← Real.rpow_def_of_pos ht0] at h3
      exact (h1.trans h2).trans ((le_div_iff₀ hδ).mpr (by linarith))
    have hrpow_split : Real.sqrt t * t ^ δ = t ^ b := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
      congr 1; dsimp only [δ]; ring
    have hsqrt_le : Real.sqrt t ≤ t ^ b := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hb_half.le
    have hterm1 : Real.sqrt t * Real.log (Real.log (Real.log t)) ≤ (1 / δ) * t ^ b := by
      calc Real.sqrt t * Real.log (Real.log (Real.log t))
          ≤ Real.sqrt t * (t ^ δ / δ) :=
            mul_le_mul_of_nonneg_left hlll_le (Real.sqrt_nonneg t)
        _ = (1 / δ) * (Real.sqrt t * t ^ δ) := by ring
        _ = (1 / δ) * t ^ b := by rw [hrpow_split]
    rcases hsgn with rfl | rfl
    · have hpsi : Chebyshev.psi t - t = (Chebyshev.theta t - t) +
          (Chebyshev.psi t - Chebyshev.theta t) := by ring
      have hlog4_nn : 0 ≤ Real.log 4 + 6 := by
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
      calc 1 * (Chebyshev.psi t - t)
          = 1 * (Chebyshev.theta t - t) + (Chebyshev.psi t - Chebyshev.theta t) := by ring
        _ ≤ Real.sqrt t * Real.log (Real.log (Real.log t)) + (Real.log 4 + 6) * Real.sqrt t :=
            add_le_add h1 hdiff
        _ ≤ (1 / δ) * t ^ b + (Real.log 4 + 6) * t ^ b :=
            add_le_add hterm1 (mul_le_mul_of_nonneg_left hsqrt_le hlog4_nn)
        _ = (1 / δ + (Real.log 4 + 6)) * t ^ b := by ring
    · have hlog4_nn : 0 ≤ Real.log 4 + 6 := by
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
      have hstep : -1 * (Chebyshev.psi t - t) ≤ -1 * (Chebyshev.theta t - t) := by linarith
      calc -1 * (Chebyshev.psi t - t)
          ≤ Real.sqrt t * Real.log (Real.log (Real.log t)) := hstep.trans h1
        _ ≤ (1 / δ) * t ^ b := hterm1
        _ ≤ (1 / δ + (Real.log 4 + 6)) * t ^ b := by
            have : 0 ≤ (Real.log 4 + 6) * t ^ b := mul_nonneg hlog4_nn (Real.rpow_nonneg ht0.le _)
            linarith
  obtain ⟨x₁, hx₁_ge, hx₁⟩ := hdir 1 (Or.inl rfl)
  obtain ⟨x₂, hx₂_ge, hx₂⟩ := hdir (-1) (Or.inr rfl)
  exact ⟨⟨x₁, hx₁_ge, by linarith⟩, ⟨x₂, hx₂_ge, by linarith⟩⟩

/-! ### 2. The `RiemannHypothesis` Branch (Dirichlet Approximation & Sine-Sum Lower Bound) -/

private lemma zetaZeroPosOrd_lt_of_lt_count {T : ℝ} {k : ℕ}
    (hk : k < Complex.zetaZeroCount T) : Complex.zetaZeroPosOrd k < T := by
  by_contra h
  push Not at h
  have h1 := (Complex.zetaZeroCount_mono h).trans (Complex.zetaZeroCount_zetaZeroPosOrd_le k)
  omega

private lemma le_zetaZeroPosOrd_of_count_le {T : ℝ} {k : ℕ}
    (hk : Complex.zetaZeroCount T ≤ k) : T ≤ Complex.zetaZeroPosOrd k := by
  by_contra h
  push Not at h
  have h1 := Complex.le_zetaZeroCount_zetaZeroPosOrd_add k (sub_pos.mpr h)
  rw [add_sub_cancel] at h1
  omega

private lemma sin_ge_two_fifths_of_mem_Icc {x : ℝ} (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x ≤ 3 / 2) :
    (2 / 5 : ℝ) ≤ Real.sin x := by
  have hpi : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hmono : Real.sin (1 / 2 : ℝ) ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (hx2.trans hpi) hx1
  have hcube := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)
  linarith

private lemma exp_neg_nine_halves_lt : Real.exp (-(9 / 2 : ℝ)) < 1 / 87 := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (87 : ℝ) ^ 2 < (Real.exp (9 / 2 : ℝ)) ^ 2 := by
    have h1 : (87 : ℝ) ^ 2 < (27 / 10 : ℝ) ^ 9 := by norm_num
    have h2 : (27 / 10 : ℝ) ^ 9 < (Real.exp 1) ^ 9 := by gcongr
    have h3 : (Real.exp 1) ^ 9 = (Real.exp (9 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; norm_num
    linarith
  have hgt : (87 : ℝ) < Real.exp (9 / 2 : ℝ) := by nlinarith [Real.exp_pos (9 / 2 : ℝ)]
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hgt

private lemma exp_neg_eight_lt : Real.exp (-8 : ℝ) < 1 / 2500 := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hgt : (2500 : ℝ) < Real.exp 8 := by
    have h1 : (2500 : ℝ) < (27 / 10 : ℝ) ^ 8 := by norm_num
    have h2 : (27 / 10 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
    have h3 : (Real.exp 1) ^ 8 = Real.exp 8 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hgt

private lemma exp_neg_four_le : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hgt : (16 : ℝ) ≤ Real.exp 4 := by
    have h1 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    have h2 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    have h3 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hgt

private lemma summable_damped_sine_abs {H : ℝ} (hH : 1 ≤ H) (u₀ : ℝ) :
    Summable (fun k : ℕ ↦
      |(2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
        (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
        Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))|) := by
  have hS₂ : Summable (fun k : ℕ ↦ 2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) :=
    (Complex.summable_inv_quarter_add_zetaZeroPosOrd_sq.mul_left 2).congr fun _ ↦ by ring
  refine (hS₂.mul_right (2 * H ^ 2)).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  set t := Complex.zetaZeroPosOrd k
  have ht : 0 < t := Complex.zetaZeroPosOrd_pos k
  have hH_pos : 0 < H := by linarith
  have hexp_le : t * Real.exp (-(t ^ 2 / (2 * H ^ 2))) ≤ 2 * H ^ 2 := by
    have h1 : t ^ 2 / (2 * H ^ 2) + 1 ≤ Real.exp (t ^ 2 / (2 * H ^ 2)) := by
      linarith [Real.add_one_le_exp (t ^ 2 / (2 * H ^ 2))]
    have h2 : t ^ 2 + 2 * H ^ 2 ≤ 2 * H ^ 2 * Real.exp (t ^ 2 / (2 * H ^ 2)) := by
      have hmul : 2 * H ^ 2 * (t ^ 2 / (2 * H ^ 2) + 1) = t ^ 2 + 2 * H ^ 2 := by
        field_simp [hH_pos.ne']
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * H ^ 2)
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_pos_of_pos hH_pos]
  rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht,
    abs_of_pos (by positivity : 0 < 1 / 4 + t ^ 2), abs_of_pos (Real.exp_pos _)]
  calc 2 * t * |Real.sin (t * u₀)| / (1 / 4 + t ^ 2) * Real.exp (-(t ^ 2 / (2 * H ^ 2)))
      ≤ 2 * t * 1 / (1 / 4 + t ^ 2) * Real.exp (-(t ^ 2 / (2 * H ^ 2))) := by
        gcongr; exact Real.abs_sin_le_one _
    _ = (2 / (1 / 4 + t ^ 2)) * (t * Real.exp (-(t ^ 2 / (2 * H ^ 2)))) := by ring
    _ ≤ (2 / (1 / 4 + t ^ 2)) * (2 * H ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma damped_sine_tail_bound {T₁ H : ℝ} (hT₁ : 100 ≤ T₁)
    (hN : ∀ T : ℝ, T₁ ≤ T →
      (9 / 10 : ℝ) * ((T / (2 * Real.pi)) * Real.log T) ≤ (Complex.zetaZeroCount T : ℝ) ∧
      (Complex.zetaZeroCount T : ℝ) ≤ (11 / 10 : ℝ) * ((T / (2 * Real.pi)) * Real.log T))
    (hH : max T₁ 2000 ≤ H) (u₀ : ℝ) :
    ∑' k : ℕ, (if Complex.zetaZeroCount (3 * H) ≤ k then
        |(2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
          (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
          Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))| else 0) ≤
      (6 / 1000 : ℝ) * Real.log H := by
  have hH_ge : 2000 ≤ H := (le_max_right _ _).trans hH
  have hH_T₁ : T₁ ≤ H := (le_max_left _ _).trans hH
  have hH_pos : 0 < H := by linarith
  have hlogH_ge1 : 1 ≤ Real.log H := by
    have : Real.exp 1 ≤ H := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 1) this
  set a : ℕ → ℝ := fun k ↦
    |(2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
      (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
      Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))|
  have ha_nn : ∀ k, 0 ≤ a k := fun _ ↦ abs_nonneg _
  have ha_summ : Summable a := summable_damped_sine_abs (by linarith) u₀
  have ha_if_summ : Summable (fun k : ℕ ↦ if Complex.zetaZeroCount (3 * H) ≤ k then a k else 0) :=
    ha_summ.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact ha_nn k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact ha_nn k])
  -- Helper bound for a single term with m * H ≤ t_k
  have ha_term : ∀ (m k : ℕ), 1 ≤ m → (m : ℝ) * H ≤ Complex.zetaZeroPosOrd k →
      a k ≤ (2 / ((m : ℝ) * H)) * Real.exp (-((m : ℝ) ^ 2 / 2)) := by
    intro m k hm ht
    set t := Complex.zetaZeroPosOrd k
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < t := Complex.zetaZeroPosOrd_pos k
    have hdiv_le : 2 * t / (1 / 4 + t ^ 2) ≤ 2 / ((m : ℝ) * H) := by
      have h1 : 2 * t / (1 / 4 + t ^ 2) ≤ 2 / t := by
        rw [div_le_div_iff₀ (by positivity) ht_pos]; nlinarith
      exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ht)
    have hexp_le : Real.exp (-(t ^ 2 / (2 * H ^ 2))) ≤ Real.exp (-((m : ℝ) ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      have hsq : ((m : ℝ) * H) ^ 2 ≤ t ^ 2 := by nlinarith [mul_pos hm_pos hH_pos]
      rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    dsimp only [a]
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht_pos,
      abs_of_pos (by positivity : 0 < 1 / 4 + t ^ 2), abs_of_pos (Real.exp_pos _)]
    calc 2 * t * |Real.sin (t * u₀)| / (1 / 4 + t ^ 2) * Real.exp (-(t ^ 2 / (2 * H ^ 2)))
        ≤ 2 * t * 1 / (1 / 4 + t ^ 2) * Real.exp (-(t ^ 2 / (2 * H ^ 2))) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (2 * t / (1 / 4 + t ^ 2)) * Real.exp (-(t ^ 2 / (2 * H ^ 2))) := by ring
      _ ≤ (2 / ((m : ℝ) * H)) * Real.exp (-((m : ℝ) ^ 2 / 2)) :=
          mul_le_mul hdiv_le hexp_le (Real.exp_pos _).le (by positivity)
  -- Block m = 3: [3H, 4H)
  have hblock3 : ∑ k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H)) (Complex.zetaZeroCount (4 * H)),
      a k ≤ (4 / 1000 : ℝ) * Real.log H := by
    have hterm : ∀ k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H)) (Complex.zetaZeroCount (4 * H)),
        a k ≤ (2 / (3 * H)) * Real.exp (-(9 / 2 : ℝ)) := by
      intro k hk
      have h1 := le_zetaZeroPosOrd_of_count_le (Finset.mem_Ico.mp hk).1
      simpa [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℝ) ^ 2 / 2 = 9 / 2 by norm_num] using
        ha_term 3 k (by omega) (by simpa using h1)
    have hsum_le : ∑ k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H)) (Complex.zetaZeroCount (4 * H)),
        a k ≤ ((Complex.zetaZeroCount (4 * H) - Complex.zetaZeroCount (3 * H) : ℕ) : ℝ) *
          ((2 / (3 * H)) * Real.exp (-(9 / 2 : ℝ))) := by
      calc ∑ k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H)) (Complex.zetaZeroCount (4 * H)), a k
          ≤ ∑ _k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H)) (Complex.zetaZeroCount (4 * H)),
              ((2 / (3 * H)) * Real.exp (-(9 / 2 : ℝ))) := Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hmono34 : Complex.zetaZeroCount (3 * H) ≤ Complex.zetaZeroCount (4 * H) :=
      Complex.zetaZeroCount_mono (by linarith)
    have hcnt : ((Complex.zetaZeroCount (4 * H) - Complex.zetaZeroCount (3 * H) : ℕ) : ℝ) ≤
        (13 / 5 : ℝ) * ((H / (2 * Real.pi)) * Real.log H) := by
      rw [Nat.cast_sub hmono34]
      have h4 := (hN (4 * H) (by linarith)).2
      have h3 := (hN (3 * H) (by linarith)).1
      have hlog4 : Real.log (4 * H) ≤ (6 / 5 : ℝ) * Real.log H := by
        rw [Real.log_mul (by norm_num) hH_pos.ne']
        have h4pow : (4 : ℝ) ^ 5 ≤ H := by linarith
        have hlog4_le : 5 * Real.log 4 ≤ Real.log H := by
          calc 5 * Real.log 4 = Real.log ((4 : ℝ) ^ 5) := by rw [Real.log_pow]; norm_num
            _ ≤ Real.log H := Real.log_le_log (by positivity) h4pow
        linarith
      have hlog3 : Real.log H ≤ Real.log (3 * H) :=
        Real.log_le_log hH_pos (by linarith)
      have h4' : (Complex.zetaZeroCount (4 * H) : ℝ) ≤
          (11 / 10 : ℝ) * ((4 * H / (2 * Real.pi)) * ((6 / 5 : ℝ) * Real.log H)) :=
        h4.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog4 (by positivity)) (by norm_num))
      have h3' : (9 / 10 : ℝ) * ((3 * H / (2 * Real.pi)) * Real.log H) ≤
          (Complex.zetaZeroCount (3 * H) : ℝ) :=
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog3 (by positivity)) (by norm_num)).trans h3
      have hcalc : (11 / 10 : ℝ) * ((4 * H / (2 * Real.pi)) * ((6 / 5 : ℝ) * Real.log H)) -
          (9 / 10 : ℝ) * ((3 * H / (2 * Real.pi)) * Real.log H) =
          (129 / 50 : ℝ) * ((H / (2 * Real.pi)) * Real.log H) := by ring
      have hpos_fac : 0 ≤ (H / (2 * Real.pi)) * Real.log H := by positivity
      nlinarith
    have hexp := exp_neg_nine_halves_lt
    calc ∑ k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H)) (Complex.zetaZeroCount (4 * H)), a k
        ≤ ((13 / 5 : ℝ) * ((H / (2 * Real.pi)) * Real.log H)) *
            ((2 / (3 * H)) * (1 / 87 : ℝ)) := by
          refine hsum_le.trans (mul_le_mul hcnt
            (mul_le_mul_of_nonneg_left hexp.le (by positivity))
            (by positivity) (by positivity))
      _ = (13 / (5 * 3 * 87 * Real.pi)) * Real.log H := by field_simp [hH_pos.ne', Real.pi_pos.ne']
      _ ≤ (4 / 1000 : ℝ) * Real.log H := by
          have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hc : 13 / (5 * 3 * 87 * Real.pi) ≤ 4 / 1000 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact mul_le_mul_of_nonneg_right hc (by linarith)
  -- Block j ↦ m = j + 4: [(j+4)H, (j+5)H)
  have hblock_ge4 : ∀ j : ℕ,
      ∑ k ∈ Finset.Ico (Complex.zetaZeroCount (((j + 4 : ℕ) : ℝ) * H))
          (Complex.zetaZeroCount (((j + 5 : ℕ) : ℝ) * H)), a k ≤
        (11 / 7500 : ℝ) * (1 / 8 : ℝ) ^ j * Real.log H := by
    intro j
    set m : ℕ := j + 4
    have hm4 : 4 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ k ∈ Finset.Ico (Complex.zetaZeroCount ((m : ℝ) * H))
        (Complex.zetaZeroCount (((m + 1 : ℕ) : ℝ) * H)),
        a k ≤ (2 / ((m : ℝ) * H)) * Real.exp (-((m : ℝ) ^ 2 / 2)) := fun k hk ↦
      ha_term m k (by omega) (le_zetaZeroPosOrd_of_count_le (Finset.mem_Ico.mp hk).1)
    have hsum_le : ∑ k ∈ Finset.Ico (Complex.zetaZeroCount ((m : ℝ) * H))
        (Complex.zetaZeroCount (((m + 1 : ℕ) : ℝ) * H)), a k ≤
        (Complex.zetaZeroCount (((m + 1 : ℕ) : ℝ) * H) : ℝ) *
          ((2 / ((m : ℝ) * H)) * Real.exp (-((m : ℝ) ^ 2 / 2))) := by
      calc ∑ k ∈ Finset.Ico (Complex.zetaZeroCount ((m : ℝ) * H))
              (Complex.zetaZeroCount (((m + 1 : ℕ) : ℝ) * H)), a k
          ≤ ∑ _k ∈ Finset.Ico (Complex.zetaZeroCount ((m : ℝ) * H))
              (Complex.zetaZeroCount (((m + 1 : ℕ) : ℝ) * H)),
              ((2 / ((m : ℝ) * H)) * Real.exp (-((m : ℝ) ^ 2 / 2))) := Finset.sum_le_sum hterm
        _ = ((Complex.zetaZeroCount (((m + 1 : ℕ) : ℝ) * H) -
              Complex.zetaZeroCount ((m : ℝ) * H) : ℕ) : ℝ) *
              ((2 / ((m : ℝ) * H)) * Real.exp (-((m : ℝ) ^ 2 / 2))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    have hNm1 : (Complex.zetaZeroCount (((m + 1 : ℕ) : ℝ) * H) : ℝ) ≤
        (11 / 10 : ℝ) * ((((m + 1 : ℕ) : ℝ) * H / (2 * Real.pi)) *
          (((m + 1 : ℕ) : ℝ) * Real.log H)) := by
      have hup := (hN (((m + 1 : ℕ) : ℝ) * H) (by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        nlinarith)).2
      have hlog : Real.log (((m + 1 : ℕ) : ℝ) * H) ≤ ((m + 1 : ℕ) : ℝ) * Real.log H := by
        rw [Real.log_mul (by positivity) hH_pos.ne']
        have h1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
          rw [Nat.cast_add, Nat.cast_one] at this ⊢
          linarith
        rw [Nat.cast_add, Nat.cast_one] at h1 ⊢
        nlinarith
      exact hup.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (by positivity)) (by norm_num))
    have hexp_m : Real.exp (-((m : ℝ) ^ 2 / 2)) ≤ (1 / 2500 : ℝ) * (1 / 16 : ℝ) ^ j := by
      have hsq : (8 : ℝ) + 4 * (j : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
        have hm_eq : (m : ℝ) = (j : ℝ) + 4 := by exact_mod_cast rfl
        rw [hm_eq]; nlinarith [sq_nonneg (j : ℝ)]
      calc Real.exp (-((m : ℝ) ^ 2 / 2))
          ≤ Real.exp (-(8 + 4 * (j : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-8 : ℝ) * (Real.exp (-4 : ℝ)) ^ j := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ (1 / 2500 : ℝ) * (1 / 16 : ℝ) ^ j :=
            mul_le_mul exp_neg_eight_lt.le
              (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_four_le j)
              (by positivity) (by norm_num)
    have hpoly : (((m + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ)) ≤ 10 * (2 : ℝ) ^ j := by
      have hpow2_all : ∀ n : ℕ, (n : ℝ) + 5 ≤ 5 * (2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ k ih =>
          push_cast; rw [pow_succ]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          linarith
      have hpow2 := hpow2_all j
      have hm_eq : (m : ℝ) = (j : ℝ) + 4 := by exact_mod_cast rfl
      rw [div_le_iff₀ hm_pos]
      have hmp1 : ((m + 1 : ℕ) : ℝ) = (j : ℝ) + 5 := by push_cast [hm_eq]; ring
      rw [hmp1, hm_eq]
      nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
    calc ∑ k ∈ Finset.Ico (Complex.zetaZeroCount ((m : ℝ) * H))
            (Complex.zetaZeroCount (((m + 1 : ℕ) : ℝ) * H)), a k
        ≤ ((11 / 10 : ℝ) * ((((m + 1 : ℕ) : ℝ) * H / (2 * Real.pi)) *
            (((m + 1 : ℕ) : ℝ) * Real.log H))) *
            ((2 / ((m : ℝ) * H)) * ((1 / 2500 : ℝ) * (1 / 16 : ℝ) ^ j)) :=
          hsum_le.trans (mul_le_mul hNm1
            (mul_le_mul_of_nonneg_left hexp_m (by positivity))
            (by positivity) (by positivity))
      _ = (11 / (10 * 2500 * Real.pi)) * ((((m + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ)) * (1 / 16 : ℝ) ^ j) *
            Real.log H := by field_simp [hH_pos.ne', hm_pos.ne', Real.pi_pos.ne']
      _ ≤ (11 / (10 * 2500 * 3)) * ((10 * (2 : ℝ) ^ j) * (1 / 16 : ℝ) ^ j) * Real.log H := by
          have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have h1 : 11 / (10 * 2500 * Real.pi) ≤ 11 / (10 * 2500 * 3) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          have h2 : (((m + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ)) * (1 / 16 : ℝ) ^ j ≤
              (10 * (2 : ℝ) ^ j) * (1 / 16 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (by positivity) (by positivity)) (by linarith)
      _ = (11 / 7500 : ℝ) * (1 / 8 : ℝ) ^ j * Real.log H := by
          have hpow : (2 : ℝ) ^ j * (1 / 16 : ℝ) ^ j = (1 / 8 : ℝ) ^ j := by
            rw [← mul_pow]; norm_num
          calc (11 / (10 * 2500 * 3)) * (10 * (2 : ℝ) ^ j * (1 / 16 : ℝ) ^ j) * Real.log H
              = (11 / 7500 : ℝ) * ((2 : ℝ) ^ j * (1 / 16 : ℝ) ^ j) * Real.log H := by ring
            _ = (11 / 7500 : ℝ) * (1 / 8 : ℝ) ^ j * Real.log H := by rw [hpow]
  have htele_all : ∀ K : ℕ,
      ∑ k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H))
        (Complex.zetaZeroCount (((K + 4 : ℕ) : ℝ) * H)), a k =
      (∑ k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H)) (Complex.zetaZeroCount (4 * H)), a k) +
      ∑ j ∈ Finset.range K,
        ∑ k ∈ Finset.Ico (Complex.zetaZeroCount (((j + 4 : ℕ) : ℝ) * H))
          (Complex.zetaZeroCount (((j + 5 : ℕ) : ℝ) * H)), a k := by
    intro K
    induction K with
    | zero => simp
    | succ n ih =>
      have h1 : Complex.zetaZeroCount (3 * H) ≤
          Complex.zetaZeroCount (((n + 4 : ℕ) : ℝ) * H) :=
        Complex.zetaZeroCount_mono (by
          have : (3 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 4)
          nlinarith)
      have h2 : Complex.zetaZeroCount (((n + 4 : ℕ) : ℝ) * H) ≤
          Complex.zetaZeroCount (((n + 5 : ℕ) : ℝ) * H) :=
        Complex.zetaZeroCount_mono (by
          have : ((n + 4 : ℕ) : ℝ) ≤ ((n + 5 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n + 4 ≤ n + 5)
          nlinarith)
      rw [Finset.sum_range_succ, ← add_assoc, ← ih,
        show n + 1 + 4 = n + 5 by omega,
        Finset.sum_Ico_consecutive a h1 h2]
  -- Bound every partial sum ∑ k ∈ Finset.range N by (6/1000) * log H
  refine ha_if_summ.tsum_le_of_sum_range_le fun N ↦ ?_
  -- Choose J large enough that N ≤ zetaZeroCount ((J + 4) * H)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, N ≤ Complex.zetaZeroCount (((J + 4 : ℕ) : ℝ) * H) := by
    have htend := Complex.tendsto_zetaZeroCount_atTop
    rw [tendsto_atTop_atTop] at htend
    obtain ⟨M, hM⟩ := htend N
    refine ⟨Nat.ceil (max M 0 / H), hM _ ?_⟩
    have h1 : max M 0 / H ≤ (Nat.ceil (max M 0 / H) : ℝ) := Nat.le_ceil _
    have h2 : max M 0 ≤ (Nat.ceil (max M 0 / H) : ℝ) * H := (div_le_iff₀ hH_pos).mp h1
    have h3 : (Nat.ceil (max M 0 / H) : ℝ) ≤ ((Nat.ceil (max M 0 / H) + 4 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ 4
    have h4 : (Nat.ceil (max M 0 / H) : ℝ) * H ≤ ((Nat.ceil (max M 0 / H) + 4 : ℕ) : ℝ) * H :=
      mul_le_mul_of_nonneg_right h3 hH_pos.le
    exact (le_max_left M 0).trans (h2.trans h4)
  have hsub : ∑ k ∈ Finset.range N, (if Complex.zetaZeroCount (3 * H) ≤ k then a k else 0) ≤
      ∑ k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H))
        (Complex.zetaZeroCount (((J + 4 : ℕ) : ℝ) * H)), a k := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ ha_nn k)
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_Ico.mpr ⟨hk.2, hk.1.trans_le hJ⟩
  have hgeom : ∑ j ∈ Finset.range J, ((11 / 7500 : ℝ) * (1 / 8 : ℝ) ^ j * Real.log H) ≤
      (2 / 1000 : ℝ) * Real.log H := by
    have hpull : ∑ j ∈ Finset.range J, ((11 / 7500 : ℝ) * (1 / 8 : ℝ) ^ j * Real.log H) =
        ((11 / 7500 : ℝ) * Real.log H) * ∑ j ∈ Finset.range J, (1 / 8 : ℝ) ^ j := by
      rw [Finset.mul_sum]; congr 1; ext j; ring
    rw [hpull]
    have hgs : ∑ j ∈ Finset.range J, (1 / 8 : ℝ) ^ j ≤ 8 / 7 := by
      rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1),
        show (1 / 8 : ℝ) - 1 = -(7 / 8) by norm_num]
      have hnn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ J := by positivity
      linarith
    have hle := mul_le_mul_of_nonneg_left hgs (show 0 ≤ (11 / 7500 : ℝ) * Real.log H by positivity)
    linarith
  calc ∑ k ∈ Finset.range N, (if Complex.zetaZeroCount (3 * H) ≤ k then a k else 0)
      ≤ (∑ k ∈ Finset.Ico (Complex.zetaZeroCount (3 * H)) (Complex.zetaZeroCount (4 * H)), a k) +
          ∑ j ∈ Finset.range J,
            ∑ k ∈ Finset.Ico (Complex.zetaZeroCount (((j + 4 : ℕ) : ℝ) * H))
              (Complex.zetaZeroCount (((j + 5 : ℕ) : ℝ) * H)), a k := hsub.trans_eq (htele_all J)
    _ ≤ (4 / 1000 : ℝ) * Real.log H +
          ∑ j ∈ Finset.range J, ((11 / 7500 : ℝ) * (1 / 8 : ℝ) ^ j * Real.log H) :=
        add_le_add hblock3 (Finset.sum_le_sum fun j _ ↦ hblock_ge4 j)
    _ ≤ (4 / 1000 : ℝ) * Real.log H + (2 / 1000 : ℝ) * Real.log H := add_le_add le_rfl hgeom
    _ = (6 / 1000 : ℝ) * Real.log H := by ring

private lemma damped_sine_main_lower {T₁ H δ A sgn : ℝ} {m : ℕ}
    {j : Fin (Complex.zetaZeroCount (3 * H)) → ℤ}
    (hT₁_ge : 100 ≤ T₁)
    (hN : ∀ T : ℝ, T₁ ≤ T →
      (9 / 10 : ℝ) * ((T / (2 * Real.pi)) * Real.log T) ≤ (Complex.zetaZeroCount T : ℝ) ∧
      (Complex.zetaZeroCount T : ℝ) ≤ (11 / 10 : ℝ) * ((T / (2 * Real.pi)) * Real.log T))
    (hH_T₁ : 2 * T₁ ≤ H) (hH_2000 : 2000 ≤ H)
    (hδ_pos : 0 < δ) (hδ_le_t0 : δ ≤ Complex.zetaZeroPosOrd 0 / 2) (hδ_le_20 : δ ≤ 1 / 20)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hdir_rad : ∀ k : ℕ, (hk : k < Complex.zetaZeroCount (3 * H)) →
      |(m : ℝ) * (Complex.zetaZeroPosOrd k * A) - 2 * Real.pi * (j ⟨k, hk⟩ : ℝ)| < δ / H) :
    (3 / 1000 : ℝ) * Real.log H ≤
      sgn * (-(∑' k : ℕ,
        (2 * Complex.zetaZeroPosOrd k *
            Real.sin (Complex.zetaZeroPosOrd k * ((m : ℝ) * A - sgn / H))) /
          (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
          Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2))))) := by
  have hH_pos : 0 < H := by linarith
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let d : ℕ := Complex.zetaZeroCount (3 * H)
  set u₀ : ℝ := (m : ℝ) * A - sgn / H
  set f : ℕ → ℝ := fun k ↦
    (2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
      (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
      Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))
  have hf_summ : Summable f := (summable_damped_sine_abs (by linarith) u₀).of_abs
  have hsplit : (∑' k : ℕ, f k) =
      (∑ k ∈ Finset.range d, f k) + ∑' k : ℕ, (if d ≤ k then f k else 0) := by
    have h1 := hf_summ.sum_add_tsum_nat_add d
    rw [← h1]
    congr 1
    have hsub : Summable (fun k : ℕ ↦ if d ≤ k then f k else 0) :=
      (summable_damped_sine_abs (H := H) (by linarith) u₀).of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs]; split_ifs <;> [exact le_rfl; (rw [abs_zero]; exact abs_nonneg _)]
    have h2 := hsub.sum_add_tsum_nat_add d
    have hzero : ∑ k ∈ Finset.range d, (if d ≤ k then f k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have : ¬ d ≤ k := not_le.mpr (Finset.mem_range.mp hk)
        simp [this]
    rw [hzero, zero_add] at h2
    rw [← h2]; congr 1; ext k; simp [Nat.le_add_left d k]
  have htail_bd : |∑' k : ℕ, (if d ≤ k then f k else 0)| ≤ (6 / 1000 : ℝ) * Real.log H := by
    have hsub : Summable (fun k : ℕ ↦ if d ≤ k then f k else 0) :=
      (summable_damped_sine_abs (H := H) (by linarith) u₀).of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs]; split_ifs <;> [exact le_rfl; (rw [abs_zero]; exact abs_nonneg _)]
    calc |∑' k : ℕ, (if d ≤ k then f k else 0)|
        ≤ ∑' k : ℕ, |if d ≤ k then f k else 0| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub.norm
      _ = ∑' k : ℕ, (if d ≤ k then |f k| else 0) := by
          congr 1; ext k; split_ifs <;> simp
      _ ≤ (6 / 1000 : ℝ) * Real.log H :=
          damped_sine_tail_bound hT₁_ge hN (max_le (by linarith) hH_2000) u₀
  have hδH : δ / H ≤ 1 / 20 := by
    calc δ / H ≤ δ / 1 := div_le_div_of_nonneg_left hδ_pos.le one_pos (by linarith)
      _ = δ := div_one _
      _ ≤ 1 / 20 := hδ_le_20
  have hterm_nn : ∀ k ∈ Finset.range d, 0 ≤ (-sgn) * f k := by
    intro k hk
    have hkd : k < d := Finset.mem_range.mp hk
    set t := Complex.zetaZeroPosOrd k
    have ht_ge : Complex.zetaZeroPosOrd 0 ≤ t := Complex.zetaZeroPosOrd_mono (Nat.zero_le k)
    have ht_lt : t < 3 * H := zetaZeroPosOrd_lt_of_lt_count hkd
    set θ : ℝ := t * u₀ - 2 * Real.pi * (j ⟨k, hkd⟩ : ℝ)
    have hsin_eq : Real.sin (t * u₀) = Real.sin θ := by
      have h1 : t * u₀ = θ + (j ⟨k, hkd⟩ : ℤ) * (2 * Real.pi) := by dsimp only [θ]; ring
      rw [h1, Real.sin_add_int_mul_two_pi]
    have herr : -(δ / H) < (m : ℝ) * (t * A) - 2 * Real.pi * (j ⟨k, hkd⟩ : ℝ) ∧
        (m : ℝ) * (t * A) - 2 * Real.pi * (j ⟨k, hkd⟩ : ℝ) < δ / H :=
      abs_lt.mp (hdir_rad k hkd)
    have hθ_eq : θ = ((m : ℝ) * (t * A) - 2 * Real.pi * (j ⟨k, hkd⟩ : ℝ)) - sgn * (t / H) := by
      dsimp only [θ, u₀]; ring
    have hδ_lt_t : δ / H < t / H :=
      div_lt_div_of_pos_right (by linarith [Complex.zetaZeroPosOrd_pos 0]) hH_pos
    have htH_lt3 : t / H < 3 := (div_lt_iff₀ hH_pos).mpr ht_lt
    have hsin_sign : 0 ≤ (-sgn) * Real.sin (t * u₀) := by
      rw [hsin_eq]
      rcases hsgn with rfl | rfl
      · have h1 : -θ ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by linarith, by linarith [Real.pi_gt_d2]⟩
        have := Real.sin_nonneg_of_mem_Icc h1
        rw [Real.sin_neg] at this; linarith
      · have h1 : θ ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by linarith, by linarith [Real.pi_gt_d2]⟩
        have := Real.sin_nonneg_of_mem_Icc h1
        linarith
    dsimp only [f]
    have hrearr : (-sgn) * ((2 * t * Real.sin (t * u₀)) / (1 / 4 + t ^ 2) *
        Real.exp (-(t ^ 2 / (2 * H ^ 2)))) =
        ((-sgn) * Real.sin (t * u₀)) *
          ((2 * t / (1 / 4 + t ^ 2)) * Real.exp (-(t ^ 2 / (2 * H ^ 2)))) := by ring
    rw [hrearr]
    exact mul_nonneg hsin_sign
      (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Complex.zetaZeroPosOrd_pos k).le)
        (by positivity)) (Real.exp_pos _).le)
  set I_main := Finset.Ico (Complex.zetaZeroCount (11 * H / 20))
    (Complex.zetaZeroCount (11 * H / 8))
  have hsub_main : I_main ⊆ Finset.range d := by
    intro k hk
    rw [Finset.mem_range]
    exact (Finset.mem_Ico.mp hk).2.trans_le (Complex.zetaZeroCount_mono (by linarith))
  have hmain_term : ∀ k ∈ I_main,
      (8 / (11 * H)) * (2 / 5 : ℝ) * (1 / 3 : ℝ) ≤ (-sgn) * f k := by
    intro k hk
    have hk_lo := le_zetaZeroPosOrd_of_count_le (Finset.mem_Ico.mp hk).1
    have hk_hi := zetaZeroPosOrd_lt_of_lt_count (Finset.mem_Ico.mp hk).2
    have hkd : k < d := Finset.mem_range.mp (hsub_main hk)
    set t := Complex.zetaZeroPosOrd k
    have ht_pos : 0 < t := Complex.zetaZeroPosOrd_pos k
    set θ : ℝ := t * u₀ - 2 * Real.pi * (j ⟨k, hkd⟩ : ℝ)
    have hsin_eq : Real.sin (t * u₀) = Real.sin θ := by
      have h1 : t * u₀ = θ + (j ⟨k, hkd⟩ : ℤ) * (2 * Real.pi) := by dsimp only [θ]; ring
      rw [h1, Real.sin_add_int_mul_two_pi]
    have herr : -(δ / H) < (m : ℝ) * (t * A) - 2 * Real.pi * (j ⟨k, hkd⟩ : ℝ) ∧
        (m : ℝ) * (t * A) - 2 * Real.pi * (j ⟨k, hkd⟩ : ℝ) < δ / H :=
      abs_lt.mp (hdir_rad k hkd)
    have hθ_eq : θ = ((m : ℝ) * (t * A) - 2 * Real.pi * (j ⟨k, hkd⟩ : ℝ)) - sgn * (t / H) := by
      dsimp only [θ, u₀]; ring
    have htH_lo : (11 / 20 : ℝ) ≤ t / H := (le_div_iff₀ hH_pos).mpr (by linarith)
    have htH_hi : t / H ≤ 11 / 8 := (div_le_iff₀ hH_pos).mpr (by linarith)
    have hsin_ge : (2 / 5 : ℝ) ≤ (-sgn) * Real.sin (t * u₀) := by
      rw [hsin_eq]
      rcases hsgn with rfl | rfl
      · have h1 := sin_ge_two_fifths_of_mem_Icc (x := -θ) (by linarith) (by linarith)
        rw [Real.sin_neg] at h1; linarith
      · have h1 := sin_ge_two_fifths_of_mem_Icc (x := θ) (by linarith) (by linarith)
        linarith
    have hdiv_ge : 8 / (11 * H) ≤ 2 * t / (1 / 4 + t ^ 2) := by
      have ht1 : 1 ≤ t := by linarith
      have h1 : 1 / t ≤ 2 * t / (1 / 4 + t ^ 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      have h2 : 8 / (11 * H) ≤ 1 / t := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
      exact h2.trans h1
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(t ^ 2 / (2 * H ^ 2))) := by
      have hsq : t ^ 2 / (2 * H ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have h1 : Real.exp (-1 : ℝ) ≤ Real.exp (-(t ^ 2 / (2 * H ^ 2))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      exact h2.trans h1
    dsimp only [f]
    have hrearr : (-sgn) * ((2 * t * Real.sin (t * u₀)) / (1 / 4 + t ^ 2) *
        Real.exp (-(t ^ 2 / (2 * H ^ 2)))) =
        (2 * t / (1 / 4 + t ^ 2)) * ((-sgn) * Real.sin (t * u₀)) *
          Real.exp (-(t ^ 2 / (2 * H ^ 2))) := by ring
    rw [hrearr]
    exact mul_le_mul (mul_le_mul hdiv_ge hsin_ge (by norm_num) (by positivity))
      hexp_ge (by norm_num) (mul_nonneg (by positivity) (by linarith))
  have hcnt_main : (6 / 10 : ℝ) * ((H / (2 * Real.pi)) * Real.log H) ≤ (I_main.card : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub (Complex.zetaZeroCount_mono (by linarith))]
    have hhi := (hN (11 * H / 8) (by linarith)).1
    have hlo := (hN (11 * H / 20) (by linarith)).2
    have hlog_hi : Real.log H ≤ Real.log (11 * H / 8) :=
      Real.log_le_log hH_pos (by linarith)
    have hlog_lo : Real.log (11 * H / 20) ≤ Real.log H :=
      Real.log_le_log (by positivity) (by linarith)
    have hhi' : (9 / 10 : ℝ) * ((11 * H / 8 / (2 * Real.pi)) * Real.log H) ≤
        (Complex.zetaZeroCount (11 * H / 8) : ℝ) :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_hi (by positivity)) (by norm_num)).trans hhi
    have hlo' : (Complex.zetaZeroCount (11 * H / 20) : ℝ) ≤
        (11 / 10 : ℝ) * ((11 * H / 20 / (2 * Real.pi)) * Real.log H) :=
      hlo.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_lo (by positivity)) (by norm_num))
    have hpos_fac : 0 ≤ (H / (2 * Real.pi)) * Real.log H := by positivity
    have hcalc : (9 / 10 : ℝ) * ((11 * H / 8 / (2 * Real.pi)) * Real.log H) -
        (11 / 10 : ℝ) * ((11 * H / 20 / (2 * Real.pi)) * Real.log H) =
        (253 / 400 : ℝ) * ((H / (2 * Real.pi)) * Real.log H) := by ring
    nlinarith
  have hmain_ge : (9 / 1000 : ℝ) * Real.log H ≤ ∑ k ∈ Finset.range d, (-sgn) * f k := by
    calc (9 / 1000 : ℝ) * Real.log H
        ≤ ((6 / 10 : ℝ) * ((H / (2 * Real.pi)) * Real.log H)) *
            ((8 / (11 * H)) * (2 / 5 : ℝ) * (1 / 3 : ℝ)) := by
          have hsimp : ((6 / 10 : ℝ) * ((H / (2 * Real.pi)) * Real.log H)) *
              ((8 / (11 * H)) * (2 / 5 : ℝ) * (1 / 3 : ℝ)) =
              (8 / (275 * Real.pi)) * Real.log H := by
            field_simp [hH_pos.ne', Real.pi_pos.ne']; ring
          rw [hsimp]
          have hc : (9 / 1000 : ℝ) ≤ 8 / (275 * Real.pi) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith [Real.pi_lt_d2]
          exact mul_le_mul_of_nonneg_right hc hlogH_pos.le
      _ ≤ (I_main.card : ℝ) * ((8 / (11 * H)) * (2 / 5 : ℝ) * (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcnt_main (by positivity)
      _ = ∑ _k ∈ I_main, ((8 / (11 * H)) * (2 / 5 : ℝ) * (1 / 3 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ I_main, (-sgn) * f k := Finset.sum_le_sum hmain_term
      _ ≤ ∑ k ∈ Finset.range d, (-sgn) * f k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_main (fun k hk _ ↦ hterm_nn k hk)
  rw [hsplit]
  have hrearr : sgn * -((∑ k ∈ Finset.range d, f k) + ∑' k : ℕ, (if d ≤ k then f k else 0)) =
      (∑ k ∈ Finset.range d, (-sgn) * f k) - sgn * (∑' k : ℕ, (if d ≤ k then f k else 0)) := by
    rw [← Finset.mul_sum]; ring
  rw [hrearr]
  have htail_sgn : sgn * (∑' k : ℕ, (if d ≤ k then f k else 0)) ≤ (6 / 1000 : ℝ) * Real.log H := by
    calc sgn * (∑' k : ℕ, (if d ≤ k then f k else 0))
        ≤ |sgn * (∑' k : ℕ, (if d ≤ k then f k else 0))| := le_abs_self _
      _ = |∑' k : ℕ, (if d ≤ k then f k else 0)| := by rw [abs_mul, hsgn_abs, one_mul]
      _ ≤ (6 / 1000 : ℝ) * Real.log H := htail_bd
  linarith

private lemma littlewood_theta_oscillation_of_rh_sign {C_err X₀ H A sgn : ℝ} {q m : ℕ}
    (hgauss : ∀ H' u₀ : ℝ, 4 ≤ H' → 6 * Real.log H' + 10 ≤ u₀ →
      |(∫ v in (-1 : ℝ)..1,
          ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
            Real.exp ((u₀ + v) / 2)) * PaperLib.LSeries.gaussianKernel H' v) -
        (-(∑' k : ℕ,
            (2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
              (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
              Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H' ^ 2)))))| ≤ C_err)
    (hH_2000 : 2000 ≤ H) (hlogH_ge : 2000 * (C_err + Real.log 4 + 10) ≤ Real.log H)
    (hA_X0 : max X₀ 27 ≤ A) (hA_log : 6 * Real.log H + 100 ≤ A) (hA_le_H : A ≤ H)
    (hq_le_H2 : (q : ℝ) ≤ H ^ 2) (hd_le : (Complex.zetaZeroCount (3 * H) : ℝ) ≤ H * Real.log H)
    (hm_pos : 0 < m) (hm_le : m ≤ q ^ Complex.zetaZeroCount (3 * H))
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hsin_lower : (3 / 1000 : ℝ) * Real.log H ≤
      sgn * (-(∑' k : ℕ,
        (2 * Complex.zetaZeroPosOrd k *
            Real.sin (Complex.zetaZeroPosOrd k * ((m : ℝ) * A - sgn / H))) /
          (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
          Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))))) :
    ∃ x : ℝ, max X₀ 27 ≤ x ∧
      (1 / 2000 : ℝ) * Real.sqrt x * Real.log (Real.log (Real.log x)) <
        sgn * (Chebyshev.theta x - x) := by
  have hH_pos : 0 < H := by linarith
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hA_ge_27 : 27 ≤ A := (le_max_right _ _).trans hA_X0
  set d : ℕ := Complex.zetaZeroCount (3 * H)
  set u₀ : ℝ := (m : ℝ) * A - sgn / H
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
  have hneg_ge : -1 ≤ -(sgn / H) := by
    rcases hsgn with rfl | rfl
    · rw [neg_le_neg_iff]; exact (div_le_one hH_pos).mpr (by linarith)
    · rw [neg_div, neg_neg]
      have : 0 ≤ 1 / H := by positivity
      linarith
  have hu₀_ge : 6 * Real.log H + 10 ≤ u₀ := by nlinarith
  have hexp_ge_X0 : ∀ v ∈ Set.Icc (-1 : ℝ) 1, max X₀ 27 ≤ Real.exp (u₀ + v) := by
    intro v hv
    have h2 : A ≤ (m : ℝ) * A := by nlinarith
    have hu_ge : 20 ≤ u₀ + v := by linarith [hv.1, hA_ge_27]
    have hexp_sq : (u₀ + v) ^ 2 / 2 ≤ Real.exp (u₀ + v) := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u₀ + v) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    nlinarith [hv.1]
  have hlll_le : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      Real.log (Real.log (Real.log (Real.exp (u₀ + v)))) ≤ 3 * Real.log H := by
    intro v hv
    rw [Real.log_exp]
    have huv_le : u₀ + v ≤ Real.exp (H ^ 3) := by
      have hm_r : (m : ℝ) ≤ (q : ℝ) ^ d := by exact_mod_cast hm_le
      have hqd : (q : ℝ) ^ d ≤ H ^ (2 * d) := by
        calc (q : ℝ) ^ d ≤ (H ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hq_le_H2 d
          _ = H ^ (2 * d) := by rw [← pow_mul]
      have hu_le : u₀ + v ≤ H ^ (2 * d + 1) + 2 := by
        have h4 : -(sgn / H) + v ≤ 2 := by
          rcases hsgn with rfl | rfl
          · have : 0 ≤ 1 / H := by positivity
            linarith [hv.2]
          · rw [neg_div, neg_neg]
            have : 1 / H ≤ 1 := (div_le_one hH_pos).mpr (by linarith)
            linarith [hv.2]
        calc u₀ + v = (m : ℝ) * A + (-(sgn / H) + v) := by ring
          _ ≤ (q : ℝ) ^ d * H + 2 := by
              have := mul_le_mul hm_r hA_le_H (by linarith) (by positivity)
              linarith
          _ ≤ H ^ (2 * d) * H + 2 := by nlinarith
          _ = H ^ (2 * d + 1) + 2 := by rw [pow_succ]
      have hH_pow : H ^ (2 * d + 1) + 2 ≤ Real.exp (H ^ 3) := by
        have hlog_bd : ((2 * d + 1 : ℕ) : ℝ) * Real.log H + 1 ≤ H ^ 3 := by
          have hlogH_lt_H : Real.log H ≤ H :=
            (Real.log_le_sub_one_of_pos hH_pos).trans (by linarith)
          push_cast
          nlinarith [hd_le, hlogH_pos]
        have hpow_eq : H ^ (2 * d + 1) = Real.exp (((2 * d + 1 : ℕ) : ℝ) * Real.log H) := by
          rw [mul_comm _ (Real.log H), Real.exp_mul, Real.exp_log hH_pos, Real.rpow_natCast]
        have h2le : (2 : ℝ) ≤ Real.exp (((2 * d + 1 : ℕ) : ℝ) * Real.log H) := by
          have : (1 : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) * Real.log H := by
            have h1 : (1 : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
            have h2 : (1 : ℝ) ≤ Real.log H := by
              have : Real.exp 1 ≤ H := by linarith [Real.exp_one_lt_d9]
              calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 1) this
            nlinarith
          linarith [Real.add_one_le_exp (((2 * d + 1 : ℕ) : ℝ) * Real.log H)]
        calc H ^ (2 * d + 1) + 2
            ≤ 2 * Real.exp (((2 * d + 1 : ℕ) : ℝ) * Real.log H) := by rw [hpow_eq]; linarith
          _ ≤ Real.exp 1 * Real.exp (((2 * d + 1 : ℕ) : ℝ) * Real.log H) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le
          _ = Real.exp (((2 * d + 1 : ℕ) : ℝ) * Real.log H + 1) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (H ^ 3) := Real.exp_le_exp.mpr hlog_bd
      exact hu_le.trans hH_pow
    have huv_gt1 : 1 < u₀ + v := by linarith [hv.1, hu₀_ge]
    have hlog1 : Real.log (u₀ + v) ≤ H ^ 3 := by
      calc Real.log (u₀ + v) ≤ Real.log (Real.exp (H ^ 3)) :=
            Real.log_le_log (by linarith) huv_le
        _ = H ^ 3 := Real.log_exp _
    have hlog1_pos : 0 < Real.log (u₀ + v) := Real.log_pos huv_gt1
    calc Real.log (Real.log (u₀ + v))
        ≤ Real.log (H ^ 3) := Real.log_le_log hlog1_pos hlog1
      _ = 3 * Real.log H := by rw [Real.log_pow]; norm_num
  by_contra hnone
  push Not at hnone
  have hpt_psi : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      sgn * ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
        Real.exp ((u₀ + v) / 2)) ≤
        (3 / 2000 : ℝ) * Real.log H + (Real.log 4 + 6) := by
    intro v hv
    set x := Real.exp (u₀ + v)
    have hx_ge : max X₀ 27 ≤ x := hexp_ge_X0 v hv
    have hx_gt0 : 0 < x := by linarith [le_max_right X₀ 27]
    have hx_ge2 : 2 ≤ x := by linarith [le_max_right X₀ 27]
    have hsqrt_eq : Real.sqrt x = Real.exp ((u₀ + v) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_gt0, Real.log_exp]; congr 1; ring
    have h1 := hnone x hx_ge
    have h2 := hlll_le v hv
    have h3 : sgn * (Chebyshev.theta x - x) ≤ (3 / 2000 : ℝ) * Real.sqrt x * Real.log H := by
      have hstep := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ (1 / 2000 : ℝ) * Real.sqrt x by positivity)
      linarith
    have hdiff : sgn * (Chebyshev.psi x - x) ≤
        sgn * (Chebyshev.theta x - x) + (Real.log 4 + 6) * Real.sqrt x := by
      have hle := PaperLib.LSeries.theta_le_psi x
      have hsub := PaperLib.LSeries.psi_sub_theta_le hx_ge2
      have hlog4_nn : 0 ≤ Real.log 4 + 6 := by
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
      rcases hsgn with rfl | rfl
      · linarith
      · have : 0 ≤ (Real.log 4 + 6) * Real.sqrt x := by positivity
        linarith
    rw [← hsqrt_eq, ← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hx_gt0)]
    nlinarith
  have hint_lhs : IntervalIntegrable (fun v : ℝ ↦
      ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
        Real.exp ((u₀ + v) / 2)) * PaperLib.LSeries.gaussianKernel H v) volume (-1 : ℝ) 1 := by
    have h1 : IntervalIntegrable (fun v : ℝ ↦ Chebyshev.psi (Real.exp (u₀ + v)))
        volume (-1 : ℝ) 1 :=
      (Chebyshev.psi_mono.comp (Real.exp_strictMono.monotone.comp
        (monotone_const.add monotone_id))).intervalIntegrable
    have h2 : IntervalIntegrable (fun v : ℝ ↦ Real.exp (u₀ + v)) volume (-1 : ℝ) 1 :=
      (Real.continuous_exp.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hcont : Continuous (fun v : ℝ ↦
        (Real.exp ((u₀ + v) / 2))⁻¹ * PaperLib.LSeries.gaussianKernel H v) :=
      ((Real.continuous_exp.comp (by fun_prop : Continuous fun v : ℝ ↦ (u₀ + v) / 2)).inv₀
        (fun _ ↦ (Real.exp_pos _).ne')).mul (PaperLib.LSeries.continuous_gaussianKernel H)
    exact ((h1.sub h2).mul_continuousOn hcont.continuousOn).congr fun v _ ↦ by
      ring
  have hint_g : IntervalIntegrable (PaperLib.LSeries.gaussianKernel H) volume (-1 : ℝ) 1 :=
    (PaperLib.LSeries.continuous_gaussianKernel H).intervalIntegrable _ _
  set M : ℝ := (3 / 2000 : ℝ) * Real.log H + (Real.log 4 + 6)
  have hM_nn : 0 ≤ M := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hint_ub : sgn * (∫ v in (-1 : ℝ)..1,
      ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
        Real.exp ((u₀ + v) / 2)) * PaperLib.LSeries.gaussianKernel H v) ≤ M := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hint_lhs.const_mul sgn) (hint_g.const_mul M) fun v hv ↦ by
        have hg_pos := PaperLib.LSeries.gaussianKernel_pos hH_pos v
        have h1 := mul_le_mul_of_nonneg_right (hpt_psi v hv) hg_pos.le
        linarith
    simp_rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_of_le_one_right hM_nn
      (PaperLib.LSeries.integral_gaussianKernel_Icc_le_one hH_pos))
  have hgb := abs_le.mp (hgauss H u₀ (by linarith) hu₀_ge)
  have hgb_sgn : sgn * (-(∑' k : ℕ,
      (2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
        (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
        Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2))))) - C_err ≤
      sgn * (∫ v in (-1 : ℝ)..1,
        ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
          Real.exp ((u₀ + v) / 2)) * PaperLib.LSeries.gaussianKernel H v) := by
    rcases hsgn with rfl | rfl <;> linarith
  dsimp only [M] at hint_ub
  linarith

private lemma littlewood_theta_oscillation_of_rh (hRH : RiemannHypothesis) :
    ∀ X₀ : ℝ,
      (∃ x₁ : ℝ, max X₀ 27 ≤ x₁ ∧
        (1 / 2000 : ℝ) * Real.sqrt x₁ * Real.log (Real.log (Real.log x₁)) <
          Chebyshev.theta x₁ - x₁) ∧
      (∃ x₂ : ℝ, max X₀ 27 ≤ x₂ ∧
        Chebyshev.theta x₂ - x₂ <
          -((1 / 2000 : ℝ) * Real.sqrt x₂ * Real.log (Real.log (Real.log x₂)))) := by
  obtain ⟨C_err, hC_err_pos, hgauss⟩ := PaperLib.LSeries.gaussian_weighted_psi_formula hRH
  have hN_ev : ∀ᶠ T : ℝ in atTop,
      (9 / 10 : ℝ) * ((T / (2 * Real.pi)) * Real.log T) ≤ (Complex.zetaZeroCount T : ℝ) ∧
      (Complex.zetaZeroCount T : ℝ) ≤ (11 / 10 : ℝ) * ((T / (2 * Real.pi)) * Real.log T) := by
    have htend := Complex.tendsto_zetaZeroCount_div_main
    have hball : ∀ᶠ T : ℝ in atTop,
        |(Complex.zetaZeroCount T : ℝ) / ((T / (2 * Real.pi)) * Real.log T) - 1| < 1 / 10 := by
      have h1 := Metric.tendsto_atTop.mp htend (1 / 10) (by norm_num)
      rw [Filter.eventually_atTop]
      obtain ⟨M, hM⟩ := h1
      exact ⟨M, fun T hT ↦ by simpa [Real.dist_eq] using hM T hT⟩
    filter_upwards [hball, eventually_ge_atTop (10 : ℝ)] with T hT hT10
    have hpos : 0 < (T / (2 * Real.pi)) * Real.log T :=
      mul_pos (div_pos (by linarith) (by positivity)) (Real.log_pos (by linarith))
    have habs := abs_lt.mp hT
    constructor
    · exact (le_div_iff₀ hpos).mp (by linarith :
        (9 / 10 : ℝ) ≤ (Complex.zetaZeroCount T : ℝ) / ((T / (2 * Real.pi)) * Real.log T))
    · exact (div_le_iff₀ hpos).mp (by linarith :
        (Complex.zetaZeroCount T : ℝ) / ((T / (2 * Real.pi)) * Real.log T) ≤ (11 / 10 : ℝ))
  rw [Filter.eventually_atTop] at hN_ev
  obtain ⟨T₀, hT₀⟩ := hN_ev
  set T₁ : ℝ := max T₀ 100
  have hT₁_ge : 100 ≤ T₁ := le_max_right _ _
  have hN : ∀ T : ℝ, T₁ ≤ T →
      (9 / 10 : ℝ) * ((T / (2 * Real.pi)) * Real.log T) ≤ (Complex.zetaZeroCount T : ℝ) ∧
      (Complex.zetaZeroCount T : ℝ) ≤ (11 / 10 : ℝ) * ((T / (2 * Real.pi)) * Real.log T) :=
    fun T hT ↦ hT₀ T ((le_max_left _ _).trans hT)
  set δ : ℝ := min (Complex.zetaZeroPosOrd 0 / 2) (1 / 20)
  have hδ_pos : 0 < δ := lt_min (by linarith [Complex.zetaZeroPosOrd_pos 0]) (by norm_num)
  have hδ_le_t0 : δ ≤ Complex.zetaZeroPosOrd 0 / 2 := min_le_left _ _
  have hδ_le_20 : δ ≤ 1 / 20 := min_le_right _ _
  intro X₀
  set H : ℝ := max (max (max (2 * T₁) 2000) (max X₀ 27 + 200))
    (max (Real.exp (2000 * (C_err + Real.log 4 + 10))) (200 * Real.pi / δ + 100))
  have hH_T₁ : 2 * T₁ ≤ H := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hH_2000 : 2000 ≤ H := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hH_X0 : max X₀ 27 + 200 ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hH_exp : Real.exp (2000 * (C_err + Real.log 4 + 10)) ≤ H :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hH_δ : 200 * Real.pi / δ + 100 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hH_pos : 0 < H := by linarith
  have hlogH_ge : 2000 * (C_err + Real.log 4 + 10) ≤ Real.log H := by
    calc 2000 * (C_err + Real.log 4 + 10)
        = Real.log (Real.exp (2000 * (C_err + Real.log 4 + 10))) := (Real.log_exp _).symm
      _ ≤ Real.log H := Real.log_le_log (Real.exp_pos _) hH_exp
  have hlogH_pos : 0 < Real.log H := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have h6logH : 6 * Real.log H + 100 ≤ H := by
    have h1 : Real.log (H / 12) ≤ H / 12 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hH_pos.ne' (by norm_num)] at h1
    have hlog12 : Real.log 12 ≤ 3 := by
      have : (12 : ℝ) ≤ Real.exp 3 := by
        have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h3 : (5 / 2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
        have he3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
        linarith [show (12 : ℝ) < (5 / 2 : ℝ) ^ 3 by norm_num]
      calc Real.log 12 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) this
        _ = 3 := Real.log_exp 3
    linarith
  set A : ℝ := max (max X₀ 27) (6 * Real.log H + 100)
  have hA_le_H : A ≤ H := max_le (by linarith) h6logH
  set d : ℕ := Complex.zetaZeroCount (3 * H)
  set q : ℕ := Nat.ceil (2 * Real.pi * H / δ) + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  have hq_gt : 2 * Real.pi * H / δ < (q : ℝ) := by
    have h1 : 2 * Real.pi * H / δ ≤ (Nat.ceil (2 * Real.pi * H / δ) : ℝ) := Nat.le_ceil _
    push_cast [q]; linarith
  have hq_le_H2 : (q : ℝ) ≤ H ^ 2 := by
    have h1 : (Nat.ceil (2 * Real.pi * H / δ) : ℝ) < 2 * Real.pi * H / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 * Real.pi * H / δ = (2 * Real.pi / δ) * H := by ring
    have hpi_le : 2 * Real.pi / δ ≤ H - 100 := by
      have hpos : 0 < 2 * Real.pi / δ := by positivity
      have h100 : 200 * Real.pi / δ = 100 * (2 * Real.pi / δ) := by ring
      linarith
    push_cast [q]
    nlinarith
  have hd_le : (d : ℝ) ≤ H * Real.log H := by
    have hup := (hN (3 * H) (by linarith)).2
    have hlog3 : Real.log (3 * H) ≤ (3 / 2 : ℝ) * Real.log H := by
      rw [Real.log_mul (by norm_num) hH_pos.ne']
      have h3 : (3 : ℝ) ^ 2 ≤ H := by linarith
      have : 2 * Real.log 3 ≤ Real.log H := by
        calc 2 * Real.log 3 = Real.log ((3 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
          _ ≤ Real.log H := Real.log_le_log (by positivity) h3
      linarith
    have h1 : (d : ℝ) ≤ (11 / 10 : ℝ) * ((3 * H / (2 * Real.pi)) * ((3 / 2 : ℝ) * Real.log H)) :=
      hup.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog3 (by positivity)) (by norm_num))
    have hcoeff : (11 / 10 : ℝ) * (3 / (2 * Real.pi)) * (3 / 2) ≤ 1 := by
      have hpi := Real.pi_gt_three
      have hden : (0 : ℝ) < 40 * Real.pi := by positivity
      calc (11 / 10 : ℝ) * (3 / (2 * Real.pi)) * (3 / 2)
          = 99 / (40 * Real.pi) := by ring
        _ ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h1' : (d : ℝ) ≤ ((11 / 10 : ℝ) * (3 / (2 * Real.pi)) * (3 / 2)) * (H * Real.log H) := by
      convert h1 using 1; ring
    calc (d : ℝ) ≤ ((11 / 10 : ℝ) * (3 / (2 * Real.pi)) * (3 / 2)) * (H * Real.log H) := h1'
      _ ≤ 1 * (H * Real.log H) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = H * Real.log H := one_mul _
  set ξ : Fin d → ℝ := fun i ↦ Complex.zetaZeroPosOrd i.val * A / (2 * Real.pi)
  obtain ⟨j, m, hm_pos, hm_le, hdir⟩ := Real.exists_pi_nat_abs_mul_sub_lt ξ hq_pos
  have hdir_rad : ∀ k : ℕ, (hk : k < d) →
      |(m : ℝ) * (Complex.zetaZeroPosOrd k * A) - 2 * Real.pi * (j ⟨k, hk⟩ : ℝ)| < δ / H := by
    intro k hk
    have h1 := hdir ⟨k, hk⟩
    have h2 : |(m : ℝ) * (Complex.zetaZeroPosOrd k * A) - 2 * Real.pi * (j ⟨k, hk⟩ : ℝ)| =
        (2 * Real.pi) * |(m : ℝ) * ξ ⟨k, hk⟩ - (j ⟨k, hk⟩ : ℝ)| := by
      calc |(m : ℝ) * (Complex.zetaZeroPosOrd k * A) - 2 * Real.pi * (j ⟨k, hk⟩ : ℝ)|
          = |(2 * Real.pi) * ((m : ℝ) * ξ ⟨k, hk⟩ - (j ⟨k, hk⟩ : ℝ))| := by
            congr 1; dsimp only [ξ]; field_simp [Real.pi_pos.ne']
        _ = (2 * Real.pi) * |(m : ℝ) * ξ ⟨k, hk⟩ - (j ⟨k, hk⟩ : ℝ)| := by
            rw [abs_mul, abs_of_pos (by positivity)]
    rw [h2]
    have h3 : (2 * Real.pi) * (1 / (q : ℝ)) < δ / H := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) hH_pos]
      have := (div_lt_iff₀ hδ_pos).mp hq_gt
      linarith
    exact (mul_lt_mul_of_pos_left h1 (by positivity)).trans h3
  have hpos_sin := damped_sine_main_lower hT₁_ge hN hH_T₁ hH_2000 hδ_pos hδ_le_t0 hδ_le_20
    (Or.inl rfl) hdir_rad
  have hneg_sin := damped_sine_main_lower hT₁_ge hN hH_T₁ hH_2000 hδ_pos hδ_le_t0 hδ_le_20
    (Or.inr rfl) hdir_rad
  obtain ⟨x₁, hx₁_ge, hx₁⟩ := littlewood_theta_oscillation_of_rh_sign hgauss hH_2000 hlogH_ge
    (le_max_left _ _) (le_max_right _ _) hA_le_H hq_le_H2 hd_le hm_pos hm_le (Or.inl rfl) hpos_sin
  obtain ⟨x₂, hx₂_ge, hx₂⟩ := littlewood_theta_oscillation_of_rh_sign hgauss hH_2000 hlogH_ge
    (le_max_left _ _) (le_max_right _ _) hA_le_H hq_le_H2 hd_le hm_pos hm_le (Or.inr rfl) hneg_sin
  exact ⟨⟨x₁, hx₁_ge, by linarith⟩, ⟨x₂, hx₂_ge, by linarith⟩⟩

/-- **Littlewood's Chebyshev oscillation theorem**: there exists a constant $c > 0$ such that for
every threshold $X_0 \in \mathbb{R}$, Chebyshev's function $\theta(x) = \sum_{p \le x} \log p$
satisfies both $\theta(x_1) - x_1 > c \sqrt{x_1} \log\log\log x_1$ and
$\theta(x_2) - x_2 < -c \sqrt{x_2} \log\log\log x_2$ at points $x_1, x_2 \ge \max(X_0, 27)$.

Deduced from Ingham's integrated explicit formula `PaperLib.LSeries.chebyshev_psi1_explicit_formula`
via Mellin–Landau continuation (when `¬ RiemannHypothesis`) and Gaussian smoothing plus
simultaneous Dirichlet approximation (when `RiemannHypothesis`).

References:
- J. E. Littlewood (1914), *Sur la distribution des nombres premiers*, C. R. Acad. Sci. Paris 158,
  1869–1872.
- G. H. Hardy and J. E. Littlewood (1916), *Contributions to the theory of the Riemann
  zeta-function and the theory of the distribution of primes*, Acta Math. 41, 119–196.
- A. E. Ingham (1932), *The Distribution of Prime Numbers*, Cambridge Tracts in Mathematics and
  Mathematical Physics 30, Cambridge University Press, Chapter V, Theorem 34. -/
theorem littlewood_theta_oscillation :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℝ,
      (∃ x₁ : ℝ, max X₀ 27 ≤ x₁ ∧
        c * Real.sqrt x₁ * Real.log (Real.log (Real.log x₁)) <
          Chebyshev.theta x₁ - x₁) ∧
      (∃ x₂ : ℝ, max X₀ 27 ≤ x₂ ∧
        Chebyshev.theta x₂ - x₂ <
          -(c * Real.sqrt x₂ * Real.log (Real.log (Real.log x₂)))) := by
  by_cases hRH : RiemannHypothesis
  · exact ⟨1 / 2000, by norm_num, littlewood_theta_oscillation_of_rh hRH⟩
  · exact littlewood_theta_oscillation_of_not_rh hRH

end PaperLib.ArithmeticFunction

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.OscillatoryIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic

/-!
# Stationary-Phase Mellin Integrand Bounds

This module develops the Gamma-function vertical-strip estimates, Stirling amplitude-phase
factorization, and weighted van der Corput oscillatory integral bounds for the `χ(1 - s) r^{-s}`
Mellin kernel used to prove Milinovich–Ng's (2014, Lemma 5.2; Conrey–Ghosh–Gonek 1998, Lemma 2;
Gonek 1984, Lemma 2) stationary-phase integral asymptotic under standard Lean axioms.

## Main definitions

* `PaperLib.RiemannZeta.DerivativeMoments.gammaMellinOsc`: oscillatory exponential factor
  `Γ(s) (2 π r)^{-s} exp(-i π s / 2)` in `χ(1 - s) r^{-s}`.
* `PaperLib.RiemannZeta.DerivativeMoments.gammaMellinConj`: rapidly decaying conjugate factor
  `Γ(s) (2 π r)^{-s} exp(i π s / 2)` in `χ(1 - s) r^{-s}`.

## Main results

* `PaperLib.RiemannZeta.DerivativeMoments.exists_real_Gamma_bound`,
  `PaperLib.RiemannZeta.DerivativeMoments.norm_Gamma_vertical_le_inv_one_add_sq`: vertical
  quadratic decay of `Complex.Gamma` on `Re(s) ∈ [1 / 4, 2]`.
* `PaperLib.RiemannZeta.DerivativeMoments.norm_integral_gammaMellinOsc_le_of_first_deriv`,
  `PaperLib.RiemannZeta.DerivativeMoments.norm_integral_gammaMellinOsc_le_of_second_deriv`,
  `PaperLib.RiemannZeta.DerivativeMoments.norm_integral_damped_gammaMellinOsc_quarter_le`:
  uniform first- and second-derivative van der Corput bounds on `gammaMellinOsc` and its
  exponentially damped quarter-line counterpart.

## References

* J. B. Conrey, A. Ghosh, and S. M. Gonek (1998), "Simple zeros of the Riemann zeta-function",
  *Proc. London Math. Soc. (3)* 76 (3), 497–522, Lemma 2.
* S. M. Gonek (1984), "Mean values of the Riemann zeta function and its derivatives",
  *Invent. Math.* 75 (1), 123–141, Lemma 2.
* M. B. Milinovich and N. Ng (2014), "Lower bounds for moments of `ζ'(ρ)`",
  *Int. Math. Res. Not. IMRN* (12), 3190–3216, Lemma 5.2.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).

## Tags

Riemann zeta function, stationary phase, Stirling approximation, van der Corput
-/

public section

open Complex Filter MeasureTheory Real RiemannZeta.DerivativeMoments Set Topology
open scoped Interval

namespace PaperLib

namespace RiemannZeta.DerivativeMoments

/-! ## Section 1: Gamma Vertical Bounds and Stirling Factorization -/

private noncomputable def phase (r t : ℝ) : ℝ :=
  t * Real.log (t / (2 * Real.pi * Real.exp 1 * r)) - Real.pi / 4

/-- Uniform positive upper bound on `Real.Gamma σ` and `Real.Gamma (σ + 2)` for
`σ ∈ [1 / 4, 2]`. -/
theorem exists_real_Gamma_bound :
    ∃ C > 0, ∀ σ ∈ Set.Icc (1 / 4 : ℝ) 2, Real.Gamma σ ≤ C ∧ Real.Gamma (σ + 2) ≤ C := by
  have hcont1 : ContinuousOn Real.Gamma (Set.Icc (1 / 4 : ℝ) 2) := fun x hx ↦
    (Real.differentiableAt_Gamma fun m hm ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hx.1]).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn (fun x : ℝ ↦ Real.Gamma (x + 2)) (Set.Icc (1 / 4 : ℝ) 2) := fun x hx ↦
    (ContinuousAt.comp (g := Real.Gamma) (f := fun y : ℝ ↦ y + 2)
      (Real.differentiableAt_Gamma (s := x + 2) fun m hm ↦ by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [hx.1]).continuousAt
      (continuous_id.add continuous_const).continuousAt).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
  refine ⟨max 1 (max C₁ C₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun σ hσ ↦ ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans ((hC₁ σ hσ).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (le_abs_self _).trans ((hC₂ σ hσ).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Uniform vertical quadratic decay of `Complex.Gamma` on the strip `Re(s) ∈ [1 / 4, 2]`. -/
theorem norm_Gamma_vertical_le_inv_one_add_sq {C : ℝ}
    (hC : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) 2, Real.Gamma σ ≤ C ∧ Real.Gamma (σ + 2) ≤ C)
    {σ t : ℝ} (hσ : σ ∈ Set.Icc (1 / 4 : ℝ) 2) :
    ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 16 * C / (1 + t ^ 2) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hprod := Complex.norm_Gamma_mul_prod_norm_le (s := s) (n := 2)
    (by rw [hs_re]; linarith [hσ.1])
  rw [Finset.prod_range_succ, Finset.prod_range_one, hs_re] at hprod
  simp only [Nat.cast_zero, add_zero, Nat.cast_one] at hprod
  have hs_sq : ‖s‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
  have hs1_sq : ‖s + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
  have h16 : (1 + t ^ 2) / 16 ≤ ‖s‖ * ‖s + 1‖ := by
    have hsq1 : (1 + t ^ 2) / 16 ≤ ‖s‖ ^ 2 := by
      rw [hs_sq]; nlinarith [hσ.1, sq_nonneg t]
    have hsq2 : ‖s‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [hs_sq, hs1_sq]; nlinarith [hσ.1]
    have hle : ‖s‖ ≤ ‖s + 1‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq2
    calc (1 + t ^ 2) / 16 ≤ ‖s‖ ^ 2 := hsq1
      _ = ‖s‖ * ‖s‖ := sq _
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hmul : ‖Complex.Gamma s‖ * ((1 + t ^ 2) / 16) ≤ C := by
    calc ‖Complex.Gamma s‖ * ((1 + t ^ 2) / 16)
      _ ≤ ‖Complex.Gamma s‖ * (‖s‖ * ‖s + 1‖) :=
        mul_le_mul_of_nonneg_left h16 (norm_nonneg _)
      _ ≤ Real.Gamma (σ + 2) := by simpa [mul_assoc] using hprod
      _ ≤ C := (hC σ hσ).2
  rw [le_div_iff₀ hden]
  linarith

private noncomputable def stirlingPhaseRem (σ t : ℝ) : ℂ :=
  TauCeti.logGamma ((σ : ℂ) + (t : ℂ) * Complex.I) -
    (((σ - 1 / 2 : ℝ) : ℂ) * (Real.log t : ℂ) + (Real.log (2 * Real.pi) / 2 : ℝ) +
      Complex.I * ((t * Real.log t - t - Real.pi / 4 : ℝ) : ℂ) +
      Complex.I * (Real.pi : ℂ) / 2 * ((σ : ℂ) + (t : ℂ) * Complex.I))

private noncomputable def stirlingAmp (r σ t : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * ((2 * Real.pi * r) ^ (-σ) : ℝ) *
    ((t ^ (σ - 1 / 2) : ℝ) : ℂ) * Complex.exp (stirlingPhaseRem σ t)

private lemma stirlingAmp_mul_exp_phase {r σ t : ℝ} (hr : 0 < r) (hσ : 0 < σ) (ht : 0 < t) :
    stirlingAmp r σ t * Complex.exp (Complex.I * (phase r t : ℂ)) =
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (2 * Real.pi * r : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_slit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [s, hσ]))
  have h2pir_pos : 0 < 2 * Real.pi * r := by positivity
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) =
      Complex.exp ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2pi_pos]
    congr 1; ring
  have hrpow1 : (((2 * Real.pi * r) ^ (-σ) : ℝ) : ℂ) =
      Complex.exp ((-σ * Real.log (2 * Real.pi * r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos h2pir_pos]
    congr 2; ring
  have hrpow2 : ((t ^ (σ - 1 / 2) : ℝ) : ℂ) =
      Complex.exp (((σ - 1 / 2) * Real.log t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos ht]
    congr 2; ring
  have hcpow : (2 * Real.pi * r : ℂ) ^ (-s) =
      Complex.exp (-s * (Real.log (2 * Real.pi * r) : ℂ)) := by
    have hne : (2 * Real.pi * r : ℂ) ≠ 0 := by
      rw [show (2 * Real.pi * r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr h2pir_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hne,
      show (2 * Real.pi * r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h2pir_pos.le, mul_comm]
  have hphi : phase r t =
      t * Real.log t - t - Real.pi / 4 - t * Real.log (2 * Real.pi * r) := by
    rw [phase,
      show t / (2 * Real.pi * Real.exp 1 * r) = t / ((2 * Real.pi * r) * Real.exp 1) by ring,
      Real.log_div ht.ne' (by positivity), Real.log_mul h2pir_pos.ne' (Real.exp_pos 1).ne',
      Real.log_exp]
    ring
  rw [stirlingAmp, hsqrt, hrpow1, hrpow2, hcpow, ← TauCeti.exp_logGamma hs_slit]
  simp only [← Complex.exp_add]
  congr 1
  rw [stirlingPhaseRem, hphi]
  push_cast
  dsimp only [s]
  ring

private lemma log_add_mul_I_eq {σ t : ℝ} (ht : 0 < t) :
    Complex.log ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (Real.log t : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
        Complex.log (1 - Complex.I * ((σ / t : ℝ) : ℂ)) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set z : ℂ := 1 - Complex.I * ((σ / t : ℝ) : ℂ)
  have hnorm_eq : ‖s‖ = t * ‖z‖ := by
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hs_eq : s = Complex.I * (t : ℂ) * z := by
      dsimp only [s, z]
      push_cast
      calc (σ : ℂ) + (t : ℂ) * Complex.I
        _ = (t : ℂ) * ((σ : ℂ) / (t : ℂ)) + (t : ℂ) * Complex.I := by
            rw [mul_div_cancel₀ _ ht_ne]
        _ = -(Complex.I * Complex.I) * ((t : ℂ) * ((σ : ℂ) / (t : ℂ))) +
            Complex.I * (t : ℂ) := by
            rw [Complex.I_mul_I, neg_neg, one_mul]; ring
        _ = Complex.I * (t : ℂ) * (1 - Complex.I * ((σ : ℂ) / (t : ℂ))) := by ring
    rw [hs_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
  have hz_re : 0 < z.re := by simp [z]
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have harg_s : s.arg = Real.pi / 2 - Real.arctan (σ / t) := by
    have h := Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos (w := s) (by simp [s, ht])
    simpa [s] using h
  have harg_z : z.arg = -Real.arctan (σ / t) := by
    rw [Complex.arg_eq_arctan_of_re_pos hz_re]
    simp only [z, sub_re, one_re, mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, sub_im, one_im, mul_im, one_mul,
      zero_add, zero_sub, div_one, Real.arctan_neg]
  apply Complex.ext
  · simp only [Complex.log_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
    rw [hnorm_eq, Real.log_mul ht.ne' (norm_pos_iff.mpr hz_ne).ne']
  · simp only [Complex.log_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    rw [harg_s, harg_z]; ring

private lemma abs_arg_add_mul_I_le {σ t : ℝ} (hσ : 0 < σ) :
    |((σ : ℂ) + (t : ℂ) * Complex.I).arg| ≤ Real.pi - Real.pi / 2 := by
  have hre : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ]
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  linarith

private lemma norm_stirlingPhaseRem_le {σ t : ℝ} (hσ : σ ∈ Set.Icc (1 / 4 : ℝ) 2) (ht : 4 ≤ t) :
    ‖stirlingPhaseRem σ t‖ ≤ 12 / t := by
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have ht_pos : 0 < t := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set u : ℂ := -Complex.I * ((σ / t : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this; linarith
  have hs_norm : t ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s; simpa [s, abs_of_pos ht_pos] using h
  have hu_norm : ‖u‖ = σ / t := by
    simp [u, abs_of_pos hσ_pos, abs_of_pos ht_pos]
  have hu_half : ‖u‖ ≤ 1 / 2 := by
    rw [hu_norm, div_le_iff₀ ht_pos]; linarith [hσ.2]
  have hu_lt1 : ‖u‖ < 1 := lt_of_le_of_lt hu_half (by norm_num)
  have hst : ‖TauCeti.logGamma s - ((s - 1 / 2) * Complex.log s - s +
      (Real.log (2 * Real.pi) / 2 : ℝ))‖ ≤ 2 / t := by
    rw [← TauCeti.stirlingRemainder_def]
    have h1 := (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (z := s)
      (by simp [s, hσ_pos.le]) hs_ne).le
    calc ‖TauCeti.stirlingRemainder s‖
      _ ≤ 1 / (6 * ‖s‖) := h1
      _ ≤ 1 / (6 * t) := by gcongr
      _ ≤ 2 / t := by rw [div_le_div_iff₀ (by positivity) ht_pos]; linarith
  have hlog : Complex.log s = (Real.log t : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
      Complex.log (1 + u) := by
    rw [log_add_mul_I_eq ht_pos]
    congr 2; dsimp only [u]; ring
  have hsplit : stirlingPhaseRem σ t =
      (TauCeti.logGamma s - ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ))) +
      Complex.I * (t : ℂ) * (Complex.log (1 + u) - u) +
      ((σ - 1 / 2 : ℝ) : ℂ) * Complex.log (1 + u) := by
    rw [stirlingPhaseRem, hlog]
    have hIt : Complex.I * (t : ℂ) * u = (σ : ℂ) := by
      dsimp only [u]
      push_cast
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      calc Complex.I * (t : ℂ) * (-Complex.I * ((σ : ℂ) / (t : ℂ)))
        _ = -(Complex.I * Complex.I) * ((t : ℂ) * ((σ : ℂ) / (t : ℂ))) := by ring
        _ = (σ : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul, mul_div_cancel₀ _ ht_ne]
    push_cast
    dsimp only [s]
    linear_combination hIt
  have hlog_sub : ‖Complex.log (1 + u) - u‖ ≤ σ ^ 2 / t ^ 2 := by
    have h := Complex.norm_log_one_add_sub_self_le hu_lt1
    have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    calc ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := h
      _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
      _ = σ ^ 2 / t ^ 2 := by rw [hu_norm]; field_simp
  have hlog_u : ‖Complex.log (1 + u)‖ ≤ 3 / 2 * (σ / t) := by
    simpa [hu_norm] using Complex.norm_log_one_add_half_le_self hu_half
  have hterm2 : ‖Complex.I * (t : ℂ) * (Complex.log (1 + u) - u)‖ ≤ 4 / t := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le]
    calc t * ‖Complex.log (1 + u) - u‖ ≤ t * (σ ^ 2 / t ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_sub ht_pos.le
      _ = σ ^ 2 / t := by field_simp [ht_pos.ne']
      _ ≤ 4 / t := by gcongr; nlinarith [hσ.1, hσ.2]
  have hterm3 : ‖((σ - 1 / 2 : ℝ) : ℂ) * Complex.log (1 + u)‖ ≤ 6 / t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |σ - 1 / 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    calc |σ - 1 / 2| * ‖Complex.log (1 + u)‖ ≤ (3 / 2) * (3 / 2 * (σ / t)) :=
          mul_le_mul habs hlog_u (norm_nonneg _) (by positivity)
      _ ≤ (3 / 2) * (3 / 2 * (2 / t)) := by gcongr; exact hσ.2
      _ ≤ 6 / t := by ring_nf; gcongr; norm_num
  rw [hsplit]
  calc ‖_ + _ + _‖
    _ ≤ ‖TauCeti.logGamma s - ((s - 1 / 2) * Complex.log s - s +
          (Real.log (2 * Real.pi) / 2 : ℝ))‖ +
        ‖Complex.I * (t : ℂ) * (Complex.log (1 + u) - u)‖ +
        ‖((σ - 1 / 2 : ℝ) : ℂ) * Complex.log (1 + u)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 / t + 4 / t + 6 / t := by linarith
    _ = 12 / t := by ring

private lemma hasDerivAt_stirlingPhaseRem {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (stirlingPhaseRem σ)
      (Complex.I * Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I) -
        ((σ - 1 / 2 : ℝ) : ℂ) / (t : ℂ) - Complex.I * (Real.log t : ℂ) +
        (Real.pi / 2 : ℝ)) t := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_slit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [s, hσ]))
  have hs_deriv : HasDerivAt (fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (σ : ℂ)
  have hlg : HasDerivAt (fun u : ℝ ↦ TauCeti.logGamma ((σ : ℂ) + (u : ℂ) * Complex.I))
      (Complex.digamma s * Complex.I) t := by
    have h1 : HasDerivAt TauCeti.logGamma (Complex.digamma s) s := by
      rw [← TauCeti.deriv_logGamma hs_slit]
      exact (TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hs_slit)).hasDerivAt
    exact h1.comp t hs_deriv
  have hlog : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ)) ((t : ℂ)⁻¹) t := by
    simpa using (Real.hasDerivAt_log ht.ne').ofReal_comp
  have h1 : HasDerivAt (fun u : ℝ ↦ ((σ - 1 / 2 : ℝ) : ℂ) * (Real.log u : ℂ) +
      (Real.log (2 * Real.pi) / 2 : ℝ)) (((σ - 1 / 2 : ℝ) : ℂ) * (t : ℂ)⁻¹) t :=
    (hlog.const_mul _).add_const _
  have h2 : HasDerivAt (fun u : ℝ ↦ Complex.I * ((u * Real.log u - u - Real.pi / 4 : ℝ) : ℂ))
      (Complex.I * (Real.log t : ℂ)) t := by
    have hreal : HasDerivAt (fun u : ℝ ↦ u * Real.log u - u - Real.pi / 4) (Real.log t) t := by
      have hm := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub (hasDerivAt_id t)
        |>.sub_const (Real.pi / 4)
      refine hm.congr_deriv ?_
      simp [mul_inv_cancel₀ ht.ne']
    exact hreal.ofReal_comp.const_mul Complex.I
  have h3 : HasDerivAt (fun u : ℝ ↦ Complex.I * (Real.pi : ℂ) / 2 * ((σ : ℂ) + (u : ℂ) * Complex.I))
      (Complex.I * (Real.pi : ℂ) / 2 * Complex.I) t :=
    hs_deriv.const_mul _
  have htot := hlg.sub (((h1.add h2).add h3))
  refine htot.congr_deriv ?_
  have hII : Complex.I * (Real.pi : ℂ) / 2 * Complex.I = -((Real.pi / 2 : ℝ) : ℂ) := by
    push_cast; rw [show Complex.I * (Real.pi : ℂ) / 2 * Complex.I =
      (Complex.I * Complex.I) * ((Real.pi : ℂ) / 2) by ring, Complex.I_mul_I]; ring
  rw [hII, div_eq_mul_inv]
  ring

private lemma norm_deriv_stirlingPhaseRem_le {σ t : ℝ} (hσ : σ ∈ Set.Icc (1 / 4 : ℝ) 2)
    (ht : 4 ≤ t) :
    ‖deriv (stirlingPhaseRem σ) t‖ ≤ 7 / t ^ 2 := by
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have ht_pos : 0 < t := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set u : ℂ := -Complex.I * ((σ / t : ℝ) : ℂ)
  rw [(hasDerivAt_stirlingPhaseRem hσ_pos ht_pos).deriv]
  have hs_ne : s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this; linarith
  have hs_norm : t ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s; simpa [s, abs_of_pos ht_pos] using h
  have hu_norm : ‖u‖ = σ / t := by simp [u, abs_of_pos hσ_pos, abs_of_pos ht_pos]
  have hu_half : ‖u‖ ≤ 1 / 2 := by rw [hu_norm, div_le_iff₀ ht_pos]; linarith [hσ.2]
  have hu_lt1 : ‖u‖ < 1 := lt_of_le_of_lt hu_half (by norm_num)
  have hdig : ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖ ≤ 2 / t ^ 2 := by
    have h1 := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le (s := s)
      (δ := Real.pi / 2) (by positivity) (abs_arg_add_mul_I_le hσ_pos)
    have hsin : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 2 / 2) := by
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
      have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hden : t ^ 2 ≤ 8 * Real.sin (Real.pi / 2 / 2) ^ 3 * ‖s‖ ^ 2 := by
      have h8 : (1 : ℝ) ≤ 8 * Real.sin (Real.pi / 2 / 2) ^ 3 := by
        have h3 : (1 / 2 : ℝ) ^ 3 ≤ Real.sin (Real.pi / 2 / 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hsin 3
        linarith
      calc t ^ 2 = 1 * t ^ 2 := (one_mul _).symm
        _ ≤ 8 * Real.sin (Real.pi / 2 / 2) ^ 3 * ‖s‖ ^ 2 :=
            mul_le_mul h8 (pow_le_pow_left₀ ht_pos.le hs_norm 2) (by positivity) (by positivity)
    exact h1.trans ((div_le_div_of_nonneg_left zero_le_one (by positivity) hden).trans
      (by gcongr; norm_num))
  have hlog : Complex.log s = (Real.log t : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
      Complex.log (1 + u) := by
    rw [log_add_mul_I_eq ht_pos]; congr 2; dsimp only [u]; ring
  have hsplit : Complex.I * Complex.digamma s - ((σ - 1 / 2 : ℝ) : ℂ) / (t : ℂ) -
      Complex.I * (Real.log t : ℂ) + (Real.pi / 2 : ℝ) =
      Complex.I * (Complex.digamma s - Complex.log s + (2 * s)⁻¹) +
      Complex.I * (Complex.log (1 + u) - u) +
      (σ : ℂ) / (2 * (t : ℂ) * s) := by
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hIu : Complex.I * u = (σ : ℂ) / (t : ℂ) := by
      dsimp only [u]; push_cast
      calc Complex.I * (-Complex.I * ((σ : ℂ) / (t : ℂ)))
        _ = -(Complex.I * Complex.I) * ((σ : ℂ) / (t : ℂ)) := by ring
        _ = (σ : ℂ) / (t : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
    have hfrac : (1 : ℂ) / (2 * (t : ℂ)) - Complex.I * (2 * s)⁻¹ = (σ : ℂ) / (2 * (t : ℂ) * s) := by
      have h2s : (2 : ℂ) * s ≠ 0 := mul_ne_zero two_ne_zero hs_ne
      field_simp [ht_ne, hs_ne, h2s]
      dsimp only [s]; ring
    have hIpi : Complex.I * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -((Real.pi / 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    have hsplit_sig : ((σ - 1 / 2 : ℝ) : ℂ) / (t : ℂ) =
        (σ : ℂ) / (t : ℂ) - (1 : ℂ) / (2 * (t : ℂ)) := by
      push_cast; field_simp [ht_ne]
    rw [hlog, hsplit_sig]
    linear_combination hIpi + hIu + hfrac
  have hlog_sub : ‖Complex.log (1 + u) - u‖ ≤ 4 / t ^ 2 := by
    have h := Complex.norm_log_one_add_sub_self_le hu_lt1
    have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    calc ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := h
      _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
      _ = σ ^ 2 / t ^ 2 := by rw [hu_norm]; field_simp
      _ ≤ 4 / t ^ 2 := by gcongr; nlinarith [hσ.1, hσ.2]
  have hfrac_bd : ‖(σ : ℂ) / (2 * (t : ℂ) * s)‖ ≤ 1 / t ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    calc σ / (2 * t * ‖s‖) ≤ 2 / (2 * t * t) := by
          gcongr; exact hσ.2
      _ = 1 / t ^ 2 := by field_simp [ht_pos.ne']
  rw [hsplit]
  calc ‖_ + _ + _‖
    _ ≤ ‖Complex.I * (Complex.digamma s - Complex.log s + (2 * s)⁻¹)‖ +
        ‖Complex.I * (Complex.log (1 + u) - u)‖ +
        ‖(σ : ℂ) / (2 * (t : ℂ) * s)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 / t ^ 2 + 4 / t ^ 2 + 1 / t ^ 2 := by
      simp only [norm_mul, Complex.norm_I, one_mul]; linarith
    _ = 7 / t ^ 2 := by ring

private lemma contDiffOn_stirlingPhaseRem {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    ContDiffOn ℝ 1 (stirlingPhaseRem σ) (Set.Icc a b) := by
  have hIcc_pos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht ↦ lt_of_lt_of_le ha ht.1
  have hofR : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t : ℂ)) (Set.Icc a b) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_id
  have harg : ContDiffOn ℝ 1 (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) (Set.Icc a b) :=
    contDiffOn_const.add (hofR.mul contDiffOn_const)
  have hlg : ContDiffOn ℝ 1 (fun t : ℝ ↦ TauCeti.logGamma ((σ : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc a b) := by
    have hcdC : ContDiffOn ℂ 1 TauCeti.logGamma Complex.slitPlane :=
      TauCeti.analyticOnNhd_logGamma.contDiffOn (n := 1) Complex.isOpen_slitPlane.uniqueDiffOn
    exact (hcdC.restrict_scalars ℝ).comp harg fun t _ ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hσ]))
  have hlog : ContDiffOn ℝ 1 (fun t : ℝ ↦ (Real.log t : ℂ)) (Set.Icc a b) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Real.contDiffOn_log.mono fun t ht ↦ (hIcc_pos t ht).ne')
  have hphase : ContDiffOn ℝ 1
      (fun t : ℝ ↦ Complex.I * ((t * Real.log t - t - Real.pi / 4 : ℝ) : ℂ)) (Set.Icc a b) :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((contDiffOn_id.mul (Real.contDiffOn_log.mono fun t ht ↦ (hIcc_pos t ht).ne')).sub
        contDiffOn_id).sub contDiffOn_const))
  have hlin : ContDiffOn ℝ 1
      (fun t : ℝ ↦ Complex.I * (Real.pi : ℂ) / 2 * ((σ : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc a b) := contDiffOn_const.mul harg
  exact hlg.sub ((((contDiffOn_const.mul hlog).add contDiffOn_const).add hphase).add hlin)

private lemma contDiffOn_stirlingAmp {r σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    ContDiffOn ℝ 1 (stirlingAmp r σ) (Set.Icc a b) := by
  have hpow : ContDiffOn ℝ 1 (fun t : ℝ ↦ ((t ^ (σ - 1 / 2) : ℝ) : ℂ)) (Set.Icc a b) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (ContDiffOn.rpow_const_of_ne contDiffOn_id fun t ht ↦ (lt_of_lt_of_le ha ht.1).ne')
  have hexp : ContDiffOn ℝ 1 (fun t : ℝ ↦ Complex.exp (stirlingPhaseRem σ t)) (Set.Icc a b) :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := 1)).restrict_scalars ℝ).comp_contDiffOn
      (contDiffOn_stirlingPhaseRem hσ ha)
  exact ((contDiffOn_const.mul contDiffOn_const).mul hpow).mul hexp

private lemma norm_stirlingAmp_le {r σ t : ℝ} (hr : 0 < r) (hσ : σ ∈ Set.Icc (1 / 4 : ℝ) 2)
    (ht : 4 ≤ t) :
    ‖stirlingAmp r σ t‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-σ) * t ^ (σ - 1 / 2) := by
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have ht_pos : 0 < t := by linarith
  have hH : ‖stirlingPhaseRem σ t‖ ≤ 3 :=
    (norm_stirlingPhaseRem_le hσ ht).trans (by rw [div_le_iff₀ ht_pos]; linarith)
  have hexp : ‖Complex.exp (stirlingPhaseRem σ t)‖ ≤ Real.exp 3 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hH)
  have h2pir : (2 * Real.pi * r) ^ (-σ) ≤ r ^ (-σ) := by
    rw [Real.mul_rpow (by positivity) hr.le]
    have h1 : (2 * Real.pi) ^ (-σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
    exact mul_le_of_le_one_left (Real.rpow_nonneg hr.le _) h1
  rw [stirlingAmp, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  calc Real.sqrt (2 * Real.pi) * (2 * Real.pi * r) ^ (-σ) * t ^ (σ - 1 / 2) *
        ‖Complex.exp (stirlingPhaseRem σ t)‖
    _ ≤ Real.sqrt (2 * Real.pi) * r ^ (-σ) * t ^ (σ - 1 / 2) * Real.exp 3 := by
      gcongr
    _ = Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-σ) * t ^ (σ - 1 / 2) := by ring

private lemma norm_deriv_stirlingAmp_le {r σ t : ℝ} (hr : 0 < r) (hσ : σ ∈ Set.Icc (1 / 4 : ℝ) 2)
    (ht : 4 ≤ t) :
    ‖deriv (stirlingAmp r σ) t‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-σ) *
        (|σ - 1 / 2| * t ^ (σ - 3 / 2) + 7 * t ^ (σ - 5 / 2)) := by
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have ht_pos : 0 < t := by linarith
  set c : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) * ((2 * Real.pi * r) ^ (-σ) : ℝ)
  have hpow : HasDerivAt (fun u : ℝ ↦ ((u ^ (σ - 1 / 2) : ℝ) : ℂ))
      ((((σ - 1 / 2) * t ^ (σ - 1 / 2 - 1) : ℝ) : ℂ)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).ofReal_comp
  have hexp_d : HasDerivAt (fun u : ℝ ↦ Complex.exp (stirlingPhaseRem σ u))
      (Complex.exp (stirlingPhaseRem σ t) * deriv (stirlingPhaseRem σ) t) t := by
    have hH := hasDerivAt_stirlingPhaseRem hσ_pos ht_pos
    simpa [hH.deriv] using hH.cexp
  have hd : HasDerivAt (stirlingAmp r σ)
      (c * ((((σ - 1 / 2) * t ^ (σ - 3 / 2) : ℝ) : ℂ) * Complex.exp (stirlingPhaseRem σ t) +
        ((t ^ (σ - 1 / 2) : ℝ) : ℂ) *
          (Complex.exp (stirlingPhaseRem σ t) * deriv (stirlingPhaseRem σ) t))) t := by
    have hfun : stirlingAmp r σ = fun u ↦ c * (((u ^ (σ - 1 / 2) : ℝ) : ℂ) *
        Complex.exp (stirlingPhaseRem σ u)) := by
      funext u; simp only [stirlingAmp, c, mul_assoc]
    rw [hfun]
    have hmul := (hpow.fun_mul hexp_d).const_mul c
    refine hmul.congr_deriv ?_
    rw [show (σ - 1 / 2 - 1 : ℝ) = σ - 3 / 2 by ring]
  rw [hd.deriv, norm_mul]
  have hc_bd : ‖c‖ ≤ Real.sqrt (2 * Real.pi) * r ^ (-σ) := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    rw [Real.mul_rpow (by positivity) hr.le]
    have h1 : (2 * Real.pi) ^ (-σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
    gcongr; exact mul_le_of_le_one_left (Real.rpow_nonneg hr.le _) h1
  have hH_exp : ‖Complex.exp (stirlingPhaseRem σ t)‖ ≤ Real.exp 3 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      ((norm_stirlingPhaseRem_le hσ ht).trans (by rw [div_le_iff₀ ht_pos]; linarith)))
  have hH'_bd := norm_deriv_stirlingPhaseRem_le hσ ht
  have hpow_div : t ^ (σ - 1 / 2) * (7 / t ^ 2) = 7 * t ^ (σ - 5 / 2) := by
    rw [show t ^ (σ - 5 / 2) = t ^ (σ - 1 / 2) * t ^ (-2 : ℝ) by
      rw [← Real.rpow_add ht_pos]; congr 1; ring,
      Real.rpow_neg ht_pos.le, Real.rpow_two]
    ring
  have hinner :
      ‖(((σ - 1 / 2) * t ^ (σ - 3 / 2) : ℝ) : ℂ) * Complex.exp (stirlingPhaseRem σ t) +
        ((t ^ (σ - 1 / 2) : ℝ) : ℂ) *
          (Complex.exp (stirlingPhaseRem σ t) * deriv (stirlingPhaseRem σ) t)‖ ≤
        Real.exp 3 * (|σ - 1 / 2| * t ^ (σ - 3 / 2) + 7 * t ^ (σ - 5 / 2)) := by
    calc _ ≤ ‖(((σ - 1 / 2) * t ^ (σ - 3 / 2) : ℝ) : ℂ) * Complex.exp (stirlingPhaseRem σ t)‖ +
          ‖((t ^ (σ - 1 / 2) : ℝ) : ℂ) *
            (Complex.exp (stirlingPhaseRem σ t) * deriv (stirlingPhaseRem σ) t)‖ := norm_add_le _ _
      _ = |σ - 1 / 2| * t ^ (σ - 3 / 2) * ‖Complex.exp (stirlingPhaseRem σ t)‖ +
          t ^ (σ - 1 / 2) * (‖Complex.exp (stirlingPhaseRem σ t)‖ *
            ‖deriv (stirlingPhaseRem σ) t‖) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      _ ≤ |σ - 1 / 2| * t ^ (σ - 3 / 2) * Real.exp 3 +
          t ^ (σ - 1 / 2) * (Real.exp 3 * (7 / t ^ 2)) := by gcongr
      _ = Real.exp 3 * (|σ - 1 / 2| * t ^ (σ - 3 / 2) + t ^ (σ - 1 / 2) * (7 / t ^ 2)) := by ring
      _ = Real.exp 3 * (|σ - 1 / 2| * t ^ (σ - 3 / 2) + 7 * t ^ (σ - 5 / 2)) := by rw [hpow_div]
  calc ‖c‖ * ‖_‖
    _ ≤ (Real.sqrt (2 * Real.pi) * r ^ (-σ)) *
        (Real.exp 3 * (|σ - 1 / 2| * t ^ (σ - 3 / 2) + 7 * t ^ (σ - 5 / 2))) :=
      mul_le_mul hc_bd hinner (norm_nonneg _) (by positivity)
    _ = Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-σ) *
        (|σ - 1 / 2| * t ^ (σ - 3 / 2) + 7 * t ^ (σ - 5 / 2)) := by ring

private lemma integral_norm_deriv_stirlingAmp_ge_half {r σ a b : ℝ} (hr : 0 < r)
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 2) (ha : 4 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, ‖deriv (stirlingAmp r σ) t‖ ≤
      8 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-σ) * b ^ (σ - 1 / 2) := by
  set K : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-σ)
  have hK : 0 ≤ K := by positivity
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hσ_mem : σ ∈ Set.Icc (1 / 4 : ℝ) 2 := ⟨by linarith, hσ2⟩
  have hcont_l : ContinuousOn (fun t : ℝ ↦ ‖deriv (stirlingAmp r σ) t‖) (Set.Icc a b) := by
    have hcd : ContDiffOn ℝ 1 (stirlingAmp r σ) (Set.Icc (a / 2) (b + 1)) :=
      contDiffOn_stirlingAmp (by linarith) (by linarith)
    refine ContinuousOn.norm fun t ht ↦ ?_
    have hnhds : Set.Icc (a / 2) (b + 1) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have hca : ContDiffAt ℝ 1 (stirlingAmp r σ) t := hcd.contDiffAt hnhds
    have hcd_d : ContinuousAt (deriv (stirlingAmp r σ)) t := by
      rw [show deriv (stirlingAmp r σ) = fun x ↦ fderiv ℝ (stirlingAmp r σ) x 1 from rfl]
      exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.continuousAt).comp
        (hca.continuousAt_fderiv (by decide))
    exact hcd_d.continuousWithinAt
  have hne_Icc : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht ↦ by linarith [ht.1]
  have hcont_r : ContinuousOn
      (fun t : ℝ ↦ K * ((σ - 1 / 2) * t ^ (σ - 3 / 2) + 7 * b ^ (σ - 1 / 2) * t ^ (-2 : ℝ)))
      (Set.Icc a b) := by
    refine continuousOn_const.mul ((continuousOn_const.mul ?_).add (continuousOn_const.mul ?_))
    · exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (hne_Icc t ht)
    · exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (hne_Icc t ht)
  have hle : ∫ t in a..b, ‖deriv (stirlingAmp r σ) t‖ ≤
      ∫ t in a..b, K * ((σ - 1 / 2) * t ^ (σ - 3 / 2) + 7 * b ^ (σ - 1 / 2) * t ^ (-2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hab (hcont_l.intervalIntegrable_of_Icc hab)
      (hcont_r.intervalIntegrable_of_Icc hab) fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1 := norm_deriv_stirlingAmp_le hr hσ_mem (by linarith [ht.1])
    rw [abs_of_nonneg (sub_nonneg.mpr hσ1)] at h1
    refine h1.trans ?_
    have hterm : t ^ (σ - 5 / 2) ≤ b ^ (σ - 1 / 2) * t ^ (-2 : ℝ) := by
      have hpow_eq : t ^ (σ - 5 / 2) = t ^ (σ - 1 / 2) * t ^ (-2 : ℝ) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht_pos.le ht.2 (sub_nonneg.mpr hσ1)) (Real.rpow_nonneg ht_pos.le _)
    dsimp only [K]
    rw [mul_assoc (7 : ℝ)]
    gcongr
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (σ - 1 / 2) * t ^ (σ - 3 / 2)) volume a b :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
      Or.inl (hne_Icc t ht))).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℝ)) volume a b :=
    (continuousOn_id.rpow_const fun t ht ↦
      Or.inl (hne_Icc t ht)).intervalIntegrable_of_Icc hab
  have hint1 : ∫ t in a..b, (σ - 1 / 2) * t ^ (σ - 3 / 2) ≤ b ^ (σ - 1 / 2) := by
    rcases hσ1.eq_or_lt with rfl | hgt
    · simp
    · have hftc : ∫ t in a..b, (σ - 1 / 2) * t ^ (σ - 3 / 2) =
          b ^ (σ - 1 / 2) - a ^ (σ - 1 / 2) := by
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ t ^ (σ - 1 / 2))
          (fun t ht ↦ by
            rw [Set.uIcc_of_le hab] at ht
            have h := Real.hasDerivAt_rpow_const (p := σ - 1 / 2) (Or.inl (hne_Icc t ht))
            rwa [show σ - 1 / 2 - 1 = σ - 3 / 2 by ring] at h) hi1
      rw [hftc]; linarith [Real.rpow_nonneg ha_pos.le (σ - 1 / 2)]
  have hint2 : ∫ t in a..b, t ^ (-2 : ℝ) ≤ 1 := by
    have hftc : ∫ t in a..b, t ^ (-2 : ℝ) = a⁻¹ - b⁻¹ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -t⁻¹) (f' := fun t : ℝ ↦ t ^ (-2 : ℝ))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hab] at ht
          have ht_pos : 0 < t := by linarith [ht.1]
          have hd := (hasDerivAt_inv ht_pos.ne').neg
          refine hd.congr_deriv ?_
          rw [neg_neg, Real.rpow_neg ht_pos.le, Real.rpow_two]) hi2
      linarith
    rw [hftc]
    have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hb_inv : 0 ≤ b⁻¹ := inv_nonneg.mpr hb_pos.le
    linarith
  calc ∫ t in a..b, ‖deriv (stirlingAmp r σ) t‖
    _ ≤ ∫ t in a..b, K * ((σ - 1 / 2) * t ^ (σ - 3 / 2) +
          7 * b ^ (σ - 1 / 2) * t ^ (-2 : ℝ)) := hle
    _ = K * ((∫ t in a..b, (σ - 1 / 2) * t ^ (σ - 3 / 2)) +
          7 * b ^ (σ - 1 / 2) * ∫ t in a..b, t ^ (-2 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hi1 (hi2.const_mul (7 * b ^ (σ - 1 / 2))),
        intervalIntegral.integral_const_mul (7 * b ^ (σ - 1 / 2))]
    _ ≤ K * (b ^ (σ - 1 / 2) + 7 * b ^ (σ - 1 / 2) * 1) := by
      gcongr
    _ = 8 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-σ) * b ^ (σ - 1 / 2) := by
      dsimp only [K]; ring

/-! ## Section 2: Phase Calculus, Damped Amplitude Variation, and Van der Corput Bounds -/

private lemma hasDerivAt_phase {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (phase r) (Real.log (t / (2 * Real.pi * r))) t := by
  let c : ℝ := 2 * Real.pi * Real.exp 1 * r
  have hc_pos : 0 < c := by positivity
  have hlog_d : HasDerivAt (fun u : ℝ ↦ Real.log (u / c)) ((1 / c) / (t / c)) t :=
    ((hasDerivAt_id' t).div_const c).log (div_ne_zero ht.ne' hc_pos.ne')
  have hmul := ((hasDerivAt_id' t).mul hlog_d).sub_const (Real.pi / 4)
  refine hmul.congr_deriv ?_
  have h1 : 1 * Real.log (t / c) + t * ((1 / c) / (t / c)) = Real.log (t / c) + 1 := by
    field_simp [ht.ne', hc_pos.ne']
  rw [h1, show t / c = (t / (2 * Real.pi * r)) / Real.exp 1 by dsimp [c]; ring,
    Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

private lemma contDiffOn_two_phase {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ContDiffOn ℝ 2 (phase r) (Set.Icc a b) := by
  let c : ℝ := 2 * Real.pi * Real.exp 1 * r
  have hc_pos : 0 < c := by positivity
  have hdiv : ContDiffOn ℝ 2 (fun t : ℝ ↦ t / c) (Set.Icc a b) := contDiffOn_id.div_const c
  have hlog : ContDiffOn ℝ 2 (fun t : ℝ ↦ Real.log (t / c)) (Set.Icc a b) :=
    Real.contDiffOn_log.comp hdiv fun t ht ↦ div_ne_zero (lt_of_lt_of_le ha ht.1).ne' hc_pos.ne'
  exact (contDiffOn_id.mul hlog).sub contDiffOn_const

private lemma iteratedDeriv_two_phase {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    iteratedDeriv 2 (phase r) t = 1 / t := by
  have hev : deriv (phase r) =ᶠ[𝓝 t] fun u : ℝ ↦ Real.log (u / (2 * Real.pi * r)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact (hasDerivAt_phase hr hu).deriv
  have hd : HasDerivAt (fun u : ℝ ↦ Real.log (u / (2 * Real.pi * r))) (1 / t) t := by
    have h2pir : 0 < 2 * Real.pi * r := by positivity
    have h1 := ((hasDerivAt_id' t).div_const (2 * Real.pi * r)).log (div_ne_zero ht.ne' h2pir.ne')
    refine h1.congr_deriv ?_
    field_simp [ht.ne', h2pir.ne']
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv]

private lemma monotoneOn_deriv_phase {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) :
    MonotoneOn (deriv (phase r)) (Set.Icc a b) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ha ht₁.1
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ha ht₂.1
  rw [(hasDerivAt_phase hr ht₁_pos).deriv, (hasDerivAt_phase hr ht₂_pos).deriv]
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hle (by positivity))

private lemma damped_stirlingAmp_quarter_bounds {r α a b : ℝ} (hr : 0 < r) (hα : 0 ≤ α)
    (ha : 4 ≤ a) (hab : a ≤ b) :
    let g : ℝ → ℂ := fun t ↦ Complex.exp (-((α * t : ℝ) : ℂ)) * stirlingAmp r (1 / 4) t
    let K : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-(1 / 4 : ℝ))
    ContDiffOn ℝ 1 g (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, ‖g t‖ ≤ K * a ^ (-(1 / 4 : ℝ))) ∧
      (∫ t in a..b, ‖deriv g t‖) ≤ 9 * K * a ^ (-(1 / 4 : ℝ)) := by
  intro g K
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hK : 0 ≤ K := by positivity
  have hq : (1 / 4 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hcd_exp : ContDiffOn ℝ 1 (fun t : ℝ ↦ Complex.exp (-((α * t : ℝ) : ℂ))) (Set.Icc a b) :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := 1)).restrict_scalars ℝ).comp_contDiffOn
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id)).neg
  have hcd_g : ContDiffOn ℝ 1 g (Set.Icc a b) :=
    hcd_exp.mul (contDiffOn_stirlingAmp (by norm_num) ha_pos)
  have hM : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ K * a ^ (-(1 / 4 : ℝ)) := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hexp_le : ‖Complex.exp (-((α * t : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]; simp only [neg_re, Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hamp := norm_stirlingAmp_le (t := t) hr hq (by linarith [ht.1])
    have hpow : t ^ (1 / 4 - 1 / 2 : ℝ) ≤ a ^ (-(1 / 4 : ℝ)) := by
      rw [show (1 / 4 - 1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos ha_pos ht.1 (by norm_num)
    calc ‖g t‖ = ‖Complex.exp (-((α * t : ℝ) : ℂ))‖ * ‖stirlingAmp r (1 / 4) t‖ := norm_mul _ _
      _ ≤ 1 * (K * t ^ (1 / 4 - 1 / 2 : ℝ)) := mul_le_mul hexp_le hamp (norm_nonneg _) zero_le_one
      _ ≤ K * a ^ (-(1 / 4 : ℝ)) := by rw [one_mul]; gcongr
  refine ⟨hcd_g, hM, ?_⟩
  have hcd_wide : ContDiffOn ℝ 1 g (Set.Icc (a / 2) (b + 1)) :=
    (((Complex.contDiff_exp (𝕜 := ℂ) (n := 1)).restrict_scalars ℝ).comp_contDiffOn
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id)).neg).mul
      (contDiffOn_stirlingAmp (by norm_num) (by linarith))
  have hcont_l : ContinuousOn (fun t : ℝ ↦ ‖deriv g t‖) (Set.Icc a b) := by
    refine ContinuousOn.norm fun t ht ↦ ?_
    have hnhds : Set.Icc (a / 2) (b + 1) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have hca : ContDiffAt ℝ 1 g t := hcd_wide.contDiffAt hnhds
    rw [show deriv g = fun x ↦ fderiv ℝ g x 1 from rfl]
    exact (((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.continuousAt).comp
      (hca.continuousAt_fderiv (by decide))).continuousWithinAt
  have hne_Icc : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht ↦ by linarith [ht.1]
  have hdom : ∀ t ∈ Set.Icc a b, ‖deriv g t‖ ≤ K * (a ^ (-(1 / 4 : ℝ)) * (α * Real.exp (-α * t)) +
      (1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ)) + 7 * a ^ (-(1 / 4 : ℝ)) * t ^ (-2 : ℝ)) := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-((α * u : ℝ) : ℂ)))
        (Complex.exp (-((α * t : ℝ) : ℂ)) * (-((α : ℝ) : ℂ))) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -((α * u : ℝ) : ℂ)) (-((α : ℝ) : ℂ)) t := by
        simpa using ((hasDerivAt_id' t).const_mul α).ofReal_comp.fun_neg
      exact h1.cexp
    have hd_amp : HasDerivAt (stirlingAmp r (1 / 4)) (deriv (stirlingAmp r (1 / 4)) t) t := by
      have hca : ContDiffAt ℝ 1 (stirlingAmp r (1 / 4)) t :=
        (contDiffOn_stirlingAmp (a := a / 2) (b := b + 1) (by norm_num) (by linarith)).contDiffAt
          (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
      exact (hca.differentiableAt one_ne_zero).hasDerivAt
    have hd_g := hd_exp.fun_mul hd_amp
    have hexp_norm : ‖Complex.exp (-((α * t : ℝ) : ℂ))‖ = Real.exp (-α * t) := by
      rw [Complex.norm_exp]; simp only [neg_re, Complex.ofReal_re, neg_mul]
    have hexp_le1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpow_le : t ^ (1 / 4 - 1 / 2 : ℝ) ≤ a ^ (-(1 / 4 : ℝ)) := by
      rw [show (1 / 4 - 1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos ha_pos ht.1 (by norm_num)
    have hamp := norm_stirlingAmp_le (t := t) hr hq (by linarith [ht.1])
    have hd_bd := norm_deriv_stirlingAmp_le (t := t) hr hq (by linarith [ht.1])
    have hterm2 : t ^ (1 / 4 - 5 / 2 : ℝ) ≤ a ^ (-(1 / 4 : ℝ)) * t ^ (-2 : ℝ) := by
      rw [show t ^ (1 / 4 - 5 / 2 : ℝ) = t ^ (-(1 / 4 : ℝ)) * t ^ (-2 : ℝ) by
        rw [← Real.rpow_add ht_pos]; congr 1; norm_num]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ha_pos ht.1 (by norm_num)) (Real.rpow_nonneg ht_pos.le _)
    rw [hd_g.deriv]
    calc ‖_ + _‖ ≤ ‖(Complex.exp (-((α * t : ℝ) : ℂ)) * (-((α : ℝ) : ℂ))) *
            stirlingAmp r (1 / 4) t‖ +
          ‖Complex.exp (-((α * t : ℝ) : ℂ)) * deriv (stirlingAmp r (1 / 4)) t‖ := norm_add_le _ _
      _ = Real.exp (-α * t) * α * ‖stirlingAmp r (1 / 4) t‖ +
          Real.exp (-α * t) * ‖deriv (stirlingAmp r (1 / 4)) t‖ := by
        rw [norm_mul, norm_mul, norm_mul, hexp_norm, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hα]
      _ ≤ Real.exp (-α * t) * α * (K * a ^ (-(1 / 4 : ℝ))) +
          1 * (K * ((1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ)) +
            7 * (a ^ (-(1 / 4 : ℝ)) * t ^ (-2 : ℝ)))) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left
            (hamp.trans (mul_le_mul_of_nonneg_left hpow_le hK)) (by positivity)
        · refine mul_le_mul hexp_le1 ?_ (norm_nonneg _) zero_le_one
          refine hd_bd.trans ?_
          rw [show |(1 / 4 : ℝ) - 1 / 2| = 1 / 4 by norm_num,
            show (1 / 4 - 3 / 2 : ℝ) = -(5 / 4 : ℝ) by norm_num]
          dsimp only [K]; gcongr
      _ = K * (a ^ (-(1 / 4 : ℝ)) * (α * Real.exp (-α * t)) +
          (1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ)) + 7 * a ^ (-(1 / 4 : ℝ)) * t ^ (-2 : ℝ)) := by ring
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ α * Real.exp (-α * t)) volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ))) volume a b :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
      Or.inl (hne_Icc t ht))).intervalIntegrable_of_Icc hab
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℝ)) volume a b :=
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hne_Icc t ht)).intervalIntegrable_of_Icc hab
  have hint1 : ∫ t in a..b, α * Real.exp (-α * t) ≤ 1 := by
    have hftc : ∫ t in a..b, α * Real.exp (-α * t) = Real.exp (-α * a) - Real.exp (-α * b) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -Real.exp (-α * t))
        (fun t _ ↦ by
          have hd := ((hasDerivAt_id' t).const_mul (-α)).exp.fun_neg
          exact hd.congr_deriv (by ring)) hi1
      linarith
    rw [hftc]
    have hle1 : Real.exp (-α * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [Real.exp_pos (-α * b)]
  have hint2 : ∫ t in a..b, (1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ)) ≤ a ^ (-(1 / 4 : ℝ)) := by
    have hftc : ∫ t in a..b, (1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ)) =
        a ^ (-(1 / 4 : ℝ)) - b ^ (-(1 / 4 : ℝ)) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -t ^ (-(1 / 4 : ℝ)))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hab] at ht
          have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl (hne_Icc t ht))).neg
          refine hd.congr_deriv ?_
          rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num]; ring) hi2
      linarith
    rw [hftc]; linarith [Real.rpow_nonneg hb_pos.le (-(1 / 4 : ℝ))]
  have hint3 : ∫ t in a..b, t ^ (-2 : ℝ) ≤ 1 := by
    have hftc : ∫ t in a..b, t ^ (-2 : ℝ) = a⁻¹ - b⁻¹ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -t⁻¹)
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hab] at ht
          have ht_pos : 0 < t := by linarith [ht.1]
          refine (hasDerivAt_inv ht_pos.ne').neg.congr_deriv ?_
          rw [neg_neg, Real.rpow_neg ht_pos.le, Real.rpow_two]) hi3
      linarith
    rw [hftc]
    have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith [inv_nonneg.mpr hb_pos.le]
  have hsum_int : IntervalIntegrable (fun t : ℝ ↦
      K * (a ^ (-(1 / 4 : ℝ)) * (α * Real.exp (-α * t)) +
        (1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ)) + 7 * a ^ (-(1 / 4 : ℝ)) * t ^ (-2 : ℝ))) volume a b :=
    (((hi1.const_mul _).add hi2).add (hi3.const_mul _)).const_mul K
  calc ∫ t in a..b, ‖deriv g t‖
    _ ≤ ∫ t in a..b, K * (a ^ (-(1 / 4 : ℝ)) * (α * Real.exp (-α * t)) +
          (1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ)) + 7 * a ^ (-(1 / 4 : ℝ)) * t ^ (-2 : ℝ)) :=
      intervalIntegral.integral_mono_on hab (hcont_l.intervalIntegrable_of_Icc hab) hsum_int hdom
    _ = K * (a ^ (-(1 / 4 : ℝ)) * (∫ t in a..b, α * Real.exp (-α * t)) +
          (∫ t in a..b, (1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ))) +
          7 * a ^ (-(1 / 4 : ℝ)) * (∫ t in a..b, t ^ (-2 : ℝ))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hi1.const_mul _).add hi2) (hi3.const_mul _),
        intervalIntegral.integral_add (hi1.const_mul _) hi2,
        intervalIntegral.integral_const_mul (a ^ (-(1 / 4 : ℝ))),
        intervalIntegral.integral_const_mul (7 * a ^ (-(1 / 4 : ℝ)))]
    _ ≤ K * (a ^ (-(1 / 4 : ℝ)) * 1 + a ^ (-(1 / 4 : ℝ)) + 7 * a ^ (-(1 / 4 : ℝ)) * 1) := by
      gcongr
    _ = 9 * K * a ^ (-(1 / 4 : ℝ)) := by ring

/-- Oscillatory exponential piece `Γ(s) (2 π r)^{-s} exp(-i π s / 2)` of `χ(1 - s) r^{-s}`. -/
@[expose] noncomputable def gammaMellinOsc (r : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma s * (2 * Real.pi * r : ℂ) ^ (-s) *
    Complex.exp (-Complex.I * (Real.pi : ℂ) * s / 2)

/-- Rapidly decaying conjugate piece `Γ(s) (2 π r)^{-s} exp(i π s / 2)` of `χ(1 - s) r^{-s}`. -/
@[expose] noncomputable def gammaMellinConj (r : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma s * (2 * Real.pi * r : ℂ) ^ (-s) *
    Complex.exp (Complex.I * (Real.pi : ℂ) * s / 2)

/-- Boundary Cahen--Mellin representation `gammaMellinOsc r s = exp(-s log(2 π r i)) Γ(s)` for
`r > 0`. -/
theorem gammaMellinOsc_eq_exp_log_mul_Gamma {r : ℝ} (hr : 0 < r) (s : ℂ) :
    gammaMellinOsc r s =
      Complex.exp (-s * Complex.log (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I)) *
        Complex.Gamma s := by
  have h2pir : 0 < 2 * Real.pi * r := by positivity
  have hlog_val : Complex.log (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) =
      (Real.log (2 * Real.pi * r) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hnorm : ‖((2 * Real.pi * r : ℝ) : ℂ) * Complex.I‖ = 2 * Real.pi * r := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg h2pir.le]
    have harg : (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I).arg = Real.pi / 2 :=
      Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp, by simp [h2pir]⟩
    apply Complex.ext
    · rw [Complex.log_re, hnorm]; simp
    · rw [Complex.log_im, harg]; simp
  rw [hlog_val, gammaMellinOsc]
  have hcpow : (2 * (Real.pi : ℂ) * (r : ℂ)) ^ (-s) =
      Complex.exp (-s * (Real.log (2 * Real.pi * r) : ℂ)) := by
    have hcast : (2 * (Real.pi : ℂ) * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2pir.ne'),
      ← Complex.ofReal_log h2pir.le, mul_comm]
  rw [hcpow]
  have hexp_eq :
      Complex.exp (-s * ((Real.log (2 * Real.pi * r) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-s * (Real.log (2 * Real.pi * r) : ℂ)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * s / 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_eq]; ring

/-- Decomposition `χ(1 - s) r^{-s} = gammaMellinOsc r s + gammaMellinConj r s` for `r > 0`. -/
theorem zetaChi_mul_cpow_eq_gammaMellin_add {r : ℝ} (_hr : 0 < r) (s : ℂ) :
    zetaChi (1 - s) * (r : ℂ) ^ (-s) = gammaMellinOsc r s + gammaMellinConj r s := by
  rw [zetaChi_one_sub]
  have hpow : (2 * Real.pi : ℂ) ^ (-s) * (r : ℂ) ^ (-s) = (2 * Real.pi * r : ℂ) ^ (-s) := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hcos : (2 : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * s / 2) +
        Complex.exp (-Complex.I * (Real.pi : ℂ) * s / 2) := by
    rw [Complex.cos]
    have h1 : (Real.pi : ℂ) * s / 2 * Complex.I = Complex.I * (Real.pi : ℂ) * s / 2 := by ring
    have h2 : -((Real.pi : ℂ) * s / 2) * Complex.I = -Complex.I * (Real.pi : ℂ) * s / 2 := by ring
    rw [h1, h2]; ring
  calc 2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2) * (r : ℂ) ^ (-s)
    _ = Complex.Gamma s * ((2 * Real.pi : ℂ) ^ (-s) * (r : ℂ) ^ (-s)) *
          ((2 : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2)) := by ring
    _ = Complex.Gamma s * (2 * Real.pi * r : ℂ) ^ (-s) *
          (Complex.exp (Complex.I * (Real.pi : ℂ) * s / 2) +
            Complex.exp (-Complex.I * (Real.pi : ℂ) * s / 2)) := by rw [hpow, hcos]
    _ = gammaMellinOsc r s + gammaMellinConj r s := by
      dsimp only [gammaMellinOsc, gammaMellinConj]; ring

private lemma norm_cpow_two_pi_mul_le {r σ t : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) :
    ‖(2 * Real.pi * r : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ r ^ (-σ) := by
  have h2pir_pos : 0 < 2 * Real.pi * r := by positivity
  rw [show (2 * Real.pi * r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos h2pir_pos,
    show (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ by simp,
    Real.mul_rpow (by positivity) hr.le]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hr.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith))

/-- Continuity of `t ↦ gammaMellinOsc r (σ + i t)` on `ℝ` for `r > 0` and `σ > 0`. -/
theorem continuous_gammaMellinOsc_vertical {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ gammaMellinOsc r ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have harg : Continuous fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I := by fun_prop
  have hgam : ContinuousAt (fun u : ℝ ↦ Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)) t := by
    refine ContinuousAt.comp (g := Complex.Gamma) (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I)
      (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt harg.continuousAt
    have hre := congrArg Complex.re hm; simp at hre; linarith
  have hpow : ContinuousAt
      (fun u : ℝ ↦ (2 * Real.pi * r : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * Complex.I))) t :=
    ContinuousAt.cpow continuousAt_const harg.continuousAt.neg
      (Or.inl (by simp [show (0 : ℝ) < 2 * Real.pi * r by positivity]))
  have hexp : ContinuousAt
      (fun u : ℝ ↦ Complex.exp (-Complex.I * (Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I) / 2))
      t := by fun_prop
  exact (hgam.mul hpow).mul hexp

/-- Continuity of `t ↦ gammaMellinConj r (σ + i t)` on `ℝ` for `r > 0` and `σ > 0`. -/
theorem continuous_gammaMellinConj_vertical {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ gammaMellinConj r ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have harg : Continuous fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I := by fun_prop
  have hgam : ContinuousAt (fun u : ℝ ↦ Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)) t := by
    refine ContinuousAt.comp (g := Complex.Gamma) (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I)
      (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt harg.continuousAt
    have hre := congrArg Complex.re hm; simp at hre; linarith
  have hpow : ContinuousAt
      (fun u : ℝ ↦ (2 * Real.pi * r : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * Complex.I))) t :=
    ContinuousAt.cpow continuousAt_const harg.continuousAt.neg
      (Or.inl (by simp [show (0 : ℝ) < 2 * Real.pi * r by positivity]))
  have hexp : ContinuousAt
      (fun u : ℝ ↦ Complex.exp (Complex.I * (Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I) / 2))
      t := by fun_prop
  exact (hgam.mul hpow).mul hexp

/-- Uniform pointwise Stirling bound on `gammaMellinOsc r (σ + i t)` for `σ ∈ [1 / 4, 2]` and
`t ≥ 4`. -/
theorem norm_gammaMellinOsc_le {r σ t : ℝ} (hr : 0 < r) (hσ : σ ∈ Set.Icc (1 / 4 : ℝ) 2)
    (ht : 4 ≤ t) :
    ‖gammaMellinOsc r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-σ) * t ^ (σ - 1 / 2) := by
  have hfac := stirlingAmp_mul_exp_phase hr (by linarith [hσ.1] : 0 < σ) (by linarith : 0 < t)
  rw [show gammaMellinOsc r ((σ : ℂ) + (t : ℂ) * Complex.I) =
      stirlingAmp r σ t * Complex.exp (Complex.I * (phase r t : ℂ)) from hfac.symm,
    norm_mul, Complex.norm_exp]
  simp only [mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
    mul_zero, sub_self, Real.exp_zero, mul_one]
  exact norm_stirlingAmp_le hr hσ ht

/-- Uniform `O(r^{-κ})` bound on the rapidly decaying conjugate integral
`∫ t in 1..T, gammaMellinConj r (κ + i t)`. -/
theorem norm_integral_gammaMellinConj_le {C₀ : ℝ}
    (hC₀ : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) 2, Real.Gamma σ ≤ C₀ ∧ Real.Gamma (σ + 2) ≤ C₀)
    {r κ T : ℝ} (hr : 0 < r) (hκ : κ ∈ Set.Icc (1 / 4 : ℝ) 2) (hT : 1 ≤ T) :
    ‖∫ t in (1 : ℝ)..T, gammaMellinConj r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (2 / Real.pi) * C₀ * r ^ (-κ) := by
  have hκ_pos : 0 < κ := by linarith [hκ.1]
  have hC₀_nn : 0 ≤ C₀ := (Real.Gamma_pos_of_pos hκ_pos).le.trans (hC₀ κ hκ).1
  have hbd : ∀ t ∈ Set.Ioc (1 : ℝ) T,
      ‖gammaMellinConj r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₀ * r ^ (-κ) * Real.exp (-Real.pi * t / 2) := by
    intro t _
    rw [gammaMellinConj, norm_mul, norm_mul, Complex.norm_exp]
    have hG : ‖Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₀ := by
      have h1 := Complex.norm_Gamma_le_Gamma_re (s := (κ : ℂ) + (t : ℂ) * Complex.I)
        (by simp [hκ_pos])
      rw [show ((κ : ℂ) + (t : ℂ) * Complex.I).re = κ by simp] at h1
      exact h1.trans (hC₀ κ hκ).1
    have hre : (Complex.I * (Real.pi : ℂ) * ((κ : ℂ) + (t : ℂ) * Complex.I) / 2).re =
        -Real.pi * t / 2 := by
      simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
      ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hG (norm_cpow_two_pi_mul_le hr hκ_pos.le) (norm_nonneg _) hC₀_nn)
      (Real.exp_pos _).le
  have hint_r : IntervalIntegrable
      (fun t : ℝ ↦ C₀ * r ^ (-κ) * Real.exp (-Real.pi * t / 2)) volume 1 T :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const 2))).intervalIntegrable 1 T
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hT (Eventually.of_forall hbd) hint_r
  have hftc : ∫ t in (1 : ℝ)..T, Real.exp (-Real.pi * t / 2) ≤ 2 / Real.pi := by
    have hi : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-Real.pi * t / 2)) volume 1 T :=
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const 2)).intervalIntegrable 1 T
    have heq : ∫ t in (1 : ℝ)..T, Real.exp (-Real.pi * t / 2) =
        -(2 / Real.pi) * Real.exp (-Real.pi * T / 2) -
          (-(2 / Real.pi) * Real.exp (-Real.pi * 1 / 2)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -(2 / Real.pi) * Real.exp (-Real.pi * t / 2))
        (fun t _ ↦ by
          have hd := (((hasDerivAt_id' t).const_mul (-Real.pi)).div_const 2).exp.const_mul
            (-(2 / Real.pi))
          refine hd.congr_deriv ?_
          field_simp [Real.pi_ne_zero]) hi
    rw [heq]
    have hle1 : Real.exp (-Real.pi * 1 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
    have hnn : 0 ≤ (2 / Real.pi) * Real.exp (-Real.pi * T / 2) := by positivity
    nlinarith [Real.pi_pos, div_pos zero_lt_two Real.pi_pos]
  calc ‖∫ t in (1 : ℝ)..T, gammaMellinConj r ((κ : ℂ) + (t : ℂ) * Complex.I)‖
    _ ≤ ∫ t in (1 : ℝ)..T, C₀ * r ^ (-κ) * Real.exp (-Real.pi * t / 2) := h1
    _ = C₀ * r ^ (-κ) * ∫ t in (1 : ℝ)..T, Real.exp (-Real.pi * t / 2) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ C₀ * r ^ (-κ) * (2 / Real.pi) :=
      mul_le_mul_of_nonneg_left hftc (by positivity)
    _ = (2 / Real.pi) * C₀ * r ^ (-κ) := by ring

/-- Uniform `O(r^{-κ})` bound on the bounded-height oscillatory integral
`∫ t in 1..b, gammaMellinOsc r (κ + i t)` for `1 ≤ b ≤ 4`. -/
theorem norm_integral_gammaMellinOsc_low_le {C₀ : ℝ}
    (hC₀ : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) 2, Real.Gamma σ ≤ C₀ ∧ Real.Gamma (σ + 2) ≤ C₀)
    {r κ b : ℝ} (hr : 0 < r) (hκ : κ ∈ Set.Icc (1 / 4 : ℝ) 2) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    ‖∫ t in (1 : ℝ)..b, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      3 * C₀ * Real.exp (2 * Real.pi) * r ^ (-κ) := by
  have hκ_pos : 0 < κ := by linarith [hκ.1]
  have hC₀_nn : 0 ≤ C₀ := (Real.Gamma_pos_of_pos hκ_pos).le.trans (hC₀ κ hκ).1
  have hbd : ∀ t ∈ Set.uIoc (1 : ℝ) b,
      ‖gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₀ * Real.exp (2 * Real.pi) * r ^ (-κ) := by
    intro t ht
    rw [Set.uIoc_of_le hb1] at ht
    rw [gammaMellinOsc, norm_mul, norm_mul, Complex.norm_exp]
    have hG : ‖Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₀ := by
      have h1 := Complex.norm_Gamma_le_Gamma_re (s := (κ : ℂ) + (t : ℂ) * Complex.I)
        (by simp [hκ_pos])
      rw [show ((κ : ℂ) + (t : ℂ) * Complex.I).re = κ by simp] at h1
      exact h1.trans (hC₀ κ hκ).1
    have hre : (-Complex.I * (Real.pi : ℂ) * ((κ : ℂ) + (t : ℂ) * Complex.I) / 2).re =
        Real.pi * t / 2 := by
      simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im]
      ring
    rw [hre]
    have hexp : Real.exp (Real.pi * t / 2) ≤ Real.exp (2 * Real.pi) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2, Real.pi_pos])
    calc ‖Complex.Gamma _‖ * ‖(2 * Real.pi * r : ℂ) ^ _‖ * Real.exp (Real.pi * t / 2)
      _ ≤ C₀ * r ^ (-κ) * Real.exp (2 * Real.pi) :=
        mul_le_mul (mul_le_mul hG (norm_cpow_two_pi_mul_le hr hκ_pos.le) (norm_nonneg _) hC₀_nn)
          hexp (Real.exp_pos _).le (by positivity)
      _ = C₀ * Real.exp (2 * Real.pi) * r ^ (-κ) := by ring
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hlen : |b - 1| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖∫ t in (1 : ℝ)..b, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖
    _ ≤ C₀ * Real.exp (2 * Real.pi) * r ^ (-κ) * |b - 1| := h1
    _ ≤ C₀ * Real.exp (2 * Real.pi) * r ^ (-κ) * 3 := by gcongr
    _ = 3 * C₀ * Real.exp (2 * Real.pi) * r ^ (-κ) := by ring

/-- First-derivative van der Corput bound on `∫ t in a..b, gammaMellinOsc r (κ + i t)` for
`1 / 2 ≤ κ ≤ 2` and `4 ≤ a ≤ b`. -/
theorem norm_integral_gammaMellinOsc_le_of_first_deriv {r κ a b δ : ℝ} (hr : 0 < r)
    (hκ1 : 1 / 2 ≤ κ) (hκ2 : κ ≤ 2) (ha : 4 ≤ a) (hab : a ≤ b) (hδ : 0 < δ)
    (hφ : ∀ t ∈ Set.Icc a b, δ ≤ |Real.log (t / (2 * Real.pi * r))|) :
    ‖∫ t in a..b, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      20 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * b ^ (κ - 1 / 2) / δ := by
  have hcongr : ∫ t in a..b, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t in a..b, stirlingAmp r κ t * Complex.exp (Complex.I * (phase r t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    exact (stirlingAmp_mul_exp_phase hr (by linarith) (by linarith [ht.1])).symm
  rw [hcongr]
  set K : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ)
  have hM : ∀ t ∈ Set.Icc a b, ‖stirlingAmp r κ t‖ ≤ K * b ^ (κ - 1 / 2) := fun t ht ↦ by
    have h1 := norm_stirlingAmp_le (t := t) hr ⟨by linarith, hκ2⟩ (by linarith [ht.1])
    refine h1.trans ?_
    dsimp only [K]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by linarith)) (by positivity)
  have hV := integral_norm_deriv_stirlingAmp_ge_half hr hκ1 hκ2 ha hab
  have hbd := PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_monotone_deriv hab hδ
    (contDiffOn_stirlingAmp (by linarith) (by linarith)) hM hV
    (contDiffOn_two_phase hr (by linarith)) (Or.inl (monotoneOn_deriv_phase hr (by linarith)))
    fun t ht ↦ by rw [(hasDerivAt_phase hr (by linarith [ht.1])).deriv]; exact hφ t ht
  refine hbd.trans_eq ?_
  dsimp only [K]; ring

/-- Second-derivative van der Corput bound on `∫ t in a..b, gammaMellinOsc r (κ + i t)` for
`1 / 2 ≤ κ ≤ 2` and `4 ≤ a ≤ b`. -/
theorem norm_integral_gammaMellinOsc_le_of_second_deriv {r κ a b : ℝ} (hr : 0 < r)
    (hκ1 : 1 / 2 ≤ κ) (hκ2 : κ ≤ 2) (ha : 4 ≤ a) (hab : a ≤ b) :
    ‖∫ t in a..b, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      108 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * b ^ κ := by
  have hb_pos : 0 < b := by linarith
  have hcongr : ∫ t in a..b, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t in a..b, stirlingAmp r κ t * Complex.exp (Complex.I * (phase r t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    exact (stirlingAmp_mul_exp_phase hr (by linarith) (by linarith [ht.1])).symm
  rw [hcongr]
  set K : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ)
  have hM : ∀ t ∈ Set.Icc a b, ‖stirlingAmp r κ t‖ ≤ K * b ^ (κ - 1 / 2) := fun t ht ↦ by
    have h1 := norm_stirlingAmp_le (t := t) hr ⟨by linarith, hκ2⟩ (by linarith [ht.1])
    refine h1.trans ?_
    dsimp only [K]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by linarith)) (by positivity)
  have hV := integral_norm_deriv_stirlingAmp_ge_half hr hκ1 hκ2 ha hab
  have hbd := PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_second_deriv hab
    (by positivity : 0 < 1 / b) (contDiffOn_stirlingAmp (by linarith) (by linarith)) hM hV
    (contDiffOn_two_phase hr (by linarith)) fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [iteratedDeriv_two_phase hr ht_pos, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one ht_pos ht.2
  refine hbd.trans_eq ?_
  have hsq : b ^ (κ - 1 / 2) / Real.sqrt (1 / b) = b ^ κ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one,
      Real.sqrt_eq_rpow, ← Real.rpow_add hb_pos]
    congr 1; ring
  calc (12 * (K * b ^ (κ - 1 / 2) + 8 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) *
          b ^ (κ - 1 / 2))) / Real.sqrt (1 / b)
    _ = 108 * K * (b ^ (κ - 1 / 2) / Real.sqrt (1 / b)) := by dsimp only [K]; ring
    _ = 108 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * b ^ κ := by
      rw [hsq]; dsimp only [K]; ring

/-- Uniform first-derivative van der Corput bound on the exponentially damped quarter-line
oscillatory integral `∫ t in a..b, exp(-α t) * gammaMellinOsc r (1 / 4 + i t)` for `α ≥ 0` and
`4 ≤ a ≤ b`. -/
theorem norm_integral_damped_gammaMellinOsc_quarter_le {r α a b δ : ℝ} (hr : 0 < r) (hα : 0 ≤ α)
    (ha : 4 ≤ a) (hab : a ≤ b) (hδ : 0 < δ)
    (hφ : ∀ t ∈ Set.Icc a b, δ ≤ |Real.log (t / (2 * Real.pi * r))|) :
    ‖∫ t in a..b, Complex.exp (-((α * t : ℝ) : ℂ)) *
        gammaMellinOsc r ((1 / 4 : ℝ) + (t : ℂ) * Complex.I)‖ ≤
      22 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-(1 / 4 : ℝ)) * a ^ (-(1 / 4 : ℝ)) / δ := by
  have hcongr : ∫ t in a..b, Complex.exp (-((α * t : ℝ) : ℂ)) *
        gammaMellinOsc r ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) =
      ∫ t in a..b, (Complex.exp (-((α * t : ℝ) : ℂ)) * stirlingAmp r (1 / 4) t) *
        Complex.exp (Complex.I * (phase r t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    rw [mul_assoc]
    congr 1
    exact (stirlingAmp_mul_exp_phase hr (by norm_num : (0 : ℝ) < 1 / 4)
      (by linarith [ht.1] : 0 < t)).symm
  rw [hcongr]
  obtain ⟨hcd, hM, hV⟩ := damped_stirlingAmp_quarter_bounds hr hα ha hab
  have hbd := PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_monotone_deriv hab hδ
    hcd hM hV (contDiffOn_two_phase hr (by linarith))
    (Or.inl (monotoneOn_deriv_phase hr (by linarith)))
    fun t ht ↦ by rw [(hasDerivAt_phase hr (by linarith [ht.1])).deriv]; exact hφ t ht
  refine hbd.trans_eq ?_
  ring

end RiemannZeta.DerivativeMoments

end PaperLib


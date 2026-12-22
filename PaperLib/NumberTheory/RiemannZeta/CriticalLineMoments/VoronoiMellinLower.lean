/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Inversion
public import PaperLib.NumberTheory.RiemannZeta.CriticalLineMoments.ComplexLaplaceMellin
public import PaperLib.NumberTheory.CriticalLineMoments.Defs
public import PaperLib.NumberTheory.CriticalLineMoments.MellinContour

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Voronoi-Type Mellin Evaluation and Lower Bound on $\mathrm{Re}(s) = -1/2$

This module evaluates the vertical Mellin integral
$\int_{\mathbb{R}} \Gamma(-1/2 + iy)\zeta(-1/2 + iy)^2 e^{-(-1/2 + iy)L}\,dy$ via the functional
equation of $\zeta(s)$ and holomorphic Mellin inversion of $\Gamma(u)$ on $\mathrm{Re}(u) = 3/2$,
obtaining the Voronoi-type exponential series $i (4\pi^2 / w) \sum_{m,n \ge 1} e^{-4\pi^2 m n / w}$
up to $O(\|w\|^{1/2})$, and deduces a $\gg \delta^{-1/2}$ lower bound for
$w = 2\pi i (e^{-i(\delta + i\alpha)} - 1)$ in the range
$\sqrt{\delta} \le \alpha \le \frac{3}{2}\sqrt{\delta}$.

All results are proved under standard Lean axioms.

## Main results

- `PaperLib.RiemannZeta.holomorphicMellinInv_three_halves_Gamma_eq_cexp_neg`: holomorphic Mellin
  inversion of $\Gamma(s)$ on $\mathrm{Re}(s) = 3/2$ equals $e^{-z}$ on $\mathrm{Re}(z) > 0$.
- `PaperLib.RiemannZeta.integral_neg_half_mellinZetaSqIntegrand_sub_voronoi_le`: uniform
  $O(\|w\|^{1/2})$ approximation of the $\mathrm{Re}(s) = -1/2$ Mellin integral by the Voronoi
  double series.
- `PaperLib.RiemannZeta.exists_voronoi_lower_bound`: unconditional
  $\ge c_{\mathrm{vor}} \delta^{-1/2}$ lower bound on $\mathrm{Re}(s) = -1/2$ for
  $\sqrt{\delta} \le \alpha \le \frac{3}{2}\sqrt{\delta}$.

## References

- A. Good (1977), *Ein $\Omega$-Resultat für das quadratische Mittel der Riemannschen Zetafunktion
  auf der kritischen Linie*, Invent. Math. 41 (3), 233–251.
- E. C. Titchmarsh (1986), *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University
  Press, Chapter VII.
* Jan Moser, *Jacob's ladders and wander from Hardy-Littlewood integral (1918) to the
  $ζ$-Platonic cube form of equivalent of the Fermat-Wiles theorem*, arXiv:2610.37723 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology

open RiemannZeta

namespace PaperLib.RiemannZeta

/-! ### 1. Holomorphic Mellin Inversion of $\Gamma(s)$ on $\mathrm{Re}(s) = 3/2$ -/

private lemma exists_norm_Gamma_three_halves_vertical_exp_decay {θ₀ : ℝ}
    (hθ₀ : θ₀ < Real.pi / 2) :
    ∃ M : ℝ, ∀ t : ℝ,
      ‖Complex.Gamma ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  obtain ⟨_, c₂, _, _, hst⟩ := exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  set η : ℝ := Real.pi / 2 - θ₀
  obtain ⟨B, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := 1) (sub_pos.mpr hθ₀)
  refine ⟨c₂ * B, fun t ↦ ?_⟩
  have h1 := (hst ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)
    (by simp; norm_num) (by simp; norm_num)).2
  have hre : ((3 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 3 / 2 := by simp
  have him : ((3 / 2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [hre, him, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num] at h1
  have hsplit : Real.exp (-Real.pi * |t| / 2) =
      Real.exp (-η * |t|) * Real.exp (-θ₀ * |t|) := by
    rw [← Real.exp_add]; congr 1; dsimp only [η]; ring
  calc ‖Complex.Gamma ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ c₂ * (1 + |t|) ^ (1 : ℝ) * Real.exp (-Real.pi * |t| / 2) := h1
    _ = c₂ * ((1 + |t|) ^ (1 : ℝ) * Real.exp (-η * |t|)) * Real.exp (-θ₀ * |t|) := by
        rw [hsplit]; ring
    _ ≤ c₂ * B * Real.exp (-θ₀ * |t|) := by
        gcongr; exact hB_bd |t| (abs_nonneg t)

/-- Holomorphic Mellin inversion of `Complex.Gamma` along `Re(s) = 3 / 2` equals `exp (-z)` on
the open right half-plane `0 < z.re`. -/
theorem holomorphicMellinInv_three_halves_Gamma_eq_cexp_neg {z : ℂ} (hz : 0 < z.re) :
    MeasureTheory.holomorphicMellinInv (3 / 2) Complex.Gamma z = Complex.exp (-z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume := by
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hnot : ∀ m : ℕ, ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ -m := fun m h ↦ by
      have := congrArg Complex.re h
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma _ hnot).continuousAt.comp
      (f := fun u : ℝ ↦ ((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  have hF_an : AnalyticOnNhd ℂ (MeasureTheory.holomorphicMellinInv (3 / 2) Complex.Gamma) U := by
    intro w₀ hw₀
    have hw₀_re : 0 < w₀.re := hw₀
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀_re
    have harg_lt : |w₀.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₀_re)
    let θ₀ : ℝ := (|w₀.arg| + Real.pi / 2) / 2
    have hθ_lt : θ₀ < Real.pi / 2 := by dsimp only [θ₀]; linarith
    obtain ⟨M, hM⟩ := exists_norm_Gamma_three_halves_vertical_exp_decay hθ_lt
    have hM' : ∀ t : ℝ, ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
      intro t
      simpa [show (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) by norm_num] using hM t
    have han_sec := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay_of_le_pi
      (c := 3 / 2) (M := M) (θ₀ := θ₀) (φ := Complex.Gamma)
      (by linarith [Real.pi_pos]) hmeas hM'
    exact han_sec w₀ ⟨hw₀_ne, by dsimp only [θ₀]; linarith⟩
  have hG_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.exp (-w)) U :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ),
      MeasureTheory.holomorphicMellinInv (3 / 2) Complex.Gamma w = Complex.exp (-w) := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨O, hO_open, h1O, hOV⟩ := hV
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hO_open 1 h1O
    let x : ℝ := 1 + min (r / 2) (1 / 2)
    have hx_gt1 : 1 < x := by dsimp only [x]; linarith [lt_min (half_pos hr_pos) one_half_pos]
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
    have hx_mem : (x : ℂ) ∈ V := by
      apply hOV
      refine ⟨hball ?_, Complex.ofReal_ne_one.mpr hx_gt1.ne'⟩
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx_gt1)]
      have : x - 1 = min (r / 2) (1 / 2) := by dsimp only [x]; ring
      rw [this]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    refine ⟨(x : ℂ), hx_mem, ?_⟩
    rw [MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv (3 / 2) Complex.Gamma hx_pos,
      Complex.mellinInv_Gamma (by norm_num : (0 : ℝ) < 3 / 2) hx_pos,
      Complex.ofReal_exp, Complex.ofReal_neg]
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U] : (1 : ℂ) ∈ U) hfreq hz

/-! ### 2. Functional Equation on $\mathrm{Re}(s) = -1/2$ and Tangent Remainder Bounds -/

private lemma sin_pi_neg_half_div_two_ne_zero (y : ℝ) :
    Complex.sin ((Real.pi : ℂ) * (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have heq : (Real.pi : ℂ) * (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2 =
      ((-Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * y / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq] at hk
  have hre := congrArg Complex.re hk
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, intCast_re, intCast_im] at hre
  have hk_pi : (4 * (k : ℝ) + 1) * Real.pi = 0 := by linarith
  have hk_eq : (4 : ℝ) * (k : ℝ) = -1 := by
    linarith [(mul_eq_zero.mp hk_pi).resolve_right Real.pi_ne_zero]
  have hk_int : (4 : ℤ) * k = -1 := by exact_mod_cast hk_eq
  omega

private lemma cos_pi_neg_half_div_two_ne_zero (y : ℝ) :
    Complex.cos ((Real.pi : ℂ) * (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have heq : (Real.pi : ℂ) * (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2 =
      ((-Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * y / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq] at hk
  have hre := congrArg Complex.re hk
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero] at hre
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrhs_re : ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2).re =
      (2 * (k : ℝ) + 1) * Real.pi / 2 := by
    rw [show (2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2 =
        (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) by push_cast; ring]
    simp
  rw [hrhs_re] at hre
  have hk_eq : (2 : ℝ) * (2 * (k : ℝ) + 1) = -1 := by
    field_simp [hpi] at hre
    linarith
  have hk_int : (2 : ℤ) * (2 * k + 1) = -1 := by exact_mod_cast hk_eq
  omega

private lemma Gamma_mul_riemannZeta_sq_neg_half (y : ℝ) :
    let s : ℂ := -(1 / 2 : ℂ) + (y : ℂ) * Complex.I
    Complex.Gamma s * riemannZeta s ^ 2 =
      (2 * (Real.pi : ℂ)) ^ (2 * s - 1) * Complex.tan ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (1 - s) * riemannZeta (1 - s) ^ 2 := by
  intro s
  have hs_neg : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp [s] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_one : 1 - s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [s] at hre
  have hfe := riemannZeta_one_sub hs_neg hs_one
  rw [sub_sub_cancel] at hfe
  have hcos_sin : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) =
      Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring,
      Complex.cos_pi_div_two_sub]
  rw [hcos_sin, show -(1 - s) = s - 1 by ring] at hfe
  have hG := Complex.Gamma_mul_Gamma_one_sub s
  have hsin2 : Complex.sin ((Real.pi : ℂ) * s) =
      2 * Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) := by
    simpa [mul_assoc, show 2 * ((Real.pi : ℂ) * s / 2) = (Real.pi : ℂ) * s by ring] using
      Complex.sin_two_mul ((Real.pi : ℂ) * s / 2)
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 := sin_pi_neg_half_div_two_ne_zero y
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := cos_pi_neg_half_div_two_ne_zero y
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcpow : (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ)) ^ (s - 1)) ^ 2 =
      (2 * (Real.pi : ℂ)) ^ (2 * s - 1) := by
    rw [sq, ← Complex.cpow_add _ _ h2pi_ne]
    conv_lhs => lhs; rw [← Complex.cpow_one (2 * (Real.pi : ℂ))]
    rw [← Complex.cpow_add _ _ h2pi_ne]
    congr 1
    ring
  rw [hfe, Complex.tan_eq_sin_div_cos]
  calc Complex.Gamma s * (2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
          Complex.sin ((Real.pi : ℂ) * s / 2) * riemannZeta (1 - s)) ^ 2
      = (Complex.Gamma s * Complex.Gamma (1 - s)) *
          (4 * ((2 * (Real.pi : ℂ)) ^ (s - 1)) ^ 2 * Complex.Gamma (1 - s) *
            Complex.sin ((Real.pi : ℂ) * s / 2) ^ 2 * riemannZeta (1 - s) ^ 2) := by ring
    _ = ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
            Complex.cos ((Real.pi : ℂ) * s / 2))) *
          (4 * ((2 * (Real.pi : ℂ)) ^ (s - 1)) ^ 2 * Complex.Gamma (1 - s) *
            Complex.sin ((Real.pi : ℂ) * s / 2) ^ 2 * riemannZeta (1 - s) ^ 2) := by
        rw [hG, hsin2]
    _ = ((2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ)) ^ (s - 1)) ^ 2) *
          (Complex.sin ((Real.pi : ℂ) * s / 2) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
          Complex.Gamma (1 - s) * riemannZeta (1 - s) ^ 2 := by
        field_simp [hsin_ne, hcos_ne]
        ring
    _ = (2 * (Real.pi : ℂ)) ^ (2 * s - 1) *
          (Complex.sin ((Real.pi : ℂ) * s / 2) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
          Complex.Gamma (1 - s) * riemannZeta (1 - s) ^ 2 := by
        rw [hcpow]

private lemma norm_tan_neg_half_sub_I_le (y : ℝ) :
    ‖Complex.tan ((Real.pi : ℂ) * (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2) - Complex.I‖ ≤
      2 ∧ (0 < y →
        ‖Complex.tan ((Real.pi : ℂ) * (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2) -
            Complex.I‖ ≤ 2 * Real.exp (-Real.pi * y)) := by
  set z : ℂ := (Real.pi : ℂ) * (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2
  set E : ℂ := Complex.exp (2 * z * Complex.I)
  set F : ℂ := Complex.exp (-2 * z * Complex.I)
  have hE_eq : E = -Complex.I * ((Real.exp (-Real.pi * y) : ℝ) : ℂ) := by
    have hexp : 2 * z * Complex.I =
        ((-Real.pi * y : ℝ) : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [show E = Complex.exp (2 * z * Complex.I) from rfl, hexp, Complex.exp_add,
      Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring
  have hF_eq : F = Complex.I * ((Real.exp (Real.pi * y) : ℝ) : ℂ) := by
    have hexp : -2 * z * Complex.I =
        ((Real.pi * y : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [show F = Complex.exp (-2 * z * Complex.I) from rfl, hexp, Complex.exp_add,
      Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring
  have hE_re : E.re = 0 := by
    rw [hE_eq, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hF_re : F.re = 0 := by
    rw [hF_eq, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h1E_ge : (1 : ℝ) ≤ ‖1 + E‖ := by
    calc (1 : ℝ) = |(1 + E).re| := by simp [hE_re]
      _ ≤ ‖1 + E‖ := Complex.abs_re_le_norm (1 + E)
  have h1F_ge : (1 : ℝ) ≤ ‖1 + F‖ := by
    calc (1 : ℝ) = |(1 + F).re| := by simp [hF_re]
      _ ≤ ‖1 + F‖ := Complex.abs_re_le_norm (1 + F)
  have h1E_ne : 1 + E ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1E_ge; linarith
  have h1F_ne : 1 + F ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1F_ge; linarith
  have hcos_ne : Complex.cos z ≠ 0 := cos_pi_neg_half_div_two_ne_zero y
  have htan_E : Complex.tan z - Complex.I = -2 * Complex.I * E / (1 + E) := by
    have he1 : Complex.cos z + Complex.sin z * Complex.I = Complex.exp (z * Complex.I) :=
      (Complex.exp_mul_I z).symm
    have hnum : (Complex.sin z - Complex.I * Complex.cos z) * Complex.exp (z * Complex.I) =
        -Complex.I * E := by
      have hsub : Complex.sin z - Complex.I * Complex.cos z =
          -Complex.I * (Complex.cos z + Complex.sin z * Complex.I) := by
        linear_combination (Complex.I_sq) * Complex.sin z
      rw [hsub, he1, show E = Complex.exp (2 * z * Complex.I) from rfl,
        show 2 * z * Complex.I = z * Complex.I + z * Complex.I by ring, Complex.exp_add]
      ring
    have hden : Complex.cos z * Complex.exp (z * Complex.I) = (1 + E) / 2 := by
      have h2c : 2 * Complex.cos z =
          Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I) := by
        rw [Complex.cos]; ring
      have hexp2 : Complex.exp (z * Complex.I) * Complex.exp (z * Complex.I) = E := by
        rw [← Complex.exp_add]; congr 1; ring
      have hexp0 : Complex.exp (-z * Complex.I) * Complex.exp (z * Complex.I) = 1 := by
        rw [← Complex.exp_add, show -z * Complex.I + z * Complex.I = 0 by ring, Complex.exp_zero]
      calc Complex.cos z * Complex.exp (z * Complex.I)
          = ((Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2) *
              Complex.exp (z * Complex.I) := by rw [← h2c]; ring
        _ = (1 + E) / 2 := by linear_combination (hexp2 + hexp0) / 2
    rw [Complex.tan_eq_sin_div_cos]
    have h_eq : Complex.sin z / Complex.cos z - Complex.I =
        ((Complex.sin z - Complex.I * Complex.cos z) * Complex.exp (z * Complex.I)) /
          (Complex.cos z * Complex.exp (z * Complex.I)) := by
      have hexp_ne : Complex.exp (z * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hcos_ne, hexp_ne]
    rw [h_eq, hnum, hden]
    field_simp [h1E_ne]
  have htan_F : Complex.tan z - Complex.I = -2 * Complex.I / (1 + F) := by
    rw [htan_E]
    have hEF : E * F = 1 := by
      dsimp only [E, F]
      rw [← Complex.exp_add, show 2 * z * Complex.I + -2 * z * Complex.I = 0 by ring,
        Complex.exp_zero]
    rw [div_eq_div_iff h1E_ne h1F_ne]
    linear_combination -2 * Complex.I * hEF
  refine ⟨?_, ?_⟩
  · rw [htan_F, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    exact div_le_self (by positivity) h1F_ge
  · intro _
    rw [htan_E, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hnormE : ‖E‖ = Real.exp (-Real.pi * y) := by
      rw [hE_eq, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnormE]
    exact div_le_self (by positivity) h1E_ge

/-! ### 3. Voronoi Approximation of the $\mathrm{Re}(s) = -1/2$ Mellin Integral -/

private lemma norm_exp_neg_half_line (L : ℂ) (y : ℝ) :
    ‖Complex.exp (-(-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) * L)‖ =
      ‖Complex.exp L‖ ^ (1 / 2 : ℝ) * Real.exp (y * L.im) := by
  have hre : (-(-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) * L).re =
      (1 / 2 : ℝ) * L.re + y * L.im := by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_add, Complex.norm_exp,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm (1 / 2 : ℝ) L.re]

private noncomputable def voronoiMainTerm (L : ℂ) (p : ℕ × ℕ) (y : ℝ) : ℂ :=
  let s : ℂ := -(1 / 2 : ℂ) + (y : ℂ) * Complex.I
  let k : ℕ := (p.1 + 1) * (p.2 + 1)
  Complex.I * (2 * (Real.pi : ℂ)) ^ (2 * s - 1) * Complex.Gamma (1 - s) *
    (k : ℂ) ^ (s - 1) * Complex.exp (-s * L)

private noncomputable def voronoiRemTerm (L : ℂ) (p : ℕ × ℕ) (y : ℝ) : ℂ :=
  let s : ℂ := -(1 / 2 : ℂ) + (y : ℂ) * Complex.I
  let k : ℕ := (p.1 + 1) * (p.2 + 1)
  (Complex.tan ((Real.pi : ℂ) * s / 2) - Complex.I) * (2 * (Real.pi : ℂ)) ^ (2 * s - 1) *
    Complex.Gamma (1 - s) * (k : ℂ) ^ (s - 1) * Complex.exp (-s * L)

private lemma main_voronoi_term_integral {L w : ℂ} (hL0 : 0 ≤ L.im)
    (hL_hi : L.im < Real.pi / 2) (hw : w = Complex.exp L) (hw_re : 0 < w.re)
    (p : ℕ × ℕ) :
    ∫ y : ℝ, voronoiMainTerm L p y =
      Complex.I * ((4 * (Real.pi : ℂ) ^ 2) / w) *
        Complex.exp (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w) := by
  set k : ℕ := (p.1 + 1) * (p.2 + 1)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  set A : ℝ := 4 * Real.pi ^ 2 * (k : ℝ)
  have hA_pos : 0 < A := by positivity
  set Z : ℂ := (A : ℂ) / w
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hZ_re : 0 < Z.re := by
    dsimp only [Z]
    rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re]
    exact mul_pos hA_pos (div_pos hw_re (Complex.normSq_pos.mpr hw_ne))
  have hlogZ : Complex.log Z = (Real.log A : ℂ) - L := by
    have hexp : Complex.exp ((Real.log A : ℂ) - L) = Z := by
      rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hA_pos,
        Complex.exp_neg, ← hw, ← div_eq_mul_inv]
    rw [← hexp, Complex.log_exp]
    · simp only [sub_im, ofReal_im, zero_sub]
      linarith [Real.pi_pos]
    · simp only [sub_im, ofReal_im, zero_sub]
      linarith [Real.pi_pos]
  have hhm := holomorphicMellinInv_three_halves_Gamma_eq_cexp_neg hZ_re
  rw [MeasureTheory.holomorphicMellinInv_apply, smul_eq_mul] at hhm
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hint_Z : ∫ y : ℝ, Complex.exp (-((3 / 2 : ℂ) + (y : ℂ) * Complex.I) * Complex.log Z) *
      Complex.Gamma ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.exp (-Z) := by
    have hmul := congrArg ((2 * (Real.pi : ℂ)) * ·) hhm
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at hmul
    simpa [smul_eq_mul, Complex.ofReal_ofNat] using hmul
  have hZ_eq : (A : ℂ) = 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) := by
    dsimp only [A]; push_cast; ring
  have h_sub_neg : ∫ y : ℝ, voronoiMainTerm L p y = ∫ y : ℝ, voronoiMainTerm L p (-y) :=
    (MeasureTheory.integral_neg_eq_self (voronoiMainTerm L p) volume).symm
  have hcongr : ∫ y : ℝ, voronoiMainTerm L p (-y) =
      (Complex.I * (2 * (Real.pi : ℂ)) / w) *
        ∫ y : ℝ, Complex.exp (-((3 / 2 : ℂ) + (y : ℂ) * Complex.I) * Complex.log Z) *
          Complex.Gamma ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    set u : ℂ := (3 / 2 : ℂ) + (y : ℂ) * Complex.I
    have hs_eq : (-(1 / 2 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) = 1 - u := by
      dsimp only [u]; push_cast; ring
    have h2pi_cpow : (2 * (Real.pi : ℂ)) ^ (2 * (1 - u) - 1) =
        (2 * (Real.pi : ℂ)) * (4 * (Real.pi : ℂ) ^ 2) ^ (-u) := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have h4pi_pos : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
      have h4pi_ne : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hlog4 : (Real.log (4 * Real.pi ^ 2) : ℂ) = 2 * (Real.log (2 * Real.pi) : ℂ) := by
        rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring, Real.log_pow]
        push_cast; ring
      rw [show 2 * (1 - u) - 1 = (1 : ℂ) + (-2 * u) by ring, Complex.cpow_add _ _ h2pi_ne,
        Complex.cpow_one, Complex.cpow_def_of_ne_zero h2pi_ne,
        Complex.cpow_def_of_ne_zero h4pi_ne,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log h2pi_pos.le,
        show (4 * (Real.pi : ℂ) ^ 2) = ((4 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log h4pi_pos.le, hlog4]
      congr 2; ring
    have hA_cpow : (4 * (Real.pi : ℂ) ^ 2) ^ (-u) * (k : ℂ) ^ (-u) =
        Complex.exp (-u * (Real.log A : ℂ)) := by
      have h4_eq : (4 * (Real.pi : ℂ) ^ 2) = ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      have hk_eq : (k : ℂ) = ((k : ℝ) : ℂ) := by push_cast; rfl
      rw [h4_eq, hk_eq, ← Complex.ofReal_mul_cpow (by positivity),
        ← Complex.ofReal_mul,
        show (4 * Real.pi ^ 2 : ℝ) * (k : ℝ) = A from rfl,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA_pos.ne'),
        ← Complex.ofReal_log hA_pos.le, mul_comm]
    have hexp_L : Complex.exp (-(1 - u) * L) = w⁻¹ * Complex.exp (u * L) := by
      rw [show -(1 - u) * L = -L + u * L by ring, Complex.exp_add, Complex.exp_neg, ← hw]
    have hexp_Z : Complex.exp (-u * (Real.log A : ℂ)) * Complex.exp (u * L) =
        Complex.exp (-u * Complex.log Z) := by
      rw [← Complex.exp_add, hlogZ]
      congr 1; ring
    dsimp only [voronoiMainTerm]
    rw [hs_eq, show 1 - (1 - u) = u by ring, show (1 - u) - 1 = -u by ring,
      h2pi_cpow, hexp_L]
    calc Complex.I * (2 * (Real.pi : ℂ) * (4 * (Real.pi : ℂ) ^ 2) ^ (-u)) * Complex.Gamma u *
          (k : ℂ) ^ (-u) * (w⁻¹ * Complex.exp (u * L))
        = (Complex.I * (2 * (Real.pi : ℂ)) / w) *
            (((4 * (Real.pi : ℂ) ^ 2) ^ (-u) * (k : ℂ) ^ (-u)) * Complex.exp (u * L) *
              Complex.Gamma u) := by ring
      _ = (Complex.I * (2 * (Real.pi : ℂ)) / w) *
            (Complex.exp (-u * Complex.log Z) * Complex.Gamma u) := by
          rw [hA_cpow, hexp_Z]
  rw [h_sub_neg, hcongr, hint_Z]
  rw [show (-Z) = -(4 * (Real.pi : ℂ) ^ 2 * (k : ℂ)) / w by dsimp only [Z]; rw [hZ_eq]; ring]
  ring

private lemma summable_k_rpow_neg_three_halves :
    Summable (fun p : ℕ × ℕ ↦ (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hhas := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
  have hsum_1d : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := hhas.summable
  have hprod := hsum_1d.mul_of_nonneg hsum_1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine hprod.congr fun p ↦ ?_
  push_cast
  exact (Real.mul_rpow (by positivity) (by positivity)).symm

private lemma integrable_voronoiMainTerm {L : ℂ} (hL_im : |L.im| < Real.pi / 2) :
    ∃ (c₂ B_L : ℝ), 0 < c₂ ∧ 0 < B_L ∧ ∀ p : ℕ × ℕ,
      Integrable (voronoiMainTerm L p) volume ∧
      (∀ y : ℝ, ‖voronoiMainTerm L p y‖ ≤
        ‖Complex.exp L‖ ^ (1 / 2 : ℝ) * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
          ((2 * Real.pi) ^ (-2 : ℝ) * c₂ * B_L *
            Real.exp (-((Real.pi / 2 - |L.im|) / 2) * |y|))) := by
  let η : ℝ := (Real.pi / 2 - |L.im|) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hL_im)
  obtain ⟨B_L, hB_L, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := 1) hη
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  refine ⟨c₂, B_L, hc₂, hB_L, fun p ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (voronoiMainTerm L p) volume := by
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y ↦ ?_)
    set s : ℂ := -(1 / 2 : ℂ) + (y : ℂ) * Complex.I
    set k : ℕ := (p.1 + 1) * (p.2 + 1)
    have hnot : ∀ m : ℕ, 1 - s ≠ -m := fun m h ↦ by
      have hre := congrArg Complex.re h
      simp [s] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hk_ne : (k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).ne'
    have hcont1 : Continuous (fun u : ℝ ↦
        Complex.I * (2 * (Real.pi : ℂ)) ^ (2 * (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I) - 1)) :=
      continuous_const.mul ((Continuous.const_cpow (by fun_prop) (Or.inl h2pi_ne)))
    have hcont2 : ContinuousAt (fun u : ℝ ↦
        Complex.Gamma (1 - (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I))) y :=
      (Complex.differentiableAt_Gamma _ hnot).continuousAt.comp
        (f := fun u : ℝ ↦ 1 - (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I)) (by fun_prop)
    have hcont3 : Continuous (fun u : ℝ ↦
        (k : ℂ) ^ (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I - 1) *
          Complex.exp (-(-(1 / 2 : ℂ) + (u : ℂ) * Complex.I) * L)) :=
      (Continuous.const_cpow (by fun_prop) (Or.inl hk_ne)).mul (by fun_prop)
    exact ((hcont1.continuousAt.mul hcont2).mul hcont3.continuousAt).congr
      (Eventually.of_forall fun u ↦ by dsimp only [voronoiMainTerm, Pi.mul_apply, k]; ring)
  have hbd : ∀ y : ℝ, ‖voronoiMainTerm L p y‖ ≤
      ‖Complex.exp L‖ ^ (1 / 2 : ℝ) * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
        ((2 * Real.pi) ^ (-2 : ℝ) * c₂ * B_L * Real.exp (-η * |y|)) := by
    intro y
    set s : ℂ := -(1 / 2 : ℂ) + (y : ℂ) * Complex.I
    set k : ℕ := (p.1 + 1) * (p.2 + 1)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have hst1 := (hst (1 - s) (by simp [s]; norm_num) (by simp [s]; norm_num)).2
    have h1s_re : (1 - s).re = 3 / 2 := by simp [s]; norm_num
    have h1s_im : |(1 - s).im| = |y| := by simp [s]
    rw [h1s_re, h1s_im, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one] at hst1
    have h2pi_norm : ‖(2 * (Real.pi : ℂ)) ^ (2 * s - 1)‖ = (2 * Real.pi) ^ (-2 : ℝ) := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 1; simp [s]; norm_num
    have hk_norm : ‖(k : ℂ) ^ (s - 1)‖ = (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
      congr 1; simp [s]; norm_num
    have hexp_y : Real.exp (y * L.im) ≤ Real.exp (|L.im| * |y|) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (by rw [abs_mul, mul_comm]))
    have hsplit : Real.exp (-Real.pi * |y| / 2) * Real.exp (|L.im| * |y|) =
        Real.exp (-η * |y|) * Real.exp (-η * |y|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [η]; ring
    have hB1 := hB_bd |y| (abs_nonneg y)
    rw [Real.rpow_one] at hB1
    dsimp only [voronoiMainTerm]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      h2pi_norm, hk_norm, norm_exp_neg_half_line]
    calc (2 * Real.pi) ^ (-2 : ℝ) * ‖Complex.Gamma (1 - s)‖ * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
          (‖Complex.exp L‖ ^ (1 / 2 : ℝ) * Real.exp (y * L.im))
        ≤ (2 * Real.pi) ^ (-2 : ℝ) *
            (c₂ * (1 + |y|) * Real.exp (-Real.pi * |y| / 2)) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
            (‖Complex.exp L‖ ^ (1 / 2 : ℝ) * Real.exp (|L.im| * |y|)) := by gcongr
      _ = ‖Complex.exp L‖ ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((2 * Real.pi) ^ (-2 : ℝ) * c₂ * (1 + |y|) *
              (Real.exp (-Real.pi * |y| / 2) * Real.exp (|L.im| * |y|))) := by ring
      _ = ‖Complex.exp L‖ ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((2 * Real.pi) ^ (-2 : ℝ) * c₂ * ((1 + |y|) * Real.exp (-η * |y|)) *
              Real.exp (-η * |y|)) := by rw [hsplit]; ring
      _ ≤ ‖Complex.exp L‖ ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((2 * Real.pi) ^ (-2 : ℝ) * c₂ * B_L * Real.exp (-η * |y|)) := by gcongr
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-η * |y|)) volume :=
    (TauCeti.integrable_exp_neg_mul_abs hη).congr
      (Eventually.of_forall fun y ↦ by simp only [neg_mul])
  have hint : Integrable (voronoiMainTerm L p) volume := by
    refine (hint_exp.const_mul
      (‖Complex.exp L‖ ^ (1 / 2 : ℝ) * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
        ((2 * Real.pi) ^ (-2 : ℝ) * c₂ * B_L))).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    have h1 := hbd y
    linarith [h1]
  exact ⟨hint, hbd⟩

private lemma norm_voronoiRemTerm_uniform {c₂ : ℝ}
    (hst_bd : ∀ y : ℝ, ‖Complex.Gamma ((3 / 2 : ℂ) - (y : ℂ) * Complex.I)‖ ≤
      c₂ * (1 + |y|) * Real.exp (-Real.pi * |y| / 2))
    {L : ℂ} (hL0 : 0 ≤ L.im) (hL_hi : L.im < Real.pi / 2) (p : ℕ × ℕ) (y : ℝ) :
    ‖voronoiRemTerm L p y‖ ≤
      ‖Complex.exp L‖ ^ (1 / 2 : ℝ) * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
        (2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂ * (1 + |y|) * Real.exp (-Real.pi * |y| / 2)) := by
  set s : ℂ := -(1 / 2 : ℂ) + (y : ℂ) * Complex.I
  set k : ℕ := (p.1 + 1) * (p.2 + 1)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have h2pi_norm : ‖(2 * (Real.pi : ℂ)) ^ (2 * s - 1)‖ = (2 * Real.pi) ^ (-2 : ℝ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1; simp [s]; norm_num
  have hk_norm : ‖(k : ℂ) ^ (s - 1)‖ = (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
    congr 1; simp [s]; norm_num
  have h1s_eq : 1 - s = (3 / 2 : ℂ) - (y : ℂ) * Complex.I := by dsimp only [s]; ring
  have hG_bd : ‖Complex.Gamma (1 - s)‖ ≤ c₂ * (1 + |y|) * Real.exp (-Real.pi * |y| / 2) := by
    rw [h1s_eq]; exact hst_bd y
  have htan := norm_tan_neg_half_sub_I_le y
  have htan_exp : ‖Complex.tan ((Real.pi : ℂ) * s / 2) - Complex.I‖ * Real.exp (y * L.im) ≤ 2 := by
    rcases lt_or_ge 0 y with hy | hy
    · have h1 := htan.2 hy
      have hy_lim : y * L.im ≤ Real.pi * y / 2 := by nlinarith
      have h2 : Real.exp (y * L.im) ≤ Real.exp (Real.pi * y / 2) := Real.exp_le_exp.mpr hy_lim
      calc ‖Complex.tan ((Real.pi : ℂ) * s / 2) - Complex.I‖ * Real.exp (y * L.im)
          ≤ (2 * Real.exp (-Real.pi * y)) * Real.exp (Real.pi * y / 2) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = 2 * Real.exp (-Real.pi * y / 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])) zero_le_two
        _ = 2 := mul_one 2
    · have hy_lim : y * L.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy hL0
      have h2 : Real.exp (y * L.im) ≤ 1 := Real.exp_le_one_iff.mpr hy_lim
      calc ‖Complex.tan ((Real.pi : ℂ) * s / 2) - Complex.I‖ * Real.exp (y * L.im)
          ≤ 2 * 1 := mul_le_mul htan.1 h2 (Real.exp_pos _).le zero_le_two
        _ = 2 := mul_one 2
  dsimp only [voronoiRemTerm]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, h2pi_norm, hk_norm, norm_exp_neg_half_line]
  calc ‖Complex.tan ((Real.pi : ℂ) * s / 2) - Complex.I‖ * (2 * Real.pi) ^ (-2 : ℝ) *
        ‖Complex.Gamma (1 - s)‖ * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
        (‖Complex.exp L‖ ^ (1 / 2 : ℝ) * Real.exp (y * L.im))
      = (‖Complex.tan ((Real.pi : ℂ) * s / 2) - Complex.I‖ * Real.exp (y * L.im)) *
          ((2 * Real.pi) ^ (-2 : ℝ) * ‖Complex.Gamma (1 - s)‖ * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
            ‖Complex.exp L‖ ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 2 * ((2 * Real.pi) ^ (-2 : ℝ) * (c₂ * (1 + |y|) * Real.exp (-Real.pi * |y| / 2)) *
          (k : ℝ) ^ (-(3 / 2 : ℝ)) * ‖Complex.exp L‖ ^ (1 / 2 : ℝ)) := by gcongr
    _ = ‖Complex.exp L‖ ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
          (2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂ * (1 + |y|) * Real.exp (-Real.pi * |y| / 2)) := by
        ring

private lemma integrable_one_add_abs_mul_exp_neg_pi_div_two :
    Integrable (fun y : ℝ ↦ (1 + |y|) * Real.exp (-Real.pi * |y| / 2)) volume := by
  have hη : (0 : ℝ) < Real.pi / 4 := by positivity
  obtain ⟨B, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := 1) hη
  have hint_exp : Integrable (fun y : ℝ ↦ B * Real.exp (-(Real.pi / 4) * |y|)) volume :=
    ((TauCeti.integrable_exp_neg_mul_abs hη).congr
      (Eventually.of_forall fun y ↦ by simp only [neg_mul])).const_mul B
  refine hint_exp.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  have hB1 := hB_bd |y| (abs_nonneg y)
  rw [Real.rpow_one] at hB1
  have hsplit : Real.exp (-Real.pi * |y| / 2) =
      Real.exp (-(Real.pi / 4) * |y|) * Real.exp (-(Real.pi / 4) * |y|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + |y|) * Real.exp (-Real.pi * |y| / 2)
      = ((1 + |y|) * Real.exp (-(Real.pi / 4) * |y|)) * Real.exp (-(Real.pi / 4) * |y|) := by
        rw [hsplit]; ring
    _ ≤ B * Real.exp (-(Real.pi / 4) * |y|) := by gcongr

private lemma integrable_voronoiRemTerm {c₂ : ℝ}
    (hst_bd : ∀ y : ℝ, ‖Complex.Gamma ((3 / 2 : ℂ) - (y : ℂ) * Complex.I)‖ ≤
      c₂ * (1 + |y|) * Real.exp (-Real.pi * |y| / 2))
    {L : ℂ} (hL0 : 0 ≤ L.im) (hL_hi : L.im < Real.pi / 2) (p : ℕ × ℕ) :
    Integrable (voronoiRemTerm L p) volume := by
  have hmeas : AEStronglyMeasurable (voronoiRemTerm L p) volume := by
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y ↦ ?_)
    set s : ℂ := -(1 / 2 : ℂ) + (y : ℂ) * Complex.I
    set k : ℕ := (p.1 + 1) * (p.2 + 1)
    have hnot : ∀ m : ℕ, 1 - s ≠ -m := fun m h ↦ by
      have hre := congrArg Complex.re h
      simp [s] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hk_ne : (k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).ne'
    have hcont_tan : ContinuousAt
        (fun u : ℝ ↦ Complex.tan ((Real.pi : ℂ) * (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I) / 2) -
          Complex.I) y := by
      have hrew : (fun u : ℝ ↦
            Complex.tan ((Real.pi : ℂ) * (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I) / 2) -
              Complex.I) =
          fun u : ℝ ↦
            Complex.sin ((Real.pi : ℂ) * (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I) / 2) /
              Complex.cos ((Real.pi : ℂ) * (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I) / 2) -
            Complex.I := by
        ext u; rw [Complex.tan_eq_sin_div_cos]
      rw [hrew]
      have hcont_arg : Continuous (fun u : ℝ ↦
          (Real.pi : ℂ) * (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I) / 2) :=
        (continuous_const.mul (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).div_const 2
      exact (((Complex.continuous_sin.comp hcont_arg).continuousAt).div
        ((Complex.continuous_cos.comp hcont_arg).continuousAt)
        (cos_pi_neg_half_div_two_ne_zero y)).sub continuousAt_const
    have hcont_2pi : Continuous
        (fun u : ℝ ↦ (2 * (Real.pi : ℂ)) ^ (2 * (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I) - 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl h2pi_ne)
    have hcont_G : ContinuousAt
        (fun u : ℝ ↦ Complex.Gamma (1 - (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I))) y :=
      (Complex.differentiableAt_Gamma _ hnot).continuousAt.comp
        (f := fun u : ℝ ↦ 1 - (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I)) (by fun_prop)
    have hcont_tail : Continuous (fun u : ℝ ↦
        (k : ℂ) ^ (-(1 / 2 : ℂ) + (u : ℂ) * Complex.I - 1) *
          Complex.exp (-(-(1 / 2 : ℂ) + (u : ℂ) * Complex.I) * L)) :=
      (Continuous.const_cpow (by fun_prop) (Or.inl hk_ne)).mul (by fun_prop)
    exact (((hcont_tan.mul hcont_2pi.continuousAt).mul hcont_G).mul
      hcont_tail.continuousAt).congr
      (Eventually.of_forall fun u ↦ by dsimp only [voronoiRemTerm, Pi.mul_apply, k]; ring)
  let C_p : ℝ := ‖Complex.exp L‖ ^ (1 / 2 : ℝ) *
    (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
    (2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂)
  refine (integrable_one_add_abs_mul_exp_neg_pi_div_two.const_mul C_p).mono' hmeas
    (Eventually.of_forall fun y ↦ ?_)
  exact (norm_voronoiRemTerm_uniform hst_bd hL0 hL_hi p y).trans_eq (by dsimp only [C_p]; ring)

private lemma summable_norm_cexp_neg_voronoi {w : ℂ} (hw_re : 0 < w.re) :
    Summable (fun p : ℕ × ℕ ↦
      ‖Complex.exp (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w)‖) := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  let c : ℝ := ((4 * (Real.pi : ℂ) ^ 2) / w).re
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [show (4 * (Real.pi : ℂ) ^ 2) = ((4 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re]
    exact mul_pos (by positivity) (div_pos hw_re (Complex.normSq_pos.mpr hw_ne))
  let r : ℝ := Real.exp (-(c / 2))
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_1d : Summable (fun n : ℕ ↦ r ^ (n + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hr_nn hr_lt).mul_left r
  have hprod : Summable (fun p : ℕ × ℕ ↦ r ^ (p.1 + 1) * r ^ (p.2 + 1)) :=
    hsum_1d.mul_of_nonneg hsum_1d (fun _ ↦ pow_nonneg hr_nn _) (fun _ ↦ pow_nonneg hr_nn _)
  refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  have hre_term :
      (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w).re =
        -(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * c := by
    have hrew : -(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w =
        (((-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ)) : ℝ) : ℂ) * ((4 * (Real.pi : ℂ) ^ 2) / w) := by
      push_cast; ring
    rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.norm_exp, hre_term]
  have hprod_ge : ((p.1 + 1 : ℕ) : ℝ) + ((p.2 + 1 : ℕ) : ℝ) ≤
      2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
  have hr_pow : r ^ (p.1 + 1) * r ^ (p.2 + 1) =
      Real.exp (-(c / 2) * (((p.1 + 1 : ℕ) : ℝ) + ((p.2 + 1 : ℕ) : ℝ))) := by
    dsimp only [r]
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; ring
  rw [hr_pow]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- **Uniform $O(\|w\|^{1/2})$ Voronoi approximation on $\mathrm{Re}(s) = -1/2$**: for
`0 ≤ L.im < π / 2`, `w = Complex.exp L`, and `0 < w.re`, the vertical Mellin integral
`∫ y, mellinZetaSqIntegrand L (-1/2 + y * I)` differs from
`I * (4 * π ^ 2 / w) * ∑' (m, n), exp (-4 * π ^ 2 * (m + 1) * (n + 1) / w)` by at most
`C_vor * ‖w‖ ^ (1 / 2 : ℝ)` for an absolute constant `C_vor > 0`. -/
theorem integral_neg_half_mellinZetaSqIntegrand_sub_voronoi_le :
    ∃ C_vor : ℝ, 0 < C_vor ∧ ∀ {L w : ℂ},
      0 ≤ L.im → L.im < Real.pi / 2 → w = Complex.exp L → 0 < w.re →
      ‖(∫ y : ℝ, mellinZetaSqIntegrand L (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * ((4 * (Real.pi : ℂ) ^ 2) / w) *
          ∑' p : ℕ × ℕ, Complex.exp
            (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w)‖ ≤
        C_vor * ‖w‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  have hst_bd : ∀ y : ℝ, ‖Complex.Gamma ((3 / 2 : ℂ) - (y : ℂ) * Complex.I)‖ ≤
      c₂ * (1 + |y|) * Real.exp (-Real.pi * |y| / 2) := by
    intro y
    have h1 := (hst ((3 / 2 : ℂ) - (y : ℂ) * Complex.I)
      (by simp; norm_num) (by simp; norm_num)).2
    have hre : ((3 / 2 : ℂ) - (y : ℂ) * Complex.I).re = 3 / 2 := by simp
    have him : |((3 / 2 : ℂ) - (y : ℂ) * Complex.I).im| = |y| := by simp
    rwa [hre, him, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one] at h1
  let I_y : ℝ := ∫ y : ℝ, (1 + |y|) * Real.exp (-Real.pi * |y| / 2)
  have : 0 ≤ I_y :=
    integral_nonneg fun y ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  let K_sum : ℝ := ∑' p : ℕ × ℕ, (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  have : 0 ≤ K_sum := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  let C_vor : ℝ := 1 + 2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂ * I_y * K_sum
  have hCvor_pos : 0 < C_vor := by
    dsimp only [C_vor]
    have h0 : 0 ≤ 2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂ * I_y * K_sum := by positivity
    linarith
  refine ⟨C_vor, hCvor_pos, fun {L w} hL0 hL_hi hw hw_re ↦ ?_⟩
  have hL_im : |L.im| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [Real.pi_pos], hL_hi⟩
  obtain ⟨c₂', B_L, _, _, hMain_prop⟩ := integrable_voronoiMainTerm hL_im
  let F : ℕ × ℕ → ℝ → ℂ := fun p y ↦ voronoiMainTerm L p y + voronoiRemTerm L p y
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) volume := fun p ↦
    (hMain_prop p).1.add (integrable_voronoiRemTerm hst_bd hL0 hL_hi p)
  have hMain_int_sum : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, ‖voronoiMainTerm L p y‖) := by
    let η : ℝ := (Real.pi / 2 - |L.im|) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr hL_im)
    have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-η * |y|)) volume :=
      (TauCeti.integrable_exp_neg_mul_abs hη).congr
        (Eventually.of_forall fun y ↦ by simp only [neg_mul])
    let C_m : ℝ := ‖Complex.exp L‖ ^ (1 / 2 : ℝ) * ((2 * Real.pi) ^ (-2 : ℝ) * c₂' * B_L) *
      ∫ y : ℝ, Real.exp (-η * |y|)
    refine (summable_k_rpow_neg_three_halves.mul_right C_m).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hle : ∫ y : ℝ, ‖voronoiMainTerm L p y‖ ≤
        ∫ y : ℝ, (‖Complex.exp L‖ ^ (1 / 2 : ℝ) *
          (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((2 * Real.pi) ^ (-2 : ℝ) * c₂' * B_L)) * Real.exp (-η * |y|) := by
      refine integral_mono (hMain_prop p).1.norm (hint_exp.const_mul _) fun y ↦ ?_
      exact ((hMain_prop p).2 y).trans_eq (by ring)
    rw [integral_const_mul] at hle
    exact hle.trans_eq (by dsimp only [C_m]; ring)
  have hRem_int_le : ∀ p : ℕ × ℕ, ∫ y : ℝ, ‖voronoiRemTerm L p y‖ ≤
      (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
        (‖w‖ ^ (1 / 2 : ℝ) * (2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂ * I_y)) := by
    intro p
    have hint_rem := integrable_voronoiRemTerm hst_bd hL0 hL_hi p
    let C_rp : ℝ := ‖Complex.exp L‖ ^ (1 / 2 : ℝ) *
      (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * (2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂)
    have hle := integral_mono hint_rem.norm
      (integrable_one_add_abs_mul_exp_neg_pi_div_two.const_mul C_rp)
      fun y ↦ (norm_voronoiRemTerm_uniform hst_bd hL0 hL_hi p y).trans_eq
        (by dsimp only [C_rp]; ring)
    rw [integral_const_mul] at hle
    refine hle.trans_eq ?_
    dsimp only [C_rp, I_y]
    rw [hw]
    ring
  have hRem_int_sum : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, ‖voronoiRemTerm L p y‖) := by
    refine (summable_k_rpow_neg_three_halves.mul_right
      (‖w‖ ^ (1 / 2 : ℝ) * (2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂ * I_y))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hRem_int_le
  have hF_sum : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, ‖F p y‖) := by
    refine (hMain_int_sum.add hRem_int_sum).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hint_sum : Integrable (fun y : ℝ ↦ ‖voronoiMainTerm L p y‖ + ‖voronoiRemTerm L p y‖)
        volume :=
      (hMain_prop p).1.norm.add (integrable_voronoiRemTerm hst_bd hL0 hL_hi p).norm
    have hle := integral_mono (hF_int p).norm hint_sum fun y ↦ norm_add_le _ _
    rwa [integral_add (hMain_prop p).1.norm
      (integrable_voronoiRemTerm hst_bd hL0 hL_hi p).norm] at hle
  have hpoint : ∀ y : ℝ,
      mellinZetaSqIntegrand L (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) = ∑' p : ℕ × ℕ, F p y := by
    intro y
    set s : ℂ := -(1 / 2 : ℂ) + (y : ℂ) * Complex.I
    have h1s_re : 1 < (1 - s).re := by simp [s]
    have hhas := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
    have hsum_norm : Summable (fun m : ℕ ↦ ‖(1 : ℂ) / ((m : ℂ) + 1) ^ (1 - s)‖) := by
      refine hhas.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [one_div, norm_inv, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, show (1 - s).re = 3 / 2 by simp [s]; norm_num,
        ← Real.rpow_neg hm_pos.le]
    have hzeta_sq : riemannZeta (1 - s) ^ 2 =
        ∑' p : ℕ × ℕ, (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) ^ (s - 1) := by
      rw [sq, zeta_eq_tsum_one_div_nat_add_one_cpow h1s_re,
        tsum_mul_tsum_of_summable_norm hsum_norm hsum_norm]
      refine tsum_congr fun p ↦ ?_
      have hm_pos : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
      have h1 : (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) =
          (((p.1 : ℝ) + 1 : ℝ) : ℂ) * (((p.2 : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, show s - 1 = -(1 - s) by ring, Complex.ofReal_mul_cpow hm_pos.le,
        Complex.cpow_neg, Complex.cpow_neg]
      push_cast; ring
    rw [mellinZetaSqIntegrand_def, Gamma_mul_riemannZeta_sq_neg_half y, hzeta_sq,
      ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun p ↦ ?_
    dsimp only [F, voronoiMainTerm, voronoiRemTerm, s]
    ring
  simp_rw [hpoint]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hMain_sum : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, voronoiMainTerm L p y) :=
    hMain_int_sum.of_norm_bounded fun p ↦ norm_integral_le_integral_norm _
  have hRem_sum : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, voronoiRemTerm L p y) :=
    hRem_int_sum.of_norm_bounded fun p ↦ norm_integral_le_integral_norm _
  have hF_split : (∑' p : ℕ × ℕ, ∫ y : ℝ, F p y) =
      (∑' p : ℕ × ℕ, ∫ y : ℝ, voronoiMainTerm L p y) +
        (∑' p : ℕ × ℕ, ∫ y : ℝ, voronoiRemTerm L p y) := by
    have h1 : (fun p : ℕ × ℕ ↦ ∫ y : ℝ, F p y) =
        fun p : ℕ × ℕ ↦ (∫ y : ℝ, voronoiMainTerm L p y) + (∫ y : ℝ, voronoiRemTerm L p y) := by
      ext p
      exact integral_add (hMain_prop p).1 (integrable_voronoiRemTerm hst_bd hL0 hL_hi p)
    rw [h1, hMain_sum.tsum_add hRem_sum]
  have hMain_eval : (∑' p : ℕ × ℕ, ∫ y : ℝ, voronoiMainTerm L p y) =
      Complex.I * ((4 * (Real.pi : ℂ) ^ 2) / w) *
        ∑' p : ℕ × ℕ, Complex.exp
          (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w) := by
    have hcongr : (∑' p : ℕ × ℕ, ∫ y : ℝ, voronoiMainTerm L p y) =
        ∑' p : ℕ × ℕ, Complex.I * ((4 * (Real.pi : ℂ) ^ 2) / w) *
          Complex.exp (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w) :=
      tsum_congr fun p ↦ main_voronoi_term_integral hL0 hL_hi hw hw_re p
    rw [hcongr, tsum_mul_left]
  rw [hF_split, hMain_eval, add_sub_cancel_left]
  have h_norm_rem : ‖∑' p : ℕ × ℕ, ∫ y : ℝ, voronoiRemTerm L p y‖ ≤
      ∑' p : ℕ × ℕ, ∫ y : ℝ, ‖voronoiRemTerm L p y‖ := by
    refine (norm_tsum_le_tsum_norm hRem_sum.norm).trans ?_
    exact hRem_sum.norm.tsum_le_tsum (fun p ↦ norm_integral_le_integral_norm _) hRem_int_sum
  have h_bound_rem : (∑' p : ℕ × ℕ, ∫ y : ℝ, ‖voronoiRemTerm L p y‖) ≤
      (2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂ * I_y * K_sum) * ‖w‖ ^ (1 / 2 : ℝ) := by
    have hsum_rhs : Summable (fun p : ℕ × ℕ ↦
        (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
          (‖w‖ ^ (1 / 2 : ℝ) * (2 * (2 * Real.pi) ^ (-2 : ℝ) * c₂ * I_y))) :=
      summable_k_rpow_neg_three_halves.mul_right _
    refine (hRem_int_sum.tsum_le_tsum hRem_int_le hsum_rhs).trans_eq ?_
    rw [tsum_mul_right]
    dsimp only [K_sum]
    ring
  refine h_norm_rem.trans (h_bound_rem.trans ?_)
  have hw_rpow_nn : 0 ≤ ‖w‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg w) _
  dsimp only [C_vor]
  nlinarith

private lemma complexLaplaceW_voronoi_params {δ α : ℝ} (hδ0 : 0 < δ) (hδ_tiny : δ < 1 / 10000)
    (hα_lo : Real.sqrt δ ≤ α) (hα_hi : α ≤ (3 / 2 : ℝ) * Real.sqrt δ) :
    let z : ℂ := (δ : ℂ) + (α : ℂ) * Complex.I
    let w : ℂ := complexLaplaceW z
    let L : ℂ := Complex.log w
    0 ≤ L.im ∧ L.im < Real.pi / 2 ∧ w = Complex.exp L ∧ 0 < w.re ∧
      2 ≤ ((4 * (Real.pi : ℂ) ^ 2) / w).re ∧
      ((4 * (Real.pi : ℂ) ^ 2) / w).re ≤ 20 ∧
      ‖w‖ ≤ 4 * Real.pi * Real.sqrt δ := by
  intro z w L
  have hsqrt_lt : Real.sqrt δ < 1 / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (hδ_tiny.trans_eq (by norm_num))
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.sqrt_pos.mpr hδ0) hα_lo
  have : α < 3 / 200 := by linarith
  have hδα : δ ≤ α := by
    have h1 : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0.le).symm
    have h2 : Real.sqrt δ * Real.sqrt δ ≤ 1 * Real.sqrt δ :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hw_re : 0 < w.re := re_complexLaplaceW_pos hδ0 (by linarith)
  have hw_im : 0 < w.im := im_complexLaplaceW_pos hδ0 (by linarith) hδα
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hL0 : 0 ≤ L.im := by
    dsimp only [L]; rw [Complex.log_im]; exact Complex.arg_nonneg_iff.mpr hw_im.le
  have hL_hi : L.im < Real.pi / 2 := by
    dsimp only [L]; rw [Complex.log_im]; exact Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
  have hw_exp : w = Complex.exp L := (Complex.exp_log hw_ne).symm
  let u₀ : ℝ := Real.exp α * Real.sin δ
  let v₀ : ℝ := Real.exp α * Real.cos δ - 1
  have hw_trig : w = (2 * (Real.pi : ℂ)) * ((u₀ : ℂ) + (v₀ : ℂ) * Complex.I) :=
    complexLaplaceW_eq_trig δ α
  have hw_re_eq : w.re = 2 * Real.pi * u₀ := by
    rw [hw_trig, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1; simp [Complex.add_re, Complex.mul_re]
  have hw_im_eq : w.im = 2 * Real.pi * v₀ := by
    rw [hw_trig, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    congr 1; simp [Complex.add_im, Complex.mul_im]
  have hw_normSq : Complex.normSq w = 4 * Real.pi ^ 2 * (u₀ ^ 2 + v₀ ^ 2) := by
    rw [Complex.normSq_apply, hw_re_eq, hw_im_eq]; ring
  have hexp_lo : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have hexp_hi : Real.exp α ≤ 1 + (41 / 40 : ℝ) * α := by
    have hb := Real.exp_bound (x := α) (by rw [abs_of_nonneg hα_pos.le]; linarith) (n := 2)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, Nat.succ_eq_add_one,
      Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at hb
    rw [abs_le, abs_of_nonneg hα_pos.le] at hb
    have hsq_le : α ^ 2 * (3 / (2 * 2)) ≤ (1 / 40 : ℝ) * α := by
      have h1 : α * (3 / 4 : ℝ) ≤ 1 / 40 := by linarith
      calc α ^ 2 * (3 / (2 * 2)) = α * (α * (3 / 4 : ℝ)) := by ring
        _ ≤ α * (1 / 40 : ℝ) := mul_le_mul_of_nonneg_left h1 hα_pos.le
        _ = (1 / 40 : ℝ) * α := mul_comm _ _
    linarith [hb.2]
  have hsin_lo : (9 / 10 : ℝ) * δ ≤ Real.sin δ := by
    have h1 := Real.sin_gt_sub_cube hδ0
    have hsq : δ ^ 2 ≤ 1 / 10000 := by
      have hle : δ ≤ 1 / 100 := by linarith
      exact (pow_le_pow_left₀ hδ0.le hle 2).trans_eq (by norm_num)
    have h2 : δ ^ 3 / 6 ≤ (1 / 10 : ℝ) * δ := by
      calc δ ^ 3 / 6 = δ * (δ ^ 2 / 6) := by ring
        _ ≤ δ * (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
        _ = (1 / 10 : ℝ) * δ := mul_comm _ _
    linarith
  have hsin_hi : Real.sin δ ≤ δ := Real.sin_le hδ0.le
  have hcos_hi : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hcos_lo : 1 - δ ^ 2 / 2 ≤ Real.cos δ := by
    have hcos_id : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (δ / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
      linarith [Real.sin_sq_add_cos_sq (δ / 2)]
    have hsin_nn : 0 ≤ Real.sin (δ / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [Real.two_le_pi])).le
    have hsq : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 :=
      pow_le_pow_left₀ hsin_nn (Real.sin_le (half_pos hδ0).le) 2
    linarith
  have hu₀_lo : (9 / 10 : ℝ) * δ ≤ u₀ := by
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp α := by linarith
    calc (9 / 10 : ℝ) * δ = 1 * ((9 / 10 : ℝ) * δ) := (one_mul _).symm
      _ ≤ Real.exp α * Real.sin δ := mul_le_mul hexp_ge1 hsin_lo (by positivity) (by positivity)
  have hu₀_nn : 0 ≤ u₀ := by linarith
  have hu₀_hi : u₀ ≤ 2 * δ := by
    have hexp_le2 : Real.exp α ≤ 2 := by linarith
    exact mul_le_mul hexp_le2 hsin_hi (Real.sin_pos_of_pos_of_lt_pi hδ0
      (by linarith [Real.two_le_pi])).le (by positivity)
  have hv₀_hi : v₀ ≤ (41 / 40 : ℝ) * α := by
    have h1 : Real.exp α * Real.cos δ ≤ Real.exp α * 1 :=
      mul_le_mul_of_nonneg_left hcos_hi (Real.exp_pos _).le
    linarith
  have hv₀_lo : (9 / 10 : ℝ) * α ≤ v₀ := by
    have hprod : (1 + α) * (1 - δ ^ 2 / 2) ≤ Real.exp α * Real.cos δ :=
      mul_le_mul hexp_lo hcos_lo (by nlinarith) (Real.exp_pos _).le
    have hδ_le_α : δ ≤ α / 100 := by
      have h1 : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0.le).symm
      have h2 : Real.sqrt δ * Real.sqrt δ ≤ (1 / 100 : ℝ) * α :=
        mul_le_mul hsqrt_lt.le hα_lo (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hδsq_le : δ ^ 2 ≤ α / 1000 := by
      have h1 : δ ≤ 1 / 10 := by linarith
      calc δ ^ 2 = δ * δ := sq δ
        _ ≤ (1 / 10 : ℝ) * (α / 100) := mul_le_mul h1 hδ_le_α hδ0.le (by norm_num)
        _ = α / 1000 := by ring
    have h_loss : (1 + α) * (δ ^ 2 / 2) ≤ α / 10 := by
      have h1 : 1 + α ≤ 2 := by linarith
      calc (1 + α) * (δ ^ 2 / 2) ≤ 2 * ((α / 1000) / 2) :=
            mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
        _ = α / 1000 := by ring
        _ ≤ α / 10 := by linarith
    have h_id : (1 + α) * (1 - δ ^ 2 / 2) - 1 = α - (1 + α) * (δ ^ 2 / 2) := by ring
    linarith [h_id]
  have hv₀_nn : 0 ≤ v₀ := by linarith
  have hsum_sq_lo : (81 / 100 : ℝ) * δ ≤ u₀ ^ 2 + v₀ ^ 2 := by
    have hα_sq : δ ≤ α ^ 2 := by
      calc δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ0.le).symm
        _ ≤ α ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hα_lo 2
    have hv_sq : (81 / 100 : ℝ) * α ^ 2 ≤ v₀ ^ 2 := by
      have h1 : ((9 / 10 : ℝ) * α) ^ 2 ≤ v₀ ^ 2 := pow_le_pow_left₀ (by positivity) hv₀_lo 2
      linarith [show ((9 / 10 : ℝ) * α) ^ 2 = (81 / 100 : ℝ) * α ^ 2 by ring]
    linarith [sq_nonneg u₀]
  have hsum_sq_hi : u₀ ^ 2 + v₀ ^ 2 ≤ (5 / 2 : ℝ) * δ := by
    have hu_sq : u₀ ^ 2 ≤ (1 / 10 : ℝ) * δ := by
      have h1 : u₀ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ hu₀_nn hu₀_hi 2
      have h2 : (2 * δ) ^ 2 = 4 * δ * δ := by ring
      have h3 : 4 * δ ≤ 1 / 10 := by linarith
      calc u₀ ^ 2 ≤ (4 * δ) * δ := by linarith [h1, h2]
        _ ≤ (1 / 10 : ℝ) * δ := mul_le_mul_of_nonneg_right h3 hδ0.le
    have hα_sq : α ^ 2 ≤ (9 / 4 : ℝ) * δ := by
      have h1 : α ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt δ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_hi 2
      have h2 : ((3 / 2 : ℝ) * Real.sqrt δ) ^ 2 = (9 / 4 : ℝ) * δ := by
        rw [mul_pow, Real.sq_sqrt hδ0.le]; ring
      linarith
    have hv_sq : v₀ ^ 2 ≤ (24 / 10 : ℝ) * δ := by
      have h1 : v₀ ^ 2 ≤ ((41 / 40 : ℝ) * α) ^ 2 := pow_le_pow_left₀ hv₀_nn hv₀_hi 2
      have h2 : ((41 / 40 : ℝ) * α) ^ 2 = (1681 / 1600 : ℝ) * α ^ 2 := by ring
      have h3 : (1681 / 1600 : ℝ) * ((9 / 4 : ℝ) * δ) ≤ (24 / 10 : ℝ) * δ := by linarith
      linarith [h1, h2, h3, mul_le_mul_of_nonneg_left hα_sq (by norm_num : (0 : ℝ) ≤ 1681 / 1600)]
    linarith
  have hx_eq : ((4 * (Real.pi : ℂ) ^ 2) / w).re = 2 * Real.pi * u₀ / (u₀ ^ 2 + v₀ ^ 2) := by
    rw [show (4 * (Real.pi : ℂ) ^ 2) = ((4 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re, hw_re_eq, hw_normSq]
    have hden_ne : u₀ ^ 2 + v₀ ^ 2 ≠ 0 := by linarith
    field_simp [Real.pi_ne_zero, hden_ne]
  have hx_lo : 2 ≤ ((4 * (Real.pi : ℂ) ^ 2) / w).re := by
    rw [hx_eq, le_div_iff₀ (by linarith)]
    have h2 : 6 * ((9 / 10 : ℝ) * δ) ≤ 2 * Real.pi * u₀ := by
      have hpi6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      exact mul_le_mul hpi6 hu₀_lo (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hx_hi : ((4 * (Real.pi : ℂ) ^ 2) / w).re ≤ 20 := by
    rw [hx_eq, div_le_iff₀ (by linarith)]
    have h1 : 2 * Real.pi * u₀ ≤ 8 * (2 * δ) := by
      have hpi8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      exact mul_le_mul hpi8 hu₀_hi hu₀_nn (by norm_num)
    linarith
  have hw_norm_hi : ‖w‖ ≤ 4 * Real.pi * Real.sqrt δ := by
    have hsq : ‖w‖ ^ 2 ≤ (4 * Real.pi * Real.sqrt δ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hw_normSq, mul_pow, mul_pow, Real.sq_sqrt hδ0.le]
      have h4 : 4 * Real.pi ^ 2 * (u₀ ^ 2 + v₀ ^ 2) ≤ 4 * Real.pi ^ 2 * ((5 / 2 : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left hsum_sq_hi (by positivity)
      have h5 : 4 * Real.pi ^ 2 * ((5 / 2 : ℝ) * δ) = 10 * Real.pi ^ 2 * δ := by ring
      have h6 : (4 * Real.pi) ^ 2 * δ = 16 * Real.pi ^ 2 * δ := by ring
      have h7 : 10 * Real.pi ^ 2 * δ ≤ 16 * Real.pi ^ 2 * δ := by
        have hpi_sq : 0 ≤ Real.pi ^ 2 * δ := mul_nonneg (sq_nonneg Real.pi) hδ0.le
        linarith
      linarith [h4, h5, h6, h7]
    exact le_of_sq_le_sq hsq (by positivity)
  exact ⟨hL0, hL_hi, hw_exp, hw_re, hx_lo, hx_hi, hw_norm_hi⟩

private lemma norm_double_exp_series_ge {w : ℂ} (hw_re : 0 < w.re)
    (hx_lo : 2 ≤ ((4 * (Real.pi : ℂ) ^ 2) / w).re)
    (hx_hi : ((4 * (Real.pi : ℂ) ^ 2) / w).re ≤ 20) :
    (1 / 2 : ℝ) * Real.exp (-20) ≤
      ‖∑' p : ℕ × ℕ, Complex.exp
        (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w)‖ := by
  let x : ℝ := ((4 * (Real.pi : ℂ) ^ 2) / w).re
  let r : ℝ := Real.exp (-x)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lo : Real.exp (-20) ≤ r := Real.exp_le_exp.mpr (by dsimp only [x]; linarith)
  have hr_hi : r ≤ 1 / 7 := by
    have he1 : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : 7 < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hr2 : r ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by dsimp only [x]; linarith)
    rw [Real.exp_neg] at hr2
    exact hr2.trans (inv_le_of_inv_le₀ (by norm_num) (by linarith))
  let f : ℕ × ℕ → ℂ := fun p ↦
    Complex.exp (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w)
  have hf_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖f p‖) := summable_norm_cexp_neg_voronoi hw_re
  let f_tail : ℕ × ℕ → ℂ := fun p ↦ if p = (0, 0) then 0 else f p
  have htail_sum : Summable (fun p : ℕ × ℕ ↦ ‖f_tail p‖) := by
    refine hf_norm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [f_tail]; split_ifs <;> simp
  have hsplit_sum : (∑' p : ℕ × ℕ, f p) = f (0, 0) + ∑' p : ℕ × ℕ, f_tail p :=
    hf_norm_sum.of_norm.tsum_eq_add_tsum_ite (0, 0)
  have hf_norm_eq : ∀ p : ℕ × ℕ, ‖f p‖ = r ^ ((p.1 + 1) * (p.2 + 1)) := by
    intro p
    dsimp only [f, r]
    have hrew : -(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w =
        (((-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ)) : ℝ) : ℂ) * ((4 * (Real.pi : ℂ) ^ 2) / w) := by
      push_cast; ring
    have hre : (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w).re =
        -(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * x := by
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Complex.norm_exp, hre, ← Real.exp_natCast_mul]
    congr 1; ring
  have hf00_norm : ‖f (0, 0)‖ = r := by simpa using hf_norm_eq (0, 0)
  have htail_bd : ‖∑' p : ℕ × ℕ, f_tail p‖ ≤ r / 2 := by
    have h1 : ‖∑' p : ℕ × ℕ, f_tail p‖ ≤ ∑' p : ℕ × ℕ, ‖f_tail p‖ :=
      norm_tsum_le_tsum_norm htail_sum
    have hprod_equiv := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖f_tail p‖)
      fun _ ↦ norm_nonneg _).mp htail_sum
    have h2 : (∑' p : ℕ × ℕ, ‖f_tail p‖) = ∑' m : ℕ, ∑' n : ℕ, ‖f_tail (m, n)‖ :=
      htail_sum.tsum_prod' hprod_equiv.1
    have houter_sum : Summable (fun m : ℕ ↦ ∑' n : ℕ, ‖f_tail (m, n)‖) := hprod_equiv.2
    have hr_lt1 : r < 1 := by linarith
    have hrow0 : (∑' n : ℕ, ‖f_tail (0, n)‖) = r ^ 2 / (1 - r) := by
      have hsum0 : Summable (fun n : ℕ ↦ ‖f_tail (0, n)‖) := hprod_equiv.1 0
      rw [hsum0.tsum_eq_zero_add]
      have hz0 : ‖f_tail (0, 0)‖ = 0 := by simp [f_tail]
      rw [hz0, zero_add]
      have hcongr : (fun n : ℕ ↦ ‖f_tail (0, n + 1)‖) = fun n : ℕ ↦ r ^ (n + 2) := by
        ext n
        have hne : ((0 : ℕ), n + 1) ≠ (0, 0) := by simp
        simp only [f_tail, hne, ↓reduceIte, hf_norm_eq]
        ring_nf
      rw [hcongr]
      have hshift : (∑' n : ℕ, r ^ (n + 2)) = (∑' n : ℕ, r ^ n) * r ^ 2 := by
        simp_rw [pow_add, tsum_mul_right]
      rw [hshift, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
      ring
    have hrow_ge : ∀ m : ℕ, (∑' n : ℕ, ‖f_tail (m + 1, n)‖) ≤ r ^ (m + 2) / (1 - r) := by
      intro m
      have hcongr : (fun n : ℕ ↦ ‖f_tail (m + 1, n)‖) =
          fun n : ℕ ↦ (r ^ (m + 2)) ^ (n + 1) := by
        ext n
        have hne : (m + 1, n) ≠ (0, 0) := by simp
        simp only [f_tail, hne, ↓reduceIte, hf_norm_eq, ← pow_mul]
      rw [hcongr]
      have hm_lt1 : r ^ (m + 2) < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (by omega)
      have hm_nn : 0 ≤ r ^ (m + 2) := pow_nonneg hr_pos.le _
      have heval : (∑' n : ℕ, (r ^ (m + 2)) ^ (n + 1)) = r ^ (m + 2) / (1 - r ^ (m + 2)) := by
        have h1' : (fun n : ℕ ↦ (r ^ (m + 2)) ^ (n + 1)) =
            fun n : ℕ ↦ r ^ (m + 2) * (r ^ (m + 2)) ^ n := by
          ext n; rw [pow_succ']
        rw [h1', tsum_mul_left, tsum_geometric_of_lt_one hm_nn hm_lt1]; ring
      rw [heval]
      have hpow_le : r ^ (m + 2) ≤ r := pow_le_of_le_one hr_pos.le hr_lt1.le (by omega)
      exact div_le_div_of_nonneg_left hm_nn (sub_pos.mpr hr_lt1) (by linarith)
    have htail_rows : (∑' m : ℕ, ∑' n : ℕ, ‖f_tail (m + 1, n)‖) ≤ r ^ 2 / (1 - r) ^ 2 := by
      have hsum1 : Summable (fun m : ℕ ↦ ∑' n : ℕ, ‖f_tail (m + 1, n)‖) :=
        houter_sum.comp_injective (fun a b h ↦ by omega)
      have hsum2 : Summable (fun m : ℕ ↦ r ^ (m + 2) / (1 - r)) := by
        refine ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left
          (r ^ 2 / (1 - r))).congr fun m ↦ ?_
        rw [pow_add]; ring
      refine (hsum1.tsum_le_tsum hrow_ge hsum2).trans_eq ?_
      have h1' : (fun m : ℕ ↦ r ^ (m + 2) / (1 - r)) =
          fun m : ℕ ↦ (r ^ 2 / (1 - r)) * r ^ m := by
        ext m; rw [pow_add]; ring
      rw [h1', tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, inv_eq_one_div,
        div_mul_div_comm, mul_one, ← sq]
    have hcomb : r ^ 2 / (1 - r) + r ^ 2 / (1 - r) ^ 2 ≤ r / 2 := by
      have h1mr : (6 / 7 : ℝ) ≤ 1 - r := by linarith
      have h1mr_pos : 0 < 1 - r := by linarith
      have hr2_1 : r ^ 2 / (1 - r) ≤ r / 6 := by
        rw [div_le_div_iff₀ h1mr_pos (by norm_num)]; nlinarith [h1mr]
      have hr2_2 : r ^ 2 / (1 - r) ^ 2 ≤ 7 * r / 36 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos h1mr_pos) (by norm_num)]
        have h1mr_sq : (36 / 49 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
        have hr_36 : r ^ 2 * 36 ≤ 7 * r * (36 / 49) := by nlinarith
        have h_mul : 7 * r * (36 / 49) ≤ 7 * r * (1 - r) ^ 2 :=
          mul_le_mul_of_nonneg_left h1mr_sq (by positivity)
        linarith
      linarith
    calc ‖∑' p : ℕ × ℕ, f_tail p‖
        ≤ ∑' p : ℕ × ℕ, ‖f_tail p‖ := h1
      _ = ∑' m : ℕ, ∑' n : ℕ, ‖f_tail (m, n)‖ := h2
      _ = (∑' n : ℕ, ‖f_tail (0, n)‖) + ∑' m : ℕ, ∑' n : ℕ, ‖f_tail (m + 1, n)‖ :=
          houter_sum.tsum_eq_zero_add
      _ ≤ r ^ 2 / (1 - r) + r ^ 2 / (1 - r) ^ 2 := by linarith
      _ ≤ r / 2 := hcomb
  have hrev : ‖f (0, 0)‖ - ‖∑' p : ℕ × ℕ, f_tail p‖ ≤ ‖f (0, 0) + ∑' p : ℕ × ℕ, f_tail p‖ := by
    have := norm_sub_norm_le (f (0, 0)) (-(∑' p : ℕ × ℕ, f_tail p))
    simpa [sub_neg_eq_add, norm_neg] using this
  change _ ≤ ‖∑' p : ℕ × ℕ, f p‖
  rw [hsplit_sum]
  linarith

/-- **Unconditional Voronoi lower bound on $\mathrm{Re}(s) = -1/2$**: there exist `c_vor > 0`
and `0 < δ₀ ≤ 1 / 16` such that for all `0 < δ < δ₀` and `√δ ≤ α ≤ (3 / 2) * √δ`,
`c_vor * δ ^ (-(1 / 2 : ℝ)) ≤ ‖∫ y, mellinZetaSqIntegrand (log (complexLaplaceW (δ + α * I)))
(-1/2 + y * I)‖`. -/
theorem exists_voronoi_lower_bound :
    ∃ c_vor δ₀ : ℝ, 0 < c_vor ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 16 ∧
      ∀ δ α : ℝ, 0 < δ → δ < δ₀ → Real.sqrt δ ≤ α → α ≤ (3 / 2 : ℝ) * Real.sqrt δ →
        c_vor * δ ^ (-(1 / 2 : ℝ)) ≤
          ‖∫ y : ℝ, mellinZetaSqIntegrand
            (Complex.log (complexLaplaceW ((δ : ℂ) + (α : ℂ) * Complex.I)))
            (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ := by
  obtain ⟨C_vor, hC_vor, h_approx⟩ := integral_neg_half_mellinZetaSqIntegrand_sub_voronoi_le
  let c_main : ℝ := (Real.pi / 2) * Real.exp (-20)
  have hc_main_pos : 0 < c_main := by positivity
  let denom : ℝ := 2 * C_vor * Real.sqrt (4 * Real.pi) + 1
  have hdenom_pos : 0 < denom := by positivity
  let δ₀ : ℝ := min (1 / 10000) ((c_main / denom) ^ 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (sq_pos_of_pos (div_pos hc_main_pos hdenom_pos))
  have hδ₀_le : δ₀ ≤ 1 / 16 := (min_le_left _ _).trans (by norm_num)
  refine ⟨c_main / 2, δ₀, half_pos hc_main_pos, hδ₀_pos, hδ₀_le,
    fun δ α hδ0 hδ_lt hα_lo hα_hi ↦ ?_⟩
  have hδ_tiny : δ < 1 / 10000 := hδ_lt.trans_le (min_le_left _ _)
  have hδ_sqrt_lt : Real.sqrt δ < c_main / denom :=
    (Real.sqrt_lt' (div_pos hc_main_pos hdenom_pos)).mpr (hδ_lt.trans_le (min_le_right _ _))
  have hsqrt_lt : Real.sqrt δ < 1 / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (hδ_tiny.trans_eq (by norm_num))
  obtain ⟨hL0, hL_hi, hw_exp, hw_re, hx_lo, hx_hi, hw_norm_hi⟩ :=
    complexLaplaceW_voronoi_params hδ0 hδ_tiny hα_lo hα_hi
  set z : ℂ := (δ : ℂ) + (α : ℂ) * Complex.I
  set w : ℂ := complexLaplaceW z
  set L : ℂ := Complex.log w
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hseries_lo := norm_double_exp_series_ge hw_re hx_lo hx_hi
  have hpref_lo : Real.pi * δ ^ (-(1 / 2 : ℝ)) ≤ ‖Complex.I * ((4 * (Real.pi : ℂ) ^ 2) / w)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_div,
      show (4 * (Real.pi : ℂ) ^ 2) = ((4 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hinv : Real.sqrt δ * δ ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ0]; norm_num
    rw [le_div_iff₀ hw_norm_pos]
    calc Real.pi * δ ^ (-(1 / 2 : ℝ)) * ‖w‖
        ≤ Real.pi * δ ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * Real.sqrt δ) := by gcongr
      _ = 4 * Real.pi ^ 2 * (Real.sqrt δ * δ ^ (-(1 / 2 : ℝ))) := by ring
      _ = 4 * Real.pi ^ 2 := by rw [hinv, mul_one]
  have hmain_lo : c_main * δ ^ (-(1 / 2 : ℝ)) ≤
      ‖Complex.I * ((4 * (Real.pi : ℂ) ^ 2) / w) * ∑' p : ℕ × ℕ, Complex.exp
        (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w)‖ := by
    rw [norm_mul]
    calc c_main * δ ^ (-(1 / 2 : ℝ))
        = (Real.pi * δ ^ (-(1 / 2 : ℝ))) * ((1 / 2 : ℝ) * Real.exp (-20)) := by
          dsimp only [c_main]; ring
      _ ≤ ‖Complex.I * ((4 * (Real.pi : ℂ) ^ 2) / w)‖ * ‖∑' p : ℕ × ℕ, Complex.exp
          (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w)‖ := by gcongr
  have herr_hi : C_vor * ‖w‖ ^ (1 / 2 : ℝ) ≤ (c_main / 2) * δ ^ (-(1 / 2 : ℝ)) := by
    have hw_le_Cw : ‖w‖ ≤ 4 * Real.pi := by
      calc ‖w‖ ≤ 4 * Real.pi * Real.sqrt δ := hw_norm_hi
        _ ≤ 4 * Real.pi * 1 := by gcongr; linarith
        _ = 4 * Real.pi := mul_one _
    have hrpow_le : ‖w‖ ^ (1 / 2 : ℝ) ≤ Real.sqrt (4 * Real.pi) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hw_le_Cw
    have h1_le : 1 ≤ (c_main / denom) * δ ^ (-(1 / 2 : ℝ)) := by
      have hinv : Real.sqrt δ * δ ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ0]; norm_num
      calc (1 : ℝ) = Real.sqrt δ * δ ^ (-(1 / 2 : ℝ)) := hinv.symm
        _ ≤ (c_main / denom) * δ ^ (-(1 / 2 : ℝ)) := by gcongr
    have hCw_bd : C_vor * Real.sqrt (4 * Real.pi) ≤ denom / 2 := by
      dsimp only [denom]; linarith
    calc C_vor * ‖w‖ ^ (1 / 2 : ℝ)
        ≤ C_vor * Real.sqrt (4 * Real.pi) := by gcongr
      _ ≤ denom / 2 := hCw_bd
      _ ≤ (denom / 2) * ((c_main / denom) * δ ^ (-(1 / 2 : ℝ))) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (c_main / 2) * δ ^ (-(1 / 2 : ℝ)) := by field_simp [hdenom_pos.ne']
  have h_app := h_approx hL0 hL_hi hw_exp hw_re
  have hrev := norm_sub_norm_le
    (Complex.I * ((4 * (Real.pi : ℂ) ^ 2) / w) * ∑' p : ℕ × ℕ, Complex.exp
      (-(4 * (Real.pi : ℂ) ^ 2 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) / w))
    (∫ y : ℝ, mellinZetaSqIntegrand L (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I))
  rw [norm_sub_rev] at hrev
  linarith

end PaperLib.RiemannZeta

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.MellinContour

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta

/-!
# Odd Completed-Zeta Contour Shift and Second-Order Stirling Cancellation

This module proves the two analytic-continuation and Gamma-factor inputs for the Gaussian-Mellin
approximate functional equation on the critical line $s = \frac{1}{2} + it$:

1. **Symmetric odd contour shift**: shifting the odd kernel
   $$H_t(w) =
     \frac{\Lambda(s + w)\,\Lambda(1 - s + w)}{\Gamma_{\mathbb{R}}(s)\,\Gamma_{\mathbb{R}}(1 - s)}
     \frac{e^{w^2}}{w}, \qquad s = \frac{1}{2} + it$$
   on $[-1, 1] \times [-R, R]$ partitioned horizontally at $y = \pm t / 2$ isolates the central
   simple pole $w = 0$ (with residue $\lvert \zeta(1/2 + it) \rvert^2$) from the shifted poles of
   $\Lambda(s + w)\Lambda(1 - s + w)$ at $\pm 1/2 \pm it$ (crushed by $e^{-t^2}$ to $O(t^{-2})$),
   giving
   $$\left\lvert \zeta\!\left(\frac{1}{2} + it\right) \right\rvert^2 =
     \mathrm{Re}\!\left(\frac{1}{\pi}\int_{-\infty}^{\infty} H_t(1 + iy)\,dy\right) +
     O(t^{-2}).$$
2. **Second-order Stirling cancellation**: using the $O(\lvert z \rvert^{-2})$ complex Stirling
   bound (`Nat.ExplicitPrimeAbundancy.norm_logGamma_sub_asymp_le_of_re_pos`), conjugate symmetry on
   $s = \frac{1}{2} + it$ cancels the $O(t^{-1})$ linear/quadratic log-Gamma remainder terms
   $(y + iy^2)/(4t)$ identically between $\Gamma_{\mathbb{R}}(s + 1 + iy)/\Gamma_{\mathbb{R}}(s)$
   and $\Gamma_{\mathbb{R}}(1 - s + 1 + iy)/\Gamma_{\mathbb{R}}(1 - s)$, approximating their
   product by $(t / (2\pi))^{1 + iy}$ up to $O((1 + \lvert y \rvert^3) / t)$ on
   $\lvert y \rvert \le \sqrt{t} / 10$.

## Main declarations

- `RiemannZeta.critPt`: critical-line point $1/2 + it$.
- `RiemannZeta.completedMomentIntegrand`: symmetric Gaussian-damped completed-zeta kernel $H_t(w)$.
- `RiemannZeta.exists_norm_zeta_sq_sub_completedMomentIntegral_le`: contour-shift identity up to
  $O(t^{-2})$ for $t \ge 200$.
- `RiemannZeta.gammaRatio`: symmetric Gamma ratio on $s = 1/2 + it$.
- `RiemannZeta.norm_gammaRatio_one_add_mul_I_sub_cpow_le`: second-order Stirling approximation on
  $\lvert y \rvert \le \sqrt{t} / 10$.
- `RiemannZeta.exists_norm_gammaRatio_one_add_mul_I_le`: global polynomial bound on
  $\mathrm{Re}(w) = 1$.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate

namespace RiemannZeta

/-! ### 1. Critical-Line Completed-Zeta Kernel, Strip Bounds, and Odd Contour Shift -/

/-- Critical-line point $s = \frac{1}{2} + it$. -/
noncomputable def critPt (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + (t : ℂ) * Complex.I

/-- Definitional expansion of `RiemannZeta.critPt`. -/
theorem critPt_def (t : ℝ) : critPt t = (1 / 2 : ℂ) + (t : ℂ) * Complex.I :=
  rfl

/-- Shift identity `critPt t + (1 + y * I) = 3 / 2 + (t + y) * I`. -/
theorem critPt_add_one_add_mul_I (t y : ℝ) :
    critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I) =
      (3 / 2 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I := by
  rw [critPt_def]
  push_cast
  ring

/-- Shift identity `1 - critPt t + (1 + y * I) = 3 / 2 + (-t + y) * I`. -/
theorem one_sub_critPt_add_one_add_mul_I (t y : ℝ) :
    1 - critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I) =
      (3 / 2 : ℂ) + ((-t + y : ℝ) : ℂ) * Complex.I := by
  rw [critPt_def]
  push_cast
  ring

private lemma one_sub_critPt_eq_conj (t : ℝ) :
    1 - critPt t = conj (critPt t) := by
  apply Complex.ext
  · simp [critPt_def]; norm_num
  · simp [critPt_def]

private lemma Gammaℝ_conj (z : ℂ) : Gammaℝ (conj z) = conj (Gammaℝ z) := by
  have h1 : -conj z / 2 = conj (-z / 2) := by rw [map_div₀, map_neg, map_ofNat]
  have h2 : conj z / 2 = conj (z / 2) := by rw [map_div₀, map_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, h1, h2, Complex.Gamma_conj]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hpi, Complex.cpow_def_of_ne_zero hpi,
    ← Complex.ofReal_log Real.pi_pos.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

private lemma differentiableAt_completedRiemannZeta {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    DifferentiableAt ℂ completedRiemannZeta z :=
  (TauCeti.analyticAt_completedRiemannZeta hz0 hz1).differentiableAt

/-- Symmetric Gaussian-damped completed-zeta integrand
$\frac{\Lambda(s + w)\,\Lambda(1 - s + w)}{\Gamma_{\mathbb{R}}(s)\,\Gamma_{\mathbb{R}}(1 - s)}
\frac{e^{w^2}}{w}$ at $s = \frac{1}{2} + it$. -/
noncomputable def completedMomentIntegrand (t : ℝ) (w : ℂ) : ℂ :=
  (completedRiemannZeta (critPt t + w) * completedRiemannZeta (1 - critPt t + w)) /
    (Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)) *
    (Complex.exp (w ^ 2) / w)

/-- Definitional expansion of `RiemannZeta.completedMomentIntegrand`. -/
theorem completedMomentIntegrand_def (t : ℝ) (w : ℂ) :
    completedMomentIntegrand t w =
      (completedRiemannZeta (critPt t + w) * completedRiemannZeta (1 - critPt t + w)) /
        (Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)) *
        (Complex.exp (w ^ 2) / w) :=
  rfl

@[simp]
theorem completedMomentIntegrand_zero (t : ℝ) : completedMomentIntegrand t 0 = 0 := by
  simp [completedMomentIntegrand_def]

private lemma completedMomentIntegrand_neg (t : ℝ) (w : ℂ) :
    completedMomentIntegrand t (-w) = -completedMomentIntegrand t w := by
  dsimp only [completedMomentIntegrand]
  have h1 : completedRiemannZeta (critPt t + -w) = completedRiemannZeta (1 - critPt t + w) := by
    rw [← completedRiemannZeta_one_sub (critPt t + -w)]
    congr 1; ring
  have h2 : completedRiemannZeta (1 - critPt t + -w) = completedRiemannZeta (critPt t + w) := by
    rw [← completedRiemannZeta_one_sub (1 - critPt t + -w)]
    congr 1; ring
  rw [h1, h2, mul_comm (completedRiemannZeta (1 - critPt t + w)), neg_sq, div_neg, mul_neg]

private lemma rectInt_neg_odd {f : ℂ → ℂ} (hodd : ∀ w : ℂ, f (-w) = -f w) (a b c d : ℝ) :
    rectInt f (-b) (-a) (-d) (-c) = rectInt f a b c d := by
  have hhor : ∀ p q r : ℝ,
      (∫ x in (-q)..(-p), f ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) =
        -∫ x in p..q, f ((x : ℂ) + (r : ℂ) * Complex.I) := fun p q r ↦ by
    rw [← intervalIntegral.integral_comp_neg (f := fun x : ℝ ↦
      f ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I))]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have heq : ((-x : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * Complex.I = -((x : ℂ) + (r : ℂ) * Complex.I) := by
      push_cast; ring
    rw [heq, hodd]
  have hver : ∀ r p q : ℝ,
      (∫ y in (-q)..(-p), f (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        -∫ y in p..q, f ((r : ℂ) + (y : ℂ) * Complex.I) := fun r p q ↦ by
    rw [← intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦
      f (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I))]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have heq : ((-r : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = -((r : ℂ) + (y : ℂ) * Complex.I) := by
      push_cast; ring
    rw [heq, hodd]
  simp only [rectInt_def]
  rw [hhor a b d, hhor a b c, hver a c d, hver b c d]
  ring

private lemma exists_completedZeta_and_denom_bounds :
    ∃ (C_Λ A_Λ C_den : ℝ), 0 < C_Λ ∧ 1 ≤ A_Λ ∧ 0 < C_den ∧
      (∀ z : ℂ, |z.re| ≤ 2 → 2 ≤ |z.im| →
        ‖completedRiemannZeta z‖ ≤
          C_Λ * (1 + |z.im|) ^ A_Λ * Real.exp (-Real.pi * |z.im| / 4)) ∧
      (∀ t : ℝ, 10 ≤ t →
        Gammaℝ (critPt t) * Gammaℝ (1 - critPt t) ≠ 0 ∧
        ‖Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)‖⁻¹ ≤
          C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  obtain ⟨Cζ, Aζ, hCζ, _, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip 0 3
  let A_Λ : ℝ := max Aζ 0 + 1
  let C_Λ : ℝ := c₂ * Cζ
  let C_den : ℝ := Real.pi ^ (1 / 2 : ℝ) / c₁ ^ 2
  have hhalf : ∀ u : ℂ, (1 / 2 : ℝ) ≤ u.re → u.re ≤ 3 → 2 ≤ |u.im| →
      ‖completedRiemannZeta u‖ ≤
        C_Λ * (1 + |u.im|) ^ A_Λ * Real.exp (-Real.pi * |u.im| / 4) := by
    intro u hlo hhi him
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hlo; linarith
    have hΓne : Gammaℝ u ≠ 0 := by
      rw [Gammaℝ_def]
      exact mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
        (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    have hΛ_eq : completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
      rw [riemannZeta_def_of_ne_zero hu0, mul_div_cancel₀ _ hΓne]
    rw [hΛ_eq, norm_mul, Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hpi_le1 : Real.pi ^ ((-u / 2).re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by simp; linarith)
    have hΓ_ub := (hst (u / 2) (by simp; linarith) (by simp; linarith)).2
    have him_half : |(u / 2).im| = |u.im| / 2 := by simp [abs_div]
    rw [him_half, show -Real.pi * (|u.im| / 2) / 2 = -Real.pi * |u.im| / 4 by ring] at hΓ_ub
    have hrpow_u : (1 + |u.im| / 2) ^ ((u / 2).re - 1 / 2) ≤ (1 + |u.im|) ^ (1 : ℝ) := by
      calc (1 + |u.im| / 2) ^ ((u / 2).re - 1 / 2)
          ≤ (1 + |u.im| / 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u.im]) (by simp; linarith)
        _ ≤ (1 + |u.im|) ^ (1 : ℝ) := by
            rw [Real.rpow_one, Real.rpow_one]; linarith [abs_nonneg u.im]
    have hζ_ub : ‖riemannZeta u‖ ≤ Cζ * (1 + |u.im|) ^ max Aζ 0 := by
      have h1 := hζ_strip u (by linarith) hhi (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u.im]) (le_max_left _ _))
        hCζ.le)
    calc Real.pi ^ (-u / 2).re * ‖Complex.Gamma (u / 2)‖ * ‖riemannZeta u‖
        ≤ 1 * (c₂ * (1 + |u.im|) ^ (1 : ℝ) * Real.exp (-Real.pi * |u.im| / 4)) *
            (Cζ * (1 + |u.im|) ^ max Aζ 0) :=
          mul_le_mul
            (mul_le_mul hpi_le1
              (hΓ_ub.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrpow_u hc₂.le) (Real.exp_pos _).le))
              (norm_nonneg _) zero_le_one)
            hζ_ub (norm_nonneg _) (by positivity)
      _ = C_Λ * ((1 + |u.im|) ^ max Aζ 0 * (1 + |u.im|) ^ (1 : ℝ)) *
            Real.exp (-Real.pi * |u.im| / 4) := by dsimp only [C_Λ]; ring
      _ = C_Λ * (1 + |u.im|) ^ A_Λ * Real.exp (-Real.pi * |u.im| / 4) := by
          rw [← Real.rpow_add (by positivity : 0 < 1 + |u.im|)]
  refine ⟨C_Λ, A_Λ, C_den, by positivity, by dsimp only [A_Λ]; linarith [le_max_right Aζ 0],
    by positivity, ?_, ?_⟩
  · intro z hz_re hz_im
    rcases le_total (1 / 2 : ℝ) z.re with hge | hle
    · exact hhalf z hge (by linarith [(abs_le.mp hz_re).2]) hz_im
    · rw [← completedRiemannZeta_one_sub z]
      have h3 : |(1 - z).im| = |z.im| := by simp
      simpa [h3] using hhalf (1 - z) (by simp; linarith)
        (by simp; linarith [(abs_le.mp hz_re).1]) (by rwa [h3])
  · intro t ht
    have ht_pos : 0 < t := by linarith
    have hconj : Gammaℝ (1 - critPt t) = conj (Gammaℝ (critPt t)) := by
      rw [one_sub_critPt_eq_conj, Gammaℝ_conj]
    have hlb_Γ := (hst (critPt t / 2)
      (by simp [critPt_def]; norm_num) (by simp [critPt_def]; norm_num)).1
    have him_c : |(critPt t / 2).im| = t / 2 := by
      simp [critPt_def, abs_of_pos ht_pos, abs_div]
    have hre_c : (critPt t / 2).re - 1 / 2 = -(1 / 4 : ℝ) := by simp [critPt_def]; norm_num
    rw [him_c, hre_c, show -Real.pi * (t / 2) / 2 = -Real.pi * t / 4 by ring] at hlb_Γ
    have hnorm_G : ‖Gammaℝ (critPt t)‖ =
        Real.pi ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma (critPt t / 2)‖ := by
      rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      congr 2; simp [critPt_def]; norm_num
    have hlb_t : (1 + t) ^ (-(1 / 4 : ℝ)) ≤ (1 + t / 2) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hlb_all : Real.pi ^ (-(1 / 4 : ℝ)) * c₁ * (1 + t) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-Real.pi * t / 4) ≤ ‖Gammaℝ (critPt t)‖ := by
      rw [hnorm_G]
      calc Real.pi ^ (-(1 / 4 : ℝ)) * c₁ * (1 + t) ^ (-(1 / 4 : ℝ)) *
              Real.exp (-Real.pi * t / 4)
          ≤ Real.pi ^ (-(1 / 4 : ℝ)) *
              (c₁ * (1 + t / 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi * t / 4)) := by
            have h := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlb_t
                (by positivity : 0 ≤ Real.pi ^ (-(1 / 4 : ℝ)) * c₁))
              (Real.exp_pos (-Real.pi * t / 4)).le
            exact h.trans_eq (by ring)
        _ ≤ Real.pi ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma (critPt t / 2)‖ :=
            mul_le_mul_of_nonneg_left hlb_Γ (by positivity)
    have hpos_lb : 0 < Real.pi ^ (-(1 / 4 : ℝ)) * c₁ * (1 + t) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-Real.pi * t / 4) := by positivity
    have hnorm_prod : ‖Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)‖ = ‖Gammaℝ (critPt t)‖ ^ 2 := by
      rw [hconj, norm_mul, Complex.norm_conj, sq]
    have hne : Gammaℝ (critPt t) * Gammaℝ (1 - critPt t) ≠ 0 := by
      rw [← norm_pos_iff, hnorm_prod]
      exact sq_pos_of_pos (hpos_lb.trans_le hlb_all)
    refine ⟨hne, ?_⟩
    rw [hnorm_prod]
    have hsq_le := pow_le_pow_left₀ hpos_lb.le hlb_all 2
    have hinv_le := inv_anti₀ (sq_pos_of_pos hpos_lb) hsq_le
    refine hinv_le.trans_eq ?_
    have hpi_sq : (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.pi ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le, Nat.cast_ofNat,
        show -(1 / 4 : ℝ) * 2 = -(1 / 2) by norm_num, Real.rpow_neg Real.pi_pos.le]
    have ht_sq : ((1 + t) ^ (-(1 / 4 : ℝ))) ^ 2 = ((1 + t) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show -(1 / 4 : ℝ) * 2 = -(1 / 2) by norm_num, Real.rpow_neg (by positivity)]
    have hexp_sq : (Real.exp (-Real.pi * t / 4)) ^ 2 = (Real.exp (Real.pi * t / 2))⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    rw [mul_pow, mul_pow, mul_pow, hpi_sq, ht_sq, hexp_sq]
    dsimp only [C_den]
    field_simp [hc₁.ne', (Real.rpow_pos_of_pos Real.pi_pos (1 / 2)).ne',
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + t) (1 / 2)).ne',
      (Real.exp_pos (Real.pi * t / 2)).ne']

private lemma exp_neg_pi_abs_cancel {t u : ℝ} (ht : 0 < t) :
    Real.exp (-Real.pi * |t + u| / 4) * Real.exp (-Real.pi * |-t + u| / 4) *
      Real.exp (Real.pi * t / 2) ≤ 1 := by
  have hsum_im : 2 * t ≤ |t + u| + |-t + u| := by
    have h := abs_sub (t + u) (-t + u)
    rw [show (t + u) - (-t + u) = 2 * t by ring, abs_of_pos (by linarith)] at h
    linarith [abs_add_le (t + u) (-(-t + u)), abs_neg (-t + u)]
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hsum_im])

private lemma one_add_abs_add_rpow_le {t u A : ℝ} (ht : 0 < t) (hA : 0 ≤ A) :
    (1 + |t + u|) ^ A ≤ (1 + t) ^ A * (1 + |u|) ^ A ∧
      (1 + |-t + u|) ^ A ≤ (1 + t) ^ A * (1 + |u|) ^ A := by
  constructor
  · rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hA
    have := abs_add_le t u; rw [abs_of_pos ht] at this; nlinarith [abs_nonneg u]
  · rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hA
    have := abs_add_le (-t) u; rw [abs_neg, abs_of_pos ht] at this; nlinarith [abs_nonneg u]

/-- Integrability of `y ↦ completedMomentIntegrand t (1 + y * I)` on `ℝ` for `t ≥ 200`. -/
theorem integrable_completedMomentIntegrand_one {t : ℝ} (ht : 200 ≤ t) :
    Integrable (fun y : ℝ ↦ completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) volume := by
  obtain ⟨C_Λ, A_Λ, C_den, hC_Λ, hA_Λ, hC_den, hΛ_bd, hden_bd⟩ :=
    exists_completedZeta_and_denom_bounds
  obtain ⟨B_g, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := 2 * A_Λ) (η := 1 / 2) (by norm_num)
  have ht10 : 10 ≤ t := by linarith
  have hcont : Continuous
      (fun y : ℝ ↦ completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this
    have hre1 : (critPt t + w).re = 3 / 2 := by
      rw [critPt_add_one_add_mul_I]; simp
    have hre2 : (1 - critPt t + w).re = 3 / 2 := by
      rw [one_sub_critPt_add_one_add_mul_I]; simp
    have hs1_0 : critPt t + w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre1; norm_num at hre1
    have hs1_1 : critPt t + w ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hre1; norm_num at hre1
    have hs2_0 : 1 - critPt t + w ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hre2; norm_num at hre2
    have hs2_1 : 1 - critPt t + w ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hre2; norm_num at hre2
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ completedRiemannZeta (critPt t + z)) w :=
      (differentiableAt_completedRiemannZeta hs1_0 hs1_1).comp w
        ((differentiableAt_const _).add differentiableAt_id)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ completedRiemannZeta (1 - critPt t + z)) w :=
      (differentiableAt_completedRiemannZeta hs2_0 hs2_1).comp w
        ((differentiableAt_const _).add differentiableAt_id)
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2) / z) w :=
      (Complex.differentiable_exp.differentiableAt.comp w
        (differentiableAt_id.pow 2)).div differentiableAt_id hw_ne
    have hd_all : DifferentiableAt ℂ (completedMomentIntegrand t) w :=
      ((hd1.mul hd2).div_const _).mul hd3
    exact hd_all.continuousAt.comp (f := fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
  let Y₀ : ℝ := 2 * t
  have hcomp : IntegrableOn
      (fun y : ℝ ↦ completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I))
      (Set.Icc (-Y₀) Y₀) volume :=
    hcont.continuousOn.integrableOn_Icc
  let K_tail : ℝ := C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp 1 * B_g
  have hdom_tail : Integrable (fun y : ℝ ↦ K_tail * Real.exp (-(1 / 2) * |y|)) volume := by
    have h1 := TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h1.congr (Eventually.of_forall fun y ↦ by rw [neg_mul])).const_mul K_tail
  have htail : IntegrableOn
      (fun y : ℝ ↦ completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I))
      (Set.Icc (-Y₀) Y₀)ᶜ volume := by
    refine hdom_tail.integrableOn.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with y hy
    have hy_big : 2 * t ≤ |y| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by dsimp only [Y₀] at h; linarith)]; dsimp only [Y₀] at h; linarith
      · rw [abs_of_pos (by dsimp only [Y₀] at h; linarith)]; dsimp only [Y₀] at h; linarith
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have him1 : |(critPt t + w).im| = |t + y| := by simp [critPt_def, w]
    have him2 : |(1 - critPt t + w).im| = |-t + y| := by simp [critPt_def, w]
    have hge1 : 2 ≤ |t + y| := by
      have := abs_sub_abs_le_abs_add y t
      rw [abs_of_pos (by linarith : 0 < t), add_comm] at this; linarith
    have hge2 : 2 ≤ |-t + y| := by
      have := abs_sub_abs_le_abs_sub y t
      rw [abs_of_pos (by linarith : 0 < t), show -t + y = y - t by ring] at *
      linarith
    have hΛ1 := hΛ_bd (critPt t + w) (by simp [critPt_def, w]; norm_num) (by rwa [him1])
    have hΛ2 := hΛ_bd (1 - critPt t + w) (by simp [critPt_def, w]; norm_num) (by rwa [him2])
    rw [him1] at hΛ1; rw [him2] at hΛ2
    have hexp_cancel := exp_neg_pi_abs_cancel (by linarith : 0 < t) (u := y)
    obtain ⟨hrpow1, hrpow2⟩ :=
      one_add_abs_add_rpow_le (t := t) (u := y) (A := A_Λ) (by linarith) (by linarith)
    have hw_inv : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      calc (1 : ℝ) = |w.re| := by simp [w]
        _ ≤ ‖w‖ := Complex.abs_re_le_norm w)
    have hexp_w : ‖Complex.exp (w ^ 2) / w‖ ≤
        Real.exp 1 * Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|) := by
      rw [norm_div, Complex.norm_exp, show (w ^ 2).re = 1 - y ^ 2 by
        rw [sq]; simp [w, Complex.mul_re]; ring, sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
      have hy_sq : Real.exp (-(y ^ 2)) ≤
          Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have : |y| ≤ |y| ^ 2 := by nlinarith
        rw [sq_abs] at this; linarith
      calc Real.exp 1 * Real.exp (-(y ^ 2)) * ‖w‖⁻¹
          ≤ Real.exp 1 * (Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hy_sq (Real.exp_pos _).le) hw_inv
              (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        _ = Real.exp 1 * Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|) := by ring
    dsimp only [completedMomentIntegrand]
    rw [norm_mul, norm_div, norm_mul, div_eq_mul_inv]
    have hnum_le : ‖completedRiemannZeta (critPt t + w)‖ *
        ‖completedRiemannZeta (1 - critPt t + w)‖ *
        ‖Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)‖⁻¹ ≤
        C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * (1 + |y|) ^ (2 * A_Λ) := by
      have hd_ub := (hden_bd t ht10).2
      have h1 := mul_le_mul
        (mul_le_mul hΛ1 hΛ2 (norm_nonneg _) (by positivity))
        hd_ub (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      have h2 : (C_Λ * (1 + |t + y|) ^ A_Λ * Real.exp (-Real.pi * |t + y| / 4)) *
          (C_Λ * (1 + |-t + y|) ^ A_Λ * Real.exp (-Real.pi * |-t + y| / 4)) *
          (C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2)) ≤
          (C_Λ ^ 2 * C_den *
            ((1 + t) ^ A_Λ * (1 + t) ^ A_Λ * (1 + t) ^ (1 / 2 : ℝ)) *
            ((1 + |y|) ^ A_Λ * (1 + |y|) ^ A_Λ)) * 1 := by
        calc (C_Λ * (1 + |t + y|) ^ A_Λ * Real.exp (-Real.pi * |t + y| / 4)) *
              (C_Λ * (1 + |-t + y|) ^ A_Λ * Real.exp (-Real.pi * |-t + y| / 4)) *
              (C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2))
            = C_Λ ^ 2 * C_den * (1 + t) ^ (1 / 2 : ℝ) *
                ((1 + |t + y|) ^ A_Λ * (1 + |-t + y|) ^ A_Λ) *
                (Real.exp (-Real.pi * |t + y| / 4) *
                  Real.exp (-Real.pi * |-t + y| / 4) * Real.exp (Real.pi * t / 2)) := by ring
          _ ≤ C_Λ ^ 2 * C_den * (1 + t) ^ (1 / 2 : ℝ) *
                (((1 + t) ^ A_Λ * (1 + |y|) ^ A_Λ) *
                  ((1 + t) ^ A_Λ * (1 + |y|) ^ A_Λ)) * 1 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul hrpow1 hrpow2 (by positivity) (by positivity)) (by positivity))
                hexp_cancel (by positivity) (by positivity)
          _ = (C_Λ ^ 2 * C_den *
                ((1 + t) ^ A_Λ * (1 + t) ^ A_Λ * (1 + t) ^ (1 / 2 : ℝ)) *
                ((1 + |y|) ^ A_Λ * (1 + |y|) ^ A_Λ)) * 1 := by ring
      refine h1.trans (h2.trans_eq ?_)
      rw [mul_one, ← Real.rpow_add (by positivity : 0 < 1 + t),
        ← Real.rpow_add (by positivity : 0 < 1 + t),
        ← Real.rpow_add (by positivity : 0 < 1 + |y|),
        show A_Λ + A_Λ = 2 * A_Λ by ring]
    have hB_y := hB_bd |y| (abs_nonneg y)
    have hpos_k : 0 ≤ C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp 1 := by positivity
    calc ‖completedRiemannZeta (critPt t + w)‖ *
          ‖completedRiemannZeta (1 - critPt t + w)‖ *
          ‖Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)‖⁻¹ * ‖Complex.exp (w ^ 2) / w‖
        ≤ (C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * (1 + |y|) ^ (2 * A_Λ)) *
            (Real.exp 1 * Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|)) :=
          mul_le_mul hnum_le hexp_w (norm_nonneg _) (by positivity)
      _ = ((C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp 1) *
            ((1 + |y|) ^ (2 * A_Λ) * Real.exp (-(1 / 2) * |y|))) *
            Real.exp (-(1 / 2) * |y|) := by ring
      _ ≤ K_tail * Real.exp (-(1 / 2) * |y|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_y hpos_k) (Real.exp_pos _).le
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-Y₀) Y₀)]
  exact hcomp.union htail

private lemma tendsto_completedMomentIntegrand_horizontal {t : ℝ} (ht : 200 ≤ t)
    {ε : ℝ} (hε : |ε| = 1) :
    Tendsto (fun R : ℝ ↦
      ∫ x : ℝ in (-1 : ℝ)..1,
        completedMomentIntegrand t ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨C_Λ, A_Λ, C_den, hC_Λ, hA_Λ, hC_den, hΛ_bd, hden_bd⟩ :=
    exists_completedZeta_and_denom_bounds
  obtain ⟨B_g, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := 2 * A_Λ) (η := 1 / 2) (by norm_num)
  have ht_pos : 0 < t := by linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let K_h : ℝ := 2 * (C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp 1 * B_g)
  have hup : Tendsto (fun R : ℝ ↦ K_h * Real.exp (-(1 / 2) * R)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul K_h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
  filter_upwards [eventually_ge_atTop (2 * t)] with R hR
  have hR_le : 2 * t ≤ R := hR
  have hR_pos : 0 < R := by linarith
  have habs : |ε * R| = R := by rw [abs_mul, hε, one_mul, abs_of_pos hR_pos]
  have hbd_x : ∀ x ∈ Set.uIoc (-1 : ℝ) 1,
      ‖completedMomentIntegrand t ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)‖ ≤
        (C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp 1 * B_g) *
          Real.exp (-(1 / 2) * R) := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    set w : ℂ := (x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I
    have him1 : |(critPt t + w).im| = |t + ε * R| := by simp [critPt_def, w]
    have him2 : |(1 - critPt t + w).im| = |-t + ε * R| := by simp [critPt_def, w]
    have hge1 : 2 ≤ |t + ε * R| := by
      have := abs_sub_abs_le_abs_add (ε * R) t
      rw [habs, abs_of_pos ht_pos, add_comm] at this; linarith
    have hge2 : 2 ≤ |-t + ε * R| := by
      have := abs_sub_abs_le_abs_sub (ε * R) t
      rw [habs, abs_of_pos ht_pos, show -t + ε * R = ε * R - t by ring] at *
      linarith
    have hre_w1 : (critPt t + w).re = 1 / 2 + x := by simp [critPt_def, w]
    have hre_w2 : (1 - critPt t + w).re = 1 - 1 / 2 + x := by simp [critPt_def, w]
    have hΛ1 := hΛ_bd (critPt t + w)
      (by rw [hre_w1]; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (by rwa [him1])
    have hΛ2 := hΛ_bd (1 - critPt t + w)
      (by rw [hre_w2]; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (by rwa [him2])
    rw [him1] at hΛ1; rw [him2] at hΛ2
    have hexp_cancel := exp_neg_pi_abs_cancel ht_pos (u := ε * R)
    obtain ⟨hrpow1, hrpow2⟩ :=
      one_add_abs_add_rpow_le (t := t) (u := ε * R) (A := A_Λ) ht_pos (by linarith)
    rw [habs] at hrpow1 hrpow2
    have hw_inv : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      calc (1 : ℝ) ≤ R := by linarith
        _ = |w.im| := by simp [w, habs]
        _ ≤ ‖w‖ := Complex.abs_im_le_norm w)
    have hexp_w : ‖Complex.exp (w ^ 2) / w‖ ≤
        Real.exp 1 * Real.exp (-(1 / 2) * R) * Real.exp (-(1 / 2) * R) := by
      have hre_w2 : (w ^ 2).re = x ^ 2 - R ^ 2 := by
        rw [sq]; simp [w, Complex.mul_re]
        have hε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
        nlinarith
      rw [norm_div, Complex.norm_exp, hre_w2, sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
      have hx_e : Real.exp (x ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
        have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
        rw [← sq_abs]; nlinarith [abs_nonneg x])
      have hR_sq : Real.exp (-(R ^ 2)) ≤ Real.exp (-(1 / 2) * R) * Real.exp (-(1 / 2) * R) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (x ^ 2) * Real.exp (-(R ^ 2)) * ‖w‖⁻¹
          ≤ Real.exp 1 * (Real.exp (-(1 / 2) * R) * Real.exp (-(1 / 2) * R)) * 1 :=
            mul_le_mul (mul_le_mul hx_e hR_sq (Real.exp_pos _).le (Real.exp_pos _).le) hw_inv
              (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        _ = Real.exp 1 * Real.exp (-(1 / 2) * R) * Real.exp (-(1 / 2) * R) := by ring
    dsimp only [completedMomentIntegrand]
    rw [norm_mul, norm_div, norm_mul, div_eq_mul_inv]
    have hd_ub := (hden_bd t (by linarith)).2
    have hnum_le : ‖completedRiemannZeta (critPt t + w)‖ *
        ‖completedRiemannZeta (1 - critPt t + w)‖ *
        ‖Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)‖⁻¹ ≤
        C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * (1 + R) ^ (2 * A_Λ) := by
      have h1 := mul_le_mul
        (mul_le_mul hΛ1 hΛ2 (norm_nonneg _) (by positivity))
        hd_ub (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      have h2 : (C_Λ * (1 + |t + ε * R|) ^ A_Λ * Real.exp (-Real.pi * |t + ε * R| / 4)) *
          (C_Λ * (1 + |-t + ε * R|) ^ A_Λ * Real.exp (-Real.pi * |-t + ε * R| / 4)) *
          (C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2)) ≤
          (C_Λ ^ 2 * C_den *
            ((1 + t) ^ A_Λ * (1 + t) ^ A_Λ * (1 + t) ^ (1 / 2 : ℝ)) *
            ((1 + R) ^ A_Λ * (1 + R) ^ A_Λ)) * 1 := by
        calc (C_Λ * (1 + |t + ε * R|) ^ A_Λ * Real.exp (-Real.pi * |t + ε * R| / 4)) *
              (C_Λ * (1 + |-t + ε * R|) ^ A_Λ * Real.exp (-Real.pi * |-t + ε * R| / 4)) *
              (C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2))
            = C_Λ ^ 2 * C_den * (1 + t) ^ (1 / 2 : ℝ) *
                ((1 + |t + ε * R|) ^ A_Λ * (1 + |-t + ε * R|) ^ A_Λ) *
                (Real.exp (-Real.pi * |t + ε * R| / 4) *
                  Real.exp (-Real.pi * |-t + ε * R| / 4) * Real.exp (Real.pi * t / 2)) := by ring
          _ ≤ C_Λ ^ 2 * C_den * (1 + t) ^ (1 / 2 : ℝ) *
                (((1 + t) ^ A_Λ * (1 + R) ^ A_Λ) *
                  ((1 + t) ^ A_Λ * (1 + R) ^ A_Λ)) * 1 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul hrpow1 hrpow2 (by positivity) (by positivity)) (by positivity))
                hexp_cancel (by positivity) (by positivity)
          _ = (C_Λ ^ 2 * C_den *
                ((1 + t) ^ A_Λ * (1 + t) ^ A_Λ * (1 + t) ^ (1 / 2 : ℝ)) *
                ((1 + R) ^ A_Λ * (1 + R) ^ A_Λ)) * 1 := by ring
      refine h1.trans (h2.trans_eq ?_)
      rw [mul_one, ← Real.rpow_add (by positivity : 0 < 1 + t),
        ← Real.rpow_add (by positivity : 0 < 1 + t),
        ← Real.rpow_add (by positivity : 0 < 1 + R),
        show A_Λ + A_Λ = 2 * A_Λ by ring]
    have hB_R := hB_bd R hR_pos.le
    have hpos_k : 0 ≤ C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp 1 := by positivity
    calc ‖completedRiemannZeta (critPt t + w)‖ *
          ‖completedRiemannZeta (1 - critPt t + w)‖ *
          ‖Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)‖⁻¹ * ‖Complex.exp (w ^ 2) / w‖
        ≤ (C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * (1 + R) ^ (2 * A_Λ)) *
            (Real.exp 1 * Real.exp (-(1 / 2) * R) * Real.exp (-(1 / 2) * R)) :=
          mul_le_mul hnum_le hexp_w (norm_nonneg _) (by positivity)
      _ = ((C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp 1) *
            ((1 + R) ^ (2 * A_Λ) * Real.exp (-(1 / 2) * R))) *
            Real.exp (-(1 / 2) * R) := by ring
      _ ≤ (C_Λ ^ 2 * C_den * (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp 1 * B_g) *
            Real.exp (-(1 / 2) * R) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_R hpos_k) (Real.exp_pos _).le
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd_x
  rw [show |(1 : ℝ) - (-1 : ℝ)| = 2 by norm_num] at hnorm_int
  exact hnorm_int.trans_eq (by dsimp only [K_h]; ring)

/-- Symmetric odd contour-shift formula: for `t ≥ 200`, `‖ζ(1/2 + it)‖^2` equals the real part of
`π⁻¹ * ∫ y, completedMomentIntegrand t (1 + y * I)` up to `O(t ^ (-2))`. -/
theorem exists_norm_zeta_sq_sub_completedMomentIntegral_le :
    ∃ C_pole : ℝ, 0 < C_pole ∧ ∀ t : ℝ, 200 ≤ t →
      |‖riemannZeta (critPt t)‖ ^ 2 -
        (Real.pi⁻¹ * ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
      C_pole * t ^ (-2 : ℝ) := by
  obtain ⟨C_Λ, A_Λ, C_den, hC_Λ, hA_Λ, hC_den, hΛ_bd, hden_bd⟩ :=
    exists_completedZeta_and_denom_bounds
  obtain ⟨B_pole, hB_pole, hB_p_bd⟩ :=
    exists_rpow_mul_exp_neg_le (A := A_Λ + 5 / 2) (η := 1 / 2) (by norm_num)
  let C_pole : ℝ := 8 * C_Λ * C_den * (2 : ℝ) ^ A_Λ * Real.exp (1 / 4) * B_pole
  refine ⟨C_pole, by positivity, fun t ht ↦ ?_⟩
  have ht10 : 10 ≤ t := by linarith
  obtain ⟨hden_ne, hden_ub⟩ := hden_bd t ht10
  set D_t : ℂ := Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)
  let F₀ : ℂ → ℂ := fun w ↦
    (completedRiemannZeta (critPt t + w) * completedRiemannZeta (1 - critPt t + w)) / D_t *
      Complex.exp (w ^ 2)
  have hF₀_0 : F₀ 0 = ((‖riemannZeta (critPt t)‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [F₀]
    simp only [add_zero, zero_pow two_ne_zero, Complex.exp_zero, mul_one]
    have hc0 : critPt t ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [critPt_def] at this
    have hc10 : 1 - critPt t ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [critPt_def] at this; norm_num at this
    have hG1 : Gammaℝ (critPt t) ≠ 0 := left_ne_zero_of_mul hden_ne
    have hG2 : Gammaℝ (1 - critPt t) ≠ 0 := right_ne_zero_of_mul hden_ne
    have hζ1 : completedRiemannZeta (critPt t) = Gammaℝ (critPt t) * riemannZeta (critPt t) := by
      rw [riemannZeta_def_of_ne_zero hc0, mul_div_cancel₀ _ hG1]
    have hζ2 : completedRiemannZeta (1 - critPt t) =
        Gammaℝ (1 - critPt t) * riemannZeta (1 - critPt t) := by
      rw [riemannZeta_def_of_ne_zero hc10, mul_div_cancel₀ _ hG2]
    have hmul_div : (Gammaℝ (critPt t) * riemannZeta (critPt t) *
        (Gammaℝ (1 - critPt t) * riemannZeta (1 - critPt t))) / D_t =
        riemannZeta (critPt t) * riemannZeta (1 - critPt t) := by
      dsimp only [D_t]; field_simp [hG1, hG2]
    rw [hζ1, hζ2, hmul_div, one_sub_critPt_eq_conj, riemannZeta_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hslice_mid : rectInt (completedMomentIntegrand t) (-1) 1 (-(t / 2)) (t / 2) =
      2 * (Real.pi : ℂ) * Complex.I * F₀ 0 := by
    let U₀ : Set ℂ := {w : ℂ | |w.im| < 3 * t / 4}
    have hU₀_open : IsOpen U₀ := isOpen_lt (continuous_abs.comp Complex.continuous_im)
      continuous_const
    have hsub₀ : Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-(t / 2)) (t / 2) ⊆ U₀ := by
      intro w hw; change |w.im| < 3 * t / 4
      exact (abs_le.mpr hw.2).trans_lt (by linarith)
    have hF₀_diff : DifferentiableOn ℂ F₀ U₀ := by
      intro w hw
      have hw_im : |w.im| < 3 * t / 4 := hw
      have hs1_0 : critPt t + w ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp [critPt_def] at this; linarith [(abs_lt.mp hw_im).1]
      have hs1_1 : critPt t + w ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp [critPt_def] at this; linarith [(abs_lt.mp hw_im).1]
      have hs2_0 : 1 - critPt t + w ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp [critPt_def] at this; linarith [(abs_lt.mp hw_im).2]
      have hs2_1 : 1 - critPt t + w ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp [critPt_def] at this; linarith [(abs_lt.mp hw_im).2]
      have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ completedRiemannZeta (critPt t + z)) w :=
        (differentiableAt_completedRiemannZeta hs1_0 hs1_1).comp w
          ((differentiableAt_const _).add differentiableAt_id)
      have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ completedRiemannZeta (1 - critPt t + z)) w :=
        (differentiableAt_completedRiemannZeta hs2_0 hs2_1).comp w
          ((differentiableAt_const _).add differentiableAt_id)
      exact (((hd1.mul hd2).div_const D_t).mul
        (Complex.differentiable_exp.differentiableAt.comp w
          (differentiableAt_id.pow 2))).differentiableWithinAt
    have hcongr : rectInt (completedMomentIntegrand t) (-1) 1 (-(t / 2)) (t / 2) =
        rectInt (fun w : ℂ ↦ F₀ w / (w - 0)) (-1) 1 (-(t / 2)) (t / 2) := by
      refine rectInt_congr_on_Icc_of_ne (by norm_num) (by linarith) (p := 0)
        (by simp) (by simp) (by simp; linarith) (by simp; linarith) fun w _ _ ↦ ?_
      dsimp only [completedMomentIntegrand, F₀, D_t]; rw [sub_zero]; ring
    rw [hcongr, rectInt_div_sub_eq hU₀_open hsub₀
      (by simp) (by simp) (by simp; linarith) (by simp; linarith) hF₀_diff]
  let p₁ : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let p₂ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let G : ℂ → ℂ := fun w ↦
    (completedRiemannZeta (critPt t + w) / D_t) * (Complex.exp (w ^ 2) / w)
  let U_top : Set ℂ := {w : ℂ | t / 4 < w.im}
  have hU_top_open : IsOpen U_top := isOpen_lt continuous_const Complex.continuous_im
  have hG_diff : DifferentiableOn ℂ G U_top := by
    intro w hw
    have hw_im : t / 4 < w.im := hw
    have hw_ne : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hw_im; linarith
    have hs1_0 : critPt t + w ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp [critPt_def] at this; linarith
    have hs1_1 : critPt t + w ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp [critPt_def] at this; linarith
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ completedRiemannZeta (critPt t + z)) w :=
      (differentiableAt_completedRiemannZeta hs1_0 hs1_1).comp w
        ((differentiableAt_const _).add differentiableAt_id)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2) / z) w :=
      (Complex.differentiable_exp.differentiableAt.comp w
        (differentiableAt_id.pow 2)).div differentiableAt_id hw_ne
    exact ((hd1.div_const D_t).mul hd2).differentiableWithinAt
  have hslice_top : ∀ R : ℝ, 2 * t < R →
      rectInt (completedMomentIntegrand t) (-1) 1 (t / 2) R =
        2 * (Real.pi : ℂ) * Complex.I * (G p₂ - G p₁) := by
    intro R hR
    have hsub_top : Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (t / 2) R ⊆ U_top := by
      intro w hw; change t / 4 < w.im; linarith [hw.2.1]
    let edges_top := Set.uIcc (-1 : ℝ) 1 ×ℂ ({t / 2, R} : Set ℝ) ∪
      ({(-1 : ℝ), 1} : Set ℝ) ×ℂ Set.uIcc (t / 2) R
    have hp1_not_edge : ∀ z ∈ edges_top, z - p₁ ≠ 0 := by
      intro z hz h
      rw [sub_eq_zero.mp h] at hz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · have h1 : p₁.im = t / 2 := him; simp [p₁] at h1; linarith
      · have h1 : p₁.im = R := him; simp [p₁] at h1; linarith
      · have h1 : p₁.re = -1 := hre; simp [p₁] at h1
      · have h1 : p₁.re = 1 := hre; simp [p₁] at h1; norm_num at h1
    have hp2_not_edge : ∀ z ∈ edges_top, z - p₂ ≠ 0 := by
      intro z hz h
      rw [sub_eq_zero.mp h] at hz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · have h1 : p₂.im = t / 2 := him; simp [p₂] at h1; linarith
      · have h1 : p₂.im = R := him; simp [p₂] at h1; linarith
      · have h1 : p₂.re = -1 := hre; simp [p₂] at h1; norm_num at h1
      · have h1 : p₂.re = 1 := hre; simp [p₂] at h1
    have hcongr_top : rectInt (completedMomentIntegrand t) (-1) 1 (t / 2) R =
        rectInt (fun w : ℂ ↦ G w * completedRiemannZeta₀ (1 - critPt t + w) +
          ((-G w) / (w - p₁) + G w / (w - p₂))) (-1) 1 (t / 2) R := by
      have hedge : ∀ z ∈ edges_top, completedMomentIntegrand t z =
          G z * completedRiemannZeta₀ (1 - critPt t + z) +
            ((-G z) / (z - p₁) + G z / (z - p₂)) := by
        intro z hz
        have h1 : 1 - critPt t + z = z - p₁ := by dsimp only [critPt, p₁]; ring
        have h2 : 1 - (z - p₁) = -(z - p₂) := by dsimp only [p₁, p₂]; ring
        dsimp only [completedMomentIntegrand, G, D_t]
        nth_rw 1 [completedRiemannZeta_eq (1 - critPt t + z)]
        nth_rw 2 [h1]
        nth_rw 2 [h1]
        rw [h2]
        have hne1 := hp1_not_edge z hz
        have hne2 := hp2_not_edge z hz
        field_simp [hne1, hne2]
        ring
      exact rectInt_congr
        (fun x hx ↦ hedge _ (Or.inl ⟨by simpa using hx, by simp⟩))
        (fun x hx ↦ hedge _ (Or.inl ⟨by simpa using hx, by simp⟩))
        (fun y hy ↦ hedge _ (Or.inr ⟨by simp, by simpa using hy⟩))
        (fun y hy ↦ hedge _ (Or.inr ⟨by simp, by simpa using hy⟩))
    have hed_sub : edges_top ⊆ U_top := by
      rintro z (⟨_, him⟩ | ⟨_, hy⟩)
      · have him' : z.im = t / 2 ∨ z.im = R := by
          simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using him
        change t / 4 < z.im
        rcases him' with h1 | h1 <;> linarith
      · have hy' : z.im ∈ Set.uIcc (t / 2) R := hy
        rw [Set.uIcc_of_le (by linarith)] at hy'
        change t / 4 < z.im; linarith [hy'.1]
    have hc_hol : ContinuousOn (fun w : ℂ ↦ G w * completedRiemannZeta₀ (1 - critPt t + w))
        edges_top :=
      ((hG_diff.mono hed_sub).continuousOn).mul
        (differentiable_completedZeta₀.continuous.comp
          ((continuous_const.add continuous_id))).continuousOn
    have hc_p1 : ContinuousOn (fun w : ℂ ↦ (-G w) / (w - p₁)) edges_top :=
      ((hG_diff.mono hed_sub).continuousOn.neg).div
        (continuousOn_id.sub continuousOn_const) hp1_not_edge
    have hc_p2 : ContinuousOn (fun w : ℂ ↦ G w / (w - p₂)) edges_top :=
      ((hG_diff.mono hed_sub).continuousOn).div
        (continuousOn_id.sub continuousOn_const) hp2_not_edge
    have hc_p12 : ContinuousOn (fun w : ℂ ↦ (-G w) / (w - p₁) + G w / (w - p₂)) edges_top :=
      hc_p1.add hc_p2
    rw [hcongr_top, rectInt_add_continuous hc_hol hc_p12,
      rectInt_add_continuous hc_p1 hc_p2]
    have h0_hol : rectInt (fun w : ℂ ↦ G w * completedRiemannZeta₀ (1 - critPt t + w))
        (-1) 1 (t / 2) R = 0 :=
      rectInt_eq_zero_of_diff (by norm_num) (by linarith)
        ((hG_diff.mono hsub_top).mul
          (differentiable_completedZeta₀.comp
            ((differentiable_const _).add differentiable_id)).differentiableOn)
    have hr_p1 : rectInt (fun w : ℂ ↦ (-G w) / (w - p₁)) (-1) 1 (t / 2) R =
        2 * (Real.pi : ℂ) * Complex.I * (-G p₁) :=
      rectInt_div_sub_eq hU_top_open hsub_top
        (by simp [p₁]; norm_num) (by simp [p₁]; norm_num)
        (by simp [p₁]; linarith) (by simp [p₁]; linarith) hG_diff.neg
    have hr_p2 : rectInt (fun w : ℂ ↦ G w / (w - p₂)) (-1) 1 (t / 2) R =
        2 * (Real.pi : ℂ) * Complex.I * G p₂ :=
      rectInt_div_sub_eq hU_top_open hsub_top
        (by simp [p₂]; norm_num) (by simp [p₂]; norm_num)
        (by simp [p₂]; linarith) (by simp [p₂]; linarith) hG_diff
    rw [h0_hol, hr_p1, hr_p2]; ring
  have hcont_vert : ∀ σ : ℝ, |σ| = 1 →
      Continuous (fun y : ℝ ↦ completedMomentIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro σ hσ
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := fun h ↦ by
      have hw_re : w.re = σ := by simp [w]
      rw [h, Complex.zero_re] at hw_re
      rw [← hw_re, abs_zero] at hσ
      norm_num at hσ
    have hre_ne : ∀ c : ℝ, |c| = 1 / 2 → σ + c ≠ 0 := fun c hc h0 ↦ by
      have : |σ| = |c| := by rw [show σ = -c by linarith, abs_neg]
      linarith
    have hs1_0 : critPt t + w ≠ 0 := fun h ↦
      hre_ne (1 / 2) (by norm_num)
        (by have := congrArg Complex.re h; simp [critPt_def, w] at this; linarith)
    have hs1_1 : critPt t + w ≠ 1 := fun h ↦
      hre_ne (-(1 / 2)) (by norm_num)
        (by have := congrArg Complex.re h; simp [critPt_def, w] at this; linarith)
    have hs2_0 : 1 - critPt t + w ≠ 0 := fun h ↦
      hre_ne (1 / 2) (by norm_num)
        (by have := congrArg Complex.re h; simp [critPt_def, w] at this; linarith)
    have hs2_1 : 1 - critPt t + w ≠ 1 := fun h ↦
      hre_ne (-(1 / 2)) (by norm_num)
        (by have := congrArg Complex.re h; simp [critPt_def, w] at this; linarith)
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ completedRiemannZeta (critPt t + z)) w :=
      (differentiableAt_completedRiemannZeta hs1_0 hs1_1).comp w
        ((differentiableAt_const _).add differentiableAt_id)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ completedRiemannZeta (1 - critPt t + z)) w :=
      (differentiableAt_completedRiemannZeta hs2_0 hs2_1).comp w
        ((differentiableAt_const _).add differentiableAt_id)
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2) / z) w :=
      (Complex.differentiable_exp.differentiableAt.comp w
        (differentiableAt_id.pow 2)).div differentiableAt_id hw_ne
    exact (((hd1.mul hd2).div_const _).mul hd3).continuousAt.comp
      (f := fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
  have hrect_ev : ∀ᶠ R : ℝ in atTop,
      rectInt (completedMomentIntegrand t) (-1) 1 (-R) R =
        2 * (Real.pi : ℂ) * Complex.I * (F₀ 0 + 2 * (G p₂ - G p₁)) := by
    filter_upwards [eventually_gt_atTop (2 * t)] with R hR
    have hsplit_v : ∀ σ : ℝ, |σ| = 1 →
        (∫ y in (-R)..(-(t / 2)), completedMomentIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ y in (-(t / 2))..(t / 2),
            completedMomentIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ y in (t / 2)..R, completedMomentIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in (-R)..R, completedMomentIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I) := by
      intro σ hσ
      have hc := hcont_vert σ hσ
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h3 : rectInt (completedMomentIntegrand t) (-1) 1 (-R) R =
        rectInt (completedMomentIntegrand t) (-1) 1 (-R) (-(t / 2)) +
          rectInt (completedMomentIntegrand t) (-1) 1 (-(t / 2)) (t / 2) +
          rectInt (completedMomentIntegrand t) (-1) 1 (t / 2) R := by
      have hv_pos := hsplit_v 1 (by norm_num)
      have hv_neg := hsplit_v (-1) (by norm_num)
      simp only [Complex.ofReal_one, Complex.ofReal_neg] at hv_pos hv_neg
      simp only [rectInt_def, Complex.ofReal_one, Complex.ofReal_neg]
      linear_combination Complex.I * hv_pos.symm - Complex.I * hv_neg.symm
    have hbot_eq : rectInt (completedMomentIntegrand t) (-1) 1 (-R) (-(t / 2)) =
        rectInt (completedMomentIntegrand t) (-1) 1 (t / 2) R := by
      have h := rectInt_neg_odd (completedMomentIntegrand_neg t) (-1) 1 (t / 2) R
      simpa using h
    rw [h3, hbot_eq, hslice_mid, hslice_top R hR]
    ring
  let J_t : ℂ := ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)
  have hint_1 := integrable_completedMomentIntegrand_one ht
  have htend_right : Tendsto (fun R : ℝ ↦
      ∫ y in (-R)..R, completedMomentIntegrand t (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 J_t) :=
    (intervalIntegral_tendsto_integral hint_1 tendsto_neg_atTop_atBot tendsto_id).congr
      fun _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by push_cast; rfl
  have htend_left : Tendsto (fun R : ℝ ↦
      ∫ y in (-R)..R, completedMomentIntegrand t (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (-J_t)) := by
    refine htend_right.neg.congr fun R ↦ ?_
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ ↦ completedMomentIntegrand t (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      (a := -R) (b := R)
    rw [neg_neg] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have heq : ((-1 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        -(((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
    rw [heq, completedMomentIntegrand_neg]
  have htend_bot : Tendsto (fun R : ℝ ↦
      ∫ x in (-1 : ℝ)..1, completedMomentIntegrand t ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) :=
    (tendsto_completedMomentIntegrand_horizontal ht (ε := -1) (by norm_num)).congr fun _ ↦ by simp
  have htend_top : Tendsto (fun R : ℝ ↦
      ∫ x in (-1 : ℝ)..1, completedMomentIntegrand t ((x : ℂ) + (R : ℂ) * Complex.I))
      atTop (𝓝 0) :=
    (tendsto_completedMomentIntegrand_horizontal ht (ε := 1) (by norm_num)).congr fun _ ↦ by simp
  have htend_rect : Tendsto
      (fun R : ℝ ↦ rectInt (completedMomentIntegrand t) (-1) 1 (-R) R) atTop
      (𝓝 (2 * Complex.I * J_t)) := by
    have h := (((htend_bot.sub htend_top).add (htend_right.const_mul Complex.I)).sub
      (htend_left.const_mul Complex.I))
    refine h.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans ?_
    rw [show (0 - 0 + Complex.I * J_t) - Complex.I * (-J_t) = 2 * Complex.I * J_t by ring]
  have heq_I := tendsto_nhds_unique htend_rect
    (tendsto_const_nhds.congr' (hrect_ev.mono fun _ h ↦ h.symm))
  have h2piI_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hJ_eq : ((Real.pi⁻¹ : ℝ) : ℂ) * J_t = F₀ 0 + 2 * (G p₂ - G p₁) := by
    have h := congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) heq_I
    rw [inv_mul_cancel_left₀ h2piI_ne] at h
    have hlhs : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * Complex.I * J_t) =
        ((Real.pi⁻¹ : ℝ) : ℂ) * J_t := by
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hlhs] at h; exact h
  have hre_diff : ‖riemannZeta (critPt t)‖ ^ 2 - (((Real.pi⁻¹ : ℝ) : ℂ) * J_t).re =
      -(2 * (G p₂ - G p₁)).re := by
    have hre := congrArg Complex.re hJ_eq
    rw [hF₀_0, Complex.add_re, Complex.ofReal_re] at hre
    linarith
  change |‖riemannZeta (critPt t)‖ ^ 2 - (((Real.pi⁻¹ : ℝ) : ℂ) * J_t).re| ≤ _
  rw [hre_diff, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hG_pole_le : ∀ p : ℂ, (p = p₁ ∨ p = p₂) →
      ‖G p‖ ≤ (C_Λ * C_den * (2 : ℝ) ^ A_Λ * Real.exp (1 / 4) * B_pole) * t ^ (-2 : ℝ) := by
    intro p hp
    have hp_im : |(critPt t + p).im| = 2 * t := by
      have him_eq : (critPt t + p).im = t + t := by
        rcases hp with rfl | rfl <;> simp [critPt_def, p₁, p₂]
      rw [him_eq, show t + t = 2 * t by ring, abs_of_pos (by linarith)]
    have hp_re : |(critPt t + p).re| ≤ 2 := by
      rcases hp with rfl | rfl <;> simp [critPt_def, p₁, p₂]; norm_num
    have hΛ_p := hΛ_bd (critPt t + p) hp_re (by rw [hp_im]; linarith)
    rw [hp_im] at hΛ_p
    have hp_sq_re : (p ^ 2).re = 1 / 4 - t ^ 2 := by
      rcases hp with rfl | rfl <;> (rw [sq]; simp [p₁, p₂, Complex.mul_re]; ring)
    have hp_inv : ‖p‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have him_p : |p.im| = t := by
        rcases hp with rfl | rfl <;> simp [p₁, p₂, abs_of_pos (by linarith : 0 < t)]
      linarith [Complex.abs_im_le_norm p, him_p])
    dsimp only [G]
    rw [norm_mul, norm_div, norm_div, Complex.norm_exp, hp_sq_re, sub_eq_add_neg, Real.exp_add,
      div_eq_mul_inv, div_eq_mul_inv]
    have hrpow_2t : (1 + 2 * t) ^ A_Λ ≤ (2 : ℝ) ^ A_Λ * (1 + t) ^ A_Λ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hexp_t2 : Real.exp (-Real.pi * (2 * t) / 4) * Real.exp (Real.pi * t / 2) *
        Real.exp (-(t ^ 2)) ≤ Real.exp (-(1 / 2) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have ht_inv2 : (1 + t) ^ (-2 : ℝ) ≤ t ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hB_t : (1 + t) ^ (A_Λ + 1 / 2) * Real.exp (-(1 / 2) * t) ≤
        B_pole * t ^ (-2 : ℝ) := by
      have h1 := hB_p_bd t (by linarith)
      have hsplit_rpow : (1 + t) ^ (A_Λ + 1 / 2) =
          (1 + t) ^ (A_Λ + 5 / 2) * (1 + t) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      rw [hsplit_rpow]
      calc (1 + t) ^ (A_Λ + 5 / 2) * (1 + t) ^ (-2 : ℝ) * Real.exp (-(1 / 2) * t)
          = ((1 + t) ^ (A_Λ + 5 / 2) * Real.exp (-(1 / 2) * t)) * (1 + t) ^ (-2 : ℝ) := by ring
        _ ≤ B_pole * t ^ (-2 : ℝ) :=
            mul_le_mul h1 ht_inv2 (by positivity) hB_pole.le
    calc ‖completedRiemannZeta (critPt t + p)‖ * ‖D_t‖⁻¹ *
          (Real.exp (1 / 4) * Real.exp (-(t ^ 2)) * ‖p‖⁻¹)
        ≤ (C_Λ * ((2 : ℝ) ^ A_Λ * (1 + t) ^ A_Λ) * Real.exp (-Real.pi * (2 * t) / 4)) *
            (C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2)) *
            (Real.exp (1 / 4) * Real.exp (-(t ^ 2)) * 1) :=
          mul_le_mul
            (mul_le_mul
              (hΛ_p.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrpow_2t hC_Λ.le) (Real.exp_pos _).le))
              hden_ub (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
            (mul_le_mul_of_nonneg_left hp_inv (by positivity))
            (by positivity) (by positivity)
      _ = (C_Λ * C_den * (2 : ℝ) ^ A_Λ * Real.exp (1 / 4)) *
            ((1 + t) ^ A_Λ * (1 + t) ^ (1 / 2 : ℝ)) *
            (Real.exp (-Real.pi * (2 * t) / 4) * Real.exp (Real.pi * t / 2) *
              Real.exp (-(t ^ 2))) := by ring
      _ ≤ (C_Λ * C_den * (2 : ℝ) ^ A_Λ * Real.exp (1 / 4)) *
            (1 + t) ^ (A_Λ + 1 / 2) * Real.exp (-(1 / 2) * t) := by
          rw [← Real.rpow_add (by linarith : 0 < 1 + t)]
          exact mul_le_mul_of_nonneg_left hexp_t2 (by positivity)
      _ = (C_Λ * C_den * (2 : ℝ) ^ A_Λ * Real.exp (1 / 4)) *
            ((1 + t) ^ (A_Λ + 1 / 2) * Real.exp (-(1 / 2) * t)) := by ring
      _ ≤ (C_Λ * C_den * (2 : ℝ) ^ A_Λ * Real.exp (1 / 4)) * (B_pole * t ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_t (by positivity)
      _ = (C_Λ * C_den * (2 : ℝ) ^ A_Λ * Real.exp (1 / 4) * B_pole) * t ^ (-2 : ℝ) := by ring
  have hp1_bd := hG_pole_le p₁ (Or.inl rfl)
  have hp2_bd := hG_pole_le p₂ (Or.inr rfl)
  rw [norm_mul, Complex.norm_ofNat]
  have htri := norm_sub_le (G p₂) (G p₁)
  calc 2 * ‖G p₂ - G p₁‖ ≤ 2 * (‖G p₂‖ + ‖G p₁‖) :=
        mul_le_mul_of_nonneg_left htri zero_le_two
    _ ≤ C_pole * t ^ (-2 : ℝ) := by
        dsimp only [C_pole]
        have : 0 ≤ (C_Λ * C_den * (2 : ℝ) ^ A_Λ * Real.exp (1 / 4) * B_pole) * t ^ (-2 : ℝ) := by
          positivity
        linarith

/-! ### 2. Second-Order Stirling Cancellation for the Symmetric Gamma Ratio -/

/-- Symmetric Gamma ratio
$\frac{\Gamma_{\mathbb{R}}(s + w)\,\Gamma_{\mathbb{R}}(1 - s + w)}
{\Gamma_{\mathbb{R}}(s)\,\Gamma_{\mathbb{R}}(1 - s)}$ at $s = \frac{1}{2} + it$. -/
noncomputable def gammaRatio (t : ℝ) (w : ℂ) : ℂ :=
  (Gammaℝ (critPt t + w) * Gammaℝ (1 - critPt t + w)) /
    (Gammaℝ (critPt t) * Gammaℝ (1 - critPt t))

/-- Definitional expansion of `RiemannZeta.gammaRatio`. -/
theorem gammaRatio_def (t : ℝ) (w : ℂ) :
    gammaRatio t w =
      (Gammaℝ (critPt t + w) * Gammaℝ (1 - critPt t + w)) /
        (Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)) :=
  rfl

private lemma norm_log_one_add_sub_quad_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 := by
  let f : ℝ → ℂ := fun τ ↦
    Complex.log (1 + (τ : ℂ) * u) - (τ : ℂ) * u + ((τ : ℂ) ^ 2 * u ^ 2) / 2
  let f' : ℝ → ℂ := fun τ ↦ ((τ : ℂ) ^ 2 * u ^ 3) / (1 + (τ : ℂ) * u)
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (1 + (τ : ℂ) * u) ∈ Complex.slitPlane := fun τ hτ ↦ by
    refine Or.inl ?_
    have h1 : ‖(τ : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      nlinarith [hτ.2, norm_nonneg u]
    have h2 := neg_le_abs ((τ : ℂ) * u).re
    have h3 := Complex.abs_re_le_norm ((τ : ℂ) * u)
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 1 + (τ : ℂ) * u ≠ 0 :=
    fun τ hτ ↦ Complex.slitPlane_ne_zero (hmem τ hτ)
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' τ) τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * u) u τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const u
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * u) u τ :=
      h1.const_add (1 : ℂ)
    have h3 : HasDerivAt (fun x : ℝ ↦ Complex.log (1 + (x : ℂ) * u))
        (u / (1 + (τ : ℂ) * u)) τ := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
        (Complex.hasDerivAt_log (hmem τ hτ)).comp τ h2
    have h4 : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) ^ 2 * u ^ 2) / 2) ((τ : ℂ) * u ^ 2) τ := by
      refine ((h1.mul h1).div_const 2).congr_of_eventuallyEq
        (Eventually.of_forall fun x : ℝ ↦ by simp only [Pi.mul_apply]; ring) |>.congr_deriv ?_
      ring
    refine ((h3.sub h1).add h4).congr_deriv ?_
    dsimp only [f']
    refine mul_right_cancel₀ (hne τ hτ) ?_
    calc (u / (1 + (τ : ℂ) * u) - u + (τ : ℂ) * u ^ 2) * (1 + (τ : ℂ) * u)
        = u / (1 + (τ : ℂ) * u) * (1 + (τ : ℂ) * u) +
            (-u + (τ : ℂ) * u ^ 2) * (1 + (τ : ℂ) * u) := by ring
      _ = u + (-u + (τ : ℂ) * u ^ 2) * (1 + (τ : ℂ) * u) := by
          rw [div_mul_cancel₀ _ (hne τ hτ)]
      _ = (τ : ℂ) ^ 2 * u ^ 3 := by ring
      _ = ((τ : ℂ) ^ 2 * u ^ 3 / (1 + (τ : ℂ) * u)) * (1 + (τ : ℂ) * u) :=
          (div_mul_cancel₀ _ (hne τ hτ)).symm
  have hcont : ContinuousOn f' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hne
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hf_ends : f 1 - f 0 = Complex.log (1 + u) - (u - u ^ 2 / 2) := by
    simp only [f, Complex.ofReal_one, Complex.ofReal_zero, one_mul, one_pow, zero_mul,
      zero_pow two_ne_zero, add_zero, zero_div, Complex.log_one, sub_zero]
    ring
  rw [hf_ends] at hftc
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (f := f') zero_le_one
    (Eventually.of_forall fun τ hτ ↦ by
      have hden : (1 / 2 : ℝ) ≤ ‖1 + (τ : ℂ) * u‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-((τ : ℂ) * u))
        simp only [norm_one, sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hτ.1.le] at htri
        nlinarith [hτ.2, norm_nonneg u]
      dsimp only [f']
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ.1.le]
      calc τ ^ 2 * ‖u‖ ^ 3 / ‖1 + (τ : ℂ) * u‖
          ≤ τ ^ 2 * ‖u‖ ^ 3 / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 2 * ‖u‖ ^ 3 * τ ^ 2 := by ring)
    (((continuous_pow 2).const_mul (2 * ‖u‖ ^ 3)).intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_const_mul, integral_pow] at hle
  have h3 : 2 * ‖u‖ ^ 3 * ((1 ^ 3 - 0 ^ 3) / (2 + 1 : ℝ)) ≤ ‖u‖ ^ 3 := by
    nlinarith [pow_nonneg (norm_nonneg u) 3]
  exact hle.trans h3

private noncomputable def singleGammaLogRem (t v : ℝ) : ℂ :=
  TauCeti.logGamma ((3 / 4 : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * Complex.I) -
    TauCeti.logGamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) -
    (((1 : ℂ) + (v : ℂ) * Complex.I) / 2) * (Real.log (t / 2) : ℂ) -
    Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I)

private lemma gammaRatio_one_add_mul_I_eq {t : ℝ} (ht : 0 < t) (y : ℝ) :
    gammaRatio t ((1 : ℂ) + (y : ℂ) * Complex.I) =
      ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (singleGammaLogRem t y + conj (singleGammaLogRem t (-y))) := by
  have hsingle : ∀ v : ℝ,
      Gammaℝ (critPt t + ((1 : ℂ) + (v : ℂ) * Complex.I)) / Gammaℝ (critPt t) =
        Complex.exp ((((1 : ℂ) + (v : ℂ) * Complex.I) / 2) *
            (Real.log (t / (2 * Real.pi)) : ℂ) +
          Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) +
          singleGammaLogRem t v) := by
    intro v
    set w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
    set z : ℂ := (3 / 4 : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * Complex.I
    set z₀ : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
    have hz_slit : z ∈ Complex.slitPlane := Or.inl (by simp [z])
    have hz0_slit : z₀ ∈ Complex.slitPlane := Or.inl (by simp [z₀])
    have hz_eq : (critPt t + w) / 2 = z := by
      dsimp only [critPt, w, z]; push_cast; ring
    have hz0_eq : critPt t / 2 = z₀ := by
      dsimp only [critPt, z₀]; push_cast; ring
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hΓ0 : Complex.Gamma z₀ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [z₀])
    have hpi0 : (Real.pi : ℂ) ^ (-critPt t / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)
    rw [Gammaℝ_def, Gammaℝ_def, hz_eq, hz0_eq]
    have hdiv : ((Real.pi : ℂ) ^ (-(critPt t + w) / 2) * Complex.Gamma z) /
        ((Real.pi : ℂ) ^ (-critPt t / 2) * Complex.Gamma z₀) =
        ((Real.pi : ℂ) ^ (-(critPt t + w) / 2) / (Real.pi : ℂ) ^ (-critPt t / 2)) *
          (Complex.Gamma z / Complex.Gamma z₀) := by
      field_simp [hpi0, hΓ0]
    rw [hdiv, Complex.cpow_def_of_ne_zero hπ, Complex.cpow_def_of_ne_zero hπ, ← Complex.exp_sub,
      ← Complex.ofReal_log Real.pi_pos.le, ← TauCeti.exp_logGamma hz_slit,
      ← TauCeti.exp_logGamma hz0_slit, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1
    have hlog_t : Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
      rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring,
        Real.log_div (by positivity) Real.pi_pos.ne']
    dsimp only [singleGammaLogRem, w, z, z₀]
    rw [hlog_t]; push_cast; ring
  have hconj_arg : 1 - critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I) =
      conj (critPt t + ((1 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) := by
    apply Complex.ext
    · simp [critPt_def]; norm_num
    · simp [critPt_def]
  have hsecond : Gammaℝ (1 - critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I)) /
      Gammaℝ (1 - critPt t) =
      conj (Gammaℝ (critPt t + ((1 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) /
        Gammaℝ (critPt t)) := by
    rw [hconj_arg, one_sub_critPt_eq_conj, Gammaℝ_conj, Gammaℝ_conj, ← map_div₀]
  dsimp only [gammaRatio]
  rw [mul_div_mul_comm, hsingle y, hsecond, hsingle (-y), ← Complex.exp_conj, ← Complex.exp_add]
  have hcpow : ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) =
      Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) * (Real.log (t / (2 * Real.pi)) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      ← Complex.ofReal_log (by positivity), mul_comm]
  rw [hcpow, ← Complex.exp_add]
  congr 1
  simp only [map_add, map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_I, map_one,
    Complex.ofReal_neg, map_ofNat]
  ring

private lemma norm_singleGammaLogRem_sub_lin_le {t v : ℝ} (ht : 200 ≤ t) (hv : |v| ≤ t / 5) :
    ‖singleGammaLogRem t v - ((v : ℂ) + Complex.I * (v : ℂ) ^ 2) / (4 * (t : ℂ))‖ ≤
      60 * ((1 + |v| ^ 3) / t ^ 2) := by
  have ht_pos : 0 < t := by linarith
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  set z : ℂ := (3 / 4 : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * Complex.I
  set z₀ : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
  set u₁ : ℂ := ((v : ℂ) - (3 / 2 : ℂ) * Complex.I) / (t : ℂ)
  set u₀ : ℂ := (-(1 / 2 : ℂ) * Complex.I) / (t : ℂ)
  have hnz_lo : 2 * t / 5 ≤ ‖z‖ := by
    have him : z.im = (t + v) / 2 := by simp [z]
    have hpos : 0 < (t + v) / 2 := by linarith [(abs_le.mp hv).1]
    have h := Complex.abs_im_le_norm z
    rw [him, abs_of_pos hpos] at h; linarith [(abs_le.mp hv).1]
  have hnz0_lo : t / 2 ≤ ‖z₀‖ := by
    have him : z₀.im = t / 2 := by simp [z₀]
    have h := Complex.abs_im_le_norm z₀
    rw [him, abs_of_pos (by linarith)] at h; exact h
  have hu₁_le : ‖u₁‖ ≤ (|v| + 3 / 2) / t := by
    dsimp only [u₁]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    refine div_le_div_of_nonneg_right ?_ ht_pos.le
    have h := norm_sub_le (v : ℂ) ((3 / 2 : ℂ) * Complex.I)
    simpa [Complex.norm_real, Real.norm_eq_abs, norm_mul] using h
  have hu₁_half : ‖u₁‖ ≤ 1 / 2 := hu₁_le.trans (by
    rw [div_le_div_iff₀ ht_pos two_pos]; linarith)
  have hu₀_eq : ‖u₀‖ = 1 / (2 * t) := by
    dsimp only [u₀]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, mul_one,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le]; ring
  have hu₀_half : ‖u₀‖ ≤ 1 / 2 := by
    rw [hu₀_eq, div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hlog_shift : ∀ (u : ℂ), ‖u‖ ≤ 1 / 2 →
      Complex.log ((Complex.I * ((t / 2 : ℝ) : ℂ)) * (1 + u)) =
        (Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Complex.log (1 + u) := by
    intro u hu
    have h1u_re : 0 < (1 + u).re := by
      have h1 := Complex.abs_re_le_norm u
      have h2 := neg_le_abs u.re
      simp only [Complex.add_re, Complex.one_re]; linarith
    have h1u_ne : 1 + u ≠ 0 := Complex.slitPlane_ne_zero (Or.inl h1u_re)
    have ha0 : Complex.I * ((t / 2 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    have harg_a : (Complex.I * ((t / 2 : ℝ) : ℂ)).arg = Real.pi / 2 := by
      rw [mul_comm, Complex.arg_ofReal_mul (by positivity) Complex.I, Complex.arg_I]
    have harg_b : |(1 + u).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1u_re)
    have hmem_arg : (Complex.I * ((t / 2 : ℝ) : ℂ)).arg + (1 + u).arg ∈
        Set.Ioc (-Real.pi) Real.pi := by
      rw [harg_a]
      exact ⟨by linarith [(abs_lt.mp harg_b).1, Real.pi_pos],
        by linarith [(abs_lt.mp harg_b).2]⟩
    have hlog_a : Complex.log (Complex.I * ((t / 2 : ℝ) : ℂ)) =
        (Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re, abs_of_pos ht_pos]
      · rw [Complex.log_im, harg_a]; simp
    rw [Complex.log_mul ha0 h1u_ne hmem_arg, hlog_a]
  have hz_mul : z = (Complex.I * ((t / 2 : ℝ) : ℂ)) * (1 + u₁) := by
    dsimp only [z, u₁]; push_cast; field_simp [ht0]; ring_nf; simp only [Complex.I_sq]; ring
  have hz0_mul : z₀ = (Complex.I * ((t / 2 : ℝ) : ℂ)) * (1 + u₀) := by
    dsimp only [z₀, u₀]; push_cast; field_simp [ht0]; ring_nf; simp only [Complex.I_sq]; ring
  have hlog_z : Complex.log z =
      (Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Complex.log (1 + u₁) := by
    rw [hz_mul]; exact hlog_shift u₁ hu₁_half
  have hlog_z0 : Complex.log z₀ =
      (Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Complex.log (1 + u₀) := by
    rw [hz0_mul]; exact hlog_shift u₀ hu₀_half
  let S : ℂ → ℂ := fun s ↦
    (s - 1 / 2) * Complex.log s - s + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) + (12 * s)⁻¹
  let E₁ : ℂ := TauCeti.logGamma z - S z
  let E₀ : ℂ := -(TauCeti.logGamma z₀ - S z₀)
  let E_l1 : ℂ := (z - 1 / 2) * (Complex.log (1 + u₁) - (u₁ - u₁ ^ 2 / 2))
  let E_l0 : ℂ := -(z₀ - 1 / 2) * (Complex.log (1 + u₀) - (u₀ - u₀ ^ 2 / 2))
  let E_inv : ℂ := (12 * z)⁻¹ - (12 * z₀)⁻¹
  let E_rat : ℂ :=
    (-((1 / 4 : ℂ) + ((v : ℂ) / 2) * Complex.I) * ((v : ℂ) - (3 / 2 : ℂ) * Complex.I) ^ 2 / 2 +
      (1 / 32 : ℂ)) / (t : ℂ) ^ 2
  have hdecomp : singleGammaLogRem t v - ((v : ℂ) + Complex.I * (v : ℂ) ^ 2) / (4 * (t : ℂ)) =
      E₁ + E₀ + E_l1 + E_l0 + E_inv + E_rat := by
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hrat_id : ((z - 1 / 2) * (u₁ - u₁ ^ 2 / 2) - z) -
        ((z₀ - 1 / 2) * (u₀ - u₀ ^ 2 / 2) - z₀) -
        ((v : ℂ) + Complex.I * (v : ℂ) ^ 2) / (4 * (t : ℂ)) = E_rat := by
      dsimp only [E_rat, z, z₀, u₁, u₀]
      push_cast; field_simp [ht0]; ring_nf; simp only [hI3, Complex.I_sq]; ring
    have hlin_id : (z - 1 / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) -
        (z₀ - 1 / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) -
        (((1 : ℂ) + (v : ℂ) * Complex.I) / 2) * (Real.log (t / 2) : ℂ) -
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) = 0 := by
      dsimp only [z, z₀]; push_cast; ring
    dsimp only [singleGammaLogRem, E₁, E₀, S, E_l1, E_l0, E_inv]
    rw [hlog_z, hlog_z0]
    linear_combination hrat_id + hlin_id
  rw [hdecomp]
  set Q : ℝ := (1 + |v| ^ 3) / t ^ 2
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have h1_le_Q : 1 / t ^ 2 ≤ Q :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg (abs_nonneg v) 3]) (by positivity)
  have hE1 : ‖E₁‖ ≤ Q := by
    have h := Nat.ExplicitPrimeAbundancy.norm_logGamma_sub_asymp_le_of_re_pos
      (s := z) (by simp [z])
    refine (h.trans ?_).trans h1_le_Q
    have hsq : (2 * t / 5) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnz_lo 2
    have hz_sq_pos : 0 < 25 * ‖z‖ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    rw [div_le_div_iff₀ hz_sq_pos (by positivity)]
    nlinarith
  have hE0 : ‖E₀‖ ≤ Q := by
    rw [norm_neg]
    have h := Nat.ExplicitPrimeAbundancy.norm_logGamma_sub_asymp_le_of_re_pos
      (s := z₀) (by simp [z₀])
    refine (h.trans ?_).trans h1_le_Q
    have hsq : (t / 2) ^ 2 ≤ ‖z₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnz0_lo 2
    have hz0_sq_pos : 0 < 25 * ‖z₀‖ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    rw [div_le_div_iff₀ hz0_sq_pos (by positivity)]
    nlinarith
  have hcube_v : (|v| + 3 / 2) ^ 3 ≤ 27 * (1 + |v| ^ 3) := by
    rcases le_or_gt |v| (3 / 2) with hv_sm | hv_lg
    · have hle : (|v| + 3 / 2) ^ 3 ≤ (3 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      nlinarith [pow_nonneg (abs_nonneg v) 3]
    · have hle : (|v| + 3 / 2) ^ 3 ≤ (2 * |v|) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have h8 : (2 * |v|) ^ 3 = 8 * |v| ^ 3 := by ring
      rw [h8] at hle
      linarith [pow_nonneg (abs_nonneg v) 3]
  have hEl1 : ‖E_l1‖ ≤ 27 * Q := by
    dsimp only [E_l1]
    rw [norm_mul]
    have hz_ub : ‖z - 1 / 2‖ ≤ t := by
      have heq : z - 1 / 2 = (1 / 4 : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [z]; ring
      rw [heq]
      have h1 := norm_add_le (1 / 4 : ℂ) ((((t + v) / 2 : ℝ) : ℂ) * Complex.I)
      have hpos : 0 ≤ (t + v) / 2 := by linarith [(abs_le.mp hv).1]
      simp only [one_div, norm_inv, Complex.norm_ofNat, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg hpos] at h1
      linarith [(abs_le.mp hv).2]
    have hq := (norm_log_one_add_sub_quad_le hu₁_half).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu₁_le 3)
    calc ‖z - 1 / 2‖ * ‖Complex.log (1 + u₁) - (u₁ - u₁ ^ 2 / 2)‖
        ≤ t * (((|v| + 3 / 2) / t) ^ 3) :=
          mul_le_mul hz_ub hq (norm_nonneg _) ht_pos.le
      _ = (|v| + 3 / 2) ^ 3 / t ^ 2 := by field_simp [ht_pos.ne']
      _ ≤ (27 * (1 + |v| ^ 3)) / t ^ 2 := div_le_div_of_nonneg_right hcube_v (by positivity)
      _ = 27 * Q := by dsimp only [Q]; ring
  have hEl0 : ‖E_l0‖ ≤ Q := by
    dsimp only [E_l0]
    rw [norm_mul, norm_neg]
    have hz0_ub : ‖z₀ - 1 / 2‖ ≤ t := by
      have heq : z₀ - 1 / 2 = -(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [z₀]; ring
      rw [heq]
      have h1 := norm_add_le (-(1 / 4 : ℂ)) (((t / 2 : ℝ) : ℂ) * Complex.I)
      simp only [norm_neg, one_div, norm_inv, Complex.norm_ofNat, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ t / 2)] at h1
      linarith
    have hq := norm_log_one_add_sub_quad_le hu₀_half
    rw [hu₀_eq] at hq
    refine (?_ : ‖z₀ - 1 / 2‖ * _ ≤ 1 / t ^ 2).trans h1_le_Q
    calc ‖z₀ - 1 / 2‖ * ‖Complex.log (1 + u₀) - (u₀ - u₀ ^ 2 / 2)‖
        ≤ t * ((1 / (2 * t)) ^ 3) := mul_le_mul hz0_ub hq (norm_nonneg _) ht_pos.le
      _ = (1 / 8) / t ^ 2 := by field_simp [ht_pos.ne']; ring
      _ ≤ 1 / t ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hEinv : ‖E_inv‖ ≤ 2 * Q := by
    have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnz_lo; linarith
    have hz0_ne : z₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnz0_lo; linarith
    have hcomb : E_inv = (z₀ - z) / (12 * z * z₀) := by
      dsimp only [E_inv]; field_simp [hz_ne, hz0_ne]
    rw [hcomb, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have hnum : ‖z₀ - z‖ ≤ 1 + |v| := by
      have heq : z₀ - z = -(1 / 2 : ℂ) - ((v / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [z, z₀]; push_cast; ring
      rw [heq]
      have h1 := norm_sub_le (-(1 / 2 : ℂ)) (((v / 2 : ℝ) : ℂ) * Complex.I)
      simp only [norm_neg, one_div, norm_inv, Complex.norm_ofNat, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num] at h1
      linarith [abs_nonneg v]
    have hden : t ^ 2 ≤ 12 * ‖z‖ * ‖z₀‖ := by nlinarith [hnz_lo, hnz0_lo]
    have hv3 : 1 + |v| ≤ 2 * (1 + |v| ^ 3) := by
      rcases le_or_gt |v| 1 with hv1 | hv1
      · nlinarith [pow_nonneg (abs_nonneg v) 3]
      · have : |v| ≤ |v| ^ 3 := by nlinarith [sq_nonneg |v|]
        linarith
    calc ‖z₀ - z‖ / (12 * ‖z‖ * ‖z₀‖)
        ≤ (1 + |v|) / t ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ ≤ (2 * (1 + |v| ^ 3)) / t ^ 2 := div_le_div_of_nonneg_right hv3 (by positivity)
      _ = 2 * Q := by dsimp only [Q]; ring
  have hErat : ‖E_rat‖ ≤ 28 * Q := by
    have hle : ‖E_rat‖ ≤ (28 * (1 + |v| ^ 3)) / t ^ 2 := by
      dsimp only [E_rat]
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := norm_add_le
        (-((1 / 4 : ℂ) + ((v : ℂ) / 2) * Complex.I) * ((v : ℂ) - (3 / 2 : ℂ) * Complex.I) ^ 2 / 2)
        (1 / 32 : ℂ)
      rw [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat,
        show ‖(1 / 32 : ℂ)‖ = (1 / 32 : ℝ) by norm_num] at h1
      have ha : ‖(1 / 4 : ℂ) + ((v : ℂ) / 2) * Complex.I‖ ≤ |v| + 3 / 2 := by
        have h := norm_add_le (1 / 4 : ℂ) (((v : ℂ) / 2) * Complex.I)
        simp only [one_div, norm_inv, Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one,
          norm_div, Complex.norm_real, Real.norm_eq_abs] at h
        linarith [abs_nonneg v]
      have hb : ‖(v : ℂ) - (3 / 2 : ℂ) * Complex.I‖ ≤ |v| + 3 / 2 := by
        have h := norm_sub_le (v : ℂ) ((3 / 2 : ℂ) * Complex.I)
        simpa [Complex.norm_real, Real.norm_eq_abs, norm_mul] using h
      have hprod : ‖(1 / 4 : ℂ) + ((v : ℂ) / 2) * Complex.I‖ *
          ‖(v : ℂ) - (3 / 2 : ℂ) * Complex.I‖ ^ 2 ≤ (|v| + 3 / 2) ^ 3 := by
        calc ‖(1 / 4 : ℂ) + ((v : ℂ) / 2) * Complex.I‖ * ‖(v : ℂ) - (3 / 2 : ℂ) * Complex.I‖ ^ 2
            ≤ (|v| + 3 / 2) * (|v| + 3 / 2) ^ 2 :=
              mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity) (by positivity)
          _ = (|v| + 3 / 2) ^ 3 := by ring
      linarith [pow_nonneg (abs_nonneg v) 3]
    exact hle.trans_eq (by dsimp only [Q]; ring)
  have htri : ‖E₁ + E₀ + E_l1 + E_l0 + E_inv + E_rat‖ ≤
      ‖E₁‖ + ‖E₀‖ + ‖E_l1‖ + ‖E_l0‖ + ‖E_inv‖ + ‖E_rat‖ := by
    linarith [norm_add_le (E₁ + E₀ + E_l1 + E_l0 + E_inv) E_rat,
      norm_add_le (E₁ + E₀ + E_l1 + E_l0) E_inv,
      norm_add_le (E₁ + E₀ + E_l1) E_l0,
      norm_add_le (E₁ + E₀) E_l1,
      norm_add_le E₁ E₀]
  linarith

/-- Second-order Stirling cancellation on the central window `|y| ≤ √t / 10` (`t ≥ 200`):
`‖gammaRatio t (1 + y * I) - (t / (2 * π)) ^ (1 + y * I)‖ ≤ 240 * (1 + |y| ^ 3) / t`. -/
theorem norm_gammaRatio_one_add_mul_I_sub_cpow_le {t y : ℝ} (ht : 200 ≤ t)
    (hy : |y| ≤ √t / 10) :
    ‖gammaRatio t ((1 : ℂ) + (y : ℂ) * Complex.I) -
        ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      240 * (1 + |y| ^ 3) / t := by
  have ht_pos : 0 < t := by linarith
  have h10_sq : 10 * √t ≤ t := by
    nlinarith [Real.sq_sqrt ht_pos.le, Real.sqrt_nonneg t]
  have hy_t100 : |y| ≤ t / 100 := by linarith
  have hy_t5 : |y| ≤ t / 5 := by linarith
  have hny_t5 : |-y| ≤ t / 5 := by rwa [abs_neg]
  have hy2_t100 : y ^ 2 ≤ t / 100 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs, div_pow, Real.sq_sqrt ht_pos.le] at h
    linarith
  have hrem_y := norm_singleGammaLogRem_sub_lin_le ht hy_t5
  have hrem_ny := norm_singleGammaLogRem_sub_lin_le ht hny_t5
  rw [abs_neg] at hrem_ny
  set S_y : ℂ := singleGammaLogRem t y + conj (singleGammaLogRem t (-y))
  have hS_eq : S_y =
      (singleGammaLogRem t y - ((y : ℂ) + Complex.I * (y : ℂ) ^ 2) / (4 * (t : ℂ))) +
        conj (singleGammaLogRem t (-y) -
          (((-y : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ) ^ 2) / (4 * (t : ℂ))) := by
    dsimp only [S_y]
    simp only [map_sub, map_div₀, map_add, map_mul, map_pow, map_neg, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, map_ofNat]
    ring
  set Q : ℝ := (1 + |y| ^ 3) / t ^ 2
  have hS_norm : ‖S_y‖ ≤ 120 * Q := by
    rw [hS_eq]
    have htri := norm_add_le
      (singleGammaLogRem t y - ((y : ℂ) + Complex.I * (y : ℂ) ^ 2) / (4 * (t : ℂ)))
      (conj (singleGammaLogRem t (-y) -
        (((-y : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ) ^ 2) / (4 * (t : ℂ))))
    rw [Complex.norm_conj] at htri
    dsimp only [Q] at *
    linarith
  have hS_le1 : ‖S_y‖ ≤ 1 := by
    have hy3 : |y| ^ 3 ≤ t ^ 2 / 10000 := by
      have h3 : |y| ^ 3 = |y| * y ^ 2 := by rw [pow_succ, sq_abs]; ring
      rw [h3]
      calc |y| * y ^ 2 ≤ (t / 100) * (t / 100) :=
            mul_le_mul hy_t100 hy2_t100 (sq_nonneg y) (by positivity)
        _ = t ^ 2 / 10000 := by ring
    refine hS_norm.trans ?_
    dsimp only [Q]
    rw [show 120 * ((1 + |y| ^ 3) / t ^ 2) = (120 * (1 + |y| ^ 3)) / t ^ 2 by ring,
      div_le_one (by positivity)]
    nlinarith
  have hexp_S : ‖Complex.exp S_y - 1‖ ≤ 240 * Q :=
    (Complex.norm_exp_sub_one_le hS_le1).trans (by linarith)
  rw [gammaRatio_one_add_mul_I_eq ht_pos y,
    show ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp S_y - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) =
      ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) *
        (Complex.exp S_y - 1) by ring,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    show ((1 : ℂ) + (y : ℂ) * Complex.I).re = 1 by simp, Real.rpow_one]
  have ht_le : t / (2 * Real.pi) ≤ t :=
    div_le_self ht_pos.le (by linarith [Real.two_le_pi])
  calc t / (2 * Real.pi) * ‖Complex.exp S_y - 1‖
      ≤ t * (240 * Q) :=
        mul_le_mul ht_le hexp_S (norm_nonneg _) ht_pos.le
    _ = 240 * (1 + |y| ^ 3) / t := by dsimp only [Q]; field_simp [ht_pos.ne']

/-- Global polynomial bound on `gammaRatio t (1 + y * I)` for `t ≥ 10` and all `y : ℝ`. -/
theorem exists_norm_gammaRatio_one_add_mul_I_le :
    ∃ C_gr : ℝ, 0 < C_gr ∧ ∀ (t y : ℝ), 10 ≤ t →
      ‖gammaRatio t ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_gr * (1 + t + |y|) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  obtain ⟨_, _, C_den, _, _, hC_den, _, hden_bd⟩ := exists_completedZeta_and_denom_bounds
  let C_gr : ℝ := c₂ ^ 2 * C_den
  refine ⟨C_gr, by positivity, fun t y ht ↦ ?_⟩
  set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
  have h1_ub : ∀ u : ℝ,
      ‖Gammaℝ ((3 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        c₂ * (1 + |u|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |u| / 4) := by
    intro u
    set s : ℂ := (3 / 2 : ℂ) + (u : ℂ) * Complex.I
    rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hpi1 : Real.pi ^ ((-s / 2).re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
        (by simp [s]; norm_num)
    have hΓ := (hst (s / 2) (by simp [s]; norm_num) (by simp [s]; norm_num)).2
    have hre : (s / 2).re - 1 / 2 = (1 / 4 : ℝ) := by simp [s]; norm_num
    have him : |(s / 2).im| = |u| / 2 := by simp [s, abs_div]
    rw [hre, him, show -Real.pi * (|u| / 2) / 2 = -Real.pi * |u| / 4 by ring] at hΓ
    have hrp : (1 + |u| / 2) ^ (1 / 4 : ℝ) ≤ (1 + |u|) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg u]) (by norm_num)
    calc Real.pi ^ (-s / 2).re * ‖Complex.Gamma (s / 2)‖
        ≤ 1 * (c₂ * (1 + |u|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |u| / 4)) :=
          mul_le_mul hpi1
            (hΓ.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrp hc₂.le) (Real.exp_pos _).le))
            (norm_nonneg _) zero_le_one
      _ = c₂ * (1 + |u|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |u| / 4) := one_mul _
  have heq1 : critPt t + w = (3 / 2 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I :=
    critPt_add_one_add_mul_I t y
  have heq2 : 1 - critPt t + w = (3 / 2 : ℂ) + ((-t + y : ℝ) : ℂ) * Complex.I :=
    one_sub_critPt_add_one_add_mul_I t y
  dsimp only [gammaRatio]
  rw [norm_div, norm_mul, heq1, heq2, div_eq_mul_inv]
  have hd_ub := (hden_bd t ht).2
  have hexp_c := exp_neg_pi_abs_cancel (by linarith : 0 < t) (u := y)
  have hr1 : (1 + |t + y|) ^ (1 / 4 : ℝ) ≤ (1 + t + |y|) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (by have := abs_add_le t y; rw [abs_of_pos (by linarith : 0 < t)] at this; linarith)
      (by norm_num)
  have hr2 : (1 + |-t + y|) ^ (1 / 4 : ℝ) ≤ (1 + t + |y|) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (by
        have := abs_add_le (-t) y
        rw [abs_neg, abs_of_pos (by linarith : 0 < t)] at this
        linarith)
      (by norm_num)
  have hr3 : (1 + t) ^ (1 / 2 : ℝ) ≤ (1 + t + |y|) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) (by norm_num)
  calc ‖Gammaℝ ((3 / 2 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I)‖ *
        ‖Gammaℝ ((3 / 2 : ℂ) + ((-t + y : ℝ) : ℂ) * Complex.I)‖ *
        ‖Gammaℝ (critPt t) * Gammaℝ (1 - critPt t)‖⁻¹
      ≤ (c₂ * (1 + |t + y|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |t + y| / 4)) *
          (c₂ * (1 + |-t + y|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |-t + y| / 4)) *
          (C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2)) :=
        mul_le_mul
          (mul_le_mul (h1_ub (t + y)) (h1_ub (-t + y)) (norm_nonneg _) (by positivity))
          hd_ub (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ = C_gr * ((1 + |t + y|) ^ (1 / 4 : ℝ) * (1 + |-t + y|) ^ (1 / 4 : ℝ) *
          (1 + t) ^ (1 / 2 : ℝ)) *
          (Real.exp (-Real.pi * |t + y| / 4) * Real.exp (-Real.pi * |-t + y| / 4) *
            Real.exp (Real.pi * t / 2)) := by dsimp only [C_gr]; ring
    _ ≤ C_gr * ((1 + t + |y|) ^ (1 / 4 : ℝ) * (1 + t + |y|) ^ (1 / 4 : ℝ) *
          (1 + t + |y|) ^ (1 / 2 : ℝ)) * 1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hr1 hr2 (by positivity) (by positivity)) hr3
              (by positivity) (by positivity)) (by positivity))
          hexp_c (by positivity) (by positivity)
    _ = C_gr * (1 + t + |y|) := by
        rw [mul_one, ← Real.rpow_add (by positivity : 0 < 1 + t + |y|),
          ← Real.rpow_add (by positivity : 0 < 1 + t + |y|),
          show (1 / 4 : ℝ) + 1 / 4 + 1 / 2 = 1 by norm_num, Real.rpow_one]

end RiemannZeta

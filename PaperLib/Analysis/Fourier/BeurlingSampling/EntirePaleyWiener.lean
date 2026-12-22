module

public import PaperLib.Analysis.Fourier.BeurlingSampling.PaleyWienerLp

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Paley–Wiener Membership from Entire Exponential-Type Decay and Double-Zero Quotients

This module provides two complex-analytic tools for one-dimensional $L^1$ Paley–Wiener spaces
$\mathrm{PW}_B^1$ (`MeasureTheory.IsPaleyWienerLp B 1`):

1. **Paley–Wiener membership from quadratic decay** (`Real.exists_isPaleyWienerLp_of_entire_decay`):
   any entire function $H : \mathbb{C} \to \mathbb{C}$ satisfying
   $|H(z)| \le C e^{2\pi B |\mathrm{Im}\, z|} / (1 + |z|^2)$ is the canonical entire
   representative $\mathrm{paleyWienerRep}_{B, 1}(f)$ of a unique tempered distribution
   $f \in \mathrm{PW}_B^1$, proved by shifting the inverse Fourier contour into the upper and
   lower half-planes via Cauchy's rectangle theorem.
2. **Symmetric double-zero quotient in $\mathrm{PW}_B^1$**
   (`Real.exists_double_zero_quotient_isPaleyWienerLp`): if $g$ is entire with
   $|g(z)| \le e^{2\pi B |\mathrm{Im}\, z|}$ and vanishes on $Y \subseteq \mathbb{R}$, then for any
   $y_+ \in Y \cap [R, \infty)$ and $y_- \in Y \cap (-\infty, -R]$ ($R \ge 1$), the divided
   difference quotient $K(z) = g(z) / ((1 - z / y_+)(1 - z / y_-))$ belongs to $\mathrm{PW}_B^1$,
   satisfies $K(0) = g(0)$, vanishes on $Y \setminus \{y_+, y_-\}$, and satisfies
   $|K(y_\pm)| \le 2 |y_\pm| e^{2\pi B}$ by the maximum modulus principle.

## Main declarations

* `Real.exists_isPaleyWienerLp_of_entire_decay`: entire functions of exponential type $2\pi B$
  with $(1 + |z|^2)^{-1}$ decay belong to $\mathrm{PW}_B^1$.
* `Real.exists_double_zero_quotient_isPaleyWienerLp`: symmetric double-zero quotient of an
  entire function of exponential type $2\pi B$ belongs to $\mathrm{PW}_B^1$.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology Metric
open scoped ENNReal FourierTransform SchwartzMap

namespace Real

/-- **Paley–Wiener membership from entire exponential-type decay**: if `0 < B`, `0 < C`, and
`H : ℂ → ℂ` is entire with `‖H z‖ ≤ C * Real.exp (2 * Real.pi * B * |z.im|) / (1 + ‖z‖ ^ 2)`,
then there exists `f ∈ PW_B^1` whose canonical entire representative equals `H` everywhere on `ℂ`.
-/
theorem exists_isPaleyWienerLp_of_entire_decay {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hH_decay : ∀ z : ℂ, ‖H z‖ ≤ C * Real.exp (2 * Real.pi * B * |z.im|) / (1 + ‖z‖ ^ 2)) :
    ∃ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B 1 f ∧
      ∀ z : ℂ, paleyWienerRep B 1 f z = H z := by
  let h_real : ℝ → ℂ := fun t ↦ H (t : ℂ)
  have hh_cont : Continuous h_real := hH.continuous.comp Complex.continuous_ofReal
  have hh_int : Integrable h_real volume := by
    refine (integrable_inv_one_add_sq.const_mul C).mono' hh_cont.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    have h1 := hH_decay (t : ℂ)
    simpa [h_real, div_eq_mul_inv] using h1
  let F : ℝ → ℂ := 𝓕⁻ h_real
  have hF_supp : ∀ ξ : ℝ, B < |ξ| → F ξ = 0 := by
    intro ξ hξ
    let Φ : ℂ → ℂ := fun z ↦ H z * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z)
    have hΦ_diff : Differentiable ℂ Φ :=
      hH.mul ((differentiable_id.const_mul (2 * Real.pi * Complex.I * (ξ : ℂ))).cexp)
    have hrect_bound : ∀ M : ℝ, 0 < M → ‖∫ t in (-M)..M, Φ (t : ℂ)‖ ≤ 4 * C / M := by
      intro M hM
      have hre_exp : ∀ (t y : ℝ),
          ‖Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))‖ =
            Real.exp (-2 * Real.pi * ξ * y) := fun t y ↦ by
        rw [Complex.norm_exp]
        congr 1
        simp [mul_add, mul_assoc]
      have hΦ_bound_upper : ∀ (t y : ℝ), B < ξ → 0 ≤ y → M ≤ ‖(t : ℂ) + (y : ℂ) * Complex.I‖ →
          ‖Φ ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / M ^ 2 := fun t y hξ_gt hy hnorm ↦ by
        dsimp only [Φ]
        rw [norm_mul, hre_exp]
        have him : ((t : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        have hH1 := hH_decay ((t : ℂ) + (y : ℂ) * Complex.I)
        rw [him, abs_of_nonneg hy] at hH1
        have hexp_le : Real.exp (2 * Real.pi * B * y) * Real.exp (-2 * Real.pi * ξ * y) ≤ 1 := by
          rw [← Real.exp_add]
          have hprod : 2 * Real.pi * (B - ξ) * y ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hy
          exact Real.exp_le_one_iff.mpr (by linarith)
        have hden : M ^ 2 ≤ 1 + ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
          nlinarith [sq_nonneg ‖(t : ℂ) + (y : ℂ) * Complex.I‖]
        calc ‖H ((t : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (-2 * Real.pi * ξ * y)
            ≤ (C * Real.exp (2 * Real.pi * B * y) / (1 + ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2)) *
                Real.exp (-2 * Real.pi * ξ * y) :=
              mul_le_mul_of_nonneg_right hH1 (Real.exp_pos _).le
          _ ≤ (C * Real.exp (2 * Real.pi * B * y) / M ^ 2) * Real.exp (-2 * Real.pi * ξ * y) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM) hden)
                (Real.exp_pos _).le
          _ = (C / M ^ 2) * (Real.exp (2 * Real.pi * B * y) * Real.exp (-2 * Real.pi * ξ * y)) := by
              ring
          _ ≤ (C / M ^ 2) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = C / M ^ 2 := mul_one _
      have hΦ_bound_lower : ∀ (t y : ℝ), ξ < -B → y ≤ 0 → M ≤ ‖(t : ℂ) + (y : ℂ) * Complex.I‖ →
          ‖Φ ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / M ^ 2 := fun t y hξ_lt hy hnorm ↦ by
        dsimp only [Φ]
        rw [norm_mul, hre_exp]
        have him : ((t : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        have hH1 := hH_decay ((t : ℂ) + (y : ℂ) * Complex.I)
        rw [him, abs_of_nonpos hy] at hH1
        have hexp_le : Real.exp (2 * Real.pi * B * (-y)) * Real.exp (-2 * Real.pi * ξ * y) ≤ 1 := by
          rw [← Real.exp_add]
          have hprod : 2 * Real.pi * (ξ + B) * (-y) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (neg_nonneg.mpr hy)
          exact Real.exp_le_one_iff.mpr (by linarith)
        have hden : M ^ 2 ≤ 1 + ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
          nlinarith [sq_nonneg ‖(t : ℂ) + (y : ℂ) * Complex.I‖]
        calc ‖H ((t : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (-2 * Real.pi * ξ * y)
            ≤ (C * Real.exp (2 * Real.pi * B * (-y)) / (1 + ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2)) *
                Real.exp (-2 * Real.pi * ξ * y) :=
              mul_le_mul_of_nonneg_right hH1 (Real.exp_pos _).le
          _ ≤ (C * Real.exp (2 * Real.pi * B * (-y)) / M ^ 2) * Real.exp (-2 * Real.pi * ξ * y) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM) hden)
                (Real.exp_pos _).le
          _ = (C / M ^ 2) *
                (Real.exp (2 * Real.pi * B * (-y)) * Real.exp (-2 * Real.pi * ξ * y)) := by ring
          _ ≤ (C / M ^ 2) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = C / M ^ 2 := mul_one _
      rcases lt_or_gt_of_ne (abs_pos.mp (lt_trans hB hξ)) with hξ_neg | hξ_pos
      · have hξ_lt : ξ < -B := by
          rw [abs_of_neg hξ_neg] at hξ; linarith
        have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ
          ((-M : ℝ) + (-M : ℝ) * Complex.I) (M : ℂ) hΦ_diff.differentiableOn
        have hz_re : (((-M : ℝ) + (-M : ℝ) * Complex.I) : ℂ).re = -M := by simp
        have hz_im : (((-M : ℝ) + (-M : ℝ) * Complex.I) : ℂ).im = -M := by simp
        have hw_re : (M : ℂ).re = M := by simp
        have hw_im : (M : ℂ).im = 0 := by simp
        rw [hz_re, hz_im, hw_re, hw_im] at hcauchy
        have hbot :
            ∫ x in (-M)..M, Φ ((x : ℂ) + (0 : ℝ) * Complex.I) = ∫ x in (-M)..M, Φ (x : ℂ) := by
          simp
        rw [hbot] at hcauchy
        have heq : ∫ x in (-M)..M, Φ (x : ℂ) =
            (∫ x in (-M)..M, Φ ((x : ℂ) + (-M : ℝ) * Complex.I)) +
            Complex.I • (∫ y in (-M)..(0 : ℝ), Φ ((M : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I • (∫ y in (-M)..(0 : ℝ), Φ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
          linear_combination -hcauchy
        have h1 : ‖∫ x in (-M)..M, Φ ((x : ℂ) + (-M : ℝ) * Complex.I)‖ ≤ (C / M ^ 2) * |M - -M| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
            hΦ_bound_lower x (-M) hξ_lt (by linarith) (by
              have him : |((x : ℂ) + (-M : ℝ) * Complex.I).im| = M := by
                simp [abs_of_pos hM]
              calc M = |((x : ℂ) + (-M : ℝ) * Complex.I).im| := him.symm
                _ ≤ ‖(x : ℂ) + (-M : ℝ) * Complex.I‖ := Complex.abs_im_le_norm _)
        have h2 : ‖∫ y in (-M)..(0 : ℝ), Φ ((M : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (C / M ^ 2) * |(0 : ℝ) - -M| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [Set.uIoc_of_le (by linarith : -M ≤ 0)] at hy
            exact hΦ_bound_lower M y hξ_lt hy.2 (by
              have hre : |((M : ℂ) + (y : ℂ) * Complex.I).re| = M := by
                simp [abs_of_pos hM]
              calc M = |((M : ℂ) + (y : ℂ) * Complex.I).re| := hre.symm
                _ ≤ ‖(M : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _)
        have h3 : ‖∫ y in (-M)..(0 : ℝ), Φ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (C / M ^ 2) * |(0 : ℝ) - -M| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [Set.uIoc_of_le (by linarith : -M ≤ 0)] at hy
            exact hΦ_bound_lower (-M) y hξ_lt hy.2 (by
              have hre : |(((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| = M := by
                simp [abs_of_pos hM]
              calc M = |(((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| := hre.symm
                _ ≤ ‖((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _)
        rw [heq]
        calc ‖(∫ x in (-M)..M, Φ ((x : ℂ) + (-M : ℝ) * Complex.I)) +
              Complex.I • (∫ y in (-M)..(0 : ℝ), Φ ((M : ℂ) + (y : ℂ) * Complex.I)) -
              Complex.I • (∫ y in (-M)..(0 : ℝ), Φ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
            ≤ ‖∫ x in (-M)..M, Φ ((x : ℂ) + (-M : ℝ) * Complex.I)‖ +
              ‖Complex.I • (∫ y in (-M)..(0 : ℝ), Φ ((M : ℂ) + (y : ℂ) * Complex.I))‖ +
              ‖Complex.I • (∫ y in (-M)..(0 : ℝ), Φ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ :=
              (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
          _ ≤ (C / M ^ 2) * |M - -M| + (C / M ^ 2) * |(0 : ℝ) - -M| +
              (C / M ^ 2) * |(0 : ℝ) - -M| := by
              rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
              exact add_le_add (add_le_add h1 h2) h3
          _ = 4 * C / M := by
              rw [abs_of_pos (by linarith : 0 < M - -M),
                abs_of_pos (by linarith : 0 < (0 : ℝ) - -M)]
              field_simp [hM.ne']; ring
      · have hξ_gt : B < ξ := by rwa [abs_of_pos hξ_pos] at hξ
        have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ
          (-M : ℂ) ((M : ℂ) + (M : ℂ) * Complex.I) hΦ_diff.differentiableOn
        have hz_re : ((-M : ℂ)).re = -M := by simp
        have hz_im : ((-M : ℂ)).im = 0 := by simp
        have hw_re : ((M : ℂ) + (M : ℂ) * Complex.I).re = M := by simp
        have hw_im : ((M : ℂ) + (M : ℂ) * Complex.I).im = M := by simp
        rw [hz_re, hz_im, hw_re, hw_im] at hcauchy
        have hbot :
            ∫ x in (-M)..M, Φ ((x : ℂ) + (0 : ℝ) * Complex.I) = ∫ x in (-M)..M, Φ (x : ℂ) := by
          simp
        rw [hbot] at hcauchy
        have heq : ∫ x in (-M)..M, Φ (x : ℂ) =
            (∫ x in (-M)..M, Φ ((x : ℂ) + (M : ℝ) * Complex.I)) -
            Complex.I • (∫ y in (0 : ℝ)..M, Φ ((M : ℂ) + (y : ℂ) * Complex.I)) +
            Complex.I • (∫ y in (0 : ℝ)..M, Φ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
          linear_combination hcauchy
        have h1 : ‖∫ x in (-M)..M, Φ ((x : ℂ) + (M : ℝ) * Complex.I)‖ ≤ (C / M ^ 2) * |M - -M| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
            hΦ_bound_upper x M hξ_gt hM.le (by
              have him : |((x : ℂ) + (M : ℝ) * Complex.I).im| = M := by
                simp [abs_of_pos hM]
              calc M = |((x : ℂ) + (M : ℝ) * Complex.I).im| := him.symm
                _ ≤ ‖(x : ℂ) + (M : ℝ) * Complex.I‖ := Complex.abs_im_le_norm _)
        have h2 : ‖∫ y in (0 : ℝ)..M, Φ ((M : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (C / M ^ 2) * |M - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [Set.uIoc_of_le hM.le] at hy
            exact hΦ_bound_upper M y hξ_gt hy.1.le (by
              have hre : |((M : ℂ) + (y : ℂ) * Complex.I).re| = M := by
                simp [abs_of_pos hM]
              calc M = |((M : ℂ) + (y : ℂ) * Complex.I).re| := hre.symm
                _ ≤ ‖(M : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _)
        have h3 : ‖∫ y in (0 : ℝ)..M, Φ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (C / M ^ 2) * |M - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [Set.uIoc_of_le hM.le] at hy
            exact hΦ_bound_upper (-M) y hξ_gt hy.1.le (by
              have hre : |(((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| = M := by
                simp [abs_of_pos hM]
              calc M = |(((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| := hre.symm
                _ ≤ ‖((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _)
        rw [heq]
        calc ‖(∫ x in (-M)..M, Φ ((x : ℂ) + (M : ℝ) * Complex.I)) -
              Complex.I • (∫ y in (0 : ℝ)..M, Φ ((M : ℂ) + (y : ℂ) * Complex.I)) +
              Complex.I • (∫ y in (0 : ℝ)..M, Φ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
            ≤ ‖∫ x in (-M)..M, Φ ((x : ℂ) + (M : ℝ) * Complex.I)‖ +
              ‖Complex.I • (∫ y in (0 : ℝ)..M, Φ ((M : ℂ) + (y : ℂ) * Complex.I))‖ +
              ‖Complex.I • (∫ y in (0 : ℝ)..M, Φ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
          _ ≤ (C / M ^ 2) * |M - -M| + (C / M ^ 2) * |M - 0| + (C / M ^ 2) * |M - 0| := by
              rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
              exact add_le_add (add_le_add h1 h2) h3
          _ = 4 * C / M := by
              rw [abs_of_pos (by linarith : 0 < M - -M), abs_of_pos (by linarith : 0 < M - 0)]
              field_simp [hM.ne']; ring
    have hΦ_int : Integrable (fun t : ℝ ↦ Φ (t : ℂ)) volume := by
      refine hh_int.norm.mono'
        (hΦ_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        (.of_forall fun t ↦ ?_)
      dsimp only [Φ]
      rw [norm_mul, Complex.norm_exp]
      have hre0 : (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)).re = 0 := by
        simp [mul_assoc]
      rw [hre0, Real.exp_zero, mul_one]
    have hlim_int := intervalIntegral_tendsto_integral hΦ_int tendsto_neg_atTop_atBot tendsto_id
    have hlim_zero : Tendsto (fun M : ℝ ↦ 4 * C / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hnorm_zero : ‖∫ t : ℝ, Φ (t : ℂ)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_int.norm hlim_zero
        ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ hrect_bound M hM)
    have hint_zero : ∫ t : ℝ, Φ (t : ℂ) = 0 :=
      norm_eq_zero.mp (le_antisymm hnorm_zero (norm_nonneg _))
    change 𝓕⁻ h_real ξ = 0
    rw [Real.fourierInv_eq]
    refine Eq.trans ?_ hint_zero
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [h_real, Φ]
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 1
    push_cast
    ring_nf
  have hF_cont : Continuous F := hh_int.continuous_fourierInv
  have hF_int : Integrable F volume := by
    have hintOn : IntegrableOn F (Icc (-B) B) volume := hF_cont.continuousOn.integrableOn_Icc
    refine (hintOn.integrable_indicator measurableSet_Icc).congr (.of_forall fun ξ ↦ ?_)
    by_cases hmem : ξ ∈ Icc (-B) B
    · exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem hmem]
      have hgt : B < |ξ| := by
        rw [mem_Icc, ← abs_le] at hmem
        exact lt_of_not_ge hmem
      exact (hF_supp ξ hgt).symm
  have hFh_int : Integrable (𝓕 h_real) volume := by
    have heq : 𝓕 h_real = fun t ↦ F (-t) := by
      ext t; simp [F, Real.fourier_eq, Real.fourierInv_eq]
    rw [heq]; exact hF_int.comp_neg
  have h_inv : 𝓕 F = h_real :=
    hh_cont.fourier_fourierInv_eq hh_int hFh_int
  let f : TemperedDistribution ℝ ℂ := 𝓕 (Lp.toTemperedDistribution (hF_int.toL1 F))
  have hf_pair : ∀ φ : 𝓢(ℝ, ℂ), f φ = ∫ ξ : ℝ, (𝓕 φ ξ) * F ξ := fun φ ↦ by
    dsimp only [f]
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hF_int.coeFn_toL1.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, smul_eq_mul]
  have hf_pw : IsPaleyWienerLp B 1 f :=
    ⟨F, memLp_one_iff_integrable.mpr hF_int, .of_forall fun ξ hξ ↦ hF_supp ξ hξ, hf_pair⟩
  have hf_real : ∀ t : ℝ, paleyWienerRep B 1 f (t : ℂ) = H (t : ℂ) := fun t ↦ by
    rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hF_int)
      (.of_forall fun ξ hξ ↦ hF_supp ξ hξ) hf_pair (t : ℂ)]
    have h1 : 𝓕 F t = h_real t := congrFun h_inv t
    dsimp only [h_real] at h1
    rw [← h1, Real.fourier_eq, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    by_cases hmem : ξ ∈ Icc (-B) B
    · simp only [Set.indicator_of_mem hmem, Circle.smul_def, smul_eq_mul,
        Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    · have hgt : B < |ξ| := by
        rw [mem_Icc, ← abs_le] at hmem
        exact lt_of_not_ge hmem
      simp [Set.indicator_of_notMem hmem, hF_supp ξ hgt]
  refine ⟨f, hf_pw, fun z ↦ ?_⟩
  exact congrFun ((differentiable_paleyWienerRep B 1 f).eq_of_ofReal_eq hH hf_real) z

/-- **Symmetric double-zero quotient in `PW_B^1`**: if `g : ℂ → ℂ` is entire with
`‖g z‖ ≤ Real.exp (2 * Real.pi * B * |z.im|)` and vanishes on `Y ⊆ ℝ`, then for any `R ≥ 1` and
`y_pos ∈ Y ∩ [R, ∞)`, `y_neg ∈ Y ∩ (-∞, -R]`, the divided-difference quotient
`z ↦ g z / ((1 - z / y_pos) * (1 - z / y_neg))` defines an element `f ∈ PW_B^1` with
`paleyWienerRep B 1 f 0 = g 0`, vanishing on `Y \ {y_pos, y_neg}`, and bounded by
`2 * |y_±| * exp(2π B)` at `y_pos` and `y_neg`. -/
theorem exists_double_zero_quotient_isPaleyWienerLp {B R : ℝ} (hB : 0 < B) (hR : 1 ≤ R)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg_bd : ∀ z : ℂ, ‖g z‖ ≤ Real.exp (2 * Real.pi * B * |z.im|))
    {Y : Set ℝ} (hg_vanish : ∀ y ∈ Y, g (y : ℂ) = 0)
    {y_pos y_neg : ℝ} (hy_pos_Y : y_pos ∈ Y) (hy_neg_Y : y_neg ∈ Y)
    (hy_pos_ge : R ≤ y_pos) (hy_neg_le : y_neg ≤ -R) :
    ∃ f : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B 1 f ∧
      paleyWienerRep B 1 f 0 = g 0 ∧
      (∀ y ∈ Y, y ≠ y_pos → y ≠ y_neg → paleyWienerRep B 1 f (y : ℂ) = 0) ∧
      ‖paleyWienerRep B 1 f (y_pos : ℂ)‖ ≤ 2 * y_pos * Real.exp (2 * Real.pi * B) ∧
      ‖paleyWienerRep B 1 f (y_neg : ℂ)‖ ≤ 2 * (-y_neg) * Real.exp (2 * Real.pi * B) := by
  have hy_pos_pos : 0 < y_pos := lt_of_lt_of_le zero_lt_one (hR.trans hy_pos_ge)
  have hy_neg_neg : y_neg < 0 := lt_of_le_of_lt hy_neg_le (by linarith)
  have hy_neg_pos : 0 < -y_neg := neg_pos.mpr hy_neg_neg
  let g₁ : ℂ → ℂ := dslope g (y_pos : ℂ)
  have hg₁_diff : Differentiable ℂ g₁ :=
    differentiableOn_univ.mp ((differentiableOn_dslope (Filter.univ_mem)).mpr hg.differentiableOn)
  have hg₁_eq : ∀ z : ℂ, z ≠ (y_pos : ℂ) → g₁ z = g z / (z - (y_pos : ℂ)) := fun z hz ↦ by
    dsimp only [g₁]
    rw [dslope_of_ne _ hz, slope_def_field, hg_vanish y_pos hy_pos_Y, sub_zero]
  have hy_ne_c : (y_neg : ℂ) ≠ (y_pos : ℂ) := fun h ↦ by
    have := Complex.ofReal_injective h; linarith
  have hg₁_yneg : g₁ (y_neg : ℂ) = 0 := by
    rw [hg₁_eq _ hy_ne_c, hg_vanish y_neg hy_neg_Y, zero_div]
  let K : ℂ → ℂ := fun z ↦ ((y_pos : ℂ) * (y_neg : ℂ)) * dslope g₁ (y_neg : ℂ) z
  have hK_diff : Differentiable ℂ K :=
    (differentiableOn_univ.mp
      ((differentiableOn_dslope (Filter.univ_mem)).mpr hg₁_diff.differentiableOn)).const_mul _
  have hK_eq : ∀ z : ℂ, z ≠ (y_pos : ℂ) → z ≠ (y_neg : ℂ) →
      K z = g z / ((1 - z / (y_pos : ℂ)) * (1 - z / (y_neg : ℂ))) := fun z hz1 hz2 ↦ by
    dsimp only [K]
    rw [dslope_of_ne _ hz2, slope_def_field, hg₁_yneg, sub_zero, hg₁_eq z hz1]
    have hp : (y_pos : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos_pos.ne'
    have hn : (y_neg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_neg_neg.ne
    have hsub1 : (y_pos : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hsub2 : (y_neg : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz2.symm
    field_simp [hp, hn, hsub1, hsub2]
    ring
  have hK_0 : K 0 = g 0 := by
    rw [hK_eq 0 (Complex.ofReal_ne_zero.mpr hy_pos_pos.ne').symm
      (Complex.ofReal_ne_zero.mpr hy_neg_neg.ne).symm]
    simp
  have hK_vanish : ∀ y ∈ Y, y ≠ y_pos → y ≠ y_neg → K (y : ℂ) = 0 := fun y hy hy1 hy2 ↦ by
    rw [hK_eq (y : ℂ) (Complex.ofReal_injective.ne hy1) (Complex.ofReal_injective.ne hy2),
      hg_vanish y hy, zero_div]
  have hK_bd_pos : ‖K (y_pos : ℂ)‖ ≤ 2 * y_pos * Real.exp (2 * Real.pi * B) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hK_diff.diffContOnCl (fun w hw ↦ ?_) (subset_closure (Metric.mem_ball_self zero_lt_one))
    rw [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_eq_norm] at hw
    have hw_ne1 : w ≠ (y_pos : ℂ) := fun h ↦ by simp [h] at hw
    have hw_ne2 : w ≠ (y_neg : ℂ) := fun h ↦ by
      rw [h, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)] at hw
      linarith
    rw [hK_eq w hw_ne1 hw_ne2, norm_div, norm_mul]
    have him : |w.im| ≤ 1 := by
      have h1 : |(w - (y_pos : ℂ)).im| ≤ ‖w - (y_pos : ℂ)‖ := Complex.abs_im_le_norm _
      simpa [hw] using h1
    have hg_w : ‖g w‖ ≤ Real.exp (2 * Real.pi * B) :=
      (hg_bd w).trans (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ 2 * Real.pi * B)).trans_eq
          (mul_one _)))
    have hden1 : ‖1 - w / (y_pos : ℂ)‖ = y_pos⁻¹ := by
      have hp : (y_pos : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos_pos.ne'
      have h1 : 1 - w / (y_pos : ℂ) = -(w - (y_pos : ℂ)) / (y_pos : ℂ) := by
        field_simp [hp]; ring
      rw [h1, norm_div, norm_neg, hw, Complex.norm_real, Real.norm_of_nonneg hy_pos_pos.le,
        one_div]
    have hden2 : 1 / 2 ≤ ‖1 - w / (y_neg : ℂ)‖ := by
      have hn : (y_neg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_neg_neg.ne
      have h1 : 1 - w / (y_neg : ℂ) = ((y_neg : ℂ) - w) / (y_neg : ℂ) := by
        field_simp [hn]
      rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonpos hy_neg_neg.le]
      have htri : ‖(y_pos : ℂ) - (y_neg : ℂ)‖ ≤ ‖(y_pos : ℂ) - w‖ + ‖w - (y_neg : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (y_pos : ℂ) w, hw, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith), norm_sub_rev w (y_neg : ℂ)] at htri
      rw [le_div_iff₀ hy_neg_pos]
      linarith
    calc ‖g w‖ / (‖1 - w / (y_pos : ℂ)‖ * ‖1 - w / (y_neg : ℂ)‖)
        ≤ Real.exp (2 * Real.pi * B) / (‖1 - w / (y_pos : ℂ)‖ * (1 / 2)) :=
          div_le_div₀ (Real.exp_pos _).le hg_w
            (mul_pos (hden1 ▸ inv_pos.mpr hy_pos_pos) (by positivity))
            (mul_le_mul_of_nonneg_left hden2 (norm_nonneg _))
      _ = 2 * y_pos * Real.exp (2 * Real.pi * B) := by
          rw [hden1]; field_simp [hy_pos_pos.ne']
  have hK_bd_neg : ‖K (y_neg : ℂ)‖ ≤ 2 * (-y_neg) * Real.exp (2 * Real.pi * B) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hK_diff.diffContOnCl (fun w hw ↦ ?_) (subset_closure (Metric.mem_ball_self zero_lt_one))
    rw [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_eq_norm] at hw
    have hw_ne2 : w ≠ (y_neg : ℂ) := fun h ↦ by simp [h] at hw
    have hw_ne1 : w ≠ (y_pos : ℂ) := fun h ↦ by
      rw [h, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)] at hw
      linarith
    rw [hK_eq w hw_ne1 hw_ne2, norm_div, norm_mul]
    have him : |w.im| ≤ 1 := by
      have h1 : |(w - (y_neg : ℂ)).im| ≤ ‖w - (y_neg : ℂ)‖ := Complex.abs_im_le_norm _
      simpa [hw] using h1
    have hg_w : ‖g w‖ ≤ Real.exp (2 * Real.pi * B) :=
      (hg_bd w).trans (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ 2 * Real.pi * B)).trans_eq
          (mul_one _)))
    have hden2 : ‖1 - w / (y_neg : ℂ)‖ = (-y_neg)⁻¹ := by
      have hn : (y_neg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_neg_neg.ne
      have h1 : 1 - w / (y_neg : ℂ) = -(w - (y_neg : ℂ)) / (y_neg : ℂ) := by
        field_simp [hn]; ring
      rw [h1, norm_div, norm_neg, hw, Complex.norm_real, Real.norm_of_nonpos hy_neg_neg.le,
        one_div]
    have hden1 : 1 / 2 ≤ ‖1 - w / (y_pos : ℂ)‖ := by
      have hp : (y_pos : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos_pos.ne'
      have h1 : 1 - w / (y_pos : ℂ) = ((y_pos : ℂ) - w) / (y_pos : ℂ) := by
        field_simp [hp]
      rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hy_pos_pos.le]
      have htri : ‖(y_pos : ℂ) - (y_neg : ℂ)‖ ≤ ‖(y_pos : ℂ) - w‖ + ‖w - (y_neg : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [hw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)] at htri
      rw [le_div_iff₀ hy_pos_pos]
      linarith
    calc ‖g w‖ / (‖1 - w / (y_pos : ℂ)‖ * ‖1 - w / (y_neg : ℂ)‖)
        ≤ Real.exp (2 * Real.pi * B) / ((1 / 2) * ‖1 - w / (y_neg : ℂ)‖) :=
          div_le_div₀ (Real.exp_pos _).le hg_w
            (mul_pos (by positivity) (hden2 ▸ inv_pos.mpr hy_neg_pos))
            (mul_le_mul_of_nonneg_right hden1 (norm_nonneg _))
      _ = 2 * (-y_neg) * Real.exp (2 * Real.pi * B) := by
          rw [hden2]; field_simp [hy_neg_pos.ne']
  let R₀ : ℝ := 2 * max y_pos (-y_neg)
  have hR₀_pos : 0 < R₀ := by positivity
  obtain ⟨M_in, hM_in⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    hK_diff.continuous.continuousOn
  let C_dec : ℝ := (max 0 M_in) * (1 + R₀ ^ 2) + 8 * y_pos * (-y_neg) + 1
  have hC_dec_pos : 0 < C_dec := by
    have h1 : 0 ≤ (max 0 M_in) * (1 + R₀ ^ 2) := mul_nonneg (le_max_left _ _) (by positivity)
    have h2 : 0 < 8 * y_pos * (-y_neg) := by positivity
    dsimp only [C_dec]; linarith
  have hK_decay : ∀ z : ℂ, ‖K z‖ ≤ C_dec * Real.exp (2 * Real.pi * B * |z.im|) / (1 + ‖z‖ ^ 2) := by
    intro z
    rcases le_or_gt ‖z‖ R₀ with hz_le | hz_gt
    · have hz_mem : z ∈ closedBall (0 : ℂ) R₀ := by
        simpa [mem_closedBall, dist_zero_right] using hz_le
      have h1 : ‖K z‖ ≤ max 0 M_in := (hM_in z hz_mem).trans (le_max_right _ _)
      have h2 : 1 + ‖z‖ ^ 2 ≤ 1 + R₀ ^ 2 := by gcongr
      have h3 : 1 ≤ Real.exp (2 * Real.pi * B * |z.im|) := Real.one_le_exp (by positivity)
      rw [le_div_iff₀ (by positivity)]
      calc ‖K z‖ * (1 + ‖z‖ ^ 2) ≤ (max 0 M_in) * (1 + R₀ ^ 2) :=
            mul_le_mul h1 h2 (by positivity) (le_max_left _ _)
        _ ≤ C_dec * 1 := by
            dsimp only [C_dec]
            linarith [show 0 < 8 * y_pos * (-y_neg) by positivity]
        _ ≤ C_dec * Real.exp (2 * Real.pi * B * |z.im|) :=
            mul_le_mul_of_nonneg_left h3 hC_dec_pos.le
    · have hz_pos : 0 < ‖z‖ := lt_trans hR₀_pos hz_gt
      have hz_ne1 : z ≠ (y_pos : ℂ) := fun h ↦ by
        rw [h, Complex.norm_real, Real.norm_of_nonneg hy_pos_pos.le] at hz_gt
        have : y_pos ≤ max y_pos (-y_neg) := le_max_left _ _
        dsimp only [R₀] at hz_gt; linarith
      have hz_ne2 : z ≠ (y_neg : ℂ) := fun h ↦ by
        rw [h, Complex.norm_real, Real.norm_of_nonpos hy_neg_neg.le] at hz_gt
        have : -y_neg ≤ max y_pos (-y_neg) := le_max_right _ _
        dsimp only [R₀] at hz_gt; linarith
      rw [hK_eq z hz_ne1 hz_ne2, norm_div, norm_mul]
      have hden1 : ‖z‖ / (2 * y_pos) ≤ ‖1 - z / (y_pos : ℂ)‖ := by
        have hp : (y_pos : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos_pos.ne'
        have h1 : 1 - z / (y_pos : ℂ) = ((y_pos : ℂ) - z) / (y_pos : ℂ) := by field_simp [hp]
        rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hy_pos_pos.le,
          div_le_div_iff₀ (by positivity) hy_pos_pos]
        have hsub := norm_sub_norm_le z (y_pos : ℂ)
        rw [norm_sub_rev z (y_pos : ℂ), Complex.norm_real,
          Real.norm_of_nonneg hy_pos_pos.le] at hsub
        have : y_pos ≤ max y_pos (-y_neg) := le_max_left _ _
        dsimp only [R₀] at hz_gt
        nlinarith
      have hden2 : ‖z‖ / (2 * (-y_neg)) ≤ ‖1 - z / (y_neg : ℂ)‖ := by
        have hn : (y_neg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_neg_neg.ne
        have h1 : 1 - z / (y_neg : ℂ) = ((y_neg : ℂ) - z) / (y_neg : ℂ) := by field_simp [hn]
        rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonpos hy_neg_neg.le,
          div_le_div_iff₀ (by positivity) hy_neg_pos]
        have hsub := norm_sub_norm_le z (y_neg : ℂ)
        rw [norm_sub_rev z (y_neg : ℂ), Complex.norm_real,
          Real.norm_of_nonpos hy_neg_neg.le] at hsub
        have : -y_neg ≤ max y_pos (-y_neg) := le_max_right _ _
        dsimp only [R₀] at hz_gt
        nlinarith
      have hprod_ge : ‖z‖ ^ 2 / (4 * y_pos * (-y_neg)) ≤
          ‖1 - z / (y_pos : ℂ)‖ * ‖1 - z / (y_neg : ℂ)‖ := by
        calc ‖z‖ ^ 2 / (4 * y_pos * (-y_neg))
            = (‖z‖ / (2 * y_pos)) * (‖z‖ / (2 * (-y_neg))) := by ring
          _ ≤ ‖1 - z / (y_pos : ℂ)‖ * ‖1 - z / (y_neg : ℂ)‖ :=
              mul_le_mul hden1 hden2 (by positivity) (norm_nonneg _)
      have hz_sq_ge : (1 + ‖z‖ ^ 2) / 2 ≤ ‖z‖ ^ 2 := by
        have : 1 ≤ ‖z‖ ^ 2 := by
          have : 1 ≤ ‖z‖ := by dsimp only [R₀] at hz_gt; linarith [le_max_left y_pos (-y_neg)]
          nlinarith
        linarith
      calc ‖g z‖ / (‖1 - z / (y_pos : ℂ)‖ * ‖1 - z / (y_neg : ℂ)‖)
          ≤ Real.exp (2 * Real.pi * B * |z.im|) / (‖z‖ ^ 2 / (4 * y_pos * (-y_neg))) :=
            div_le_div₀ (Real.exp_pos _).le (hg_bd z) (by positivity) hprod_ge
        _ = (4 * y_pos * (-y_neg)) * Real.exp (2 * Real.pi * B * |z.im|) / ‖z‖ ^ 2 := by
            field_simp [hz_pos.ne', hy_pos_pos.ne', hy_neg_pos.ne']
        _ ≤ (8 * y_pos * (-y_neg)) * Real.exp (2 * Real.pi * B * |z.im|) / (1 + ‖z‖ ^ 2) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hz_pos) (by positivity)]
            have hmul_le : 4 * y_pos * (-y_neg) * Real.exp (2 * Real.pi * B * |z.im|) *
                (1 + ‖z‖ ^ 2) ≤
                8 * y_pos * (-y_neg) * Real.exp (2 * Real.pi * B * |z.im|) * ‖z‖ ^ 2 := by
              calc 4 * y_pos * (-y_neg) * Real.exp (2 * Real.pi * B * |z.im|) * (1 + ‖z‖ ^ 2)
                  = (8 * y_pos * (-y_neg) * Real.exp (2 * Real.pi * B * |z.im|)) *
                      ((1 + ‖z‖ ^ 2) / 2) := by ring
                _ ≤ (8 * y_pos * (-y_neg) * Real.exp (2 * Real.pi * B * |z.im|)) * ‖z‖ ^ 2 :=
                    mul_le_mul_of_nonneg_left hz_sq_ge (by positivity)
            linarith
        _ ≤ C_dec * Real.exp (2 * Real.pi * B * |z.im|) / (1 + ‖z‖ ^ 2) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
            dsimp only [C_dec]
            linarith [mul_nonneg (le_max_left 0 M_in) (by positivity : 0 ≤ 1 + R₀ ^ 2)]
  obtain ⟨f, hf_pw, hf_rep⟩ := exists_isPaleyWienerLp_of_entire_decay hB hC_dec_pos hK_diff hK_decay
  exact ⟨f, hf_pw, by simpa [hf_rep] using hK_0,
    fun y hy hy1 hy2 ↦ by simpa [hf_rep] using hK_vanish y hy hy1 hy2,
    by simpa [hf_rep] using hK_bd_pos,
    by simpa [hf_rep] using hK_bd_neg⟩

end Real

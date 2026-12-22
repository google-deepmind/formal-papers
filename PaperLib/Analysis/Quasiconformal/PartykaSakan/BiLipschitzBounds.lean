/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Complex.Poisson
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import TauCeti.Analysis.Fourier.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PaperLib.Analysis.Quasiconformal.PartykaSakan.BoundaryDistortion
import PaperLib.Analysis.Quasiconformal.PartykaSakan.BoundaryHomeomorph
import PaperLib.Analysis.Quasiconformal.PartykaSakan.PoissonGradient
import PaperLib.Analysis.Quasiconformal.PartykaSakan.UpperBound

/-!
# Partyka--Sakan--Kalaj boundary bi-Lipschitz theorem for quasiconformal harmonic disk mappings

This file completes the proof of the Partyka--Sakan (2007) and Kalaj (2008) boundary bi-Lipschitz
theorem for $K$-quasiconformal harmonic self-mappings $f : \mathbb{D} \to \mathbb{D}$ fixing $0$:

1. **Angular Poisson derivative convergence** (`tendsto_deriv_angular_of_hasDerivAt`): at every
   angle $\theta$ where the boundary map $\Phi(t) = F(e^{it})$ is differentiable with derivative
   $v$, differentiating the Poisson integral under the integral sign yields
   $$\lim_{r \to 1^-} \frac{\partial}{\partial \theta} f(r e^{i\theta}) = v.$$
2. **Quantitative lower derivative bound** (`lower_bound_of_hasDerivAt`): combining the
   $K$-quasiconformality inequality $\|\partial_r f\| \le K \|\partial_\theta f\| / r$, the radial
   mean-value estimate for $1 - \mathrm{Re}(\overline{F(e^{i\theta})} f(r e^{i\theta}))$,
   the Poisson chord-square identity, the Mori--Hersch--Pfluger lower chord bound, and Bernoulli's
   inequality gives
   $$\frac{2^{5(1 - K^2)/2}}{(K^2 + K - 1)^K} \le \frac{2^{5(1 - K)}}{K (2K - 1)} \le \|v\|.$$
3. **Assembly** (`exists_partykaSakan_boundary_biLipschitz`): combining the boundary homeomorphism
   extension (`exists_boundaryHomeomorph_of_isQuasiconformalHarmonicOn_unitBall`), the sharp upper
   derivative bound (`norm_fderiv_le_partykaSakanUpperBound`), Rademacher's theorem on Lipschitz
   curves, and the lower bound above proves all seven conclusions of the Partyka--Sakan--Kalaj
   theorem under standard Lean axioms alone.

## References

- D. Partyka and K.-i. Sakan, *On bi-Lipschitz type inequalities for quasiconformal harmonic
  mappings*, Ann. Acad. Sci. Fenn. Math. **32** (2007), 579--594.
- D. Kalaj, *Quasiconformal harmonic mappings between Jordan domains*, Math. Z. **260** (2008),
  237--252.
-/

public section

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace PaperLib

/-! ### Elementary constant comparison for the lower bound -/

/-- For every `K ≥ 1`, `2^(5(1 - K²)/2) / (K² + K - 1)^K ≤ 2^(5(1 - K)) / (K * (2 * K - 1))`. -/
private lemma lower_bound_const_le {K : ℝ} (hK1 : 1 ≤ K) :
    (2 : ℝ) ^ (5 * (1 - K ^ 2) / 2) / (K ^ 2 + K - 1) ^ K ≤
      (2 : ℝ) ^ (5 * (1 - K)) / (K * (2 * K - 1)) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hden_pos : 0 < K * (2 * K - 1) := by nlinarith
  have hnum : (2 : ℝ) ^ (5 * (1 - K ^ 2) / 2) ≤ (2 : ℝ) ^ (5 * (1 - K)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  have hden : K * (2 * K - 1) ≤ (K ^ 2 + K - 1) ^ K := by
    set s : ℝ := (K - 1) * (K + 2)
    have hs : -1 ≤ s := by dsimp only [s]; nlinarith
    have h1s : 1 + s = K ^ 2 + K - 1 := by dsimp only [s]; ring
    have hbern := one_add_mul_self_le_rpow_one_add hs hK1
    rw [h1s] at hbern
    have hpoly : K * (2 * K - 1) ≤ 1 + K * s := by
      dsimp only [s]
      have hdiff : (1 + K * ((K - 1) * (K + 2))) - K * (2 * K - 1) =
          (K - 1) ^ 2 * (K + 1) := by ring
      have hnn : 0 ≤ (K - 1) ^ 2 * (K + 1) := by positivity
      linarith
    exact hpoly.trans hbern
  exact div_le_div₀ (by positivity) hnum hden_pos hden

/-! ### Polar Poisson kernel derivative and angular convergence -/

/-- Explicit polar Poisson kernel `P_r(s) = (1 - r²) / (1 - 2 r cos s + r²)`. -/
private noncomputable def polarPoisson (r s : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos s + r ^ 2)

/-- Angular derivative `P_r'(s) = -(1 - r²) * (2 r sin s) / (1 - 2 r cos s + r²)²`. -/
private noncomputable def polarPoissonDeriv (r s : ℝ) : ℝ :=
  -(1 - r ^ 2) * (2 * r * Real.sin s) / (1 - 2 * r * Real.cos s + r ^ 2) ^ 2

private lemma one_sub_two_mul_cos_add_sq_eq (r s : ℝ) :
    1 - 2 * r * Real.cos s + r ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := by
  have hcos : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
    have h := Real.cos_two_mul' (s / 2)
    have hs2 : 2 * (s / 2) = s := by ring
    rw [hs2] at h
    have hcs := Real.cos_sq_add_sin_sq (s / 2)
    linarith
  rw [hcos]
  ring

private lemma one_sub_two_mul_cos_add_sq_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (s : ℝ) :
    0 < 1 - 2 * r * Real.cos s + r ^ 2 := by
  rw [one_sub_two_mul_cos_add_sq_eq]
  have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  have h2 : 0 ≤ 4 * r * Real.sin (s / 2) ^ 2 := by positivity
  linarith

private lemma poissonKernel_eq_polarPoisson {r : ℝ} (θ t : ℝ) :
    poissonKernel 0 ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) (Complex.exp ((t : ℂ) * I)) =
      polarPoisson r (θ - t) := by
  have hpol := poissonKernel_polar_eq r θ (t - θ)
  have hadd : θ + (t - θ) = t := by ring
  rw [hadd] at hpol
  rw [hpol]
  dsimp only [polarPoisson]
  rw [one_sub_two_mul_cos_add_sq_eq]
  have hsin : Real.sin ((t - θ) / 2) ^ 2 = Real.sin ((θ - t) / 2) ^ 2 := by
    have hneg : (t - θ) / 2 = -((θ - t) / 2) := by ring
    rw [hneg, Real.sin_neg, neg_sq]
  rw [hsin]

private lemma hasDerivAt_polarPoisson {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (s : ℝ) :
    HasDerivAt (polarPoisson r) (polarPoissonDeriv r s) s := by
  have hden_ne : 1 - 2 * r * Real.cos s + r ^ 2 ≠ 0 :=
    (one_sub_two_mul_cos_add_sq_pos hr0 hr1 s).ne'
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ 1 - 2 * r * Real.cos x + r ^ 2)
      (2 * r * Real.sin s) s := by
    have hcos : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * r * Real.cos x) (2 * r * (-Real.sin s)) s :=
      hcos.const_mul (2 * r)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * r * Real.cos x) (-(2 * r * (-Real.sin s))) s :=
      h1.const_sub 1
    simpa [mul_neg, neg_neg] using h2.add_const (r ^ 2)
  have hdiv := (hasDerivAt_const s (1 - r ^ 2)).div hden_deriv hden_ne
  have hval : (0 * (1 - 2 * r * Real.cos s + r ^ 2) - (1 - r ^ 2) * (2 * r * Real.sin s)) /
      (1 - 2 * r * Real.cos s + r ^ 2) ^ 2 = polarPoissonDeriv r s := by
    dsimp only [polarPoissonDeriv]; ring
  rw [← hval]
  exact hdiv

private lemma integral_polarPoisson_neg_pi_pi {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ s in (-π)..π, polarPoisson r s = 2 * π := by
  have hz : ((r : ℂ) * Complex.exp ((0 : ℝ) * I)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hone := circleAverage_poissonKernel_eq_one hz
  rw [Real.circleAverage_def, smul_eq_mul] at hone
  have hcongr : ∫ t in (0 : ℝ)..2 * π, poissonKernel 0 ((r : ℂ) * Complex.exp ((0 : ℝ) * I))
        (circleMap 0 1 t) =
      ∫ t in (0 : ℝ)..2 * π, polarPoisson r (-t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hcm : circleMap (0 : ℂ) 1 t = Complex.exp ((t : ℂ) * I) := by simp [circleMap]
    rw [hcm, poissonKernel_eq_polarPoisson 0 t, zero_sub]
  rw [hcongr] at hone
  have heven : ∀ t : ℝ, polarPoisson r (-t) = polarPoisson r t := fun t ↦ by
    simp [polarPoisson, Real.cos_neg]
  have hper : Function.Periodic (polarPoisson r) (2 * π) := fun t ↦ by
    simp [polarPoisson, Real.cos_add_two_pi]
  have h02pi : ∫ t in (0 : ℝ)..2 * π, polarPoisson r t = 2 * π := by
    have h1 : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, polarPoisson r t = 1 := by
      simpa [heven] using hone
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
    calc ∫ t in (0 : ℝ)..2 * π, polarPoisson r t
        = (2 * π) * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, polarPoisson r t) := by
          field_simp [h2pi_ne]
      _ = 2 * π := by rw [h1, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at hshift
  rw [hshift, h02pi]

private lemma integral_neg_mul_polarPoissonDeriv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ s in (-π)..π, (-s * polarPoissonDeriv r s) = 2 * π * (2 * r / (1 + r)) := by
  have hderiv : ∀ s ∈ uIcc (-π) π,
      HasDerivAt (fun x : ℝ ↦ x * polarPoisson r x)
        (polarPoisson r s + s * polarPoissonDeriv r s) s := fun s _ ↦ by
    have h := (hasDerivAt_id' s).fun_mul (hasDerivAt_polarPoisson hr0 hr1 s)
    simpa only [one_mul] using h
  have hP_cont : Continuous (polarPoisson r) :=
    continuous_const.div (by fun_prop) fun s ↦ (one_sub_two_mul_cos_add_sq_pos hr0 hr1 s).ne'
  have hP'_cont : Continuous (polarPoissonDeriv r) :=
    (by fun_prop : Continuous fun s : ℝ ↦ -(1 - r ^ 2) * (2 * r * Real.sin s)).div
      (by fun_prop) fun s ↦ pow_ne_zero 2 (one_sub_two_mul_cos_add_sq_pos hr0 hr1 s).ne'
  have hftc : ∫ s in (-π)..π, (polarPoisson r s + s * polarPoissonDeriv r s) =
      π * polarPoisson r π - (-π) * polarPoisson r (-π) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hP_cont.add (continuous_id.mul hP'_cont)).intervalIntegrable _ _)
  have hP_pi : polarPoisson r π = (1 - r) / (1 + r) := by
    dsimp only [polarPoisson]
    rw [Real.cos_pi]
    have h1r : 1 + r ≠ 0 := by linarith
    have hden : 1 - 2 * r * (-1) + r ^ 2 = (1 + r) ^ 2 := by ring
    rw [hden]
    field_simp [h1r]
    ring
  have hP_npi : polarPoisson r (-π) = (1 - r) / (1 + r) := by
    rw [show polarPoisson r (-π) = polarPoisson r π by simp [polarPoisson, Real.cos_neg], hP_pi]
  rw [hP_pi, hP_npi] at hftc
  have hadd : ∫ s in (-π)..π, (polarPoisson r s + s * polarPoissonDeriv r s) =
      (∫ s in (-π)..π, polarPoisson r s) + ∫ s in (-π)..π, s * polarPoissonDeriv r s :=
    intervalIntegral.integral_add (hP_cont.intervalIntegrable _ _)
      ((continuous_id.mul hP'_cont).intervalIntegrable _ _)
  rw [hadd, integral_polarPoisson_neg_pi_pi hr0 hr1] at hftc
  have hneg : ∫ s in (-π)..π, (-s * polarPoissonDeriv r s) =
      -(∫ s in (-π)..π, s * polarPoissonDeriv r s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hneg]
  have h1r : 1 + r ≠ 0 := by linarith
  have hval : 2 * π - (π * ((1 - r) / (1 + r)) - -π * ((1 - r) / (1 + r))) =
      2 * π * (2 * r / (1 + r)) := by
    field_simp [h1r]
    ring
  linarith

/-- At every angle `θ` where the Lipschitz boundary curve `Φ(t) = F(e^{it})` has derivative `v`,
the angular derivative `∂_θ (f (r e^{iθ}))` converges to `v` as `r → 1⁻`. -/
private lemma tendsto_deriv_angular_of_hasDerivAt {f F : ℂ → ℂ} {U : ℝ}
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ = 1)
    (hP : ∀ z ∈ ball (0 : ℂ) 1,
      f z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1)
    (hU0 : 0 ≤ U)
    (hF_lip : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, ‖F z - F w‖ ≤ U * ‖z - w‖)
    {θ : ℝ} {v : ℂ}
    (hΦ_deriv : HasDerivAt (fun t : ℝ ↦ F (Complex.exp ((t : ℂ) * I))) v θ) :
    Tendsto (fun r : ℝ ↦ deriv (fun α : ℝ ↦ f ((r : ℂ) * Complex.exp ((α : ℂ) * I))) θ)
      (𝓝[<] 1) (𝓝 v) := by
  let Φ : ℝ → ℂ := fun t ↦ F (Complex.exp ((t : ℂ) * I))
  have hΦ_cont : Continuous Φ :=
    hF_cont.comp_continuous (by fun_prop) fun t ↦ by
      rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  have hΦ_norm : ∀ t : ℝ, ‖Φ t‖ = 1 := fun t ↦
    hF_sph _ (by simp [Complex.norm_exp_ofReal_mul_I])
  have hΦ_lip : ∀ t₁ t₂ : ℝ, ‖Φ t₂ - Φ t₁‖ ≤ U * |t₂ - t₁| := fun t₁ t₂ ↦ by
    have h1 := hF_lip (Complex.exp ((t₂ : ℂ) * I))
      (by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I])
      (Complex.exp ((t₁ : ℂ) * I))
      (by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I])
    have h2 : ‖Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I)‖ ≤ |t₂ - t₁| := by
      rw [norm_exp_sub_exp_eq_two_mul_abs_sin]
      have hsin : |Real.sin ((t₂ - t₁) / 2)| ≤ |(t₂ - t₁) / 2| := Real.abs_sin_le_abs
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hU0)
  -- Formula for the angular derivative at any `r ∈ (0, 1)`.
  have hderiv_eq : ∀ {r : ℝ}, 0 < r → r < 1 →
      deriv (fun α : ℝ ↦ f ((r : ℂ) * Complex.exp ((α : ℂ) * I))) θ -
        (((2 * r / (1 + r) : ℝ) : ℂ) * v) =
      ((2 * π)⁻¹ : ℝ) •
        ∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * (Φ (θ - s) - Φ θ + (s : ℂ) * v) := by
    intro r hr0 hr1
    have hP_cont : Continuous (polarPoisson r) :=
      continuous_const.div (by fun_prop) fun s ↦ (one_sub_two_mul_cos_add_sq_pos hr0 hr1 s).ne'
    have hP'_cont : Continuous (polarPoissonDeriv r) :=
      (by fun_prop : Continuous fun s : ℝ ↦ -(1 - r ^ 2) * (2 * r * Real.sin s)).div
        (by fun_prop) fun s ↦ pow_ne_zero 2 (one_sub_two_mul_cos_add_sq_pos hr0 hr1 s).ne'
    -- Represent `α ↦ f(r e^{i α})` via `polarPoisson`.
    have hf_rep : ∀ α : ℝ, f ((r : ℂ) * Complex.exp ((α : ℂ) * I)) =
        ((2 * π)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..2 * π, ((polarPoisson r (α - t) : ℝ) : ℂ) * Φ t := by
      intro α
      have hz : (r : ℂ) * Complex.exp ((α : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr1
      rw [hP _ hz, Real.circleAverage_def]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hcm : circleMap (0 : ℂ) 1 t = Complex.exp ((t : ℂ) * I) := by simp [circleMap]
      rw [hcm, poissonKernel_eq_polarPoisson α t, Complex.real_smul]
    -- Differentiate under the integral sign at `α = θ`.
    set M_bound : ℝ := (1 - r ^ 2) * (2 * r) / (1 - r) ^ 4
    have hint_deriv : HasDerivAt
        (fun α : ℝ ↦ ∫ t in (0 : ℝ)..2 * π, ((polarPoisson r (α - t) : ℝ) : ℂ) * Φ t)
        (∫ t in (0 : ℝ)..2 * π, ((polarPoissonDeriv r (θ - t) : ℝ) : ℂ) * Φ t) θ := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun α t ↦ ((polarPoisson r (α - t) : ℝ) : ℂ) * Φ t)
        (F' := fun α t ↦ ((polarPoissonDeriv r (α - t) : ℝ) : ℂ) * Φ t)
        (s := Set.univ) (bound := fun _ ↦ M_bound) (x₀ := θ) (a := (0 : ℝ)) (b := 2 * π)
        Filter.univ_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
      · exact Eventually.of_forall fun α ↦
          ((Complex.continuous_ofReal.comp (hP_cont.comp (continuous_const.sub continuous_id))).mul
            hΦ_cont).aestronglyMeasurable
      · exact ((Complex.continuous_ofReal.comp
          (hP_cont.comp (continuous_const.sub continuous_id))).mul hΦ_cont).intervalIntegrable _ _
      · exact ((Complex.continuous_ofReal.comp
          (hP'_cont.comp (continuous_const.sub continuous_id))).mul hΦ_cont).aestronglyMeasurable
      · refine Eventually.of_forall fun t _ α _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hΦ_norm t, mul_one]
        dsimp only [polarPoissonDeriv, M_bound]
        have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
        have hden_ge : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos (α - t) + r ^ 2 := by
          rw [one_sub_two_mul_cos_add_sq_eq]
          have : 0 ≤ 4 * r * Real.sin ((α - t) / 2) ^ 2 := by positivity
          linarith
        have hden4 : (1 - r) ^ 4 ≤ (1 - 2 * r * Real.cos (α - t) + r ^ 2) ^ 2 := by
          have hsq : ((1 - r) ^ 2) ^ 2 ≤ (1 - 2 * r * Real.cos (α - t) + r ^ 2) ^ 2 := by
            gcongr
          calc (1 - r) ^ 4 = ((1 - r) ^ 2) ^ 2 := by ring
            _ ≤ (1 - 2 * r * Real.cos (α - t) + r ^ 2) ^ 2 := hsq
        rw [abs_div, abs_mul, abs_neg, abs_of_pos h1r2, abs_mul,
          abs_of_pos (by linarith : 0 < 2 * r),
          abs_of_pos (sq_pos_of_pos (one_sub_two_mul_cos_add_sq_pos hr0 hr1 (α - t)))]
        have hnum : (1 - r ^ 2) * (2 * r * |Real.sin (α - t)|) ≤ (1 - r ^ 2) * (2 * r) := by
          have hsin1 : |Real.sin (α - t)| ≤ 1 := Real.abs_sin_le_one _
          nlinarith [mul_pos h1r2 (show (0 : ℝ) < 2 * r by linarith)]
        exact div_le_div₀ (by positivity) hnum (pow_pos (sub_pos.mpr hr1) 4) hden4
      · refine Eventually.of_forall fun t _ α _ ↦ ?_
        have hsub : HasDerivAt (fun x : ℝ ↦ x - t) 1 α := (hasDerivAt_id' α).sub_const t
        have hP_d : HasDerivAt (fun x : ℝ ↦ polarPoisson r (x - t))
            (polarPoissonDeriv r (α - t)) α := by
          simpa only [Function.comp_def, mul_one] using
            (hasDerivAt_polarPoisson hr0 hr1 (α - t)).comp α hsub
        have hC_d : HasDerivAt (fun x : ℝ ↦ ((polarPoisson r (x - t) : ℝ) : ℂ))
            ((polarPoissonDeriv r (α - t) : ℝ) : ℂ) α :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt α hP_d
        simpa using hC_d.mul_const (Φ t)
    have hderiv_at : HasDerivAt (fun α : ℝ ↦ f ((r : ℂ) * Complex.exp ((α : ℂ) * I)))
        (((2 * π)⁻¹ : ℝ) •
          ∫ t in (0 : ℝ)..2 * π, ((polarPoissonDeriv r (θ - t) : ℝ) : ℂ) * Φ t) θ := by
      have h1 := hint_deriv.const_smul ((2 * π)⁻¹ : ℝ)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun α ↦ hf_rep α)
    rw [hderiv_at.deriv]
    -- Shift `[0, 2π]` to `[θ - π, θ + π]` and substitute `t = θ - s`.
    let g : ℝ → ℂ := fun t ↦ ((polarPoissonDeriv r (θ - t) : ℝ) : ℂ) * Φ t
    have hg_per : Function.Periodic g (2 * π) := fun t ↦ by
      have hsin : Real.sin (θ - (t + 2 * π)) = Real.sin (θ - t) := by
        rw [show θ - (t + 2 * π) = (θ - t) - 2 * π by ring, Real.sin_sub_two_pi]
      have hcos : Real.cos (θ - (t + 2 * π)) = Real.cos (θ - t) := by
        rw [show θ - (t + 2 * π) = (θ - t) - 2 * π by ring, Real.cos_sub_two_pi]
      have hexp : Complex.exp (((t + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((t : ℂ) * I) := by
        rw [ofReal_add, add_mul, Complex.exp_add, ofReal_mul, ofReal_ofNat,
          Complex.exp_two_pi_mul_I, mul_one]
      simp only [g, polarPoissonDeriv, Φ, hsin, hcos, hexp]
    have hshift : ∫ t in (0 : ℝ)..2 * π, g t =
        ∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * Φ (θ - s) := by
      have h1 := hg_per.intervalIntegral_add_eq (θ - π) 0
      rw [zero_add, show θ - π + 2 * π = θ + π by ring] at h1
      rw [← h1]
      have hsub := intervalIntegral.integral_comp_sub_left g θ (a := -π) (b := π)
      rw [sub_neg_eq_add] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [g]
      have : θ - (θ - s) = s := by ring
      rw [this]
    -- Subtract `Φ θ` (zero integral of `P'`) and `(2r / (1 + r)) * v` (using `∫ -s P'`).
    have hint_P' : ∫ s in (-π)..π, polarPoissonDeriv r s = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
        (fun s _ ↦ hasDerivAt_polarPoisson hr0 hr1 s) (hP'_cont.intervalIntegrable (-π) π)
      rw [hftc]
      simp [polarPoisson, Real.cos_neg]
    have hint_P'_C : ∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * Φ θ = 0 := by
      rw [intervalIntegral.integral_mul_const]
      have h1 : ∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) =
          ((∫ s in (-π)..π, polarPoissonDeriv r s : ℝ) : ℂ) :=
        Complex.ofRealCLM.intervalIntegral_comp_comm (hP'_cont.intervalIntegrable _ _)
      rw [h1, hint_P', ofReal_zero, zero_mul]
    have hint_sP'_C : ((2 * π)⁻¹ : ℝ) •
        ∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * ((s : ℂ) * v) =
        -(((2 * r / (1 + r) : ℝ) : ℂ) * v) := by
      have hcongr : ∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * ((s : ℂ) * v) =
          (∫ s in (-π)..π, (((s * polarPoissonDeriv r s : ℝ) : ℂ))) * v := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun s _ ↦ by push_cast; ring
      rw [hcongr]
      have hreal : ∫ s in (-π)..π, (((s * polarPoissonDeriv r s : ℝ) : ℂ)) =
          ((∫ s in (-π)..π, s * polarPoissonDeriv r s : ℝ) : ℂ) :=
        Complex.ofRealCLM.intervalIntegral_comp_comm
          ((continuous_id.mul hP'_cont).intervalIntegrable _ _)
      have hval : ∫ s in (-π)..π, s * polarPoissonDeriv r s = -(2 * π * (2 * r / (1 + r))) := by
        have h1 := integral_neg_mul_polarPoissonDeriv hr0 hr1
        have h2 : ∫ s in (-π)..π, (-s * polarPoissonDeriv r s) =
            -(∫ s in (-π)..π, s * polarPoissonDeriv r s) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ ↦ by ring
        linarith
      rw [hreal, hval, Complex.real_smul]
      have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
      push_cast
      field_simp [h2pi_ne]
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ ((polarPoissonDeriv r s : ℝ) : ℂ) * Φ (θ - s))
        volume (-π) π :=
      ((Complex.continuous_ofReal.comp hP'_cont).mul
        (hΦ_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ ((polarPoissonDeriv r s : ℝ) : ℂ) * Φ θ)
        volume (-π) π :=
      ((Complex.continuous_ofReal.comp hP'_cont).mul continuous_const).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun s : ℝ ↦ ((polarPoissonDeriv r s : ℝ) : ℂ) * ((s : ℂ) * v))
        volume (-π) π :=
      ((Complex.continuous_ofReal.comp hP'_cont).mul
        ((Complex.continuous_ofReal).mul continuous_const)).intervalIntegrable _ _
    have hcomb : ∫ s in (-π)..π,
          ((polarPoissonDeriv r s : ℝ) : ℂ) * (Φ (θ - s) - Φ θ + (s : ℂ) * v) =
        (∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * Φ (θ - s)) -
        (∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * Φ θ) +
        (∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * ((s : ℂ) * v)) := by
      have h1 : ∫ s in (-π)..π,
            (((polarPoissonDeriv r s : ℝ) : ℂ) * Φ (θ - s) -
              ((polarPoissonDeriv r s : ℝ) : ℂ) * Φ θ +
              ((polarPoissonDeriv r s : ℝ) : ℂ) * ((s : ℂ) * v)) =
          (∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * Φ (θ - s)) -
          (∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * Φ θ) +
          (∫ s in (-π)..π, ((polarPoissonDeriv r s : ℝ) : ℂ) * ((s : ℂ) * v)) := by
        rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
      rw [← h1]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    change (((2 * π)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..2 * π, g t) - _ = _
    rw [hshift, hcomb, hint_P'_C, sub_zero, smul_add, hint_sP'_C]
    abel
  -- Prove convergence to `v` via `Metric.tendsto_nhds`.
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose `δ ∈ (0, π)` from `HasDerivAt Φ v θ`.
  have hlittle := hΦ_deriv.isLittleO
  have hbound_ev := hlittle.bound (show (0 : ℝ) < ε / 3 by linarith)
  rw [Metric.eventually_nhds_iff] at hbound_ev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hbound_ev
  set δ : ℝ := min (δ₀ / 2) (π / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_lt_pi : δ < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hsmall : ∀ s : ℝ, |s| ≤ δ → ‖Φ (θ - s) - Φ θ + (s : ℂ) * v‖ ≤ (ε / 3) * |s| := by
    intro s hs
    have hdist : dist (θ - s) θ < δ₀ := by
      rw [Real.dist_eq, show θ - s - θ = -s by ring, abs_neg]
      exact lt_of_le_of_lt hs (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h := hδ₀ hdist
    have hsmul : (θ - s - θ) • v = -((s : ℂ) * v) := by
      rw [show θ - s - θ = -s by ring, Complex.real_smul]
      push_cast; ring
    rw [hsmul, sub_neg_eq_add, show θ - s - θ = -s by ring, Real.norm_eq_abs, abs_neg] at h
    exact h
  -- Note `sin (δ / 2) > 0`.
  have hsinδ_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  -- Tail term `T(r) = (U + ‖v‖) * (1 - r²) * π / (8 * r * sin(δ/2)^4)` tends to `0` as `r → 1⁻`.
  set T : ℝ → ℝ := fun r ↦ (U + ‖v‖) * ((1 - r ^ 2) * π / (8 * r * Real.sin (δ / 2) ^ 4))
  have hT_tend : Tendsto T (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt T 1 := by
      dsimp only [T]
      refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      positivity
    have hval : T 1 = 0 := by dsimp only [T]; simp
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- Scaling error `‖((2r / (1 + r)) - 1) * v‖` tends to `0` as `r → 1⁻`.
  have hscale_tend : Tendsto (fun r : ℝ ↦ ‖(((2 * r / (1 + r) : ℝ) : ℂ) * v) - v‖)
      (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ ‖(((2 * r / (1 + r) : ℝ) : ℂ) * v) - v‖) 1 := by
      refine ContinuousAt.norm ((ContinuousAt.mul ?_ continuousAt_const).sub continuousAt_const)
      exact Complex.continuous_ofReal.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    have hval : ‖(((2 * (1 : ℝ) / (1 + 1) : ℝ) : ℂ) * v) - v‖ = 0 := by norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    hT_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3)),
    hscale_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))]
    with r ⟨hr_half, hr1⟩ hTr hsr
  have hr0 : 0 < r := by linarith
  have hP'_cont : Continuous (polarPoissonDeriv r) :=
    (by fun_prop : Continuous fun s : ℝ ↦ -(1 - r ^ 2) * (2 * r * Real.sin s)).div
      (by fun_prop) fun s ↦ pow_ne_zero 2 (one_sub_two_mul_cos_add_sq_pos hr0 hr1 s).ne'
  -- Pointwise bound on `[-π, π]`: `|P'(s)| * ‖err(s)‖ ≤ (ε / 3) * (-s P'(s)) + T r`.
  have hpt : ∀ s ∈ Icc (-π) π,
      |polarPoissonDeriv r s| * ‖Φ (θ - s) - Φ θ + (s : ℂ) * v‖ ≤
        (ε / 3) * (-s * polarPoissonDeriv r s) + T r := by
    intro s hs
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hden_pos : 0 < 1 - 2 * r * Real.cos s + r ^ 2 :=
      one_sub_two_mul_cos_add_sq_pos hr0 hr1 s
    -- Key identity on `[-π, π]`: `|P'_r(s)| * |s| = -s * P'_r(s) ≥ 0`.
    have hs_sin_nn : 0 ≤ s * Real.sin s := by
      rcases le_or_gt 0 s with hs0 | hs0
      · exact mul_nonneg hs0 (Real.sin_nonneg_of_nonneg_of_le_pi hs0 hs.2)
      · have hsin_le : Real.sin s ≤ 0 := by
          have hpos : 0 ≤ Real.sin (-s) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hs.1])
          rw [Real.sin_neg] at hpos; linarith
        exact mul_nonneg_of_nonpos_of_nonpos hs0.le hsin_le
    have hprod_eq : |polarPoissonDeriv r s| * |s| = -s * polarPoissonDeriv r s := by
      dsimp only [polarPoissonDeriv]
      rw [abs_div, abs_mul, abs_neg, abs_of_pos h1r2, abs_mul, abs_of_pos (by linarith : 0 < 2 * r),
        abs_of_pos (sq_pos_of_pos hden_pos)]
      have habs : |Real.sin s| * |s| = s * Real.sin s := by
        rw [← abs_mul, mul_comm, abs_of_nonneg hs_sin_nn]
      calc (1 - r ^ 2) * (2 * r * |Real.sin s|) / (1 - 2 * r * Real.cos s + r ^ 2) ^ 2 * |s|
          = (1 - r ^ 2) * (2 * r * (|Real.sin s| * |s|)) /
              (1 - 2 * r * Real.cos s + r ^ 2) ^ 2 := by ring
        _ = (1 - r ^ 2) * (2 * r * (s * Real.sin s)) /
              (1 - 2 * r * Real.cos s + r ^ 2) ^ 2 := by rw [habs]
        _ = -s * (-(1 - r ^ 2) * (2 * r * Real.sin s) /
              (1 - 2 * r * Real.cos s + r ^ 2) ^ 2) := by ring
    have hK_nn : 0 ≤ -s * polarPoissonDeriv r s := by
      rw [← hprod_eq]; positivity
    have hT_nn : 0 ≤ T r := by dsimp only [T]; positivity
    by_cases hsd : |s| ≤ δ
    · have h1 := hsmall s hsd
      calc |polarPoissonDeriv r s| * ‖Φ (θ - s) - Φ θ + (s : ℂ) * v‖
          ≤ |polarPoissonDeriv r s| * ((ε / 3) * |s|) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (ε / 3) * (|polarPoissonDeriv r s| * |s|) := by ring
        _ = (ε / 3) * (-s * polarPoissonDeriv r s) := by rw [hprod_eq]
        _ ≤ (ε / 3) * (-s * polarPoissonDeriv r s) + T r := le_add_of_nonneg_right hT_nn
    · push Not at hsd
      have herr : ‖Φ (θ - s) - Φ θ + (s : ℂ) * v‖ ≤ (U + ‖v‖) * |s| := by
        have hlip := hΦ_lip θ (θ - s)
        rw [show θ - s - θ = -s by ring, abs_neg] at hlip
        calc ‖Φ (θ - s) - Φ θ + (s : ℂ) * v‖
            ≤ ‖Φ (θ - s) - Φ θ‖ + ‖(s : ℂ) * v‖ := norm_add_le _ _
          _ ≤ U * |s| + |s| * ‖v‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
          _ = (U + ‖v‖) * |s| := by ring
      -- Bound `-s * P'_r(s)` for `|s| ∈ (δ, π]` using `|sin(s/2)| ≥ sin(δ/2)`.
      have hsin_ge : Real.sin (δ / 2) ≤ |Real.sin (s / 2)| := by
        have habs_s : |s| ≤ π := abs_le.mpr hs
        have h1 : δ / 2 ≤ |s| / 2 := by linarith
        have h2 : |s| / 2 ≤ π / 2 := by linarith
        have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 h1
        have hsin_abs : Real.sin (|s| / 2) = |Real.sin (s / 2)| := by
          rcases le_or_gt 0 s with hs0 | hs0
          · rw [abs_of_nonneg hs0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
              (by linarith) (by linarith [hs.2]))]
          · rw [abs_of_neg hs0, neg_div, Real.sin_neg]
            have hneg : Real.sin (s / 2) ≤ 0 := by
              have hpos : 0 ≤ Real.sin (-s / 2) :=
                Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hs.1])
              rw [neg_div, Real.sin_neg] at hpos; linarith
            rw [abs_of_nonpos hneg]
        rwa [← hsin_abs]
      have hden_ge : 4 * r * Real.sin (δ / 2) ^ 2 ≤ 1 - 2 * r * Real.cos s + r ^ 2 := by
        rw [one_sub_two_mul_cos_add_sq_eq]
        have hsq : Real.sin (δ / 2) ^ 2 ≤ Real.sin (s / 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hsinδ_pos]; exact hsin_ge)
        nlinarith [sq_nonneg (1 - r)]
      have hK_le : -s * polarPoissonDeriv r s ≤
          (1 - r ^ 2) * π / (8 * r * Real.sin (δ / 2) ^ 4) := by
        rw [← hprod_eq]
        dsimp only [polarPoissonDeriv]
        rw [abs_div, abs_mul, abs_neg, abs_of_pos h1r2, abs_mul,
          abs_of_pos (by linarith : 0 < 2 * r),
          abs_of_pos (sq_pos_of_pos hden_pos)]
        have hnum_le : (1 - r ^ 2) * (2 * r * |Real.sin s|) * |s| ≤ (1 - r ^ 2) * (2 * r) * π := by
          have hsin1 : |Real.sin s| ≤ 1 := Real.abs_sin_le_one s
          have hs_pi : |s| ≤ π := abs_le.mpr hs
          have h1 : |Real.sin s| * |s| ≤ 1 * π :=
            mul_le_mul hsin1 hs_pi (abs_nonneg s) zero_le_one
          nlinarith [mul_pos h1r2 (show (0 : ℝ) < 2 * r by linarith)]
        have hden_sq : (4 * r * Real.sin (δ / 2) ^ 2) ^ 2 ≤
            (1 - 2 * r * Real.cos s + r ^ 2) ^ 2 := by gcongr
        calc (1 - r ^ 2) * (2 * r * |Real.sin s|) / (1 - 2 * r * Real.cos s + r ^ 2) ^ 2 * |s|
            = (1 - r ^ 2) * (2 * r * |Real.sin s|) * |s| /
                (1 - 2 * r * Real.cos s + r ^ 2) ^ 2 := by ring
          _ ≤ (1 - r ^ 2) * (2 * r) * π / (4 * r * Real.sin (δ / 2) ^ 2) ^ 2 :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_sq
          _ = (1 - r ^ 2) * π / (8 * r * Real.sin (δ / 2) ^ 4) := by
              have hr_ne : r ≠ 0 := hr0.ne'
              have hs_ne : Real.sin (δ / 2) ≠ 0 := hsinδ_pos.ne'
              field_simp [hr_ne, hs_ne]
              ring
      calc |polarPoissonDeriv r s| * ‖Φ (θ - s) - Φ θ + (s : ℂ) * v‖
          ≤ |polarPoissonDeriv r s| * ((U + ‖v‖) * |s|) :=
            mul_le_mul_of_nonneg_left herr (abs_nonneg _)
        _ = (U + ‖v‖) * (|polarPoissonDeriv r s| * |s|) := by ring
        _ = (U + ‖v‖) * (-s * polarPoissonDeriv r s) := by rw [hprod_eq]
        _ ≤ (U + ‖v‖) * ((1 - r ^ 2) * π / (8 * r * Real.sin (δ / 2) ^ 4)) :=
            mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = T r := rfl
        _ ≤ (ε / 3) * (-s * polarPoissonDeriv r s) + T r :=
            le_add_of_nonneg_left (mul_nonneg (by linarith) hK_nn)
  -- Integrate the pointwise bound over `[-π, π]`.
  have hmain_err :
      ‖deriv (fun α : ℝ ↦ f ((r : ℂ) * Complex.exp ((α : ℂ) * I))) θ -
        (((2 * r / (1 + r) : ℝ) : ℂ) * v)‖ ≤ ε / 3 + T r := by
    rw [hderiv_eq hr0 hr1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hcont_lhs : Continuous
        (fun s : ℝ ↦ |polarPoissonDeriv r s| * ‖Φ (θ - s) - Φ θ + (s : ℂ) * v‖) :=
      (hP'_cont.abs).mul
        ((((hΦ_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).add
          (Complex.continuous_ofReal.mul continuous_const)).norm)
    have hcont_rhs : Continuous (fun s : ℝ ↦ (ε / 3) * (-s * polarPoissonDeriv r s) + T r) :=
      (continuous_const.mul ((continuous_neg).mul hP'_cont)).add continuous_const
    have hint_le : ∫ s in (-π)..π, |polarPoissonDeriv r s| * ‖Φ (θ - s) - Φ θ + (s : ℂ) * v‖ ≤
        ∫ s in (-π)..π, ((ε / 3) * (-s * polarPoissonDeriv r s) + T r) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) hpt
    have heval_rhs : ∫ s in (-π)..π, ((ε / 3) * (-s * polarPoissonDeriv r s) + T r) =
        (ε / 3) * (2 * π * (2 * r / (1 + r))) + 2 * π * T r := by
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ (ε / 3) * (-s * polarPoissonDeriv r s))
          volume (-π) π :=
        (continuous_const.mul (continuous_neg.mul hP'_cont)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hint1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_neg_mul_polarPoissonDeriv hr0 hr1,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h2r_le1 : 2 * r / (1 + r) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    calc (2 * π)⁻¹ * ‖∫ s in (-π)..π,
            ((polarPoissonDeriv r s : ℝ) : ℂ) * (Φ (θ - s) - Φ θ + (s : ℂ) * v)‖
        ≤ (2 * π)⁻¹ * ∫ s in (-π)..π,
            ‖((polarPoissonDeriv r s : ℝ) : ℂ) * (Φ (θ - s) - Φ θ + (s : ℂ) * v)‖ :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos]))
            (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (2 * π)⁻¹ * ∫ s in (-π)..π,
            |polarPoissonDeriv r s| * ‖Φ (θ - s) - Φ θ + (s : ℂ) * v‖ := by
          congr 1
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (2 * π)⁻¹ * ((ε / 3) * (2 * π * (2 * r / (1 + r))) + 2 * π * T r) := by
          rw [← heval_rhs]
          exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (ε / 3) * (2 * r / (1 + r)) + T r := by
          have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
          field_simp [h2pi_ne]
      _ ≤ ε / 3 + T r := by nlinarith
  rw [dist_eq_norm]
  calc ‖deriv (fun α : ℝ ↦ f ((r : ℂ) * Complex.exp ((α : ℂ) * I))) θ - v‖
      = ‖(deriv (fun α : ℝ ↦ f ((r : ℂ) * Complex.exp ((α : ℂ) * I))) θ -
            (((2 * r / (1 + r) : ℝ) : ℂ) * v)) +
          ((((2 * r / (1 + r) : ℝ) : ℂ) * v) - v)‖ := by congr 1; ring
    _ ≤ ‖deriv (fun α : ℝ ↦ f ((r : ℂ) * Complex.exp ((α : ℂ) * I))) θ -
            (((2 * r / (1 + r) : ℝ) : ℂ) * v)‖ +
        ‖(((2 * r / (1 + r) : ℝ) : ℂ) * v) - v‖ := norm_add_le _ _
    _ < ε := by linarith

/-! ### Quantitative Partyka--Sakan lower boundary derivative bound -/

/-- At every angle `θ` where the boundary curve `t ↦ F (exp (i t))` has derivative `v`,
the sharp Partyka--Sakan lower bound holds:
`2^(5(1 - K²)/2) / (K² + K - 1)^K ≤ ‖v‖`. -/
private lemma lower_bound_of_hasDerivAt {K : ℝ} {f F : ℂ → ℂ} {U : ℝ}
    (hf : Complex.IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_bij : Set.BijOn F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hF_sph : Set.BijOn F (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1))
    (hP : ∀ z ∈ ball (0 : ℂ) 1,
      f z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1)
    (hU0 : 0 ≤ U)
    (hF_lip : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, ‖F z - F w‖ ≤ U * ‖z - w‖)
    {θ : ℝ} {v : ℂ}
    (hΦ_deriv : HasDerivAt (fun t : ℝ ↦ F (Complex.exp ((t : ℂ) * I))) v θ) :
    (2 : ℝ) ^ (5 * (1 - K ^ 2) / 2) / (K ^ 2 + K - 1) ^ K ≤ ‖v‖ := by
  have hK1 : 1 ≤ K := hf.1.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hpi : 0 < π := Real.pi_pos
  have hF_sph_norm : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ = 1 := fun ζ hζ ↦ by
    simpa [mem_sphere] using hF_sph.mapsTo hζ
  -- Step 1: relate radial derivative to angular derivative via `K`-quasiconformality.
  have hrad_le_ang : ∀ {t : ℝ}, 0 < t → t < 1 →
      ‖fderiv ℝ f ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) (Complex.exp ((θ : ℂ) * I))‖ ≤
        (K / t) * ‖deriv (fun α : ℝ ↦ f ((t : ℂ) * Complex.exp ((α : ℂ) * I))) θ‖ := by
    intro t ht0 ht1
    set z : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * I)
    have hz : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ht1
    have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hf.1.2.2.1 z hz).1.differentiableAt (by simp)).hasFDerivAt
    have hexp : HasDerivAt (fun α : ℝ ↦ (t : ℂ) * Complex.exp ((α : ℂ) * I))
        ((t : ℂ) * (Complex.exp ((θ : ℂ) * I) * I)) θ := by
      have h1 : HasDerivAt (fun α : ℝ ↦ (α : ℂ) * I) I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
      simpa [mul_assoc] using (h1.cexp.const_mul (t : ℂ))
    have hang_eq : deriv (fun α : ℝ ↦ f ((t : ℂ) * Complex.exp ((α : ℂ) * I))) θ =
        fderiv ℝ f z ((t : ℂ) * (Complex.exp ((θ : ℂ) * I) * I)) :=
      (hfd.comp_hasDerivAt θ hexp).deriv
    -- Lower bound on `‖Df(z)(w)‖ ≥ minDirectionalStretch f z * ‖w‖`.
    have hmin_bound : ∀ w : ℂ, Complex.minDirectionalStretch f z * ‖w‖ ≤ ‖fderiv ℝ f z w‖ := by
      intro w
      rw [Complex.minDirectionalStretch_apply,
        Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
      set a := Complex.planarWirtingerDeriv f z
      set b := Complex.planarWirtingerDerivBar f z
      have htri1 : ‖a * w‖ - ‖b * conj w‖ ≤ ‖a * w + b * conj w‖ := by
        have h := norm_sub_le (a * w + b * conj w) (b * conj w)
        rw [add_sub_cancel_right] at h
        linarith
      have htri2 : ‖b * conj w‖ - ‖a * w‖ ≤ ‖a * w + b * conj w‖ := by
        have h := norm_sub_le (a * w + b * conj w) (a * w)
        rw [add_sub_cancel_left] at h
        linarith
      rw [norm_mul, norm_mul, Complex.norm_conj] at htri1 htri2
      rcases le_total ‖b‖ ‖a‖ with hba | hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
        linarith
    have hw_norm : ‖(t : ℂ) * (Complex.exp ((θ : ℂ) * I) * I)‖ = t := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
    have hmin_le : Complex.minDirectionalStretch f z * t ≤
        ‖deriv (fun α : ℝ ↦ f ((t : ℂ) * Complex.exp ((α : ℂ) * I))) θ‖ := by
      have h1 := hmin_bound ((t : ℂ) * (Complex.exp ((θ : ℂ) * I) * I))
      rw [hw_norm, ← hang_eq] at h1
      exact h1
    have hmax_le : ‖fderiv ℝ f z (Complex.exp ((θ : ℂ) * I))‖ ≤
        Complex.maxDirectionalStretch f z := by
      rw [← Complex.norm_fderiv_eq_maxDirectionalStretch]
      simpa [Complex.norm_exp_ofReal_mul_I] using
        ContinuousLinearMap.le_opNorm (fderiv ℝ f z) (Complex.exp ((θ : ℂ) * I))
    have hqc : Complex.maxDirectionalStretch f z ≤ K * Complex.minDirectionalStretch f z :=
      hf.1.2.2.2 z hz
    have hmin_div : Complex.minDirectionalStretch f z ≤
        ‖deriv (fun α : ℝ ↦ f ((t : ℂ) * Complex.exp ((α : ℂ) * I))) θ‖ / t :=
      (le_div_iff₀ ht0).mpr hmin_le
    calc ‖fderiv ℝ f z (Complex.exp ((θ : ℂ) * I))‖
        ≤ K * Complex.minDirectionalStretch f z := hmax_le.trans hqc
      _ ≤ K * (‖deriv (fun α : ℝ ↦ f ((t : ℂ) * Complex.exp ((α : ℂ) * I))) θ‖ / t) :=
          mul_le_mul_of_nonneg_left hmin_div hK_pos.le
      _ = (K / t) * ‖deriv (fun α : ℝ ↦ f ((t : ℂ) * Complex.exp ((α : ℂ) * I))) θ‖ := by ring
  -- Step 2: prove `2^(5(1 - K)) / (2 K - 1) ≤ K * ‖v‖`.
  have hmain : (2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) ≤ K * ‖v‖ := by
    -- Suffices to prove `2^(5(1 - K)) / (2 K - 1) ≤ K * ‖v‖ + ε` for every `ε > 0`.
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hang_tend := tendsto_deriv_angular_of_hasDerivAt hF_cont hF_sph_norm hP hU0 hF_lip hΦ_deriv
    have hprod_tend : Tendsto
        (fun t : ℝ ↦ (K / t) * ‖deriv (fun α : ℝ ↦ f ((t : ℂ) * Complex.exp ((α : ℂ) * I))) θ‖)
        (𝓝[<] 1) (𝓝 (K * ‖v‖)) := by
      have hkt : Tendsto (fun t : ℝ ↦ K / t) (𝓝[<] 1) (𝓝 K) := by
        have h1 : Tendsto (fun t : ℝ ↦ K / t) (𝓝 (1 : ℝ)) (𝓝 (K / 1)) :=
          tendsto_const_nhds.div tendsto_id one_ne_zero
        simpa only [div_one] using h1.mono_left nhdsWithin_le_nhds
      exact hkt.mul hang_tend.norm
    have hev := hprod_tend.eventually (gt_mem_nhds (by linarith : K * ‖v‖ < K * ‖v‖ + ε))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη_pos, hη⟩ := hev
    set r₀ : ℝ := max (1 / 2) (1 - η / 2)
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr₀_lt1 : r₀ < 1 := max_lt (by norm_num) (by linarith)
    -- Upper bound `(1 - Re (conj (F(e^{iθ})) * f(r e^{iθ}))) / (1 - r) ≤ K * ‖v‖ + ε`.
    have hub_rad : ∀ {r : ℝ}, r₀ ≤ r → r < 1 →
        (1 - (conj (F (Complex.exp ((θ : ℂ) * I))) *
          f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re) / (1 - r) ≤ K * ‖v‖ + ε := by
      intro r hr0 hr1
      set u : ℂ := F (Complex.exp ((θ : ℂ) * I))
      have hu1 : ‖u‖ = 1 := hF_sph_norm _ (by simp [Complex.norm_exp_ofReal_mul_I])
      have hre_le : 1 - (conj u * f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re ≤
          ‖u - f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
        have h1 : (conj u * u).re = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]; simp
        have hdiff : 1 - (conj u * f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re =
            (conj u * (u - f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))).re := by
          rw [mul_sub, sub_re, h1]
        rw [hdiff]
        calc (conj u * (u - f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))).re
            ≤ ‖conj u * (u - f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))‖ := Complex.re_le_norm _
          _ = ‖u - f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
              rw [norm_mul, Complex.norm_conj, hu1, one_mul]
      -- MVT along the radial segment `[r, ρ]` and send `ρ → 1⁻`.
      have hseg : ∀ {ρ : ℝ}, r ≤ ρ → ρ < 1 →
          ‖f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * I)) - f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
            (K * ‖v‖ + ε) * (ρ - r) := by
        intro ρ hρ0 hρ1
        let γ : ℝ → ℂ := fun t ↦ f ((t : ℂ) * Complex.exp ((θ : ℂ) * I))
        have hγ_deriv : ∀ t ∈ Icc r ρ, HasDerivAt γ
            (fderiv ℝ f ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) (Complex.exp ((θ : ℂ) * I))) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hr₀_pos hr0) ht.1
          have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 hρ1
          have hmem : (t : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos ht_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact ht_lt1
          have hfd : HasFDerivAt f (fderiv ℝ f ((t : ℂ) * Complex.exp ((θ : ℂ) * I)))
              ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) :=
            ((hf.1.2.2.1 _ hmem).1.differentiableAt (by simp)).hasFDerivAt
          have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp ((θ : ℂ) * I))
              (Complex.exp ((θ : ℂ) * I)) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
              (Complex.exp ((θ : ℂ) * I))
          exact hfd.comp_hasDerivAt t hlin
        have hbound : ∀ t ∈ Icc r ρ, ‖deriv γ t‖ ≤ K * ‖v‖ + ε := by
          intro t ht
          rw [(hγ_deriv t ht).deriv]
          have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hr₀_pos hr0) ht.1
          have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 hρ1
          have hdist : dist t 1 < η := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt1)]
            have : 1 - η / 2 ≤ t := le_trans (le_max_right _ _) (le_trans hr0 ht.1)
            linarith
          exact (hrad_le_ang ht_pos ht_lt1).trans (hη hdist ht_lt1).le
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc r ρ)
          (fun t ht ↦ (hγ_deriv t ht).differentiableAt) hbound (convex_Icc r ρ)
          (left_mem_Icc.mpr hρ0) (right_mem_Icc.mpr hρ0)
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hρ0)] using hmvt
      -- Take `ρ → 1⁻` to get `‖u - f(r e^{iθ})‖ ≤ (K * ‖v‖ + ε) * (1 - r)`.
      have hrad_lim : ‖u - f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
          (K * ‖v‖ + ε) * (1 - r) := by
        let ρ : ℕ → ℝ := fun n ↦ 1 - (1 - r) / ((n : ℝ) + 2)
        have hρ_tend : Tendsto ρ atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 - r) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
              (tendsto_add_atTop_nat 1)).const_mul (1 - r)
            rw [mul_zero] at h1
            exact h1.congr fun n ↦ by
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
          simpa only [sub_zero] using tendsto_const_nhds.sub h0
        have hρ_mem : ∀ n : ℕ, r ≤ ρ n ∧ ρ n < 1 := fun n ↦ by
          dsimp only [ρ]
          have h1 : (1 - r) / ((n : ℝ) + 2) ≤ 1 - r :=
            div_le_self (sub_pos.mpr hr1).le (by linarith)
          have h2 : 0 < (1 - r) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hr1) (by positivity)
          exact ⟨by linarith, by linarith⟩
        have ht_pt : Tendsto (fun n : ℕ ↦ ((ρ n : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I))
            atTop (𝓝 (Complex.exp ((θ : ℂ) * I))) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hρ_tend).mul
            (tendsto_const_nhds (x := Complex.exp ((θ : ℂ) * I)))
        have ht_F : Tendsto (fun n : ℕ ↦ F (((ρ n : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)))
            atTop (𝓝 u) := by
          have hmem_cl : Complex.exp ((θ : ℂ) * I) ∈ closedBall (0 : ℂ) 1 := by
            rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
          refine (hF_cont.continuousWithinAt hmem_cl).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_pt
              (Eventually.of_forall fun n ↦ ?_))
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (lt_of_lt_of_le (lt_of_lt_of_le hr₀_pos hr0) (hρ_mem n).1),
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (hρ_mem n).2.le
        have ht_lhs : Tendsto
            (fun n : ℕ ↦ ‖F (((ρ n : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) -
              f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
            atTop (𝓝 ‖u - f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖) :=
          (ht_F.sub tendsto_const_nhds).norm
        have ht_rhs : Tendsto (fun n : ℕ ↦ (K * ‖v‖ + ε) * (ρ n - r))
            atTop (𝓝 ((K * ‖v‖ + ε) * (1 - r))) :=
          (hρ_tend.sub tendsto_const_nhds).const_mul _
        refine le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall fun n ↦ ?_)
        have hmem_b : ((ρ n : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (lt_of_lt_of_le (lt_of_lt_of_le hr₀_pos hr0) (hρ_mem n).1),
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (hρ_mem n).2
        dsimp only
        rw [hF_eq hmem_b]
        exact hseg (hρ_mem n).1 (hρ_mem n).2
      rw [div_le_iff₀ (sub_pos.mpr hr1)]
      exact hre_le.trans hrad_lim
    -- Step 2b: for any `δ ∈ (0, π)`, obtain the lower bound with factor `1 - (δ / π)^(2K - 1)`.
    have hlb_delta : ∀ {δ : ℝ}, 0 < δ → δ < π →
        (2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1)) ≤ K * ‖v‖ + ε := by
      intro δ hδ0 hδ_pi
      have hsinδ_pos : 0 < Real.sin (δ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      -- For `r ∈ [r₀, 1)`, bound the Poisson chord-square integral from below on `δ ≤ |s| ≤ π`.
      have hstep : ∀ {r : ℝ}, r₀ ≤ r → r < 1 →
          (1 + r) / 2 *
            (4 * Real.sin (δ / 2) ^ 2 / ((1 - r) ^ 2 + 4 * r * Real.sin (δ / 2) ^ 2)) *
            ((2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1))) ≤
            K * ‖v‖ + ε := by
        intro r hr0 hr1
        have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr0
        have hpois := one_sub_re_conj_mul_eq_poisson_chord_sq
          (hF_cont.mono sphere_subset_closedBall) hF_sph_norm hP hr_pos hr1 θ
        let g : ℝ → ℝ := fun s ↦
          ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
            ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2)
        have hg_cont : Continuous g := by
          have hden_pos : ∀ s : ℝ, 0 < (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := fun s ↦ by
            have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
            have h2 : 0 ≤ 4 * r * Real.sin (s / 2) ^ 2 := by positivity
            linarith
          have hexp : Continuous (fun s : ℝ ↦ Complex.exp (((θ + s : ℝ) : ℂ) * I)) := by fun_prop
          have hF_comp : Continuous (fun s : ℝ ↦ F (Complex.exp (((θ + s : ℝ) : ℂ) * I))) :=
            hF_cont.comp_continuous hexp fun s ↦ by
              rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
          exact (((hF_comp.sub continuous_const).norm).pow 2).div (by fun_prop) fun s ↦
            (hden_pos s).ne'
        have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ by
          dsimp only [g]
          have hden_pos : 0 < (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := by
            have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
            have h2 : 0 ≤ 4 * r * Real.sin (s / 2) ^ 2 := by positivity
            linarith
          exact div_nonneg (sq_nonneg _) hden_pos.le
        have hsplit : (∫ s in (-π)..(-δ), g s) + (∫ s in δ..π, g s) ≤ ∫ s in (-π)..π, g s := by
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (μ := volume) (-π) (-δ))
            (hg_cont.intervalIntegrable (μ := volume) (-δ) δ)
          have h2 := intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (μ := volume) (-π) δ)
            (hg_cont.intervalIntegrable (μ := volume) δ π)
          have hmid_nn : 0 ≤ ∫ s in (-δ)..δ, g s :=
            intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ hg_nn s
          linarith
        -- Pointwise lower bound for `δ ≤ |s| ≤ π`.
        set c_r : ℝ := 4 * Real.sin (δ / 2) ^ 2 / ((1 - r) ^ 2 + 4 * r * Real.sin (δ / 2) ^ 2)
        have hpt_lb : ∀ s : ℝ, δ ≤ |s| → |s| ≤ π →
            c_r * (2 : ℝ) ^ (5 * (1 - K)) * (|s| / π) ^ (2 * K - 2) ≤ g s := by
          intro s hsd hs_pi
          have hs_pos : 0 < |s| := lt_of_lt_of_le hδ0 hsd
          have hdiff : |(θ + s) - θ| = |s| := by simp
          have hdist := (boundary_chord_distortion_of_isQuasiconformalHarmonicOn_unitBall
            hf hf0 hF_cont hF_eq hF_bij hF_sph (by rwa [hdiff]) (by rwa [hdiff])).1
          rw [hdiff, norm_exp_sub_exp_eq_two_mul_abs_sin] at hdist
          simp only [add_sub_cancel_left] at hdist
          have hsq_num :
              (2 : ℝ) ^ (5 * (1 - K)) * (|s| / π) ^ (2 * K - 2) * (4 * Real.sin (s / 2) ^ 2) ≤
                ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 := by
            have h1 : ((2 : ℝ) ^ (5 * (1 - K) / 2) * (|s| / π) ^ (K - 1) *
                (2 * |Real.sin (s / 2)|)) ^ 2 ≤
                ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 := by
              gcongr
            have hlhs : ((2 : ℝ) ^ (5 * (1 - K) / 2) * (|s| / π) ^ (K - 1) *
                (2 * |Real.sin (s / 2)|)) ^ 2 =
                (2 : ℝ) ^ (5 * (1 - K)) * (|s| / π) ^ (2 * K - 2) *
                  (4 * Real.sin (s / 2) ^ 2) := by
              rw [mul_pow, mul_pow, mul_pow, sq_abs,
                ← Real.rpow_natCast ((2 : ℝ) ^ (5 * (1 - K) / 2)) 2,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_natCast ((|s| / π) ^ (K - 1)) 2,
                ← Real.rpow_mul (div_pos hs_pos hpi).le]
              have h1e : 5 * (1 - K) / 2 * ((2 : ℕ) : ℝ) = 5 * (1 - K) := by push_cast; ring
              have h2e : (K - 1) * ((2 : ℕ) : ℝ) = 2 * K - 2 := by push_cast; ring
              rw [h1e, h2e]; ring
            rwa [hlhs] at h1
          -- Monotonicity of `t ↦ t / ((1 - r)² + r t)` for `t ≥ 0`.
          have hsin_ge : Real.sin (δ / 2) ≤ |Real.sin (s / 2)| := by
            have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith) (by linarith : |s| / 2 ≤ π / 2) (by linarith : δ / 2 ≤ |s| / 2)
            have hsin_abs : Real.sin (|s| / 2) = |Real.sin (s / 2)| := by
              rcases le_or_gt 0 s with hs0 | hs0
              · rw [abs_of_nonneg hs0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
                  (by linarith) (by linarith [abs_of_nonneg hs0]))]
              · rw [abs_of_neg hs0, neg_div, Real.sin_neg]
                have hneg : Real.sin (s / 2) ≤ 0 := by
                  have hpos : 0 ≤ Real.sin (-s / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
                    (by linarith) (by linarith [abs_of_neg hs0])
                  rw [neg_div, Real.sin_neg] at hpos; linarith
                rw [abs_of_nonpos hneg]
            rwa [← hsin_abs]
          have hsin2_le : 4 * Real.sin (δ / 2) ^ 2 ≤ 4 * Real.sin (s / 2) ^ 2 := by
            have hsq : Real.sin (δ / 2) ^ 2 ≤ Real.sin (s / 2) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_pos hsinδ_pos]; exact hsin_ge)
            linarith
          have hfrac_le : c_r ≤ 4 * Real.sin (s / 2) ^ 2 /
              ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) := by
            dsimp only [c_r]
            have hd1 : 0 < (1 - r) ^ 2 + 4 * r * Real.sin (δ / 2) ^ 2 := by
              have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
              have h2 : 0 ≤ 4 * r * Real.sin (δ / 2) ^ 2 := by positivity
              linarith
            have hd2 : 0 < (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := by
              have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
              have h2 : 0 ≤ 4 * r * Real.sin (s / 2) ^ 2 := by positivity
              linarith
            rw [div_le_div_iff₀ hd1 hd2]
            nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
          have hden_pos : 0 < (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := by
            have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
            have h2 : 0 ≤ 4 * r * Real.sin (s / 2) ^ 2 := by positivity
            linarith
          calc c_r * (2 : ℝ) ^ (5 * (1 - K)) * (|s| / π) ^ (2 * K - 2)
              ≤ (4 * Real.sin (s / 2) ^ 2 / ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2)) *
                  ((2 : ℝ) ^ (5 * (1 - K)) * (|s| / π) ^ (2 * K - 2)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right hfrac_le (by positivity)
            _ = ((2 : ℝ) ^ (5 * (1 - K)) * (|s| / π) ^ (2 * K - 2) *
                  (4 * Real.sin (s / 2) ^ 2)) /
                ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) := by ring
            _ ≤ g s := div_le_div_of_nonneg_right hsq_num hden_pos.le
        -- Evaluate `∫_δ^π (s / π)^(2K - 2) ds = (π / (2K - 1)) * (1 - (δ / π)^(2K - 1))`.
        have heval_pos : ∫ s in δ..π, (s / π) ^ (2 * K - 2) =
            π / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1)) := by
          have hcomp := intervalIntegral.integral_comp_div (fun u : ℝ ↦ u ^ (2 * K - 2))
            (a := δ) (b := π) hpi.ne'
          rw [div_self hpi.ne', integral_rpow (Or.inl (by linarith)), Real.one_rpow] at hcomp
          have h21 : 2 * K - 2 + 1 = 2 * K - 1 := by ring
          rw [h21, smul_eq_mul] at hcomp
          rw [hcomp]
          ring
        have hcont_pow : ContinuousOn (fun s : ℝ ↦ c_r * (2 : ℝ) ^ (5 * (1 - K)) *
            (s / π) ^ (2 * K - 2)) (uIcc δ π) := by
          rw [uIcc_of_le hδ_pi.le]
          refine continuousOn_const.mul ?_
          exact (continuousOn_id.div_const π).rpow_const fun s hs ↦
            Or.inl (div_pos (lt_of_lt_of_le hδ0 hs.1) hpi).ne'
        have hright : c_r * (2 : ℝ) ^ (5 * (1 - K)) *
            (π / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1))) ≤ ∫ s in δ..π, g s := by
          rw [← heval_pos, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hδ_pi.le hcont_pow.intervalIntegrable
            (hg_cont.intervalIntegrable _ _) fun s hs ↦ ?_
          have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
          simpa [abs_of_pos hs_pos] using hpt_lb s (by rw [abs_of_pos hs_pos]; exact hs.1)
            (by rw [abs_of_pos hs_pos]; exact hs.2)
        have hleft : c_r * (2 : ℝ) ^ (5 * (1 - K)) *
            (π / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1))) ≤ ∫ s in (-π)..(-δ), g s := by
          have hneg := intervalIntegral.integral_comp_neg (fun s ↦ g (-s)) (a := -π) (b := -δ)
          simp only [neg_neg] at hneg
          rw [hneg, ← heval_pos, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hδ_pi.le hcont_pow.intervalIntegrable
            ((hg_cont.comp continuous_neg).intervalIntegrable _ _) fun s hs ↦ ?_
          have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
          have hns : |-s| = s := by rw [abs_neg, abs_of_pos hs_pos]
          simpa [hns] using hpt_lb (-s) (by rw [hns]; exact hs.1) (by rw [hns]; exact hs.2)
        have hint_lb : 2 * (c_r * (2 : ℝ) ^ (5 * (1 - K)) *
            (π / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1)))) ≤ ∫ s in (-π)..π, g s := by
          linarith
        have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
        have hdiv_eq : (1 - (conj (F (Complex.exp ((θ : ℂ) * I))) *
              f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re) / (1 - r) =
            (1 + r) / (4 * π) * ∫ s in (-π)..π, g s := by
          rw [hpois]
          change ((1 - r ^ 2) / (4 * π) * ∫ s in (-π)..π, g s) / (1 - r) =
            (1 + r) / (4 * π) * ∫ s in (-π)..π, g s
          have h1r_ne : 1 - r ≠ 0 := h1r_pos.ne'
          have hpi_ne : (4 * π : ℝ) ≠ 0 := by positivity
          field_simp [h1r_ne, hpi_ne]
          ring
        have hbound_val := hub_rad hr0 hr1
        rw [hdiv_eq] at hbound_val
        have hfac_eq : (1 + r) / (4 * π) *
            (2 * (c_r * (2 : ℝ) ^ (5 * (1 - K)) *
              (π / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1))))) =
            (1 + r) / 2 * c_r *
              ((2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1))) := by
          have hpi_ne : π ≠ 0 := hpi.ne'
          field_simp [hpi_ne]
          ring
        calc (1 + r) / 2 * c_r *
              ((2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1)))
            = (1 + r) / (4 * π) * (2 * (c_r * (2 : ℝ) ^ (5 * (1 - K)) *
                (π / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1))))) := hfac_eq.symm
          _ ≤ (1 + r) / (4 * π) * ∫ s in (-π)..π, g s :=
              mul_le_mul_of_nonneg_left hint_lb (by positivity)
          _ ≤ K * ‖v‖ + ε := hbound_val
      -- Send `r → 1⁻` in `hstep`.
      let rseq : ℕ → ℝ := fun n ↦ 1 - (1 - r₀) / ((n : ℝ) + 2)
      have hr_tend : Tendsto rseq atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 - r₀) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (tendsto_add_atTop_nat 1)).const_mul (1 - r₀)
          rw [mul_zero] at h1
          exact h1.congr fun n ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      have hlhs_tend : Tendsto
          (fun n : ℕ ↦ (1 + rseq n) / 2 *
            (4 * Real.sin (δ / 2) ^ 2 /
              ((1 - rseq n) ^ 2 + 4 * rseq n * Real.sin (δ / 2) ^ 2)) *
            ((2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1))))
          atTop
          (𝓝 ((2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1)))) := by
        have hcont : ContinuousAt
            (fun r : ℝ ↦ (1 + r) / 2 *
              (4 * Real.sin (δ / 2) ^ 2 / ((1 - r) ^ 2 + 4 * r * Real.sin (δ / 2) ^ 2)) *
              ((2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1)))) 1 := by
          refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop)
            (ContinuousAt.div continuousAt_const (by fun_prop) ?_)) continuousAt_const
          have h1 : (1 - (1 : ℝ)) ^ 2 + 4 * 1 * Real.sin (δ / 2) ^ 2 =
              4 * Real.sin (δ / 2) ^ 2 := by ring
          rw [h1]; positivity
        have hval : (1 + (1 : ℝ)) / 2 *
            (4 * Real.sin (δ / 2) ^ 2 / ((1 - 1) ^ 2 + 4 * 1 * Real.sin (δ / 2) ^ 2)) *
            ((2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1))) =
            (2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δ / π) ^ (2 * K - 1)) := by
          have hs_ne : 4 * Real.sin (δ / 2) ^ 2 ≠ 0 := by positivity
          have h1 : (1 - (1 : ℝ)) ^ 2 + 4 * 1 * Real.sin (δ / 2) ^ 2 =
              4 * Real.sin (δ / 2) ^ 2 := by ring
          rw [h1, div_self hs_ne]; norm_num
        have hcomp := hcont.tendsto.comp hr_tend
        rw [hval] at hcomp
        exact hcomp
      refine le_of_tendsto hlhs_tend (Eventually.of_forall fun n ↦ ?_)
      have h1 : r₀ ≤ rseq n := by
        dsimp only [rseq]
        have : (1 - r₀) / ((n : ℝ) + 2) ≤ 1 - r₀ :=
          div_le_self (sub_pos.mpr hr₀_lt1).le (by linarith)
        linarith
      have h2 : rseq n < 1 := by
        dsimp only [rseq]
        have : 0 < (1 - r₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hr₀_lt1) (by positivity)
        linarith
      exact hstep h1 h2
    -- Send `δ → 0⁺` in `hlb_delta`.
    let δseq : ℕ → ℝ := fun n ↦ π / ((n : ℝ) + 2)
    have hδ_tend : Tendsto (fun n : ℕ ↦ (δseq n / π) ^ (2 * K - 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ δseq n / π) atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        exact h1.congr fun n ↦ by
          dsimp only [δseq, Function.comp_apply]
          have hpi_ne : π ≠ 0 := hpi.ne'
          push_cast
          field_simp [hpi_ne]
          ring
      have hrp := (Real.continuous_rpow_const
        (by linarith : (0 : ℝ) ≤ 2 * K - 1)).continuousAt.tendsto.comp h0
      simpa [Function.comp_def, Real.zero_rpow (show (2 * K - 1 : ℝ) ≠ 0 by linarith)] using hrp
    have hlim : Tendsto
        (fun n : ℕ ↦ (2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) * (1 - (δseq n / π) ^ (2 * K - 1)))
        atTop (𝓝 ((2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1))) := by
      simpa only [sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_tend).const_mul
          ((2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1))
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hδ0 : 0 < δseq n := by dsimp only [δseq]; positivity
    have hδ_pi : δseq n < π := by
      dsimp only [δseq]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hpi]
    exact hlb_delta hδ0 hδ_pi
  -- Step 3: divide by `K` and compare constants via `lower_bound_const_le`.
  have hdiv : (2 : ℝ) ^ (5 * (1 - K)) / (K * (2 * K - 1)) ≤ ‖v‖ := by
    have h1 : (2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) / K ≤ ‖v‖ := by
      rw [div_le_iff₀ hK_pos]
      linarith [hmain]
    calc (2 : ℝ) ^ (5 * (1 - K)) / (K * (2 * K - 1))
        = (2 : ℝ) ^ (5 * (1 - K)) / (2 * K - 1) / K := by rw [div_div, mul_comm (2 * K - 1) K]
      _ ≤ ‖v‖ := h1
  exact (lower_bound_const_le hK1).trans hdiv

/-! ### Main Partyka--Sakan--Kalaj boundary bi-Lipschitz theorem -/

/-- **Partyka--Sakan (2007) and Kalaj (2008) boundary bi-Lipschitz theorem** under standard Lean
axioms: every $K$-quasiconformal harmonic self-mapping `f` of `Metric.ball 0 1` fixing `0` extends
continuously to a boundary homeomorphism `F` on `Metric.closedBall 0 1` recovering `f` via the
Poisson integral, such that `t ↦ F (circleMap 0 1 t)` is absolutely continuous on `[0, 2π]` with
almost-everywhere derivative `Φ'` satisfying the sharp Partyka--Sakan bounds on `(0, 2π]`. -/
theorem exists_partykaSakan_boundary_biLipschitz
    {K : ℝ} {f : ℂ → ℂ}
    (hf : Complex.IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) :
    ∃ (F : ℂ → ℂ) (Φ' : ℝ → ℂ),
      ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      Set.EqOn F f (ball (0 : ℂ) 1) ∧
      (∃ e : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1,
        ∀ ζ : sphere (0 : ℂ) 1, (e ζ : ℂ) = F ζ.val) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        f z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1) ∧
      AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (circleMap 0 1 t)) 0 (2 * π) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        HasDerivAt (fun s : ℝ ↦ F (circleMap 0 1 s)) (Φ' t) t) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        (2 : ℝ) ^ (5 * (1 - K ^ 2) / 2) / (K ^ 2 + K - 1) ^ K ≤ ‖Φ' t‖ ∧
        ‖Φ' t‖ ≤ K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - K⁻¹) / 2)) := by
  have hK1 : 1 ≤ K := hf.1.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  obtain ⟨F, G, e, hFc, _, hFeq, _, hFmaps, hGmaps, hGF, hFG, he, _⟩ :=
    exists_boundaryHomeomorph_of_isQuasiconformalHarmonicOn_unitBall hf
  have hF_bij : Set.BijOn F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
    ⟨hFmaps, fun x hx y hy hxy ↦ by rw [← hGF x hx, ← hGF y hy, hxy],
      fun y hy ↦ ⟨G y, hGmaps hy, hFG y hy⟩⟩
  have hF_sph : Set.BijOn F (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
    refine ⟨fun ζ hζ ↦ by rw [← he ⟨ζ, hζ⟩]; exact (e ⟨ζ, hζ⟩).property,
      fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
    · have h1 : (e ⟨x, hx⟩ : ℂ) = (e ⟨y, hy⟩ : ℂ) := by rw [he, he, hxy]
      have h2 : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext h1
      exact congrArg Subtype.val (e.injective h2)
    · refine ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← he (e.symm ⟨y, hy⟩), e.apply_symm_apply]
  -- Poisson representation on `ball 0 1`.
  have hP : ∀ z ∈ ball (0 : ℂ) 1,
      f z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1 :=
    fun z hz ↦ circleAverage_poissonKernel_smul_eq_of_harmonicOnNhd hf.1.2.2.1 hFc hFeq hz
  -- Sharp upper bound `U := K^(3K) * 2^(5(K - K⁻¹)/2)` on `‖fderiv ℝ f z‖` and Lipschitz `F`.
  set U : ℝ := K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - K⁻¹) / 2)
  have hU0 : 0 ≤ U := by positivity
  have hDf_le : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ≤ U := fun z hz ↦
    norm_fderiv_le_partykaSakanUpperBound hf hf0 hFc hFeq hF_bij hF_sph hz
  have hF_lip : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
      ‖F z - F w‖ ≤ U * ‖z - w‖ := fun z hz w hw ↦
    norm_sub_le_mul_of_norm_fderiv_le_on_ball hf.1.2.2.1 hFc hFeq hDf_le hz hw
  -- Boundary curve `Φ t = F (circleMap 0 1 t)` is `U`-Lipschitz on `ℝ`.
  let Φ : ℝ → ℂ := fun t ↦ F (circleMap 0 1 t)
  have hΦ_eq_exp : Φ = fun t : ℝ ↦ F (Complex.exp ((t : ℂ) * I)) := by
    ext t; simp [Φ, circleMap]
  have hΦ_lip : LipschitzWith U.toNNReal Φ := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [Real.coe_toNNReal U hU0, dist_eq_norm, Real.dist_eq, hΦ_eq_exp]
    have h1 := hF_lip (Complex.exp ((t₁ : ℂ) * I))
      (by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I])
      (Complex.exp ((t₂ : ℂ) * I))
      (by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I])
    have h2 : ‖Complex.exp ((t₁ : ℂ) * I) - Complex.exp ((t₂ : ℂ) * I)‖ ≤ |t₁ - t₂| := by
      rw [norm_exp_sub_exp_eq_two_mul_abs_sin]
      have hsin : |Real.sin ((t₁ - t₂) / 2)| ≤ |(t₁ - t₂) / 2| := Real.abs_sin_le_abs
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hU0)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 (2 * π) :=
    hΦ_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  -- Rademacher's theorem gives a.e. differentiability of `Φ` on `ℝ`, hence on `Ioc 0 (2π)`.
  have hae_diff : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)), DifferentiableAt ℝ Φ t :=
    ae_restrict_of_ae hΦ_lip.ae_differentiableAt
  refine ⟨F, deriv Φ, hFc, hFeq, ⟨e, he⟩, hP, hΦ_ac, ?_, ?_⟩
  · filter_upwards [hae_diff] with t ht
    exact ht.hasDerivAt
  · filter_upwards [hae_diff] with t ht
    have hd : HasDerivAt (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))) (deriv Φ t) t := by
      simpa only [hΦ_eq_exp] using ht.hasDerivAt
    have hlb : (2 : ℝ) ^ (5 * (1 - K ^ 2) / 2) / (K ^ 2 + K - 1) ^ K ≤ ‖deriv Φ t‖ :=
      lower_bound_of_hasDerivAt hf hf0 hFc hFeq hF_bij hF_sph hP hU0 hF_lip hd
    have hub : ‖deriv Φ t‖ ≤ U := by
      have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp ht.hasDerivAt).norm
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hne : h ≠ 0 := mem_compl_singleton_iff.mp hh
      rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
      have hdist := hΦ_lip.dist_le_mul (t + h) t
      rw [Real.coe_toNNReal U hU0, dist_eq_norm, Real.dist_eq, add_sub_cancel_left] at hdist
      simpa [mul_comm] using hdist
    exact ⟨hlb, hub⟩

end PaperLib

end

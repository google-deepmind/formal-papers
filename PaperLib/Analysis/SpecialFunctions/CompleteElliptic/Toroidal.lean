/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.CompleteElliptic.Basic
public import PaperLib.Analysis.SpecialFunctions.ToroidalLegendre.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Cohl–Tohline Evaluations and Zero-Mode Monotonicity of Toroidal Legendre Functions

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module connects the
half-integer toroidal Legendre functions $\mathfrak{Q}_{n - 1/2}(\chi)$
(`PaperLib.Analysis.SpecialFunctions.legendreQHalf`) on $(1, \infty)$ to the complete elliptic
integrals $K$ and $E$ (`Real.completeEllipticK` and `Real.completeEllipticE`), establishing the
exact Cohl–Tohline initial values at $n = 0, 1$, the elliptic formula for the derivative of
$\mathfrak{Q}_{-1/2}$, and strict monotonicity of $\mathfrak{Q}_{-1/2}$ on $(1, \infty)$.

The general three-term recurrence, exact first derivative, and $C^\infty$-smoothness of
$\mathfrak{Q}_{n - 1/2}$ on $(1, \infty)$ are re-exported from
`PaperLib.Analysis.SpecialFunctions.ToroidalLegendre.Basic`.

## Main results

* `PaperLib.Analysis.SpecialFunctions.legendreQHalf_zero_eq_mul_completeEllipticK`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_one_eq_mul_completeElliptic`: Cohl–Tohline
  initial values for $\mathfrak{Q}_{-1/2}(\chi)$ and $\mathfrak{Q}_{1/2}(\chi)$ at $\chi > 1$ in
  terms of $K(\mu)$ and $E(\mu)$ with $\mu = \sqrt{2 / (1 + \chi)}$.
* `PaperLib.Analysis.SpecialFunctions.deriv_legendreQHalf_zero_eq`,
  `PaperLib.Analysis.SpecialFunctions.deriv_legendreQHalf_zero_neg`: explicit elliptic derivative
  $\mathfrak{Q}'_{-1/2}(\chi) = -\frac{\mu E(\mu)}{2(\chi - 1)}$ and strict negativity on
  $(1, \infty)$.
* `PaperLib.Analysis.SpecialFunctions.strictAntiOn_legendreQHalf_zero`: strict anti-monotonicity
  of $\mathfrak{Q}_{-1/2}$ on $(1, \infty)$.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge Univ. Press, 1999,
  doi:10.1017/cbo9781107325937.
* P. F. Byrd and M. D. Friedman, *Handbook of Elliptic Integrals for Engineers and Scientists*,
  Springer, 1971, doi:10.1007/978-3-642-65138-0.
* B. C. Carlson, *Numerical computation of real or complex elliptic integrals*, Numer. Algorithms
  **10** (1995), no. 1, 13–26, doi:10.1007/bf02198293.
* H. S. Cohl and J. E. Tohline, *A Compact Cylindrical Green's Function Expansion for the Solution
  of Potential Problems*, Astrophys. J. **527** (1999), no. 1, 86–101, doi:10.1086/308062.
* Michael J. Carley, *A Fast Multipole Method for axisymmetric domains*, arXiv:2301.01179 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.Analysis.SpecialFunctions

/-! ### Cohl–Tohline initial values for `n = 0` and `n = 1` -/

private lemma sub_cos_pos {χ : ℝ} (hχ : 1 < χ) (θ : ℝ) : 0 < χ - Real.cos θ := by
  linarith [Real.cos_le_one θ]

private lemma mu_bounds {χ : ℝ} (hχ : 1 < χ) :
    0 < Real.sqrt (2 / (1 + χ)) ∧ Real.sqrt (2 / (1 + χ)) < 1 ∧
      |Real.sqrt (2 / (1 + χ))| < 1 := by
  have h1 : 0 < 1 + χ := by linarith
  have h2 : 0 < 2 / (1 + χ) := by positivity
  have hlt : 2 / (1 + χ) < 1 := (div_lt_one h1).mpr (by linarith)
  have hpos : 0 < Real.sqrt (2 / (1 + χ)) := Real.sqrt_pos.mpr h2
  have hlt1 : Real.sqrt (2 / (1 + χ)) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt)
  exact ⟨hpos, hlt1, abs_lt.mpr ⟨by linarith, hlt1⟩⟩

private lemma legendreQHalf_eq_mu_mul_integral (n : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    legendreQHalf n χ =
      Real.sqrt (2 / (1 + χ)) *
        ∫ α in (0 : ℝ)..(Real.pi / 2),
          Real.cos ((n : ℝ) * (Real.pi - 2 * α)) /
            Real.sqrt (1 - (Real.sqrt (2 / (1 + χ))) ^ 2 * Real.sin α ^ 2) := by
  let f : ℝ → ℝ := fun θ ↦ Real.cos ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ))
  have hf_cont : Continuous f :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
      (Real.sqrt_pos.mpr (by linarith [sub_cos_pos hχ θ])).ne'
  have heven : ∀ θ : ℝ, f (-θ) = f θ := fun θ ↦ by
    simp [f, mul_neg, Real.cos_neg]
  have hneg : (∫ θ in (-Real.pi)..0, f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) f
    simpa [heven] using hcomp.symm
  have hsplit : legendreQHalf n χ = 2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    rw [legendreQHalf_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-Real.pi) 0) (hf_cont.intervalIntegrable 0 Real.pi),
      hneg, two_mul]
  have hsub := intervalIntegral.integral_comp_sub_mul
    (a := (0 : ℝ)) (b := Real.pi / 2) f (by norm_num : (2 : ℝ) ≠ 0) Real.pi
  have hlim : Real.pi - 2 * (Real.pi / 2) = 0 := by ring
  have hlim0 : Real.pi - 2 * (0 : ℝ) = Real.pi := by ring
  rw [hlim, hlim0, smul_eq_mul] at hsub
  have h4 : legendreQHalf n χ = 4 * ∫ α in (0 : ℝ)..(Real.pi / 2), f (Real.pi - 2 * α) := by
    rw [hsplit]
    have h2 : (∫ θ in (0 : ℝ)..Real.pi, f θ) =
        2 * ∫ α in (0 : ℝ)..(Real.pi / 2), f (Real.pi - 2 * α) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    rw [h2]; ring
  rw [h4, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1 with α
  obtain ⟨hμ_pos, _, hμ_abs⟩ := mu_bounds hχ
  set μ := Real.sqrt (2 / (1 + χ))
  have hμ_sq : μ ^ 2 = 2 / (1 + χ) := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (Real.pi - 2 * α) = 2 * Real.sin α ^ 2 - 1 := by
    rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_sq']; ring
  have h1s : 0 < 1 - μ ^ 2 * Real.sin α ^ 2 := by
    have ⟨hmu1, hmu2⟩ := abs_lt.mp hμ_abs
    have hsq : μ ^ 2 < 1 := by nlinarith
    nlinarith [Real.sin_sq_le_one α, sq_nonneg (Real.sin α)]
  have h8 : 8 * (χ - Real.cos (Real.pi - 2 * α)) =
      (4 / μ) ^ 2 * (1 - μ ^ 2 * Real.sin α ^ 2) := by
    have h1χ : 1 + χ ≠ 0 := by linarith
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    rw [hcos, div_pow]
    field_simp
    rw [hμ_sq]
    field_simp
    ring
  have hsqrt : Real.sqrt (8 * (χ - Real.cos (Real.pi - 2 * α))) =
      (4 / μ) * Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2) := by
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  dsimp [f]
  rw [hsqrt]
  have hs_ne : Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1s).ne'
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  field_simp

/-- Cohl–Tohline evaluation of the zero-mode toroidal Legendre function:
$$\mathfrak{Q}_{-1/2}(\chi) = \sqrt{\frac{2}{1 + \chi}}\,K\!\left(\sqrt{\frac{2}{1 + \chi}}\right)$$
for every $\chi > 1$. -/
theorem legendreQHalf_zero_eq_mul_completeEllipticK {χ : ℝ} (hχ : 1 < χ) :
    legendreQHalf 0 χ =
      Real.sqrt (2 / (1 + χ)) * Real.completeEllipticK (Real.sqrt (2 / (1 + χ))) := by
  rw [legendreQHalf_eq_mu_mul_integral 0 hχ, Real.completeEllipticK_def]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, one_div]

/-- Cohl–Tohline evaluation of the first-mode toroidal Legendre function:
$$\mathfrak{Q}_{1/2}(\chi) =
  \chi \sqrt{\frac{2}{1 + \chi}}\,K\!\left(\sqrt{\frac{2}{1 + \chi}}\right) -
  (1 + \chi)\sqrt{\frac{2}{1 + \chi}}\,E\!\left(\sqrt{\frac{2}{1 + \chi}}\right)$$
for every $\chi > 1$. -/
theorem legendreQHalf_one_eq_mul_completeElliptic {χ : ℝ} (hχ : 1 < χ) :
    legendreQHalf 1 χ =
      χ * Real.sqrt (2 / (1 + χ)) * Real.completeEllipticK (Real.sqrt (2 / (1 + χ))) -
        (1 + χ) * Real.sqrt (2 / (1 + χ)) * Real.completeEllipticE (Real.sqrt (2 / (1 + χ))) := by
  obtain ⟨_, _, hμ_abs⟩ := mu_bounds hχ
  set μ := Real.sqrt (2 / (1 + χ))
  have hμ_sq : μ ^ 2 = 2 / (1 + χ) := Real.sq_sqrt (by positivity)
  have h1χ : 1 + χ ≠ 0 := by linarith
  have h_integrand : ∀ α : ℝ,
      Real.cos ((1 : ℤ) * (Real.pi - 2 * α)) / Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2) =
        χ * (Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2))⁻¹ -
          (1 + χ) * Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2) := by
    intro α
    have h1s : 0 < 1 - μ ^ 2 * Real.sin α ^ 2 := by
      have ⟨hmu1, hmu2⟩ := abs_lt.mp hμ_abs
      have hsq : μ ^ 2 < 1 := by nlinarith
      nlinarith [Real.sin_sq_le_one α, sq_nonneg (Real.sin α)]
    have hs_pos : 0 < Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2) := Real.sqrt_pos.mpr h1s
    have hcos : Real.cos ((1 : ℤ) * (Real.pi - 2 * α)) = 2 * Real.sin α ^ 2 - 1 := by
      rw [Int.cast_one, one_mul, Real.cos_pi_sub, Real.cos_two_mul, Real.cos_sq']; ring
    have hnum : 2 * Real.sin α ^ 2 - 1 = χ - (1 + χ) * (1 - μ ^ 2 * Real.sin α ^ 2) := by
      have hmul : (1 + χ) * μ ^ 2 = 2 := by rw [hμ_sq]; field_simp
      rw [← hmul]
      ring
    rw [hcos, hnum, eq_comm]
    have hsq : Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2) ^ 2 = 1 - μ ^ 2 * Real.sin α ^ 2 :=
      Real.sq_sqrt h1s.le
    have hs_ne : Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2) ≠ 0 := hs_pos.ne'
    field_simp
    rw [hsq]
  have hc1 : Continuous fun α : ℝ ↦ χ * (Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2))⁻¹ :=
    continuous_const.mul ((Continuous.sqrt (by fun_prop)).inv₀ fun α ↦ by
      have ⟨hmu1, hmu2⟩ := abs_lt.mp hμ_abs
      have hsq : μ ^ 2 < 1 := by nlinarith
      exact (Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one α, sq_nonneg (Real.sin α)])).ne')
  have hc2 : Continuous fun α : ℝ ↦ (1 + χ) * Real.sqrt (1 - μ ^ 2 * Real.sin α ^ 2) :=
    continuous_const.mul (Continuous.sqrt (by fun_prop))
  rw [legendreQHalf_eq_mu_mul_integral 1 hχ,
    intervalIntegral.integral_congr (fun α _ ↦ h_integrand α),
    intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← Real.completeEllipticK_def, ← Real.completeEllipticE_def]
  ring

/-! ### Zero-mode derivative and strict anti-monotonicity on `(1, ∞)` -/

/-- Exact elliptic expression for the derivative of $\mathfrak{Q}_{-1/2}$ on $(1, \infty)$:
$$\frac{\mathrm{d}}{\mathrm{d}\chi}\mathfrak{Q}_{-1/2}(\chi) =
  -\frac{\sqrt{2 / (1 + \chi)}\,E\!\left(\sqrt{2 / (1 + \chi)}\right)}{2(\chi - 1)}.$$ -/
theorem deriv_legendreQHalf_zero_eq {χ : ℝ} (hχ : 1 < χ) :
    deriv (legendreQHalf 0) χ =
      -(Real.sqrt (2 / (1 + χ)) * Real.completeEllipticE (Real.sqrt (2 / (1 + χ)))) /
        (2 * (χ - 1)) := by
  rw [deriv_legendreQHalf 0 hχ, zero_sub, legendreQHalf_neg,
    legendreQHalf_zero_eq_mul_completeEllipticK hχ,
    legendreQHalf_one_eq_mul_completeElliptic hχ]
  have h1 : χ - 1 ≠ 0 := by linarith
  have h2 : χ + 1 ≠ 0 := by linarith
  have hfac : χ ^ 2 - 1 = (χ - 1) * (χ + 1) := by ring
  rw [hfac]
  field_simp
  ring

/-- Strict negativity of the zero-mode derivative on $(1, \infty)$:
$\frac{\mathrm{d}}{\mathrm{d}\chi}\mathfrak{Q}_{-1/2}(\chi) < 0$ for every $\chi > 1$. -/
theorem deriv_legendreQHalf_zero_neg {χ : ℝ} (hχ : 1 < χ) :
    deriv (legendreQHalf 0) χ < 0 := by
  rw [deriv_legendreQHalf_zero_eq hχ]
  obtain ⟨hμ_pos, _, hμ_abs⟩ := mu_bounds hχ
  have hE_pos : 0 < Real.completeEllipticE (Real.sqrt (2 / (1 + χ))) :=
    Real.completeEllipticE_pos hμ_abs
  have hsub : 0 < χ - 1 := sub_pos.mpr hχ
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hμ_pos hE_pos)) (by positivity)

/-- Strict monotonicity (decreasing) of $\mathfrak{Q}_{-1/2}$ on $(1, \infty)$. -/
theorem strictAntiOn_legendreQHalf_zero : StrictAntiOn (legendreQHalf 0) (Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1) (continuousOn_legendreQHalf 0) fun χ hχ ↦ ?_
  rw [interior_Ioi] at hχ
  exact deriv_legendreQHalf_zero_neg (by simpa using hχ)

end PaperLib.Analysis.SpecialFunctions

end

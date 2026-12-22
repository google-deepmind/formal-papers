/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Backward Heat Flow on $L^1(\mathcal{N}(0, T))$ via Gaussian Transition Expectations

This module develops the $L^1(\mathcal{N}(0, T))$ smoothing, joint $C^{1,2}$ interior
regularity, and backward heat equation for the Gaussian transition expectation
$$u(t, x) \coloneqq \int_{\mathbb{R}} g(z) \, p_{T - t}(x, z) \, \mathrm{d}z,$$
where $p_v(x, z) = (2\pi v)^{-1/2} \exp(-(z - x)^2 / (2v))$ is `ProbabilityTheory.gaussianPDFReal`
evaluated at `v = Real.toNNReal (T - t)`. Without assuming boundedness ($L^\infty$) or
continuity of $g$, the single integrability hypothesis
`Integrable g (gaussianReal 0 (NNReal.mk T hT.le))` suffices for interior well-posedness and
$C^{1,2}$ regularity on $(0, T) \times \mathbb{R}$, via an exact completing-the-square kernel
domination argument on compact space-time boxes $[t_0, t_1] \times [-R, R] \subset (0, T) \times
\mathbb{R}$.

## Main declarations

* `ProbabilityTheory.backwardHeatFlow`: the Gaussian transition expectation
  `∫ z, g z * gaussianPDFReal x (Real.toNNReal (T - t)) z`, with `backwardHeatFlow_def`,
  `backwardHeatFlow_apply`, `backwardHeatFlow_of_le`, `backwardHeatFlow_eq_integral_gaussianReal`,
  and `backwardHeatFlow_zero_zero`.
* `ProbabilityTheory.backwardHeatFlow_complete_square` and
  `ProbabilityTheory.exists_bound_one_add_abs_sub_pow_four_mul_gaussianPDFReal_box`: exact
  completing-the-square identity and uniform compact-box quartic-weight domination against
  `gaussianPDFReal 0 (NNReal.mk T _)`.
* `ProbabilityTheory.exists_integrable_bound_backwardHeatFlow_box` and
  `ProbabilityTheory.integrable_backwardGaussianHeatFlow_kernel`: uniform `volume`-integrable box
  majorant and kernel integrability on `(0, T) × ℝ`.
* `ProbabilityTheory.hasDerivAt_backwardHeatFlow_x`,
  `ProbabilityTheory.hasDerivAt_deriv_backwardHeatFlow_x`, and
  `ProbabilityTheory.hasDerivAt_backwardHeatFlow_t`: first and second spatial derivatives and
  time derivative on `(0, T) × ℝ` with explicit integral formulas.
* `ProbabilityTheory.continuousOn_backwardHeatFlow`,
  `ProbabilityTheory.continuousOn_deriv_backwardHeatFlow_x`,
  `ProbabilityTheory.continuousOn_deriv_deriv_backwardHeatFlow_x`, and
  `ProbabilityTheory.continuousOn_deriv_backwardHeatFlow_t`: joint continuity of $u$,
  $\partial_x u$, $\partial_{xx} u$, and $\partial_t u$ on `(0, T) ×ˢ univ`.
* `ProbabilityTheory.backwardHeatFlow_heat_eq`: the backward heat equation
  $\partial_t u + \frac{1}{2} \partial_{xx} u = 0$ on `(0, T) × ℝ`.
* `ProbabilityTheory.backwardHeatFlow_pos`, `ProbabilityTheory.backwardHeatFlow_one`,
  `ProbabilityTheory.backwardHeatFlow_exp`, and
  `ProbabilityTheory.backwardHeatFlow_exp_heat_eq`: strict positivity and explicit constant and
  unbounded exponential solutions.

## Formalization notes

None.

## References

* Beso Chikvinidze, Michael Mania, Revaz Tevzadze, *Functional Equations for the Stochastic
  Exponential*, arXiv:2112.14189 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open MeasureTheory Filter Metric Set Real
open scoped Topology NNReal

namespace ProbabilityTheory

section Definition

/-- Gaussian transition expectation
$u(t, x) = \int_{\mathbb{R}} g(z) \, p_{T - t}(x, z) \, \mathrm{d}z$, where
$p_v(x, z) = \mathrm{gaussianPDFReal}\, x\, v\, z$ and $v = (T - t)_+$. For $t \ge T$, the
variance parameter is $0$ and the flow vanishes identically. -/
noncomputable def backwardHeatFlow (T : ℝ) (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ z, g z * gaussianPDFReal x (Real.toNNReal (T - t)) z

/-- Definitional formula for `backwardHeatFlow` as a function of `(t, x)`. -/
lemma backwardHeatFlow_def (T : ℝ) (g : ℝ → ℝ) :
    backwardHeatFlow T g =
      fun t x ↦ ∫ z, g z * gaussianPDFReal x (Real.toNNReal (T - t)) z := rfl

/-- Pointwise evaluation formula for `backwardHeatFlow`. -/
@[simp, grind =]
lemma backwardHeatFlow_apply (T : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    backwardHeatFlow T g t x =
      ∫ z, g z * gaussianPDFReal x (Real.toNNReal (T - t)) z := rfl

/-- For `T ≤ t`, the nonnegative variance `(T - t)_+` vanishes, so `backwardHeatFlow` is `0`. -/
lemma backwardHeatFlow_of_le {T : ℝ} {g : ℝ → ℝ} {t : ℝ} (ht : T ≤ t) (x : ℝ) :
    backwardHeatFlow T g t x = 0 := by
  have h0 : Real.toNNReal (T - t) = 0 := Real.toNNReal_of_nonpos (sub_nonpos.mpr ht)
  simp [backwardHeatFlow_apply, h0]

/-- For `t < T`, `backwardHeatFlow T g t x` coincides with the expectation of `g` under the
real Gaussian distribution `gaussianReal x (NNReal.mk (T - t) _)`. -/
theorem backwardHeatFlow_eq_integral_gaussianReal {T : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (ht : t < T) (x : ℝ) :
    backwardHeatFlow T g t x =
      ∫ z, g z ∂(gaussianReal x (NNReal.mk (T - t) (sub_nonneg.mpr ht.le))) := by
  have hv_ne : NNReal.mk (T - t) (sub_nonneg.mpr ht.le) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mk]
    exact sub_ne_zero.mpr ht.ne'
  have hto : Real.toNNReal (T - t) = NNReal.mk (T - t) (sub_nonneg.mpr ht.le) :=
    Real.toNNReal_of_nonneg (sub_nonneg.mpr ht.le)
  rw [backwardHeatFlow_apply, hto, integral_gaussianReal_eq_integral_smul hv_ne]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- At `(t, x) = (0, 0)` with `0 < T`, `backwardHeatFlow T g 0 0` equals the expectation of `g`
under `gaussianReal 0 (NNReal.mk T hT.le)`. -/
theorem backwardHeatFlow_zero_zero {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) :
    backwardHeatFlow T g 0 0 = ∫ z, g z ∂(gaussianReal 0 (NNReal.mk T hT.le)) := by
  rw [backwardHeatFlow_eq_integral_gaussianReal hT 0]
  congr 2
  rw [← NNReal.coe_inj, NNReal.coe_mk, NNReal.coe_mk, sub_zero]

end Definition

section Domination

/-- Algebraic completing-the-square identity relating the transition exponent at remaining time
`T - t` to the reference exponent at time `T`:
`(z - x)^2 / (2(T - t)) = z^2 / (2T) + t / (2T(T - t)) * (z - (T / t) x)^2 - x^2 / (2t)`. -/
theorem backwardHeatFlow_complete_square {T t : ℝ} (ht : 0 < t) (htT : t < T) (x z : ℝ) :
    (z - x) ^ 2 / (2 * (T - t)) =
      z ^ 2 / (2 * T) + t / (2 * T * (T - t)) * (z - (T / t) * x) ^ 2 - x ^ 2 / (2 * t) := by
  have hT : T ≠ 0 := by linarith
  have ht0 : t ≠ 0 := ht.ne'
  have hTt : T - t ≠ 0 := sub_ne_zero.mpr htT.ne'
  field_simp
  ring

private lemma real_one_add_pow_four_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (u : ℝ) :
    (1 + |u| ^ 4) * rexp (-c * u ^ 2) ≤ 1 + 2 / c ^ 2 := by
  set w : ℝ := c * u ^ 2
  have hw : 0 ≤ w := by positivity
  have hexp_sum := Real.sum_le_exp_of_nonneg hw 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hexp_sum
  have h1 : 1 ≤ rexp w := by linarith [sq_nonneg w]
  have hw2 : w ^ 2 ≤ 2 * rexp w := by linarith
  have hu4 : |u| ^ 4 ≤ (2 / c ^ 2) * rexp w := by
    have hsq : |u| ^ 4 = w ^ 2 / c ^ 2 := by
      have habs4 : |u| ^ 4 = u ^ 4 := by
        rw [show |u| ^ 4 = (|u| ^ 2) ^ 2 by ring, sq_abs]
        ring
      rw [habs4]
      simp only [w, mul_pow]
      field_simp
    rw [hsq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hw2 (by positivity)
  have hsum : 1 + |u| ^ 4 ≤ (1 + 2 / c ^ 2) * rexp w := by linarith
  calc (1 + |u| ^ 4) * rexp (-c * u ^ 2)
      = (1 + |u| ^ 4) * (rexp w)⁻¹ := by rw [neg_mul, Real.exp_neg]
    _ ≤ ((1 + 2 / c ^ 2) * rexp w) * (rexp w)⁻¹ :=
        mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr (Real.exp_pos w).le)
    _ = 1 + 2 / c ^ 2 := by
        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos w).ne', mul_one]

/-- On any compact box `[t₀, t₁] × [-R, R]` with `0 < t₀ ≤ t₁ < T`, the quartically weighted
kernel `(1 + |z - x| ^ 4) * gaussianPDFReal x (Real.toNNReal (T - t)) z` is uniformly dominated
by a positive constant multiple of `gaussianPDFReal 0 (NNReal.mk T _) z`. -/
theorem exists_bound_one_add_abs_sub_pow_four_mul_gaussianPDFReal_box {T t₀ t₁ R : ℝ}
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T) :
    ∃ C > 0, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc (-R) R, ∀ z : ℝ,
      (1 + |z - x| ^ 4) * gaussianPDFReal x (Real.toNNReal (T - t)) z ≤
        C * gaussianPDFReal 0 (NNReal.mk T (by linarith)) z := by
  have hT : 0 < T := by linarith
  have hTt₁ : 0 < T - t₁ := sub_pos.mpr ht₁
  set c₀ : ℝ := t₀ / (4 * T ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  set C : ℝ := Real.sqrt (T / (T - t₁)) * (1 + 2 / c₀ ^ 2) * rexp (R ^ 2 / t₀)
  refine ⟨C, by positivity, fun t ht x hx z ↦ ?_⟩
  have htT : t < T := lt_of_le_of_lt ht.2 ht₁
  have hTt : 0 < T - t := sub_pos.mpr htT
  set τ : ℝ := t - t₀ / 2
  have hτ_ge : t₀ / 2 ≤ τ := by dsimp [τ]; linarith [ht.1]
  have hτ_pos : 0 < τ := by linarith
  have hτT : τ < T := by dsimp [τ]; linarith
  have hTτ : 0 < T - τ := sub_pos.mpr hτT
  have hTτ_eq : T - τ = T - t + t₀ / 2 := by dsimp [τ]; ring
  have hinv_diff :
      1 / (2 * (T - t)) - 1 / (2 * (T - τ)) = t₀ / (4 * (T - t) * (T - τ)) := by
    have hTt_ne : T - t ≠ 0 := hTt.ne'
    have hTτ_ne : T - τ ≠ 0 := hTτ.ne'
    rw [hTτ_eq] at hTτ_ne ⊢
    field_simp
    ring
  have hc₀_le : c₀ ≤ t₀ / (4 * (T - t) * (T - τ)) := by
    dsimp [c₀]
    rw [sq T]
    refine div_le_div_of_nonneg_left ht₀.le (by positivity) ?_
    have hmul : (T - t) * (T - τ) ≤ T * T :=
      mul_le_mul (by linarith) (by linarith) hTτ.le hT.le
    nlinarith
  have hcs := backwardHeatFlow_complete_square hτ_pos hτT x z
  have hmid_nonneg : 0 ≤ τ / (2 * T * (T - τ)) * (z - (T / τ) * x) ^ 2 := by positivity
  have hx_sq : x ^ 2 ≤ R ^ 2 := by
    have hax : |x| ≤ R := abs_le.mpr hx
    nlinarith [abs_nonneg x, sq_abs x]
  have hx_bound : x ^ 2 / (2 * τ) ≤ R ^ 2 / t₀ := by
    have h2τ : t₀ ≤ 2 * τ := by linarith
    calc x ^ 2 / (2 * τ) ≤ R ^ 2 / (2 * τ) := div_le_div_of_nonneg_right hx_sq (by positivity)
      _ ≤ R ^ 2 / t₀ := div_le_div_of_nonneg_left (sq_nonneg R) ht₀ h2τ
  have hsplit :
      (z - x) ^ 2 / (2 * (T - t)) =
        (z - x) ^ 2 / (2 * (T - τ)) + t₀ / (4 * (T - t) * (T - τ)) * (z - x) ^ 2 := by
    calc (z - x) ^ 2 / (2 * (T - t))
        = (z - x) ^ 2 * (1 / (2 * (T - t))) := by ring
      _ = (z - x) ^ 2 * (1 / (2 * (T - τ)) + t₀ / (4 * (T - t) * (T - τ))) := by
          rw [← hinv_diff]; ring
      _ = (z - x) ^ 2 / (2 * (T - τ)) + t₀ / (4 * (T - t) * (T - τ)) * (z - x) ^ 2 := by ring
  have hquad : c₀ * (z - x) ^ 2 ≤ t₀ / (4 * (T - t) * (T - τ)) * (z - x) ^ 2 :=
    mul_le_mul_of_nonneg_right hc₀_le (sq_nonneg _)
  have hexp_arg :
      -(z - x) ^ 2 / (2 * (T - t)) ≤
        -z ^ 2 / (2 * T) + R ^ 2 / t₀ + (-c₀ * (z - x) ^ 2) := by
    rw [neg_div, neg_div]
    calc -((z - x) ^ 2 / (2 * (T - t)))
        = -((z - x) ^ 2 / (2 * (T - τ))) - t₀ / (4 * (T - t) * (T - τ)) * (z - x) ^ 2 := by
            linarith [hsplit]
      _ ≤ -(z ^ 2 / (2 * T) + 0 - x ^ 2 / (2 * τ)) - c₀ * (z - x) ^ 2 := by
            linarith [hcs, hmid_nonneg, hquad]
      _ ≤ -(z ^ 2 / (2 * T)) + R ^ 2 / t₀ + (-c₀ * (z - x) ^ 2) := by
            linarith [hx_bound]
  have hexp_bound :
      rexp (-(z - x) ^ 2 / (2 * (T - t))) ≤
        rexp (R ^ 2 / t₀) * rexp (-c₀ * (z - x) ^ 2) * rexp (-z ^ 2 / (2 * T)) := by
    calc rexp (-(z - x) ^ 2 / (2 * (T - t)))
        ≤ rexp (-z ^ 2 / (2 * T) + R ^ 2 / t₀ + (-c₀ * (z - x) ^ 2)) :=
          Real.exp_le_exp.mpr hexp_arg
      _ = rexp (R ^ 2 / t₀) * rexp (-c₀ * (z - x) ^ 2) * rexp (-z ^ 2 / (2 * T)) := by
          rw [Real.exp_add, Real.exp_add]
          ring
  have hpref :
      (Real.sqrt (2 * π * (T - t)))⁻¹ ≤
        Real.sqrt (T / (T - t₁)) * (Real.sqrt (2 * π * T))⁻¹ := by
    have h1 : (Real.sqrt (2 * π * (T - t)))⁻¹ ≤ (Real.sqrt (2 * π * (T - t₁)))⁻¹ := by
      refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, ht.2])
    have h2 :
        (Real.sqrt (2 * π * (T - t₁)))⁻¹ =
          Real.sqrt (T / (T - t₁)) * (Real.sqrt (2 * π * T))⁻¹ := by
      rw [Real.sqrt_div hT.le, Real.sqrt_mul (by positivity) (T - t₁),
        Real.sqrt_mul (by positivity) T]
      have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
      have hsTt₁ : 0 < Real.sqrt (T - t₁) := Real.sqrt_pos.mpr hTt₁
      have hs2π : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
      field_simp
    exact h1.trans_eq h2
  have hpdf_x :
      gaussianPDFReal x (Real.toNNReal (T - t)) z =
        (Real.sqrt (2 * π * (T - t)))⁻¹ * rexp (-(z - x) ^ 2 / (2 * (T - t))) := by
    rw [gaussianPDFReal_def, Real.coe_toNNReal (T - t) hTt.le]
  have hpdf_0 :
      gaussianPDFReal 0 (NNReal.mk T (by linarith)) z =
        (Real.sqrt (2 * π * T))⁻¹ * rexp (-z ^ 2 / (2 * T)) := by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [NNReal.coe_mk, sub_zero]
  have hpoly := real_one_add_pow_four_mul_exp_neg_le hc₀ (z - x)
  rw [hpdf_x, hpdf_0]
  calc (1 + |z - x| ^ 4) *
          ((Real.sqrt (2 * π * (T - t)))⁻¹ * rexp (-(z - x) ^ 2 / (2 * (T - t))))
      ≤ (1 + |z - x| ^ 4) *
          ((Real.sqrt (T / (T - t₁)) * (Real.sqrt (2 * π * T))⁻¹) *
            (rexp (R ^ 2 / t₀) * rexp (-c₀ * (z - x) ^ 2) * rexp (-z ^ 2 / (2 * T)))) := by
          gcongr
    _ = (Real.sqrt (T / (T - t₁)) * ((1 + |z - x| ^ 4) * rexp (-c₀ * (z - x) ^ 2)) *
            rexp (R ^ 2 / t₀)) *
          ((Real.sqrt (2 * π * T))⁻¹ * rexp (-z ^ 2 / (2 * T))) := by
          ring
    _ ≤ (Real.sqrt (T / (T - t₁)) * (1 + 2 / c₀ ^ 2) * rexp (R ^ 2 / t₀)) *
          ((Real.sqrt (2 * π * T))⁻¹ * rexp (-z ^ 2 / (2 * T))) := by
          gcongr

/-- If `g` is integrable with respect to `gaussianReal 0 (NNReal.mk T hT.le)` for `0 < T`, then
`z ↦ |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z` is integrable with respect to `volume`. -/
theorem integrable_abs_mul_gaussianPDFReal_zero_horizon {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) :
    Integrable fun z ↦ |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z := by
  have hv_ne : NNReal.mk T hT.le ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mk]
    exact hT.ne'
  rw [gaussianReal_of_var_ne_zero 0 hv_ne,
    integrable_withDensity_iff (measurable_gaussianPDF 0 (NNReal.mk T hT.le))
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hg
  refine hg.norm.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [toReal_gaussianPDF, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 (NNReal.mk T hT.le) z)]

/-- Any function integrable with respect to `gaussianReal 0 (NNReal.mk T hT.le)` (`0 < T`) is
a.e.-strongly measurable with respect to Lebesgue measure `volume`. -/
theorem aestronglyMeasurable_of_integrable_gaussianReal_zero_horizon {T : ℝ} (hT : 0 < T) {g : ℝ →
    ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) :
    AEStronglyMeasurable g volume := by
  have hv_ne : NNReal.mk T hT.le ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mk]
    exact hT.ne'
  exact hg.aestronglyMeasurable.mono_ac (gaussianReal_absolutelyContinuous' 0 hv_ne)

/-- Uniform `volume`-integrable box majorant: for `g ∈ L¹(gaussianReal 0 T)` and any compact
box `[t₀, t₁] × [-R, R]` with `0 < t₀ ≤ t₁ < T`, `|g z| * (1 + |z - x| ^ 4) * p_{T-t}(x, z)`
is uniformly bounded by `C * |g z| * p_T(0, z)`. -/
theorem exists_integrable_bound_backwardHeatFlow_box {T t₀ t₁ R : ℝ} (hT : 0 < T)
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) :
    ∃ C > 0, Integrable (fun z ↦ C * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc (-R) R, ∀ z : ℝ,
        |g z| * (1 + |z - x| ^ 4) * gaussianPDFReal x (Real.toNNReal (T - t)) z ≤
          C * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_bound_one_add_abs_sub_pow_four_mul_gaussianPDFReal_box (R := R) ht₀ ht₀₁ ht₁
  have hInt : Integrable (fun z ↦ C * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z) := by
    simpa only [mul_assoc] using (integrable_abs_mul_gaussianPDFReal_zero_horizon hT hg).const_mul C
  refine ⟨C, hC_pos, hInt, fun t ht x hx z ↦ ?_⟩
  calc |g z| * (1 + |z - x| ^ 4) * gaussianPDFReal x (Real.toNNReal (T - t)) z
      = |g z| * ((1 + |z - x| ^ 4) * gaussianPDFReal x (Real.toNNReal (T - t)) z) := by ring
    _ ≤ |g z| * (C * gaussianPDFReal 0 (NNReal.mk T hT.le) z) :=
        mul_le_mul_of_nonneg_left (hC t ht x hx z) (abs_nonneg _)
    _ = C * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z := by ring

/-- At `(t, x) = (0, 0)`, `g ∈ L¹(gaussianReal 0 T)` implies Lebesgue integrability of the
transition kernel product `z ↦ g z * gaussianPDFReal 0 (Real.toNNReal T) z`. -/
theorem integrable_backwardGaussianHeatFlow_kernel_zero_zero {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) :
    Integrable fun z ↦ g z * gaussianPDFReal 0 (Real.toNNReal T) z := by
  have hv_ne : NNReal.mk T hT.le ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mk]
    exact hT.ne'
  rw [gaussianReal_of_var_ne_zero 0 hv_ne,
    integrable_withDensity_iff (measurable_gaussianPDF 0 (NNReal.mk T hT.le))
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hg
  refine hg.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [toReal_gaussianPDF, Real.toNNReal_of_nonneg hT.le]

private lemma integrable_weighted_gaussianHeatFlow_kernel {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ)
    {w : ℝ → ℝ → ℝ → ℝ} (hw_meas : Measurable (w t x))
    {M : ℝ} (hM : 0 ≤ M) (hw_bound : ∀ z, |w t x z| ≤ M * (1 + |z - x| ^ 4)) :
    Integrable fun z ↦ g z * (w t x z * gaussianPDFReal x (Real.toNNReal (T - t)) z) := by
  obtain ⟨C, -, hInt, hbox⟩ := exists_integrable_bound_backwardHeatFlow_box
    (t₀ := t) (t₁ := t) (R := |x|) hT ht.1 le_rfl ht.2 hg
  have hg_meas := aestronglyMeasurable_of_integrable_gaussianReal_zero_horizon hT hg
  have hpdf_meas : Measurable (fun z ↦ gaussianPDFReal x (Real.toNNReal (T - t)) z) :=
    measurable_gaussianPDFReal _ _
  have hint_meas :
      AEStronglyMeasurable
        (fun z ↦ g z * (w t x z * gaussianPDFReal x (Real.toNNReal (T - t)) z)) volume :=
    hg_meas.mul (hw_meas.mul hpdf_meas).aestronglyMeasurable
  refine (hInt.const_mul M).mono' hint_meas (ae_of_all _ fun z ↦ ?_)
  have hpdf_nn : 0 ≤ gaussianPDFReal x (Real.toNNReal (T - t)) z := gaussianPDFReal_nonneg _ _ _
  have hzx := hbox t ⟨le_rfl, le_rfl⟩ x ⟨neg_abs_le x, le_abs_self x⟩ z
  calc ‖g z * (w t x z * gaussianPDFReal x (Real.toNNReal (T - t)) z)‖
      = |g z| * (|w t x z| * gaussianPDFReal x (Real.toNNReal (T - t)) z) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpdf_nn]
    _ ≤ |g z| * ((M * (1 + |z - x| ^ 4)) * gaussianPDFReal x (Real.toNNReal (T - t)) z) := by
          gcongr
          exact hw_bound z
    _ = M * (|g z| * (1 + |z - x| ^ 4) * gaussianPDFReal x (Real.toNNReal (T - t)) z) := by
          ring
    _ ≤ M * (C * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z) :=
        mul_le_mul_of_nonneg_left hzx hM

/-- For `g ∈ L¹(gaussianReal 0 T)` and every `(t, x) ∈ (0, T) × ℝ`, the Gaussian transition
integrand `z ↦ g z * gaussianPDFReal x (Real.toNNReal (T - t)) z` is `volume`-integrable. -/
theorem integrable_backwardGaussianHeatFlow_kernel {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    Integrable fun z ↦ g z * gaussianPDFReal x (Real.toNNReal (T - t)) z := by
  have h := integrable_weighted_gaussianHeatFlow_kernel hT hg ht x
    (w := fun _ _ _ ↦ 1) measurable_const zero_le_one (fun z ↦ by
      rw [abs_one, one_mul]
      linarith [pow_nonneg (abs_nonneg (z - x)) 4])
  simpa only [one_mul] using h

end Domination

section RegularityAndPDE

private lemma abs_le_one_add_pow_four (u : ℝ) : |u| ≤ 1 + |u| ^ 4 := by
  nlinarith [sq_nonneg (|u| - 1), sq_nonneg (|u| ^ 2 - 1), abs_nonneg u]

private lemma abs_sq_le_one_add_pow_four (u : ℝ) : |u| ^ 2 ≤ 1 + |u| ^ 4 := by
  nlinarith [sq_nonneg (|u| ^ 2 - 1), abs_nonneg u]

private lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private lemma abs_hessian_coeff_le {v v₀ : ℝ} (hv₀ : 0 < v₀) (hv : v₀ ≤ v) (u : ℝ) :
    |u ^ 2 / v ^ 2 - 1 / v| ≤ (1 / v₀ ^ 2 + 1 / v₀) * (1 + |u| ^ 4) := by
  have hv_pos : 0 < v := lt_of_lt_of_le hv₀ hv
  have htri : |u ^ 2 / v ^ 2 - 1 / v| ≤ u ^ 2 / v ^ 2 + 1 / v := by
    calc |u ^ 2 / v ^ 2 - 1 / v|
        ≤ |u ^ 2 / v ^ 2| + |1 / v| := abs_sub_le_abs_add_abs _ _
      _ = u ^ 2 / v ^ 2 + 1 / v := by
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
            abs_of_nonneg (div_nonneg zero_le_one hv_pos.le)]
  have h1 : (1 : ℝ) ≤ 1 + |u| ^ 4 := by linarith [pow_nonneg (abs_nonneg u) 4]
  have hsq : u ^ 2 ≤ 1 + |u| ^ 4 := by
    rw [← sq_abs u]
    exact abs_sq_le_one_add_pow_four u
  calc |u ^ 2 / v ^ 2 - 1 / v|
      ≤ u ^ 2 / v ^ 2 + 1 / v := htri
    _ ≤ (1 + |u| ^ 4) / v₀ ^ 2 + (1 / v₀) * (1 + |u| ^ 4) := by
        refine add_le_add ?_ ?_
        · exact div_le_div₀ (by linarith) hsq (sq_pos_of_pos hv₀) (pow_le_pow_left₀ hv₀.le hv 2)
        · exact (div_le_div_of_nonneg_left zero_le_one hv₀ hv).trans
            (le_mul_of_one_le_right (div_nonneg zero_le_one hv₀.le) h1)
    _ = (1 / v₀ ^ 2 + 1 / v₀) * (1 + |u| ^ 4) := by ring

private lemma abs_time_coeff_le {v v₀ : ℝ} (hv₀ : 0 < v₀) (hv : v₀ ≤ v) (u : ℝ) :
    |1 / (2 * v) - u ^ 2 / (2 * v ^ 2)| ≤ ((1 / 2) * (1 / v₀ ^ 2 + 1 / v₀)) * (1 + |u| ^ 4) := by
  have heq : 1 / (2 * v) - u ^ 2 / (2 * v ^ 2) = -(1 / 2) * (u ^ 2 / v ^ 2 - 1 / v) := by ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left (abs_hessian_coeff_le hv₀ hv u)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

private lemma hasDerivAt_gaussianPDFReal_mean {v : ℝ≥0} (hv : v ≠ 0) (z x : ℝ) :
    HasDerivAt (fun y ↦ gaussianPDFReal y v z)
      ((z - x) / (v : ℝ) * gaussianPDFReal x v z) x := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h1 : HasDerivAt (fun y ↦ z - y) (-1) x := (hasDerivAt_id x).const_sub z
  have h2 : HasDerivAt (fun y ↦ -(z - y) ^ 2 / (2 * (v : ℝ))) ((z - x) / (v : ℝ)) x := by
    refine (((h1.pow 2).neg).div_const (2 * (v : ℝ))).congr_deriv ?_
    field_simp
    ring
  refine ((h2.exp).const_mul (Real.sqrt (2 * π * (v : ℝ)))⁻¹).congr_deriv ?_
  rw [gaussianPDFReal_def]
  ring

private lemma hasDerivAt_gaussianPDFReal_dx_mean {v : ℝ≥0} (hv : v ≠ 0) (z x : ℝ) :
    HasDerivAt (fun y ↦ (z - y) / (v : ℝ) * gaussianPDFReal y v z)
      (((z - x) ^ 2 / (v : ℝ) ^ 2 - 1 / (v : ℝ)) * gaussianPDFReal x v z) x := by
  have hlin : HasDerivAt (fun y ↦ (z - y) / (v : ℝ)) (-1 / (v : ℝ)) x :=
    ((hasDerivAt_id x).const_sub z).div_const (v : ℝ)
  refine (hlin.mul (hasDerivAt_gaussianPDFReal_mean hv z x)).congr_deriv ?_
  have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  field_simp
  ring

private lemma hasDerivAt_gaussianPDFReal_time {T t : ℝ} (ht : t ∈ Ioo 0 T) (x z : ℝ) :
    HasDerivAt (fun s ↦ gaussianPDFReal x (Real.toNNReal (T - s)) z)
      ((1 / (2 * (T - t)) - (z - x) ^ 2 / (2 * (T - t) ^ 2)) *
        gaussianPDFReal x (Real.toNNReal (T - t)) z) t := by
  have hTt : 0 < T - t := sub_pos.mpr ht.2
  set F : ℝ → ℝ := fun s ↦
    (Real.sqrt (2 * π * (T - s)))⁻¹ * rexp (-(z - x) ^ 2 / (2 * (T - s)))
  have hev : (fun s ↦ gaussianPDFReal x (Real.toNNReal (T - s)) z) =ᶠ[𝓝 t] F := by
    refine eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
    dsimp only
    rw [gaussianPDFReal_def, Real.coe_toNNReal (T - s) (sub_pos.mpr hs.2).le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsub : HasDerivAt (fun s ↦ T - s) (-1) t := (hasDerivAt_id t).const_sub T
  have hrad : HasDerivAt (fun s ↦ 2 * π * (T - s)) (-2 * π) t :=
    (hsub.const_mul (2 * π)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * π * (T - s)))
      ((-2 * π) / (2 * Real.sqrt (2 * π * (T - t)))) t :=
    hrad.sqrt (by positivity)
  have hinv_sqrt : HasDerivAt (fun s ↦ (Real.sqrt (2 * π * (T - s)))⁻¹)
      (1 / (2 * (T - t)) * (Real.sqrt (2 * π * (T - t)))⁻¹) t := by
    refine (hsqrt.inv (Real.sqrt_pos.mpr (by positivity)).ne').congr_deriv ?_
    have hs_pos : 0 < Real.sqrt (2 * π * (T - t)) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (2 * π * (T - t)) ^ 2 = 2 * π * (T - t) :=
      Real.sq_sqrt (by positivity)
    field_simp [hs_pos.ne', hTt.ne', Real.pi_pos.ne']
    rw [hsq]
  have hexp_arg : HasDerivAt (fun s ↦ -(z - x) ^ 2 / (2 * (T - s)))
      (-(z - x) ^ 2 / (2 * (T - t) ^ 2)) t := by
    have hden : HasDerivAt (fun s ↦ 2 * (T - s)) (-2) t :=
      (hsub.const_mul 2).congr_deriv (by ring)
    refine ((hasDerivAt_const t (-(z - x) ^ 2)).div hden (by positivity)).congr_deriv ?_
    field_simp [hTt.ne']
    ring
  refine (hinv_sqrt.mul hexp_arg.exp).congr_deriv ?_
  rw [gaussianPDFReal_def, Real.coe_toNNReal (T - t) hTt.le]
  ring

private lemma hasDerivAt_integral_of_box_bound {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    {F F' : ℝ → ℝ → ℝ} {s₀ : ℝ} {s : Set ℝ} (hs_nhds : s ∈ 𝓝 s₀)
    (hF_meas : ∀ᶠ y in 𝓝 s₀, AEStronglyMeasurable (fun z ↦ g z * F y z) volume)
    (hF_int : Integrable (fun z ↦ g z * F s₀ z) volume)
    (hF'_meas : AEStronglyMeasurable (fun z ↦ g z * F' s₀ z) volume)
    (h_diff : ∀ z, ∀ y ∈ s, HasDerivAt (fun u ↦ g z * F u z) (g z * F' y z) y)
    (h_dom : ∃ C > 0, Integrable (fun z ↦ C * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z) ∧
      ∀ y ∈ s, ∀ z, |F' y z| ≤ C * gaussianPDFReal 0 (NNReal.mk T hT.le) z) :
    HasDerivAt (fun y ↦ ∫ z, g z * F y z) (∫ z, g z * F' s₀ z) s₀ := by
  obtain ⟨C, -, hInt, hbound⟩ := h_dom
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) hs_nhds hF_meas hF_int
    hF'_meas ?_ hInt (ae_of_all _ fun z y hy ↦ h_diff z y hy)).2
  filter_upwards with z y hy
  rw [Real.norm_eq_abs, abs_mul]
  calc |g z| * |F' y z| ≤ |g z| * (C * gaussianPDFReal 0 (NNReal.mk T hT.le) z) :=
        mul_le_mul_of_nonneg_left (hbound y hy z) (abs_nonneg _)
    _ = C * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z := by ring

/-- Spatial differentiability of `backwardHeatFlow`: for `g ∈ L¹(gaussianReal 0 T)`, `t ∈ (0, T)`,
and `x ∈ ℝ`, `y ↦ backwardHeatFlow T g t y` is differentiable at `x` with derivative given by
differentiating the Gaussian kernel under the integral sign. -/
theorem hasDerivAt_backwardHeatFlow_x {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ backwardHeatFlow T g t y)
      (∫ z, g z * ((z - x) / (T - t) * gaussianPDFReal x (Real.toNNReal (T - t)) z)) x := by
  have hTt : 0 < T - t := sub_pos.mpr ht.2
  have hv_ne : Real.toNNReal (T - t) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hTt.le]
    exact hTt.ne'
  let R : ℝ := |x| + 1
  obtain ⟨C, hC_pos, hbox⟩ := exists_bound_one_add_abs_sub_pow_four_mul_gaussianPDFReal_box
    (R := R) ht.1 le_rfl ht.2
  have hg_meas := aestronglyMeasurable_of_integrable_gaussianReal_zero_horizon hT hg
  have hM_int :
      Integrable (fun z ↦ (C / (T - t)) * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z) := by
    simpa only [mul_assoc] using
      (integrable_abs_mul_gaussianPDFReal_zero_horizon hT hg).const_mul (C / (T - t))
  have hs_nhds : Ioo (-R) R ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x])
    (by linarith [le_abs_self x])
  simp_rw [backwardHeatFlow_apply]
  refine hasDerivAt_integral_of_box_bound hT (g := g)
    (F := fun y z ↦ gaussianPDFReal y (Real.toNNReal (T - t)) z)
    (F' := fun y z ↦ (z - y) / (T - t) * gaussianPDFReal y (Real.toNNReal (T - t)) z)
    hs_nhds ?_ (integrable_backwardGaussianHeatFlow_kernel hT hg ht x) ?_ ?_
    ⟨C / (T - t), by positivity, hM_int, ?_⟩
  · exact Eventually.of_forall fun y ↦
      hg_meas.mul (measurable_gaussianPDFReal _ _).aestronglyMeasurable
  · refine hg_meas.mul (((measurable_id.sub_const _).div_const _).mul
      (measurable_gaussianPDFReal _ _)).aestronglyMeasurable
  · intro z y _
    have hd := (hasDerivAt_gaussianPDFReal_mean hv_ne z y).const_mul (g z)
    rwa [Real.coe_toNNReal _ hTt.le] at hd
  · intro y hy z
    have hpdf_nn : 0 ≤ gaussianPDFReal y (Real.toNNReal (T - t)) z := gaussianPDFReal_nonneg _ _ _
    rw [abs_mul, abs_div, abs_of_pos hTt, abs_of_nonneg hpdf_nn]
    calc |z - y| / (T - t) * gaussianPDFReal y (Real.toNNReal (T - t)) z
        ≤ ((1 + |z - y| ^ 4) / (T - t)) * gaussianPDFReal y (Real.toNNReal (T - t)) z := by
          gcongr
          exact abs_le_one_add_pow_four (z - y)
      _ = ((1 + |z - y| ^ 4) * gaussianPDFReal y (Real.toNNReal (T - t)) z) / (T - t) := by
          ring
      _ ≤ (C * gaussianPDFReal 0 (NNReal.mk T hT.le) z) / (T - t) :=
          div_le_div_of_nonneg_right (hbox t ⟨le_rfl, le_rfl⟩ y ⟨hy.1.le, hy.2.le⟩ z) hTt.le
      _ = C / (T - t) * gaussianPDFReal 0 (NNReal.mk T hT.le) z := by ring

/-- Explicit integral formula for the first spatial derivative
`deriv (backwardHeatFlow T g t) x`. -/
theorem deriv_backwardHeatFlow_x {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    deriv (backwardHeatFlow T g t) x =
      ∫ z, g z * ((z - x) / (T - t) * gaussianPDFReal x (Real.toNNReal (T - t)) z) :=
  (hasDerivAt_backwardHeatFlow_x hT hg ht x).deriv

/-- Second spatial differentiability of `backwardHeatFlow`: for `g ∈ L¹(gaussianReal 0 T)`,
`t ∈ (0, T)`, and `x ∈ ℝ`, `y ↦ deriv (backwardHeatFlow T g t) y` is differentiable at `x`
with explicit second-order Hermite kernel integral. -/
theorem hasDerivAt_deriv_backwardHeatFlow_x {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ deriv (backwardHeatFlow T g t) y)
      (∫ z, g z * (((z - x) ^ 2 / (T - t) ^ 2 - 1 / (T - t)) *
        gaussianPDFReal x (Real.toNNReal (T - t)) z)) x := by
  have hTt : 0 < T - t := sub_pos.mpr ht.2
  have hv_ne : Real.toNNReal (T - t) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hTt.le]
    exact hTt.ne'
  have hderiv_eq : (fun y ↦ deriv (backwardHeatFlow T g t) y) =
      fun y ↦ ∫ z, g z * ((z - y) / (T - t) * gaussianPDFReal y (Real.toNNReal (T - t)) z) :=
    funext fun y ↦ deriv_backwardHeatFlow_x hT hg ht y
  rw [hderiv_eq]
  let R : ℝ := |x| + 1
  let B : ℝ := 1 / (T - t) ^ 2 + 1 / (T - t)
  have hB_nn : 0 ≤ B := add_nonneg (div_nonneg zero_le_one (sq_nonneg _))
    (div_nonneg zero_le_one hTt.le)
  obtain ⟨C, hC_pos, hbox⟩ := exists_bound_one_add_abs_sub_pow_four_mul_gaussianPDFReal_box
    (R := R) ht.1 le_rfl ht.2
  have hg_meas := aestronglyMeasurable_of_integrable_gaussianReal_zero_horizon hT hg
  have hM_int :
      Integrable (fun z ↦ (C * B) * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z) := by
    simpa only [mul_assoc] using
      (integrable_abs_mul_gaussianPDFReal_zero_horizon hT hg).const_mul (C * B)
  have h_meas : ∀ y : ℝ, AEStronglyMeasurable
      (fun z ↦ g z * ((z - y) / (T - t) * gaussianPDFReal y (Real.toNNReal (T - t)) z)) volume :=
    fun y ↦ hg_meas.mul (((measurable_id.sub_const _).div_const _).mul
      (measurable_gaussianPDFReal _ _)).aestronglyMeasurable
  have hF_int : Integrable
      (fun z ↦ g z * ((z - x) / (T - t) * gaussianPDFReal x (Real.toNNReal (T - t)) z)) :=
    integrable_weighted_gaussianHeatFlow_kernel hT hg ht x
      (w := fun s y z ↦ (z - y) / (T - s)) ((measurable_id.sub_const _).div_const _)
      (inv_nonneg.mpr hTt.le) fun z ↦ by
        rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hTt.le), mul_comm |z - x|]
        exact mul_le_mul_of_nonneg_left (abs_le_one_add_pow_four _) (inv_nonneg.mpr hTt.le)
  have hF'_meas : AEStronglyMeasurable
      (fun z ↦ g z * (((z - x) ^ 2 / (T - t) ^ 2 - 1 / (T - t)) *
        gaussianPDFReal x (Real.toNNReal (T - t)) z)) volume :=
    hg_meas.mul (((((measurable_id.sub_const _).pow_const 2).div_const _).sub_const _).mul
      (measurable_gaussianPDFReal _ _)).aestronglyMeasurable
  have hs_nhds : Ioo (-R) R ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x])
    (by linarith [le_abs_self x])
  refine hasDerivAt_integral_of_box_bound hT (g := g)
    (F := fun y z ↦ (z - y) / (T - t) * gaussianPDFReal y (Real.toNNReal (T - t)) z)
    (F' := fun y z ↦
      ((z - y) ^ 2 / (T - t) ^ 2 - 1 / (T - t)) * gaussianPDFReal y (Real.toNNReal (T - t)) z)
    hs_nhds (Eventually.of_forall h_meas) hF_int hF'_meas ?_
    ⟨C * B, mul_pos hC_pos (by dsimp [B]; positivity), hM_int, ?_⟩
  · intro z y _
    have hd := (hasDerivAt_gaussianPDFReal_dx_mean hv_ne z y).const_mul (g z)
    rwa [Real.coe_toNNReal _ hTt.le] at hd
  · intro y hy z
    have hpdf_nn : 0 ≤ gaussianPDFReal y (Real.toNNReal (T - t)) z := gaussianPDFReal_nonneg _ _ _
    rw [abs_mul, abs_of_nonneg hpdf_nn]
    calc |((z - y) ^ 2 / (T - t) ^ 2 - 1 / (T - t))| *
            gaussianPDFReal y (Real.toNNReal (T - t)) z
        ≤ (B * (1 + |z - y| ^ 4)) * gaussianPDFReal y (Real.toNNReal (T - t)) z :=
          mul_le_mul_of_nonneg_right (abs_hessian_coeff_le hTt le_rfl (z - y)) hpdf_nn
      _ = B * ((1 + |z - y| ^ 4) * gaussianPDFReal y (Real.toNNReal (T - t)) z) := by ring
      _ ≤ B * (C * gaussianPDFReal 0 (NNReal.mk T hT.le) z) :=
          mul_le_mul_of_nonneg_left (hbox t ⟨le_rfl, le_rfl⟩ y ⟨hy.1.le, hy.2.le⟩ z) hB_nn
      _ = C * B * gaussianPDFReal 0 (NNReal.mk T hT.le) z := by ring

/-- Explicit integral formula for the second spatial derivative
`deriv (fun y ↦ deriv (backwardHeatFlow T g t) y) x`. -/
theorem deriv_deriv_backwardHeatFlow_x {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    deriv (fun y ↦ deriv (backwardHeatFlow T g t) y) x =
      ∫ z, g z * (((z - x) ^ 2 / (T - t) ^ 2 - 1 / (T - t)) *
        gaussianPDFReal x (Real.toNNReal (T - t)) z) :=
  (hasDerivAt_deriv_backwardHeatFlow_x hT hg ht x).deriv

/-- Temporal differentiability of `backwardHeatFlow`: for `g ∈ L¹(gaussianReal 0 T)`, `t ∈ (0, T)`,
and `x ∈ ℝ`, `s ↦ backwardHeatFlow T g s x` is differentiable at `t` with explicit time-derivative
kernel integral. -/
theorem hasDerivAt_backwardHeatFlow_t {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun s ↦ backwardHeatFlow T g s x)
      (∫ z, g z * ((1 / (2 * (T - t)) - (z - x) ^ 2 / (2 * (T - t) ^ 2)) *
        gaussianPDFReal x (Real.toNNReal (T - t)) z)) t := by
  let t₀ : ℝ := t / 2
  let t₁ : ℝ := (t + T) / 2
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith [ht.1]
  have ht₀₁ : t₀ ≤ t₁ := by dsimp [t₀, t₁]; linarith [ht.2]
  have ht₁ : t₁ < T := by dsimp [t₁]; linarith [ht.2]
  have hTt₁ : 0 < T - t₁ := sub_pos.mpr ht₁
  let B : ℝ := (1 / 2) * (1 / (T - t₁) ^ 2 + 1 / (T - t₁))
  have hB_pos : 0 < B := mul_pos (by norm_num)
    (add_pos (div_pos one_pos (sq_pos_of_pos hTt₁)) (div_pos one_pos hTt₁))
  obtain ⟨C, hC_pos, hbox⟩ := exists_bound_one_add_abs_sub_pow_four_mul_gaussianPDFReal_box
    (R := |x|) ht₀ ht₀₁ ht₁
  have hg_meas := aestronglyMeasurable_of_integrable_gaussianReal_zero_horizon hT hg
  have hM_int :
      Integrable (fun z ↦ (C * B) * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z) := by
    simpa only [mul_assoc] using
      (integrable_abs_mul_gaussianPDFReal_zero_horizon hT hg).const_mul (C * B)
  have hF'_meas : AEStronglyMeasurable
      (fun z ↦ g z * ((1 / (2 * (T - t)) - (z - x) ^ 2 / (2 * (T - t) ^ 2)) *
        gaussianPDFReal x (Real.toNNReal (T - t)) z)) volume :=
    hg_meas.mul (((measurable_const.sub
      (((measurable_id.sub_const x).pow_const 2).div_const _))).mul
        (measurable_gaussianPDFReal _ _)).aestronglyMeasurable
  have hs_nhds : Ioo t₀ t₁ ∈ 𝓝 t :=
    Ioo_mem_nhds (by dsimp [t₀]; linarith [ht.1]) (by dsimp [t₁]; linarith [ht.2])
  simp_rw [backwardHeatFlow_apply]
  refine hasDerivAt_integral_of_box_bound hT (g := g)
    (F := fun s z ↦ gaussianPDFReal x (Real.toNNReal (T - s)) z)
    (F' := fun s z ↦
      (1 / (2 * (T - s)) - (z - x) ^ 2 / (2 * (T - s) ^ 2)) *
        gaussianPDFReal x (Real.toNNReal (T - s)) z)
    hs_nhds
    (Eventually.of_forall fun s ↦ hg_meas.mul (measurable_gaussianPDFReal _ _).aestronglyMeasurable)
    (integrable_backwardGaussianHeatFlow_kernel hT hg ht x) hF'_meas ?_
    ⟨C * B, mul_pos hC_pos hB_pos, hM_int, ?_⟩
  · intro z s hs
    exact (hasDerivAt_gaussianPDFReal_time ⟨lt_trans ht₀ hs.1, lt_trans hs.2 ht₁⟩ x z).const_mul
      (g z)
  · intro s hs z
    have hTs_ge : T - t₁ ≤ T - s := sub_le_sub_left hs.2.le T
    have hpdf_nn : 0 ≤ gaussianPDFReal x (Real.toNNReal (T - s)) z := gaussianPDFReal_nonneg _ _ _
    rw [abs_mul, abs_of_nonneg hpdf_nn]
    calc |1 / (2 * (T - s)) - (z - x) ^ 2 / (2 * (T - s) ^ 2)| *
            gaussianPDFReal x (Real.toNNReal (T - s)) z
        ≤ (B * (1 + |z - x| ^ 4)) * gaussianPDFReal x (Real.toNNReal (T - s)) z :=
          mul_le_mul_of_nonneg_right (abs_time_coeff_le hTt₁ hTs_ge (z - x)) hpdf_nn
      _ = B * ((1 + |z - x| ^ 4) * gaussianPDFReal x (Real.toNNReal (T - s)) z) := by ring
      _ ≤ B * (C * gaussianPDFReal 0 (NNReal.mk T hT.le) z) :=
          mul_le_mul_of_nonneg_left
            (hbox s ⟨hs.1.le, hs.2.le⟩ x ⟨neg_abs_le x, le_abs_self x⟩ z) hB_pos.le
      _ = C * B * gaussianPDFReal 0 (NNReal.mk T hT.le) z := by ring

/-- Explicit integral formula for the time derivative
`deriv (fun s ↦ backwardHeatFlow T g s x) t`. -/
theorem deriv_backwardHeatFlow_t {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ backwardHeatFlow T g s x) t =
      ∫ z, g z * ((1 / (2 * (T - t)) - (z - x) ^ 2 / (2 * (T - t) ^ 2)) *
        gaussianPDFReal x (Real.toNNReal (T - t)) z) :=
  (hasDerivAt_backwardHeatFlow_t hT hg ht x).deriv

/-- **Backward Heat Equation**: for every `g ∈ L¹(gaussianReal 0 T)` (`0 < T`), `t ∈ (0, T)`,
and `x ∈ ℝ`, `backwardHeatFlow T g` solves
`∂_t u(t, x) + (1 / 2) ∂_{xx} u(t, x) = 0`. -/
theorem backwardHeatFlow_heat_eq {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ backwardHeatFlow T g s x) t +
      (1 / 2) * deriv (fun y ↦ deriv (backwardHeatFlow T g t) y) x = 0 := by
  have hTt : 0 < T - t := sub_pos.mpr ht.2
  have hdt := deriv_backwardHeatFlow_t hT hg ht x
  have hdxx := deriv_deriv_backwardHeatFlow_x hT hg ht x
  let Mt : ℝ := (1 / 2) * (1 / (T - t) ^ 2 + 1 / (T - t))
  have hMt_nn : 0 ≤ Mt := mul_nonneg (by norm_num)
    (add_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (div_nonneg zero_le_one hTt.le))
  have int_t : Integrable (fun z ↦
      g z * ((1 / (2 * (T - t)) - (z - x) ^ 2 / (2 * (T - t) ^ 2)) *
        gaussianPDFReal x (Real.toNNReal (T - t)) z)) :=
    integrable_weighted_gaussianHeatFlow_kernel hT hg ht x
      (w := fun s y z ↦ 1 / (2 * (T - s)) - (z - y) ^ 2 / (2 * (T - s) ^ 2))
      (measurable_const.sub (((measurable_id.sub_const x).pow_const 2).div_const _))
      hMt_nn fun z ↦ abs_time_coeff_le hTt le_rfl (z - x)
  let Mxx : ℝ := 1 / (T - t) ^ 2 + 1 / (T - t)
  have hMxx_nn : 0 ≤ Mxx := add_nonneg (div_nonneg zero_le_one (sq_nonneg _))
    (div_nonneg zero_le_one hTt.le)
  have int_xx : Integrable (fun z ↦
      g z * (((z - x) ^ 2 / (T - t) ^ 2 - 1 / (T - t)) *
        gaussianPDFReal x (Real.toNNReal (T - t)) z)) :=
    integrable_weighted_gaussianHeatFlow_kernel hT hg ht x
      (w := fun s y z ↦ (z - y) ^ 2 / (T - s) ^ 2 - 1 / (T - s))
      ((((measurable_id.sub_const x).pow_const 2).div_const _).sub_const _)
      hMxx_nn fun z ↦ abs_hessian_coeff_le hTt le_rfl (z - x)
  rw [hdt, hdxx, ← integral_const_mul (1 / 2), ← integral_add int_t (int_xx.const_mul (1 / 2))]
  convert integral_zero ℝ ℝ with z
  have hTt_ne : T - t ≠ 0 := hTt.ne'
  field_simp
  ring

private lemma continuousOn_prod_gaussianHeatFlow_weighted {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) {w : ℝ → ℝ → ℝ → ℝ}
    (hw_cont : ∀ z, ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 z) (Ioo 0 T ×ˢ univ))
    (hw_meas : ∀ t ∈ Ioo 0 T, ∀ x : ℝ, Measurable (w t x))
    (hw_box : ∀ t₀ t₁ R : ℝ, 0 < t₀ → t₀ ≤ t₁ → t₁ < T →
      ∃ B ≥ 0, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc (-R) R, ∀ z, |w t x z| ≤ B * (1 + |z - x| ^ 4)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z, g z * (w p.1 p.2 z *
      gaussianPDFReal p.2 (Real.toNNReal (T - p.1)) z)) (Ioo 0 T ×ˢ univ) := by
  intro p₀ hp₀
  rcases hp₀ with ⟨ht₀, _⟩
  let a : ℝ := p₀.1 / 2
  let b : ℝ := (p₀.1 + T) / 2
  let R : ℝ := |p₀.2| + 1
  have ha : 0 < a := by dsimp [a]; linarith [ht₀.1]
  have hab : a ≤ b := by dsimp [a, b]; linarith [ht₀.2]
  have hb : b < T := by dsimp [b]; linarith [ht₀.2]
  obtain ⟨B, hB_nonneg, hB⟩ := hw_box a b R ha hab hb
  obtain ⟨C, _, hInt, hbox⟩ :=
    exists_integrable_bound_backwardHeatFlow_box (R := R) hT ha hab hb hg
  have hg_meas := aestronglyMeasurable_of_integrable_gaussianReal_zero_horizon hT hg
  have h_nhds : (Ioo a b ×ˢ Ioo (-R) R) ∈ 𝓝 p₀ :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by dsimp [a]; linarith [ht₀.1], by dsimp [b]; linarith [ht₀.2]⟩,
       ⟨by dsimp [R]; linarith [neg_abs_le p₀.2], by dsimp [R]; linarith [le_abs_self p₀.2]⟩⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (μ := volume)
    (bound := fun z ↦ B * (C * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z)) ?_ ?_
    (hInt.const_mul B) ?_
  · filter_upwards [h_nhds] with p hp
    have hp_t : p.1 ∈ Ioo 0 T := ⟨lt_trans ha hp.1.1, lt_trans hp.1.2 hb⟩
    exact hg_meas.mul
      ((hw_meas p.1 hp_t p.2).mul (measurable_gaussianPDFReal _ _)).aestronglyMeasurable
  · filter_upwards [h_nhds] with p hp
    refine ae_of_all _ fun z ↦ ?_
    have hpdf_nn : 0 ≤ gaussianPDFReal p.2 (Real.toNNReal (T - p.1)) z :=
      gaussianPDFReal_nonneg _ _ _
    have h1 : |w p.1 p.2 z| ≤ B * (1 + |z - p.2| ^ 4) :=
      hB p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 ⟨hp.2.1.le, hp.2.2.le⟩ z
    have h2 := hbox p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 ⟨hp.2.1.le, hp.2.2.le⟩ z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpdf_nn]
    calc |g z| * (|w p.1 p.2 z| * gaussianPDFReal p.2 (Real.toNNReal (T - p.1)) z)
        ≤ |g z| * ((B * (1 + |z - p.2| ^ 4)) *
            gaussianPDFReal p.2 (Real.toNNReal (T - p.1)) z) := by
          gcongr
      _ = B * (|g z| * (1 + |z - p.2| ^ 4) *
            gaussianPDFReal p.2 (Real.toNNReal (T - p.1)) z) := by
          ring
      _ ≤ B * (C * |g z| * gaussianPDFReal 0 (NNReal.mk T hT.le) z) :=
          mul_le_mul_of_nonneg_left h2 hB_nonneg
  · refine ae_of_all _ fun z ↦ ?_
    have hopen : IsOpen (Ioo 0 T ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hw_at : ContinuousAt (fun p : ℝ × ℝ ↦ w p.1 p.2 z) p₀ :=
      (hw_cont z).continuousAt (hopen.mem_nhds ⟨ht₀, trivial⟩)
    have hpdf_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        (Real.sqrt (2 * π * (T - p.1)))⁻¹ * rexp (-(z - p.2) ^ 2 / (2 * (T - p.1))))
        (Ioo 0 T ×ˢ univ) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop)) fun p hp ↦ ?_
        exact (Real.sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hp.1.2))).ne'
      · refine ContinuousOn.rexp (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_)
        exact (mul_pos two_pos (sub_pos.mpr hp.1.2)).ne'
    have hev_pdf : (fun p : ℝ × ℝ ↦ gaussianPDFReal p.2 (Real.toNNReal (T - p.1)) z) =ᶠ[𝓝 p₀]
        fun p : ℝ × ℝ ↦ (Real.sqrt (2 * π * (T - p.1)))⁻¹ *
          rexp (-(z - p.2) ^ 2 / (2 * (T - p.1))) := by
      filter_upwards [h_nhds] with p hp
      have hTp : 0 ≤ T - p.1 := (sub_pos.mpr (lt_trans hp.1.2 hb)).le
      rw [gaussianPDFReal_def, Real.coe_toNNReal (T - p.1) hTp]
    have hpdf_at : ContinuousAt (fun p : ℝ × ℝ ↦
        gaussianPDFReal p.2 (Real.toNNReal (T - p.1)) z) p₀ :=
      (hpdf_cont.continuousAt (hopen.mem_nhds ⟨ht₀, trivial⟩)).congr hev_pdf.symm
    exact continuousAt_const.mul (hw_at.mul hpdf_at)

/-- Joint continuity of `backwardHeatFlow T g` on `(0, T) × ℝ` for `g ∈ L¹(gaussianReal 0 T)`. -/
theorem continuousOn_backwardHeatFlow {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ backwardHeatFlow T g p.1 p.2) (Ioo 0 T ×ˢ univ) := by
  have h := continuousOn_prod_gaussianHeatFlow_weighted hT hg (w := fun _ _ _ ↦ 1)
    (fun _ ↦ continuousOn_const) (fun _ _ _ ↦ measurable_const)
    fun _ _ _ _ _ _ ↦ ⟨1, zero_le_one, fun _ _ x _ z ↦ by
      rw [abs_one, one_mul]
      linarith [pow_nonneg (abs_nonneg (z - x)) 4]⟩
  simpa only [one_mul, backwardHeatFlow_apply] using h

/-- Joint continuity of the first spatial derivative `∂_x (backwardHeatFlow T g)` on
`(0, T) × ℝ`. -/
theorem continuousOn_deriv_backwardHeatFlow_x {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (backwardHeatFlow T g p.1) p.2) (Ioo 0 T ×ˢ univ) := by
  have h := continuousOn_prod_gaussianHeatFlow_weighted hT hg
    (w := fun t x z ↦ (z - x) / (T - t))
    (fun z ↦ ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ (sub_pos.mpr hp.1.2).ne')
    (fun t _ x ↦ (measurable_id.sub_const x).div_const _)
    fun t₀ t₁ R _ _ ht₁ ↦ ⟨1 / (T - t₁), div_nonneg zero_le_one (sub_pos.mpr ht₁).le,
      fun t ht x _ z ↦ by
        have hTt₁ : 0 < T - t₁ := sub_pos.mpr ht₁
        have hTt : 0 < T - t := lt_of_lt_of_le hTt₁ (sub_le_sub_left ht.2 T)
        rw [abs_div, abs_of_pos hTt]
        calc |z - x| / (T - t) ≤ (1 + |z - x| ^ 4) / (T - t₁) :=
              div_le_div₀ (by linarith [pow_nonneg (abs_nonneg (z - x)) 4])
                (abs_le_one_add_pow_four _) hTt₁ (sub_le_sub_left ht.2 T)
          _ = 1 / (T - t₁) * (1 + |z - x| ^ 4) := by ring⟩
  refine h.congr fun p hp ↦ ?_
  exact deriv_backwardHeatFlow_x hT hg hp.1 p.2

/-- Joint continuity of the second spatial derivative `∂_{xx} (backwardHeatFlow T g)` on
`(0, T) × ℝ`. -/
theorem continuousOn_deriv_deriv_backwardHeatFlow_x {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (backwardHeatFlow T g p.1) y) p.2)
      (Ioo 0 T ×ˢ univ) := by
  have h := continuousOn_prod_gaussianHeatFlow_weighted hT hg
    (w := fun t x z ↦ (z - x) ^ 2 / (T - t) ^ 2 - 1 / (T - t))
    (fun z ↦ ContinuousOn.sub
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
        pow_ne_zero 2 (sub_pos.mpr hp.1.2).ne')
      (ContinuousOn.div continuousOn_const (by fun_prop) fun p hp ↦ (sub_pos.mpr hp.1.2).ne'))
    (fun t _ x ↦ (((measurable_id.sub_const x).pow_const 2).div_const _).sub_const _)
    fun t₀ t₁ R _ _ ht₁ ↦
      ⟨1 / (T - t₁) ^ 2 + 1 / (T - t₁),
        add_nonneg (div_nonneg zero_le_one (sq_nonneg _))
          (div_nonneg zero_le_one (sub_pos.mpr ht₁).le),
        fun t ht x _ z ↦
          abs_hessian_coeff_le (sub_pos.mpr ht₁) (sub_le_sub_left ht.2 T) (z - x)⟩
  refine h.congr fun p hp ↦ ?_
  exact deriv_deriv_backwardHeatFlow_x hT hg hp.1 p.2

/-- Joint continuity of the time derivative `∂_t (backwardHeatFlow T g)` on `(0, T) × ℝ`. -/
theorem continuousOn_deriv_backwardHeatFlow_t {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun s ↦ backwardHeatFlow T g s p.2) p.1)
      (Ioo 0 T ×ˢ univ) := by
  have h := (continuousOn_deriv_deriv_backwardHeatFlow_x hT hg).const_smul (-(1 / 2 : ℝ))
  refine h.congr fun p hp ↦ ?_
  have hpde := backwardHeatFlow_heat_eq hT hg hp.1 p.2
  change _ = -(1 / 2 : ℝ) * _
  linarith

end RegularityAndPDE

section PositivityAndWitnesses

/-- Nonnegativity preservation: if `g ≥ 0` everywhere, then `backwardHeatFlow T g t x ≥ 0`. -/
theorem backwardHeatFlow_nonneg {T : ℝ} {g : ℝ → ℝ} (hg : ∀ z, 0 ≤ g z) (t x : ℝ) :
    0 ≤ backwardHeatFlow T g t x := by
  rw [backwardHeatFlow_apply]
  exact integral_nonneg fun z ↦ mul_nonneg (hg z) (gaussianPDFReal_nonneg _ _ _)

/-- Strict positivity preservation: if `g ∈ L¹(gaussianReal 0 T)` satisfies `0 < g z` for all
`z : ℝ`, then `0 < backwardHeatFlow T g t x` for all `t ∈ (0, T)` and `x : ℝ`. -/
theorem backwardHeatFlow_pos {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 (NNReal.mk T hT.le))) (hg_pos : ∀ z, 0 < g z)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    0 < backwardHeatFlow T g t x := by
  have hint := integrable_backwardGaussianHeatFlow_kernel hT hg ht x
  have hTt : 0 < T - t := sub_pos.mpr ht.2
  have hv_ne : Real.toNNReal (T - t) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hTt.le]
    exact hTt.ne'
  have hpos : ∀ z, 0 < g z * gaussianPDFReal x (Real.toNNReal (T - t)) z := fun z ↦
    mul_pos (hg_pos z) (gaussianPDFReal_pos x (Real.toNNReal (T - t)) z hv_ne)
  rw [backwardHeatFlow_apply,
    integral_pos_iff_support_of_nonneg (fun z ↦ (hpos z).le) hint]
  have hsupp :
      Function.support (fun z ↦ g z * gaussianPDFReal x (Real.toNNReal (T - t)) z) = univ :=
    eq_univ_of_forall fun z ↦ (hpos z).ne'
  rw [hsupp]
  simp

/-- Constant datum witness `g = 1`: `backwardHeatFlow T 1 t x = 1` for all `t < T` and `x : ℝ`. -/
theorem backwardHeatFlow_one {T : ℝ} {t : ℝ} (ht : t < T) (x : ℝ) :
    backwardHeatFlow T 1 t x = 1 := by
  have hv_ne : Real.toNNReal (T - t) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ (sub_pos.mpr ht).le]
    exact (sub_pos.mpr ht).ne'
  simpa [backwardHeatFlow_apply] using integral_gaussianPDFReal_eq_one x hv_ne

/-- Constant datum witness `g ≡ c`: `backwardHeatFlow T (fun _ ↦ c) t x = c` for `t < T`. -/
theorem backwardHeatFlow_const {T : ℝ} (c : ℝ) {t : ℝ} (ht : t < T) (x : ℝ) :
    backwardHeatFlow T (fun _ ↦ c) t x = c := by
  have hv_ne : Real.toNNReal (T - t) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ (sub_pos.mpr ht).le]
    exact (sub_pos.mpr ht).ne'
  rw [backwardHeatFlow_apply, integral_const_mul, integral_gaussianPDFReal_eq_one x hv_ne, mul_one]

/-- Every exponential function `z ↦ Real.exp (c * z)` belongs to
`L¹(gaussianReal 0 (NNReal.mk T _))` (providing a concrete unbounded family of admissible data). -/
theorem integrable_exp_mul_gaussianReal_zero_horizon {T : ℝ} (hT : 0 < T) (c : ℝ) :
    Integrable (fun z ↦ rexp (c * z)) (gaussianReal 0 (NNReal.mk T hT.le)) :=
  integrable_exp_mul_gaussianReal c

/-- Closed-form exponential solution: for any `c : ℝ`, `t < T`, and `x : ℝ`,
`backwardHeatFlow T (fun z ↦ Real.exp (c * z)) t x = Real.exp (c * x + (T - t) * c ^ 2 / 2)`. -/
theorem backwardHeatFlow_exp {T : ℝ} (c : ℝ) {t : ℝ} (ht : t < T) (x : ℝ) :
    backwardHeatFlow T (fun z ↦ rexp (c * z)) t x = rexp (c * x + (T - t) * c ^ 2 / 2) := by
  rw [backwardHeatFlow_eq_integral_gaussianReal ht x]
  have hmgf := congr_fun
    (mgf_fun_id_gaussianReal (μ := x) (v := NNReal.mk (T - t) (sub_nonneg.mpr ht.le))) c
  rw [NNReal.coe_mk] at hmgf
  simpa [mgf, mul_comm c] using hmgf

/-- Explicit verification that the unbounded exponential witness `backwardHeatFlow T (exp (c * ·))`
solves the backward heat equation on `(0, T) × ℝ`. -/
theorem backwardHeatFlow_exp_heat_eq {T : ℝ} (hT : 0 < T) (c : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (x : ℝ) :
    deriv (fun s ↦ backwardHeatFlow T (fun z ↦ rexp (c * z)) s x) t +
      (1 / 2) * deriv (fun y ↦ deriv (backwardHeatFlow T (fun z ↦ rexp (c * z)) t) y) x = 0 :=
  backwardHeatFlow_heat_eq hT (integrable_exp_mul_gaussianReal_zero_horizon hT c) ht x

end PositivityAndWitnesses

end ProbabilityTheory

module

public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.Interval.Set.Infinite

/-!
# Second-Order Delayed Characteristic Quasipolynomials and History-Space Dimension

This module develops spectral stability, Hopf crossing, transversality, and infinite-dimensional
state-space obstructions for second-order linear retarded functional differential equations with a
single discrete delay $\tau \ge 0$:
$$x''(t) + \mu x'(t) + k x(t) + \gamma x(t - \tau) = 0.$$

## Main declarations

* Characteristic quasipolynomial & crossing frequency pair:
  `ODE.delayedCharPoly`, `ODE.delayedCharPoly_def`, `ODE.delayedCharPoly_apply`,
  `ODE.delayedCharPoly_zero_delay`, `ODE.delayedCharPoly_conj`,
  `ODE.delayedCharPoly_conj_eq_zero_iff`, `ODE.hasDerivAt_delayedCharPoly`,
  `ODE.delayedCharPoly_purelyImag_iff`, `ODE.delayedCrossBiquad`,
  `ODE.delayedCrossBiquad_def`, `ODE.delayedCrossBiquad_apply`,
  `ODE.delayedCrossBiquad_eq_zero_of_purelyImag`, `ODE.delayedBiquadDisc`,
  `ODE.delayedBiquadDisc_def`, `ODE.delayedBiquadDisc_apply`,
  `ODE.delayedCrossFreqPlus`, `ODE.delayedCrossFreqPlus_def`,
  `ODE.delayedCrossFreqMinus`, `ODE.delayedCrossFreqMinus_def`,
  `ODE.delayedCrossBiquad_eq_mul`, `ODE.delayedCrossBiquad_eq_zero_iff`.
* Hopf critical delay, transversality & spectral stability interval:
  `ODE.delayedCritTau`, `ODE.delayedCritTau_def`, `ODE.delayedCritTau_pos`,
  `ODE.delayedCharPoly_purelyImag_critTau_eq_zero`,
  `ODE.arccos_div_lt_delayedCritTau`,
  `ODE.delayedCharPoly_purelyImag_arccos_div_ne_zero`,
  `ODE.partialLambda_delayedCharPoly_purelyImag_ne_zero`,
  `ODE.re_hopfRatio_critTau_pos`,
  `ODE.forall_re_neg_of_delayedCharPoly_eq_zero_of_lt_critTau`,
  `ODE.forall_re_neg_of_delayedCharPoly_eq_zero_of_lt_critTau_of_sq_mul_le`,
  `ODE.exists_pos_of_delayedCharPoly_eq_zero_of_add_neg`,
  `ODE.forall_re_neg_of_delayedCharPoly_zero_delay_iff`.
* Retarded history-space infinite dimensionality:
  `ODE.not_finiteDimensional_continuousMap_Icc`,
  `ODE.isEmpty_linearEquiv_continuousMap_Icc`,
  `ODE.not_nonempty_continuousLinearEquiv_continuousMap_Icc`.
* Witnesses: `ODE.exists_delayedCharPoly_stability_and_crossing_witnesses`.

## References

* Mattia Coccolo, Miguel A. F. Sanjuán, *Nonlinear delayed forcing drives a non-delayed Duffing
  oscillator*, arXiv:2309.07512 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Real Set
open scoped Topology

namespace ODE

/-! ### 1. Second-Order Delayed Characteristic Quasipolynomial and Crossing Frequencies -/

section CharacteristicQuasipolynomial

/-- The second-order retarded characteristic quasipolynomial
$F(\mu, k, \gamma, \tau; z) = z^2 + \mu z + k + \gamma e^{-z \tau}$. -/
noncomputable def delayedCharPoly (μ k γ τ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + (μ : ℂ) * z + (k : ℂ) + (γ : ℂ) * Complex.exp (-z * (τ : ℂ))

/-- Definitional unfolding of `ODE.delayedCharPoly`. -/
theorem delayedCharPoly_def (μ k γ τ : ℝ) (z : ℂ) :
    delayedCharPoly μ k γ τ z =
      z ^ 2 + (μ : ℂ) * z + (k : ℂ) + (γ : ℂ) * Complex.exp (-z * (τ : ℂ)) := rfl

/-- Pointwise evaluation formula for `ODE.delayedCharPoly`. -/
@[simp, grind =]
theorem delayedCharPoly_apply (μ k γ τ : ℝ) (z : ℂ) :
    delayedCharPoly μ k γ τ z =
      z ^ 2 + (μ : ℂ) * z + (k : ℂ) + (γ : ℂ) * Complex.exp (-z * (τ : ℂ)) := rfl

/-- At zero delay $\tau = 0$, the characteristic quasipolynomial reduces to the quadratic
$z^2 + \mu z + (k + \gamma)$. -/
theorem delayedCharPoly_zero_delay (μ k γ : ℝ) (z : ℂ) :
    delayedCharPoly μ k γ 0 z = z ^ 2 + (μ : ℂ) * z + ((k + γ : ℝ) : ℂ) := by
  simp only [delayedCharPoly_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, Complex.ofReal_add]
  ring

/-- Complex conjugation equivariance of `ODE.delayedCharPoly` for real parameters. -/
theorem delayedCharPoly_conj (μ k γ τ : ℝ) (z : ℂ) :
    delayedCharPoly μ k γ τ (starRingEnd ℂ z) = starRingEnd ℂ (delayedCharPoly μ k γ τ z) := by
  simp only [delayedCharPoly_apply, map_add, map_pow, map_mul, Complex.conj_ofReal]
  rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]

/-- Complex conjugation invariance of roots of `ODE.delayedCharPoly`. -/
theorem delayedCharPoly_conj_eq_zero_iff (μ k γ τ : ℝ) (z : ℂ) :
    delayedCharPoly μ k γ τ (starRingEnd ℂ z) = 0 ↔ delayedCharPoly μ k γ τ z = 0 := by
  rw [delayedCharPoly_conj, map_eq_zero]

/-- Complex derivative of $z \mapsto F(\mu, k, \gamma, \tau; z)$ with respect to $z$. -/
theorem hasDerivAt_delayedCharPoly (μ k γ τ : ℝ) (z : ℂ) :
    HasDerivAt (delayedCharPoly μ k γ τ)
      (2 * z + (μ : ℂ) - (γ : ℂ) * (τ : ℂ) * Complex.exp (-z * (τ : ℂ))) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2 + (μ : ℂ) * w + (k : ℂ)) (2 * z + (μ : ℂ)) z := by
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
    have hmul : HasDerivAt (fun w : ℂ ↦ (μ : ℂ) * w) (μ : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (μ : ℂ)
    exact ((hsq.add hmul).add_const (k : ℂ)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun w : ℂ ↦ (γ : ℂ) * Complex.exp (-w * (τ : ℂ)))
      ((γ : ℂ) * (Complex.exp (-z * (τ : ℂ)) * (-(τ : ℂ)))) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (τ : ℂ)
    exact hlin.cexp.const_mul (γ : ℂ)
  exact (h1.add h2).congr_deriv (by ring)

/-- Routh–Hurwitz criterion at $\tau = 0$: every root of $z^2 + \mu z + (k + \gamma) = 0$ has
strictly negative real part if and only if $0 < \mu$ and $0 < k + \gamma$. -/
theorem forall_re_neg_of_delayedCharPoly_zero_delay_iff (μ k γ : ℝ) :
    (∀ z : ℂ, delayedCharPoly μ k γ 0 z = 0 → z.re < 0) ↔ 0 < μ ∧ 0 < k + γ := by
  simpa only [delayedCharPoly_zero_delay] using forall_re_neg_of_quadratic_iff μ (k + γ)

/-- Real-part separation for $F(\mu, k, \gamma, \tau; z) = 0$ on $z = x + i y$. -/
theorem delayedCharPoly_re (μ k γ τ : ℝ) (z : ℂ) :
    (delayedCharPoly μ k γ τ z).re =
      z.re ^ 2 - z.im ^ 2 + μ * z.re + k +
        γ * Real.exp (-z.re * τ) * Real.cos (z.im * τ) := by
  have hexp : (-z * (τ : ℂ)).re = -z.re * τ := by
    simp [Complex.mul_re]
  have him : (-z * (τ : ℂ)).im = -(z.im * τ) := by
    simp [Complex.mul_im]
  rw [delayedCharPoly_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, sq, Complex.exp_re, hexp, him, Real.cos_neg]
  ring

/-- Imaginary-part separation for $F(\mu, k, \gamma, \tau; z) = 0$ on $z = x + i y$. -/
theorem delayedCharPoly_im (μ k γ τ : ℝ) (z : ℂ) :
    (delayedCharPoly μ k γ τ z).im =
      z.im * (2 * z.re + μ) - γ * Real.exp (-z.re * τ) * Real.sin (z.im * τ) := by
  have hexp : (-z * (τ : ℂ)).re = -z.re * τ := by
    simp [Complex.mul_re]
  have him : (-z * (τ : ℂ)).im = -(z.im * τ) := by
    simp [Complex.mul_im]
  rw [delayedCharPoly_apply]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, sq, Complex.exp_im, hexp, him, Real.sin_neg]
  ring

/-- System of real and imaginary equations equivalent to $F(\mu, k, \gamma, \tau; z) = 0$. -/
theorem delayedCharPoly_eq_zero_iff_re_im (μ k γ τ : ℝ) (z : ℂ) :
    delayedCharPoly μ k γ τ z = 0 ↔
      z.re ^ 2 - z.im ^ 2 + μ * z.re + k + γ * Real.exp (-z.re * τ) * Real.cos (z.im * τ) = 0 ∧
      z.im * (2 * z.re + μ) - γ * Real.exp (-z.re * τ) * Real.sin (z.im * τ) = 0 := by
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im, delayedCharPoly_re, delayedCharPoly_im]

/-- Characterization of purely imaginary characteristic roots $z = i \omega$
($\omega \in \mathbb{R}$): $F(\mu, k, \gamma, \tau; i\omega) = 0$ iff
$\omega^2 - k = \gamma\cos(\omega\tau)$ and $\mu\omega = \gamma\sin(\omega\tau)$. -/
theorem delayedCharPoly_purelyImag_iff (μ k γ τ ω : ℝ) :
    delayedCharPoly μ k γ τ ((ω : ℂ) * Complex.I) = 0 ↔
      ω ^ 2 - k = γ * Real.cos (ω * τ) ∧ μ * ω = γ * Real.sin (ω * τ) := by
  rw [delayedCharPoly_eq_zero_iff_re_im]
  have hre : ((ω : ℂ) * Complex.I).re = 0 := by simp
  have him : ((ω : ℂ) * Complex.I).im = ω := by simp
  rw [hre, him]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one,
    add_zero, zero_sub]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- The **biquadratic crossing equation residual**
$B(\mu, k, \gamma; \omega) = (\omega^2 - k)^2 + (\mu\omega)^2 - \gamma^2$. -/
def delayedCrossBiquad (μ k γ ω : ℝ) : ℝ :=
  (ω ^ 2 - k) ^ 2 + (μ * ω) ^ 2 - γ ^ 2

/-- Definitional unfolding of `ODE.delayedCrossBiquad`. -/
theorem delayedCrossBiquad_def (μ k γ ω : ℝ) :
    delayedCrossBiquad μ k γ ω = (ω ^ 2 - k) ^ 2 + (μ * ω) ^ 2 - γ ^ 2 := rfl

/-- Pointwise evaluation formula for `ODE.delayedCrossBiquad`. -/
@[simp, grind =]
theorem delayedCrossBiquad_apply (μ k γ ω : ℝ) :
    delayedCrossBiquad μ k γ ω = (ω ^ 2 - k) ^ 2 + (μ * ω) ^ 2 - γ ^ 2 := rfl

/-- Every purely imaginary characteristic root $i\omega$ solves the biquadratic crossing equation
$(\omega^2 - k)^2 + (\mu\omega)^2 = \gamma^2$. -/
theorem delayedCrossBiquad_eq_zero_of_purelyImag {μ k γ τ ω : ℝ}
    (h : delayedCharPoly μ k γ τ ((ω : ℂ) * Complex.I) = 0) :
    delayedCrossBiquad μ k γ ω = 0 := by
  obtain ⟨h1, h2⟩ := (delayedCharPoly_purelyImag_iff μ k γ τ ω).mp h
  rw [delayedCrossBiquad_apply, h1, h2]
  linear_combination γ ^ 2 * Real.cos_sq_add_sin_sq (ω * τ)

/-- The **biquadratic discriminant** $\Delta(\mu, k, \gamma) = (2 k - \mu^2)^2 - 4(k^2 - \gamma^2)
= 4\gamma^2 - 4 k \mu^2 + \mu^4$ of the crossing equation in $\omega^2$. -/
def delayedBiquadDisc (μ k γ : ℝ) : ℝ :=
  (2 * k - μ ^ 2) ^ 2 - 4 * (k ^ 2 - γ ^ 2)

/-- Definitional unfolding of `ODE.delayedBiquadDisc`. -/
theorem delayedBiquadDisc_def (μ k γ : ℝ) :
    delayedBiquadDisc μ k γ = (2 * k - μ ^ 2) ^ 2 - 4 * (k ^ 2 - γ ^ 2) := rfl

/-- Pointwise evaluation formula for `ODE.delayedBiquadDisc`. -/
@[simp, grind =]
theorem delayedBiquadDisc_apply (μ k γ : ℝ) :
    delayedBiquadDisc μ k γ = (2 * k - μ ^ 2) ^ 2 - 4 * (k ^ 2 - γ ^ 2) := rfl

/-- Expanded algebraic identity $\Delta(\mu, k, \gamma) = 4\gamma^2 - 4 k \mu^2 + \mu^4$. -/
theorem delayedBiquadDisc_eq (μ k γ : ℝ) :
    delayedBiquadDisc μ k γ = 4 * γ ^ 2 - 4 * k * μ ^ 2 + μ ^ 4 := by
  rw [delayedBiquadDisc_apply]; ring

/-- Larger positive crossing frequency $\omega_+$ solving
$(\omega^2 - k)^2 + (\mu\omega)^2 = \gamma^2$. -/
noncomputable def delayedCrossFreqPlus (μ k γ : ℝ) : ℝ :=
  Real.sqrt (((2 * k - μ ^ 2) + Real.sqrt (delayedBiquadDisc μ k γ)) / 2)

/-- Definitional unfolding of `ODE.delayedCrossFreqPlus`. -/
theorem delayedCrossFreqPlus_def (μ k γ : ℝ) :
    delayedCrossFreqPlus μ k γ =
      Real.sqrt (((2 * k - μ ^ 2) + Real.sqrt (delayedBiquadDisc μ k γ)) / 2) := rfl

/-- Smaller positive crossing frequency $\omega_-$ solving
$(\omega^2 - k)^2 + (\mu\omega)^2 = \gamma^2$. -/
noncomputable def delayedCrossFreqMinus (μ k γ : ℝ) : ℝ :=
  Real.sqrt (((2 * k - μ ^ 2) - Real.sqrt (delayedBiquadDisc μ k γ)) / 2)

/-- Definitional unfolding of `ODE.delayedCrossFreqMinus`. -/
theorem delayedCrossFreqMinus_def (μ k γ : ℝ) :
    delayedCrossFreqMinus μ k γ =
      Real.sqrt (((2 * k - μ ^ 2) - Real.sqrt (delayedBiquadDisc μ k γ)) / 2) := rfl

private lemma sqrt_delayedBiquadDisc_lt_of_abs_lt {μ k γ : ℝ} (hγk : |γ| < k)
    (hm : μ ^ 2 < 2 * k) (hdisc : 0 ≤ delayedBiquadDisc μ k γ) :
    Real.sqrt (delayedBiquadDisc μ k γ) < 2 * k - μ ^ 2 := by
  have hk_sq : γ ^ 2 < k ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos ((abs_nonneg γ).trans_lt hγk)]; exact hγk)
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * k - μ ^ 2)]
  refine Real.sqrt_lt_sqrt hdisc ?_
  rw [delayedBiquadDisc_apply]; linarith

/-- When $|\gamma| < k$, $\mu^2 < 2k$, and $\Delta > 0$, both $\omega_+^2$ and $\omega_-^2$ are
strictly positive and satisfy $0 < \omega_- < \omega_+$. -/
theorem delayedCrossFreqMinus_pos_and_lt_plus {μ k γ : ℝ}
    (hγk : |γ| < k) (hm : μ ^ 2 < 2 * k) (hdisc : 0 < delayedBiquadDisc μ k γ) :
    0 < delayedCrossFreqMinus μ k γ ∧
    delayedCrossFreqMinus μ k γ < delayedCrossFreqPlus μ k γ := by
  have hlt := sqrt_delayedBiquadDisc_lt_of_abs_lt hγk hm hdisc.le
  have hsqrt_pos : 0 < Real.sqrt (delayedBiquadDisc μ k γ) := Real.sqrt_pos.mpr hdisc
  have hm_pos : 0 < delayedCrossFreqMinus μ k γ := by
    rw [delayedCrossFreqMinus_def]; exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨hm_pos, ?_⟩
  rw [delayedCrossFreqMinus_def, delayedCrossFreqPlus_def]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- Squared value of $\omega_+$ when $\mu^2 \le 2k$. -/
theorem delayedCrossFreqPlus_sq {μ k γ : ℝ} (hm : μ ^ 2 ≤ 2 * k) :
    delayedCrossFreqPlus μ k γ ^ 2 =
      ((2 * k - μ ^ 2) + Real.sqrt (delayedBiquadDisc μ k γ)) / 2 := by
  rw [delayedCrossFreqPlus_def]
  exact Real.sq_sqrt (by linarith [Real.sqrt_nonneg (delayedBiquadDisc μ k γ)])

/-- Squared value of $\omega_-$ when $|\gamma| < k$, $\mu^2 < 2k$, and $0 \le \Delta$. -/
theorem delayedCrossFreqMinus_sq {μ k γ : ℝ} (hγk : |γ| < k) (hm : μ ^ 2 < 2 * k)
    (hdisc : 0 ≤ delayedBiquadDisc μ k γ) :
    delayedCrossFreqMinus μ k γ ^ 2 =
      ((2 * k - μ ^ 2) - Real.sqrt (delayedBiquadDisc μ k γ)) / 2 := by
  have hlt := sqrt_delayedBiquadDisc_lt_of_abs_lt hγk hm hdisc
  rw [delayedCrossFreqMinus_def]
  exact Real.sq_sqrt (by linarith)

/-- Complete biquadratic factorization
$(\omega^2 - k)^2 + (\mu\omega)^2 - \gamma^2 = (\omega^2 - \omega_+^2)(\omega^2 - \omega_-^2)$. -/
theorem delayedCrossBiquad_eq_mul {μ k γ : ℝ}
    (hγk : |γ| < k) (hm : μ ^ 2 < 2 * k) (hdisc : 0 ≤ delayedBiquadDisc μ k γ) (ω : ℝ) :
    delayedCrossBiquad μ k γ ω =
      (ω ^ 2 - delayedCrossFreqPlus μ k γ ^ 2) * (ω ^ 2 - delayedCrossFreqMinus μ k γ ^ 2) := by
  rw [delayedCrossBiquad_apply, delayedCrossFreqPlus_sq hm.le,
    delayedCrossFreqMinus_sq hγk hm hdisc]
  have hsq : Real.sqrt (delayedBiquadDisc μ k γ) ^ 2 = delayedBiquadDisc μ k γ := Real.sq_sqrt hdisc
  simp only [delayedBiquadDisc_apply] at hsq ⊢
  linear_combination (1 / 4 : ℝ) * hsq

/-- Classification of real roots of $(\omega^2 - k)^2 + (\mu\omega)^2 = \gamma^2$ as
$\pm \omega_+$ and $\pm \omega_-$. -/
theorem delayedCrossBiquad_eq_zero_iff {μ k γ : ℝ}
    (hγk : |γ| < k) (hm : μ ^ 2 < 2 * k) (hdisc : 0 < delayedBiquadDisc μ k γ) (ω : ℝ) :
    delayedCrossBiquad μ k γ ω = 0 ↔
      ω = delayedCrossFreqPlus μ k γ ∨ ω = -delayedCrossFreqPlus μ k γ ∨
      ω = delayedCrossFreqMinus μ k γ ∨ ω = -delayedCrossFreqMinus μ k γ := by
  rw [delayedCrossBiquad_eq_mul hγk hm hdisc.le ω, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg, or_assoc]

/-- When $k \mu^2 < \gamma^2$, one has $\Delta(\mu, k, \gamma) > 0$ and $\omega_+^2 > k$. -/
theorem k_lt_delayedCrossFreqPlus_sq {μ k γ : ℝ} (hkμ : k * μ ^ 2 < γ ^ 2) (hm : μ ^ 2 ≤ 2 * k) :
    0 < delayedBiquadDisc μ k γ ∧ k < delayedCrossFreqPlus μ k γ ^ 2 := by
  have hdisc : 0 < delayedBiquadDisc μ k γ := by
    rw [delayedBiquadDisc_eq]
    nlinarith [sq_nonneg (μ ^ 2)]
  have hlt : μ ^ 2 < Real.sqrt (delayedBiquadDisc μ k γ) := by
    rw [← Real.sqrt_sq (sq_nonneg μ)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [delayedBiquadDisc_eq, show (μ ^ 2) ^ 2 = μ ^ 4 by ring]
    linarith
  refine ⟨hdisc, ?_⟩
  rw [delayedCrossFreqPlus_sq hm]
  linarith

end CharacteristicQuasipolynomial

/-! ### 2. Critical Hopf Delay, Transversality, and Sharp Spectral Stability Interval -/

section CriticalDelayAndStability

/-- Smallest positive critical Hopf delay $\tau_{\mathrm{crit}}$ associated to $\omega_+$ for
$\gamma < 0$ and $\mu > 0$:
$$\tau_{\mathrm{crit}} = \frac{2\pi - \arccos\bigl((\omega_+^2 - k) / \gamma\bigr)}{\omega_+}.$$ -/
noncomputable def delayedCritTau (μ k γ : ℝ) : ℝ :=
  (2 * Real.pi - Real.arccos ((delayedCrossFreqPlus μ k γ ^ 2 - k) / γ)) /
    delayedCrossFreqPlus μ k γ

/-- Definitional unfolding of `ODE.delayedCritTau`. -/
theorem delayedCritTau_def (μ k γ : ℝ) :
    delayedCritTau μ k γ =
      (2 * Real.pi - Real.arccos ((delayedCrossFreqPlus μ k γ ^ 2 - k) / γ)) /
        delayedCrossFreqPlus μ k γ := rfl

private lemma delayedCrossFreqPlus_biquad {μ k γ : ℝ}
    (hm : μ ^ 2 ≤ 2 * k) (hdisc : 0 ≤ delayedBiquadDisc μ k γ) :
    (delayedCrossFreqPlus μ k γ ^ 2 - k) ^ 2 + (μ * delayedCrossFreqPlus μ k γ) ^ 2 = γ ^ 2 := by
  rw [mul_pow, delayedCrossFreqPlus_sq hm]
  have hsq : Real.sqrt (delayedBiquadDisc μ k γ) ^ 2 = delayedBiquadDisc μ k γ := Real.sq_sqrt hdisc
  simp only [delayedBiquadDisc_apply] at hsq ⊢
  linear_combination (1 / 4 : ℝ) * hsq

private lemma crit_cos_mem_Ioo {μ k γ : ℝ} (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k)
    (hm : μ ^ 2 < 2 * k) (hdisc : 0 < delayedBiquadDisc μ k γ) :
    (delayedCrossFreqPlus μ k γ ^ 2 - k) / γ ∈ Ioo (-1 : ℝ) 1 := by
  have hω_pos : 0 < delayedCrossFreqPlus μ k γ :=
    (delayedCrossFreqMinus_pos_and_lt_plus (by rwa [abs_of_neg hγ]) hm hdisc).1.trans
      (delayedCrossFreqMinus_pos_and_lt_plus (by rwa [abs_of_neg hγ]) hm hdisc).2
  have hb := delayedCrossFreqPlus_biquad hm.le hdisc.le
  have hstrict : (delayedCrossFreqPlus μ k γ ^ 2 - k) ^ 2 < γ ^ 2 := by
    have hμω : 0 < (μ * delayedCrossFreqPlus μ k γ) ^ 2 := pow_pos (mul_pos hμ hω_pos) 2
    linarith
  have hsq_lt : ((delayedCrossFreqPlus μ k γ ^ 2 - k) / γ) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (pow_pos (neg_pos.mpr hγ) 2 |>.trans_eq (by ring))]
    exact hstrict
  exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp hsq_lt)

/-- Strict positivity of `ODE.delayedCritTau` (and explicit upper bound `< 2 * π / ω₊`). -/
theorem delayedCritTau_pos {μ k γ : ℝ} (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k)
    (hm : μ ^ 2 < 2 * k) (hdisc : 0 < delayedBiquadDisc μ k γ) :
    Real.pi / delayedCrossFreqPlus μ k γ < delayedCritTau μ k γ ∧
    delayedCritTau μ k γ < 2 * Real.pi / delayedCrossFreqPlus μ k γ := by
  have hpair := delayedCrossFreqMinus_pos_and_lt_plus (by rwa [abs_of_neg hγ]) hm hdisc
  have hω_pos : 0 < delayedCrossFreqPlus μ k γ := hpair.1.trans hpair.2
  have hc := crit_cos_mem_Ioo hμ hγ hγk hm hdisc
  have harc_pos : 0 < Real.arccos ((delayedCrossFreqPlus μ k γ ^ 2 - k) / γ) :=
    Real.arccos_pos.mpr hc.2
  have harc_lt : Real.arccos ((delayedCrossFreqPlus μ k γ ^ 2 - k) / γ) < Real.pi :=
    (Real.strictAntiOn_arccos (Set.left_mem_Icc.mpr (by norm_num)) ⟨hc.1.le, hc.2.le⟩ hc.1).trans_eq
      Real.arccos_neg_one
  rw [delayedCritTau_def]
  exact ⟨div_lt_div_of_pos_right (by linarith) hω_pos,
    div_lt_div_of_pos_right (by linarith) hω_pos⟩

/-- At $\tau = \tau_{\mathrm{crit}}$, $\lambda = i \omega_+$ is an exact purely imaginary root of
`ODE.delayedCharPoly`. -/
theorem delayedCharPoly_purelyImag_critTau_eq_zero {μ k γ : ℝ}
    (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k) (hm : μ ^ 2 < 2 * k)
    (hdisc : 0 < delayedBiquadDisc μ k γ) :
    delayedCharPoly μ k γ (delayedCritTau μ k γ)
      ((delayedCrossFreqPlus μ k γ : ℂ) * Complex.I) = 0 := by
  have hpair := delayedCrossFreqMinus_pos_and_lt_plus (by rwa [abs_of_neg hγ]) hm hdisc
  have hω_pos : 0 < delayedCrossFreqPlus μ k γ := hpair.1.trans hpair.2
  set ω := delayedCrossFreqPlus μ k γ
  set c := (ω ^ 2 - k) / γ
  have hc := crit_cos_mem_Ioo hμ hγ hγk hm hdisc
  have harg : ω * delayedCritTau μ k γ = 2 * Real.pi - Real.arccos c := by
    rw [delayedCritTau_def]; exact mul_div_cancel₀ _ hω_pos.ne'
  rw [delayedCharPoly_purelyImag_iff, harg]
  constructor
  · rw [Real.cos_two_pi_sub, Real.cos_arccos hc.1.le hc.2.le]
    exact (mul_div_cancel₀ _ hγ.ne).symm
  · rw [Real.sin_two_pi_sub, Real.sin_arccos]
    have h1mc : 1 - c ^ 2 = (μ * ω / (-γ)) ^ 2 := by
      have hb := delayedCrossFreqPlus_biquad hm.le hdisc.le
      dsimp [c]; field_simp [hγ.ne]; linarith
    rw [h1mc, Real.sqrt_sq (div_nonneg (mul_nonneg hμ.le hω_pos.le) (neg_nonneg.mpr hγ.le))]
    field_simp [hγ.ne]

/-- Principal-branch delay $\tau_{\arccos} = \arccos\bigl((\omega_+^2 - k)/\gamma\bigr) / \omega_+$
lies strictly in $(0, \pi / \omega_+)$ and is strictly smaller than `ODE.delayedCritTau`. -/
theorem arccos_div_lt_delayedCritTau {μ k γ : ℝ} (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k)
    (hm : μ ^ 2 < 2 * k) (hdisc : 0 < delayedBiquadDisc μ k γ) :
    let ω := delayedCrossFreqPlus μ k γ
    let τ0 := Real.arccos ((ω ^ 2 - k) / γ) / ω
    0 < τ0 ∧ τ0 < Real.pi / ω ∧ τ0 < delayedCritTau μ k γ := by
  intro ω τ0
  have hpair := delayedCrossFreqMinus_pos_and_lt_plus (by rwa [abs_of_neg hγ]) hm hdisc
  have hω_pos : 0 < ω := hpair.1.trans hpair.2
  have hc := crit_cos_mem_Ioo hμ hγ hγk hm hdisc
  have harc_pos : 0 < Real.arccos ((ω ^ 2 - k) / γ) := Real.arccos_pos.mpr hc.2
  have harc_lt : Real.arccos ((ω ^ 2 - k) / γ) < Real.pi :=
    (Real.strictAntiOn_arccos (Set.left_mem_Icc.mpr (by norm_num)) ⟨hc.1.le, hc.2.le⟩ hc.1).trans_eq
      Real.arccos_neg_one
  have hτ_pos : 0 < τ0 := div_pos harc_pos hω_pos
  have hτ_lt_pi : τ0 < Real.pi / ω := div_lt_div_of_pos_right harc_lt hω_pos
  have hcrit := delayedCritTau_pos hμ hγ hγk hm hdisc
  exact ⟨hτ_pos, hτ_lt_pi, hτ_lt_pi.trans hcrit.1⟩

/-- The principal-branch delay
$\tau_{\arccos} = \arccos\bigl((\omega_+^2 - k)/\gamma\bigr)/\omega_+$ never produces a purely
imaginary root $i\omega_+$ for $\mu > 0$ and $\gamma < 0$, because
$\gamma\sin(\omega_+\tau_{\arccos}) < 0 < \mu\omega_+$. -/
theorem delayedCharPoly_purelyImag_arccos_div_ne_zero {μ k γ : ℝ}
    (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k) (hm : μ ^ 2 < 2 * k)
    (hdisc : 0 < delayedBiquadDisc μ k γ) :
    let ω := delayedCrossFreqPlus μ k γ
    let τ0 := Real.arccos ((ω ^ 2 - k) / γ) / ω
    delayedCharPoly μ k γ τ0 ((ω : ℂ) * Complex.I) ≠ 0 := by
  intro ω τ0 hroot
  have hpair := delayedCrossFreqMinus_pos_and_lt_plus (by rwa [abs_of_neg hγ]) hm hdisc
  have hω_pos : 0 < ω := hpair.1.trans hpair.2
  have hc := crit_cos_mem_Ioo hμ hγ hγk hm hdisc
  have him : μ * ω = γ * Real.sin (ω * τ0) :=
    ((delayedCharPoly_purelyImag_iff μ k γ τ0 ω).mp hroot).2
  have harg : ω * τ0 = Real.arccos ((ω ^ 2 - k) / γ) := mul_div_cancel₀ _ hω_pos.ne'
  have hsin_pos : 0 < Real.sin (ω * τ0) := by
    rw [harg, Real.sin_arccos]
    refine Real.sqrt_pos.mpr ?_
    nlinarith [hc.1, hc.2]
  have hrhs_neg : γ * Real.sin (ω * τ0) < 0 := mul_neg_of_neg_of_pos hγ hsin_pos
  have hlhs_pos : 0 < μ * ω := mul_pos hμ hω_pos
  linarith

private lemma hopf_invRatio_re_eq {μ k γ : ℝ}
    (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k) (hm : μ ^ 2 < 2 * k)
    (hdisc : 0 < delayedBiquadDisc μ k γ) :
    let ω := delayedCrossFreqPlus μ k γ
    let τ := delayedCritTau μ k γ
    let dlam : ℂ := 2 * ((ω : ℂ) * Complex.I) + (μ : ℂ) -
      (γ : ℂ) * (τ : ℂ) * Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ))
    let dtau : ℂ := -(γ : ℂ) * ((ω : ℂ) * Complex.I) *
      Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ));
    -dtau ≠ 0 ∧ (dlam / (-dtau)).re = Real.sqrt (delayedBiquadDisc μ k γ) / γ ^ 2 := by
  intro ω τ dlam dtau
  have hpair := delayedCrossFreqMinus_pos_and_lt_plus (by rwa [abs_of_neg hγ]) hm hdisc
  have hω_pos : 0 < ω := hpair.1.trans hpair.2
  have hroot := delayedCharPoly_purelyImag_critTau_eq_zero hμ hγ hγk hm hdisc
  set A : ℂ := ((ω : ℂ) * Complex.I) ^ 2 + (μ : ℂ) * ((ω : ℂ) * Complex.I) + (k : ℂ)
  have hexp : (γ : ℂ) * Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ)) = -A :=
    eq_neg_of_add_eq_zero_right (by simpa [delayedCharPoly_apply, A] using hroot)
  have hA_ne : A ≠ 0 := by
    rw [← neg_ne_zero, ← hexp]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne) (Complex.exp_ne_zero _)
  have hiw : (ω : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω_pos.ne') Complex.I_ne_zero
  have hdtau_eq : -dtau = -((ω : ℂ) * Complex.I) * A := by
    dsimp [dtau]
    calc
      -(-(γ : ℂ) * ((ω : ℂ) * Complex.I) *
          Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ)))
        = ((ω : ℂ) * Complex.I) *
            ((γ : ℂ) * Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ))) := by ring
      _ = ((ω : ℂ) * Complex.I) * (-A) := by rw [hexp]
      _ = -((ω : ℂ) * Complex.I) * A := by ring
  have hdtau_ne : -dtau ≠ 0 := by
    rw [hdtau_eq]
    exact mul_ne_zero (neg_ne_zero.mpr hiw) hA_ne
  have hdlam_eq : dlam = 2 * ((ω : ℂ) * Complex.I) + (μ : ℂ) + (τ : ℂ) * A := by
    dsimp [dlam]
    linear_combination -(τ : ℂ) * hexp
  have htau_split : dlam / (-dtau) =
      (2 * ((ω : ℂ) * Complex.I) + (μ : ℂ)) / (-((ω : ℂ) * Complex.I) * A) -
        (τ : ℂ) / ((ω : ℂ) * Complex.I) := by
    rw [hdtau_eq, hdlam_eq]
    field_simp [hiw, hA_ne]
    ring
  have htau_re : ((τ : ℂ) / ((ω : ℂ) * Complex.I)).re = 0 := by
    simp [Complex.div_re]
  have hden_eq : -((ω : ℂ) * Complex.I) * A = ⟨μ * ω ^ 2, ω * (ω ^ 2 - k)⟩ := by
    apply Complex.ext <;> (simp [A, sq]; ring)
  have hden_re : (-((ω : ℂ) * Complex.I) * A).re = μ * ω ^ 2 := by rw [hden_eq]
  have hden_im : (-((ω : ℂ) * Complex.I) * A).im = ω * (ω ^ 2 - k) := by rw [hden_eq]
  have hnum_re : (2 * ((ω : ℂ) * Complex.I) + (μ : ℂ)).re = μ := by simp
  have hnum_im : (2 * ((ω : ℂ) * Complex.I) + (μ : ℂ)).im = 2 * ω := by simp
  have hden_normSq : Complex.normSq (-((ω : ℂ) * Complex.I) * A) = ω ^ 2 * γ ^ 2 := by
    rw [Complex.normSq_apply, hden_re, hden_im]
    have hb := delayedCrossFreqPlus_biquad hm.le hdisc.le
    calc
      μ * ω ^ 2 * (μ * ω ^ 2) + ω * (ω ^ 2 - k) * (ω * (ω ^ 2 - k))
        = ω ^ 2 * ((ω ^ 2 - k) ^ 2 + (μ * ω) ^ 2) := by ring
      _ = ω ^ 2 * γ ^ 2 := by rw [hb]
  refine ⟨hdtau_ne, ?_⟩
  rw [htau_split, Complex.sub_re, htau_re, sub_zero, Complex.div_re, hnum_re, hnum_im,
    hden_re, hden_im, hden_normSq]
  have hnum_simp : μ * (μ * ω ^ 2) + 2 * ω * (ω * (ω ^ 2 - k)) =
      ω ^ 2 * Real.sqrt (delayedBiquadDisc μ k γ) := by
    have hω2 := delayedCrossFreqPlus_sq (γ := γ) hm.le
    change ω ^ 2 = ((2 * k - μ ^ 2) + Real.sqrt (delayedBiquadDisc μ k γ)) / 2 at hω2
    linear_combination 2 * ω ^ 2 * hω2
  calc
    μ * (μ * ω ^ 2) / (ω ^ 2 * γ ^ 2) + 2 * ω * (ω * (ω ^ 2 - k)) / (ω ^ 2 * γ ^ 2)
      = (μ * (μ * ω ^ 2) + 2 * ω * (ω * (ω ^ 2 - k))) / (ω ^ 2 * γ ^ 2) := by ring
    _ = (ω ^ 2 * Real.sqrt (delayedBiquadDisc μ k γ)) / (ω ^ 2 * γ ^ 2) := by rw [hnum_simp]
    _ = Real.sqrt (delayedBiquadDisc μ k γ) / γ ^ 2 := by field_simp [hω_pos.ne']

/-- Non-degeneracy of the Hopf crossing root: $\partial_\lambda F(\tau_{\mathrm{crit}}, i\omega_+)
\neq 0$ whenever $\mu > 0$, $\gamma < 0$, $|\gamma| < k$, $\mu^2 < 2k$, and $\Delta > 0$. -/
theorem partialLambda_delayedCharPoly_purelyImag_ne_zero {μ k γ : ℝ}
    (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k) (hm : μ ^ 2 < 2 * k)
    (hdisc : 0 < delayedBiquadDisc μ k γ) :
    2 * ((delayedCrossFreqPlus μ k γ : ℂ) * Complex.I) + (μ : ℂ) -
      (γ : ℂ) * (delayedCritTau μ k γ : ℂ) *
        Complex.exp (-((delayedCrossFreqPlus μ k γ : ℂ) * Complex.I) *
          (delayedCritTau μ k γ : ℂ)) ≠ 0 := by
  obtain ⟨_, hratio⟩ := hopf_invRatio_re_eq hμ hγ hγk hm hdisc
  intro hzero
  rw [hzero, zero_div, Complex.zero_re] at hratio
  have hpos : 0 < Real.sqrt (delayedBiquadDisc μ k γ) / γ ^ 2 :=
    div_pos (Real.sqrt_pos.mpr hdisc) (sq_pos_of_ne_zero hγ.ne)
  linarith

/-- **Hopf transversality ratio**: at $(\tau_{\mathrm{crit}}, i\omega_+)$, the crossing speed
$-\partial_\tau F / \partial_\lambda F$ has strictly positive real part. -/
theorem re_hopfRatio_critTau_pos {μ k γ : ℝ}
    (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k) (hm : μ ^ 2 < 2 * k)
    (hdisc : 0 < delayedBiquadDisc μ k γ) :
    let ω := delayedCrossFreqPlus μ k γ
    let τ := delayedCritTau μ k γ
    let dlam : ℂ := 2 * ((ω : ℂ) * Complex.I) + (μ : ℂ) -
      (γ : ℂ) * (τ : ℂ) * Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ))
    let dtau : ℂ := -(γ : ℂ) * ((ω : ℂ) * Complex.I) *
      Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ))
    0 < (-dtau / dlam).re := by
  intro ω τ dlam dtau
  have hdlam_ne : dlam ≠ 0 := partialLambda_delayedCharPoly_purelyImag_ne_zero hμ hγ hγk hm hdisc
  obtain ⟨hdtau_ne, hratio⟩ := hopf_invRatio_re_eq hμ hγ hγk hm hdisc
  have hinv_re : 0 < (dlam / (-dtau)).re := by
    rw [hratio]
    exact div_pos (Real.sqrt_pos.mpr hdisc) (sq_pos_of_ne_zero hγ.ne)
  rw [← inv_div dlam (-dtau), Complex.inv_re]
  exact div_pos hinv_re (Complex.normSq_pos.mpr (div_ne_zero hdlam_ne hdtau_ne))

/-- **Sharp sub-critical spectral stability theorem**: if $0 < \mu$, $\gamma < 0$, $-\gamma < k$,
$k \mu^2 < \gamma^2$, and $\mu \omega_+ \le -\gamma / 2$, then for every delay
$\tau \in [0, \tau_{\mathrm{crit}})$, every root $z \in \mathbb{C}$ of
$F(\mu, k, \gamma, \tau; z) = 0$ satisfies $\mathrm{Re}(z) < 0$. -/
theorem forall_re_neg_of_delayedCharPoly_eq_zero_of_lt_critTau {μ k γ τ : ℝ}
    (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k) (hkμ : k * μ ^ 2 < γ ^ 2)
    (hsmall : μ * delayedCrossFreqPlus μ k γ ≤ -γ / 2)
    (hτ0 : 0 ≤ τ) (hτ_lt : τ < delayedCritTau μ k γ)
    {z : ℂ} (hz : delayedCharPoly μ k γ τ z = 0) : z.re < 0 := by
  have hk_pos : 0 < k := (neg_pos.mpr hγ).trans hγk
  have hm : μ ^ 2 < 2 * k := by
    have hkk : k * μ ^ 2 < k ^ 2 := hkμ.trans (by nlinarith)
    nlinarith
  have ⟨hdisc, hk_lt_ω⟩ := k_lt_delayedCrossFreqPlus_sq hkμ hm.le
  have hpair := delayedCrossFreqMinus_pos_and_lt_plus (by rwa [abs_of_neg hγ]) hm hdisc
  set ωp := delayedCrossFreqPlus μ k γ
  set ωm := delayedCrossFreqMinus μ k γ
  have hω_pos : 0 < ωp := hpair.1.trans hpair.2
  by_contra! hx_nonneg
  wlog hy_nonneg : 0 ≤ z.im generalizing z
  · have hbar := this ((delayedCharPoly_conj_eq_zero_iff μ k γ τ z).mpr hz)
      (by simpa using hx_nonneg) (by simpa using (not_le.mp hy_nonneg).le)
    simp at hbar
  set x := z.re
  set y := z.im
  obtain ⟨hre_eq, him_eq⟩ := (delayedCharPoly_eq_zero_iff_re_im μ k γ τ z).mp hz
  change x ^ 2 - y ^ 2 + μ * x + k + γ * Real.exp (-x * τ) * Real.cos (y * τ) = 0 at hre_eq
  change y * (2 * x + μ) - γ * Real.exp (-x * τ) * Real.sin (y * τ) = 0 at him_eq
  have hnorm_sq : (x ^ 2 - y ^ 2 + μ * x + k) ^ 2 + (y * (2 * x + μ)) ^ 2 =
      (γ * Real.exp (-x * τ)) ^ 2 := by
    have hcos : x ^ 2 - y ^ 2 + μ * x + k =
        -(γ * Real.exp (-x * τ) * Real.cos (y * τ)) := by linarith
    have hsin : y * (2 * x + μ) = γ * Real.exp (-x * τ) * Real.sin (y * τ) := by linarith
    calc
      (x ^ 2 - y ^ 2 + μ * x + k) ^ 2 + (y * (2 * x + μ)) ^ 2
        = (γ * Real.exp (-x * τ) * Real.cos (y * τ)) ^ 2 +
            (γ * Real.exp (-x * τ) * Real.sin (y * τ)) ^ 2 := by rw [hcos, hsin, neg_sq]
      _ = (γ * Real.exp (-x * τ)) ^ 2 *
            (Real.cos (y * τ) ^ 2 + Real.sin (y * τ) ^ 2) := by ring
      _ = (γ * Real.exp (-x * τ)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hexp_le : Real.exp (-x * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hx_nonneg hτ0))
  have hbiq_le : delayedCrossBiquad μ k γ y ≤ 0 := by
    set u := x ^ 2 + μ * x
    have hu : 0 ≤ u := add_nonneg (sq_nonneg x) (mul_nonneg hμ.le hx_nonneg)
    have hid : (x ^ 2 - y ^ 2 + μ * x + k) ^ 2 + (y * (2 * x + μ)) ^ 2 =
        (y ^ 2 - k) ^ 2 + (μ * y) ^ 2 + u ^ 2 + 2 * (k + y ^ 2) * u := by
      dsimp [u]; ring
    have hexp_sq_le : Real.exp (-x * τ) ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq' (by linarith [Real.exp_pos (-x * τ)]) hexp_le
    have h2 : (γ * Real.exp (-x * τ)) ^ 2 ≤ γ ^ 2 := by
      calc
        (γ * Real.exp (-x * τ)) ^ 2 = γ ^ 2 * Real.exp (-x * τ) ^ 2 := mul_pow _ _ 2
        _ ≤ γ ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left hexp_sq_le (sq_nonneg γ)
        _ = γ ^ 2 := by ring
    have hsum_le : (y ^ 2 - k) ^ 2 + (μ * y) ^ 2 ≤
        (x ^ 2 - y ^ 2 + μ * x + k) ^ 2 + (y * (2 * x + μ)) ^ 2 := by
      have hterm : 0 ≤ u ^ 2 + 2 * (k + y ^ 2) * u :=
        add_nonneg (sq_nonneg u) (mul_nonneg (by positivity) hu)
      linarith
    rw [delayedCrossBiquad_apply]
    linarith
  have hy_le : y ≤ ωp := by
    rw [delayedCrossBiquad_eq_mul (by rwa [abs_of_neg hγ]) hm hdisc.le y] at hbiq_le
    by_contra! hy_gt
    have hf1 : 0 < y ^ 2 - ωp ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hy_gt)
    have hf2 : 0 < y ^ 2 - ωm ^ 2 :=
      sub_pos.mpr (sq_lt_sq' (by linarith [hpair.1, hpair.2]) (hpair.2.trans hy_gt))
    linarith [mul_pos hf1 hf2]
  have hy_pos : 0 < y := by
    rcases hy_nonneg.eq_or_lt with hy0 | hy0
    · rw [← hy0, delayedCrossBiquad_apply] at hbiq_le
      have hpos : 0 < (k + γ) * (k - γ) := mul_pos (by linarith) (by linarith)
      linarith
    · exact hy0
  set c := (ωp ^ 2 - k) / γ
  have hc := crit_cos_mem_Ioo hμ hγ hγk hm hdisc
  have hneg_one_lt_c : -1 < c := hc.1
  have hc_lt_one : c < 1 := hc.2
  have hc_neg : c < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hk_lt_ω) hγ
  set δcrit := Real.arccos (-c)
  have hcrit_eq : ωp * delayedCritTau μ k γ = Real.pi + δcrit := by
    have harc : Real.arccos c = Real.pi - δcrit := by
      nth_rw 1 [← neg_neg c]
      exact Real.arccos_neg (-c)
    rw [delayedCritTau_def, mul_div_cancel₀ _ hω_pos.ne', harc]
    ring
  have hδc_pos : 0 < δcrit := Real.arccos_pos.mpr (by linarith)
  have hδc_lt : δcrit < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ (neg_pos.mpr hc_neg)
  have hsin_crit : Real.sin δcrit = μ * ωp / (-γ) := by
    dsimp [δcrit]
    rw [Real.sin_arccos]
    have h1mc : 1 - (-c) ^ 2 = (μ * ωp / (-γ)) ^ 2 := by
      have hb := delayedCrossFreqPlus_biquad hm.le hdisc.le
      dsimp [c]; field_simp [hγ.ne]; linarith
    rw [h1mc, Real.sqrt_sq (div_nonneg (mul_nonneg hμ.le hω_pos.le) (neg_nonneg.mpr hγ.le))]
  have hcos_crit : 1 / 2 < Real.cos δcrit := by
    have hcos_sq : Real.cos δcrit ^ 2 = 1 - Real.sin δcrit ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq δcrit]
    have hsin_le : Real.sin δcrit ≤ 1 / 2 := by
      rw [hsin_crit, div_le_iff₀ (neg_pos.mpr hγ)]; linarith
    have hsin_nn : 0 ≤ Real.sin δcrit := by
      rw [hsin_crit]
      exact div_nonneg (mul_nonneg hμ.le hω_pos.le) (neg_nonneg.mpr hγ.le)
    have hsin_sq_le : Real.sin δcrit ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg hsin_nn, abs_of_nonneg (by norm_num)]
      exact hsin_le
    have hcos_nn : 0 ≤ Real.cos δcrit :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hδc_pos], by linarith [hδc_lt]⟩
    have hsq_gt : (1 / 2 : ℝ) ^ 2 < Real.cos δcrit ^ 2 := by linarith
    have hlt_abs : |(1 / 2 : ℝ)| < |Real.cos δcrit| := sq_lt_sq.mp hsq_gt
    rwa [abs_of_nonneg (by norm_num), abs_of_nonneg hcos_nn] at hlt_abs
  have hsin_neg : Real.sin (y * τ) < 0 := by
    have hpos_lhs : 0 < y * (2 * x + μ) := mul_pos hy_pos (by linarith)
    have hrhs : 0 < γ * Real.exp (-x * τ) * Real.sin (y * τ) := by linarith
    have hneg : γ * Real.exp (-x * τ) < 0 := mul_neg_of_neg_of_pos hγ (Real.exp_pos _)
    exact ((mul_pos_iff.mp hrhs).resolve_left fun h ↦ absurd h.1 hneg.not_gt).2
  have hyτ_lt : y * τ < Real.pi + δcrit := calc
    y * τ ≤ ωp * τ := mul_le_mul_of_nonneg_right hy_le hτ0
    _ < ωp * delayedCritTau μ k γ := mul_lt_mul_of_pos_left hτ_lt hω_pos
    _ = Real.pi + δcrit := hcrit_eq
  have hyτ_gt_pi : Real.pi < y * τ := by
    by_contra! hle_pi
    have hsin_nn := Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg hy_pos.le hτ0, hle_pi⟩
    linarith
  set δ := y * τ - Real.pi
  have hδ_pos : 0 < δ := sub_pos.mpr hyτ_gt_pi
  have hδ_lt : δ < δcrit := by dsimp [δ]; linarith
  have hsin_δ_lb : (y / ωp) * Real.sin δcrit ≤ Real.sin δ := by
    have hsin_yτ : Real.sin δ = -Real.sin (y * τ) := by
      rw [show y * τ = δ + Real.pi by dsimp [δ]; ring, Real.sin_add_pi]; ring
    have h1 : y * μ ≤ (-γ) * Real.sin δ := by
      rw [hsin_yτ]
      have hyx : 0 ≤ y * x := mul_nonneg hy_pos.le hx_nonneg
      have hle_ymu : y * μ ≤ y * (2 * x + μ) := by linarith
      have h2 : y * (2 * x + μ) = (-γ) * Real.exp (-x * τ) * (-Real.sin (y * τ)) := by linarith
      have h3 : (-γ) * Real.exp (-x * τ) * (-Real.sin (y * τ)) ≤ (-γ) * (-Real.sin (y * τ)) := by
        have hsin_pos : 0 < -Real.sin (y * τ) := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (neg_pos.mpr hγ).le hexp_le)
          hsin_pos.le
      linarith
    rw [hsin_crit, show (y / ωp) * (μ * ωp / (-γ)) = y * μ / (-γ) by
      field_simp [hω_pos.ne', hγ.ne]]
    exact (div_le_iff₀ (neg_pos.mpr hγ)).mpr (by linarith)
  rcases hy_le.eq_or_lt with hy_eq | hy_lt
  · have hsin_lt : Real.sin δ < Real.sin δcrit :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ hδ_lt
    rw [hy_eq, div_self hω_pos.ne', one_mul] at hsin_δ_lb
    linarith
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hδ_lt
      (Real.continuous_sin.continuousOn) fun t _ ↦ Real.hasDerivAt_sin t
    have hcos_ξ : 1 / 2 < Real.cos ξ := by
      have hle : Real.cos δcrit ≤ Real.cos ξ :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [hδ_pos, hξ_mem.1], by linarith [hδc_lt, hξ_mem.2, Real.pi_pos]⟩
          ⟨hδc_pos.le, by linarith [hδc_lt, Real.pi_pos]⟩ hξ_mem.2.le
      linarith
    have hdiff_pos : 0 < δcrit - δ := sub_pos.mpr hδ_lt
    have hdiff_sin : (1 / 2 : ℝ) * (δcrit - δ) < Real.sin δcrit - Real.sin δ := by
      have hslope : Real.sin δcrit - Real.sin δ = Real.cos ξ * (δcrit - δ) := by
        rw [hξ_eq, div_mul_cancel₀ _ hdiff_pos.ne']
      rw [hslope]
      exact mul_lt_mul_of_pos_right hcos_ξ hdiff_pos
    have hdiff_δ : (1 - y / ωp) * (Real.pi + δcrit) < δcrit - δ := by
      have h1 : Real.pi + δ = y * τ := by dsimp [δ]; ring
      have h2 : (y / ωp) * (Real.pi + δcrit) = y * delayedCritTau μ k γ := by
        rw [← hcrit_eq]; field_simp [hω_pos.ne']
      have h3 : y * τ < y * delayedCritTau μ k γ := mul_lt_mul_of_pos_left hτ_lt hy_pos
      linarith
    have halpha : 0 < 1 - y / ωp := sub_pos.mpr ((div_lt_one hω_pos).mpr hy_lt)
    have hsin_ub : Real.sin δcrit ≤ 1 := Real.sin_le_one δcrit
    have hstep1 : (1 - y / ωp) * (Real.pi / 2) < (1 / 2 : ℝ) * (δcrit - δ) := by
      have hpi_lt : Real.pi < Real.pi + δcrit := by linarith
      calc
        (1 - y / ωp) * (Real.pi / 2)
          = (1 / 2 : ℝ) * ((1 - y / ωp) * Real.pi) := by ring
        _ < (1 / 2 : ℝ) * ((1 - y / ωp) * (Real.pi + δcrit)) := by gcongr
        _ < (1 / 2 : ℝ) * (δcrit - δ) := by linarith
    have hstep2 : (1 - y / ωp) * Real.sin δcrit < (1 - y / ωp) * (Real.pi / 2) := by
      have h1_lt_pi2 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
      exact mul_lt_mul_of_pos_left (hsin_ub.trans_lt h1_lt_pi2) halpha
    have hstep3 : Real.sin δcrit - Real.sin δ ≤ (1 - y / ωp) * Real.sin δcrit := by
      have hrew : (1 - y / ωp) * Real.sin δcrit = Real.sin δcrit - (y / ωp) * Real.sin δcrit := by
        ring
      linarith
    linarith

/-- Convenient parameter-only version of
`ODE.forall_re_neg_of_delayedCharPoly_eq_zero_of_lt_critTau` replacing `(k * μ ^ 2 < γ ^ 2)` and
`(μ * ω_+ ≤ -γ / 2)` by the single explicit polynomial inequality
$\mu^2 (k - \gamma) \le \gamma^2 / 4$. -/
theorem forall_re_neg_of_delayedCharPoly_eq_zero_of_lt_critTau_of_sq_mul_le {μ k γ τ : ℝ}
    (hμ : 0 < μ) (hγ : γ < 0) (hγk : -γ < k) (hbd : μ ^ 2 * (k - γ) ≤ γ ^ 2 / 4)
    (hτ0 : 0 ≤ τ) (hτ_lt : τ < delayedCritTau μ k γ)
    {z : ℂ} (hz : delayedCharPoly μ k γ τ z = 0) : z.re < 0 := by
  have hkμ : k * μ ^ 2 < γ ^ 2 := by
    have h1 : k * μ ^ 2 < μ ^ 2 * (k - γ) := by nlinarith [pow_pos hμ 2, neg_pos.mpr hγ]
    have h2 : γ ^ 2 / 4 < γ ^ 2 := by nlinarith [pow_pos (neg_pos.mpr hγ) 2]
    linarith
  have hm : μ ^ 2 ≤ 2 * k := by
    have hk_pos : 0 < k := (neg_pos.mpr hγ).trans hγk
    have h1 : k * μ ^ 2 < k ^ 2 := hkμ.trans (by nlinarith)
    nlinarith
  have ⟨hdisc, _⟩ := k_lt_delayedCrossFreqPlus_sq hkμ hm
  have hb := delayedCrossFreqPlus_biquad hm hdisc.le
  have hω_le : delayedCrossFreqPlus μ k γ ^ 2 ≤ k - γ := by
    have hsq_le : (delayedCrossFreqPlus μ k γ ^ 2 - k) ^ 2 ≤ (-γ) ^ 2 := by
      nlinarith [sq_nonneg (μ * delayedCrossFreqPlus μ k γ)]
    have hle : |delayedCrossFreqPlus μ k γ ^ 2 - k| ≤ -γ := by
      have h1 := sq_le_sq.mp hsq_le
      rwa [abs_of_pos (neg_pos.mpr hγ)] at h1
    linarith [(abs_le.mp hle).2]
  have hsmall : μ * delayedCrossFreqPlus μ k γ ≤ -γ / 2 := by
    have hsq_le : (μ * delayedCrossFreqPlus μ k γ) ^ 2 ≤ (-γ / 2) ^ 2 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hω_le (sq_nonneg μ)).trans (by linarith)
    nlinarith
  exact forall_re_neg_of_delayedCharPoly_eq_zero_of_lt_critTau hμ hγ hγk hkμ hsmall hτ0 hτ_lt hz

/-- **Unconditional positive saddle characteristic root**: whenever $k + \gamma < 0$, for every
damping $\mu \in \mathbb{R}$ and every delay $\tau \ge 0$, the characteristic equation
$F(\mu, k, \gamma, \tau; r) = 0$ admits a strictly positive real root $r > 0$. -/
theorem exists_pos_of_delayedCharPoly_eq_zero_of_add_neg (μ : ℝ) {k γ τ : ℝ}
    (hkg : k + γ < 0) (hτ : 0 ≤ τ) :
    ∃ r : ℝ, 0 < r ∧ delayedCharPoly μ k γ τ (r : ℂ) = 0 := by
  let g : ℝ → ℝ := fun r ↦ r ^ 2 + μ * r + k + γ * Real.exp (-r * τ)
  have hg_cont : Continuous g := by fun_prop
  let R : ℝ := |μ| + |k| + |γ| + 2
  have hR_pos : 0 < R := by positivity
  have hg0 : g 0 < 0 := by simpa [g] using hkg
  have hgR : 0 < g R := by
    have hexp_pos : 0 < Real.exp (-R * τ) := Real.exp_pos _
    have hexp_le : Real.exp (-R * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : -|μ| * R ≤ μ * R := by nlinarith [neg_abs_le μ]
    have h2 : -|k| ≤ k := neg_abs_le k
    have h3 : -|γ| ≤ γ * Real.exp (-R * τ) := by
      rcases le_or_gt 0 γ with hγ | hγ
      · linarith [abs_nonneg γ, mul_nonneg hγ hexp_pos.le]
      · rw [abs_of_neg hγ, neg_neg]
        nlinarith [neg_pos.mpr hγ]
    have hR2 : |μ| * R + |k| + |γ| < R ^ 2 := by
      dsimp [R]
      nlinarith [abs_nonneg μ, abs_nonneg k, abs_nonneg γ]
    dsimp [g]
    linarith
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hR_pos.le hg_cont.continuousOn
    ⟨hg0.le, hgR.le⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h0 ↦ by
    rw [← h0] at hr_eq; linarith
  refine ⟨r, hr_pos, ?_⟩
  rw [delayedCharPoly_apply]
  have hr_coe : ((r : ℂ) ^ 2 + (μ : ℂ) * (r : ℂ) + (k : ℂ) +
      (γ : ℂ) * Complex.exp (-(r : ℂ) * (τ : ℂ))) = ((g r : ℝ) : ℂ) := by
    simp only [g]
    push_cast
    rw [show -(r : ℂ) * (τ : ℂ) = (((-r * τ : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  rw [hr_coe, hr_eq, Complex.ofReal_zero]

end CriticalDelayAndStability

/-! ### 3. Infinite Dimensionality of Continuous Delay History Spaces -/

section HistorySpaceDimension

private noncomputable def monomialOnIcc (a b : ℝ) (n : ℕ) : C(Set.Icc a b, ℝ) :=
  ⟨fun t ↦ (t : ℝ) ^ n, continuous_subtypeVal.pow n⟩

private lemma linearIndependent_monomialOnIcc {a b : ℝ} (hab : a < b) :
    LinearIndependent ℝ (monomialOnIcc a b) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let p : Polynomial ℝ := ∑ k ∈ s, Polynomial.C (g k) * Polynomial.X ^ k
  have hp_root : ∀ x ∈ Set.Icc a b, Polynomial.IsRoot p x := fun x hx ↦ by
    have hpt : (∑ k ∈ s, g k • monomialOnIcc a b k) ⟨x, hx⟩ = 0 := by
      rw [hg]; rfl
    have hsum : (∑ k ∈ s, g k • monomialOnIcc a b k) ⟨x, hx⟩ =
        ∑ k ∈ s, g k * x ^ k := by
      simp [monomialOnIcc, smul_eq_mul]
    have heval : p.eval x = ∑ k ∈ s, g k * x ^ k := by
      simp [p, Polynomial.eval_finsetSum]
    rw [Polynomial.IsRoot.def, heval, ← hsum, hpt]
  have hinf : Set.Infinite {x : ℝ | Polynomial.IsRoot p x} :=
    (Set.Icc_infinite hab).mono fun x hx ↦ hp_root x hx
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  have hcoeff : g i = p.coeff i := by
    simp [p, hi]
  rw [hcoeff, hp0, Polynomial.coeff_zero]

private lemma false_of_finiteDimensional_continuousMap_Icc {a b : ℝ}
    [FiniteDimensional ℝ C(Set.Icc a b, ℝ)] (hab : a < b) : False := by
  let d : ℕ := Module.finrank ℝ C(Set.Icc a b, ℝ)
  have hli : LinearIndependent ℝ (fun j : Fin (d + 1) ↦ monomialOnIcc a b j.val) :=
    (linearIndependent_monomialOnIcc hab).comp Fin.val Fin.val_injective
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  exact (Nat.lt_succ_self d).not_ge hcard

/-- **Infinite dimensionality of continuous interval function spaces**: whenever $a < b$, the Banach
space $C([a, b], \mathbb{R})$ of continuous real-valued functions on $[a, b]$ is not
finite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_continuousMap_Icc {a b : ℝ} (hab : a < b) :
    ¬ FiniteDimensional ℝ C(Set.Icc a b, ℝ) :=
  fun hfin ↦ @false_of_finiteDimensional_continuousMap_Icc a b hfin hab

/-- Whenever $a < b$, there is no $\mathbb{R}$-linear equivalence
$C([a, b], \mathbb{R}) \simeq_{\mathbb{R}} E$ with any finite-dimensional real vector space `E`. -/
theorem isEmpty_linearEquiv_continuousMap_Icc {a b : ℝ} (hab : a < b)
    (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :
    IsEmpty (C(Set.Icc a b, ℝ) ≃ₗ[ℝ] E) :=
  ⟨fun e ↦ not_finiteDimensional_continuousMap_Icc hab (LinearEquiv.finiteDimensional e.symm)⟩

/-- Whenever $a < b$, there is no continuous linear equivalence
$C([a, b], \mathbb{R}) \simeq_L[\mathbb{R}] E$ with any finite-dimensional real normed space `E`. -/
theorem not_nonempty_continuousLinearEquiv_continuousMap_Icc {a b : ℝ} (hab : a < b)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ¬ Nonempty (C(Set.Icc a b, ℝ) ≃L[ℝ] E) := by
  rintro ⟨e⟩
  exact (isEmpty_linearEquiv_continuousMap_Icc hab E).false e.toLinearEquiv

end HistorySpaceDimension

/-! ### 4. Stability, Crossing, and Sharpness Witnesses -/

section Witnesses

/-- Positive and negative sharpness witnesses for `ODE.delayedCharPoly` and
`ODE.not_finiteDimensional_continuousMap_Icc`:
1. At $(\mu, k, \gamma) = (1/4, 3, -1)$, $\mu^2(k - \gamma) = 1/4 = \gamma^2/4$: every delay
   $\tau \in [0, \tau_{\mathrm{crit}})$ has all characteristic roots strictly in the open left
   half-plane, while at $\tau = \tau_{\mathrm{crit}}$ the purely imaginary root $i \omega_+$
   achieves $\mathrm{Re} = 0$, breaking strict left half-plane stability.
2. At $(\mu, k, \gamma) = (1, 1, -2)$ ($k + \gamma < 0$), every delay $\tau \ge 0$ admits a
   strictly positive real root $r > 0$.
3. On $C([-1, 0], \mathbb{R})$, $a = -1 < 0$ prevents finite dimensionality, whereas at delay
   $\tau = 0$ ($a = b = 0$), $C([0, 0], \mathbb{R})$ is finite-dimensional (showing $a < b$ is
   sharp). -/
theorem exists_delayedCharPoly_stability_and_crossing_witnesses :
    (∀ τ ∈ Ico (0 : ℝ) (delayedCritTau (1 / 4) 3 (-1)),
      ∀ z : ℂ, delayedCharPoly (1 / 4) 3 (-1) τ z = 0 → z.re < 0) ∧
    (0 < delayedCritTau (1 / 4) 3 (-1) ∧
      delayedCharPoly (1 / 4) 3 (-1) (delayedCritTau (1 / 4) 3 (-1))
        ((delayedCrossFreqPlus (1 / 4) 3 (-1) : ℂ) * Complex.I) = 0 ∧
      ¬ (∀ z : ℂ, delayedCharPoly (1 / 4) 3 (-1) (delayedCritTau (1 / 4) 3 (-1)) z = 0 →
        z.re < 0)) ∧
    (∀ τ ≥ (0 : ℝ), ∃ r : ℝ, 0 < r ∧ delayedCharPoly 1 1 (-2) τ (r : ℂ) = 0) ∧
    (¬ FiniteDimensional ℝ C(Set.Icc (-1 : ℝ) 0, ℝ) ∧
      FiniteDimensional ℝ C(Set.Icc (0 : ℝ) 0, ℝ)) := by
  have hk_disc := k_lt_delayedCrossFreqPlus_sq (μ := (1 / 4 : ℝ)) (k := 3) (γ := -1)
    (by norm_num) (by norm_num)
  have h1 : ∀ τ ∈ Ico (0 : ℝ) (delayedCritTau (1 / 4) 3 (-1)),
      ∀ z : ℂ, delayedCharPoly (1 / 4) 3 (-1) τ z = 0 → z.re < 0 := fun τ hτ z hz ↦
    forall_re_neg_of_delayedCharPoly_eq_zero_of_lt_critTau_of_sq_mul_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ.1 hτ.2 hz
  have htau := delayedCritTau_pos (μ := (1 / 4 : ℝ)) (k := 3) (γ := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_disc.1
  have hω_pos : 0 < delayedCrossFreqPlus (1 / 4) 3 (-1) := by
    have hp := delayedCrossFreqMinus_pos_and_lt_plus (μ := (1 / 4 : ℝ)) (k := 3) (γ := -1)
      (by norm_num) (by norm_num) hk_disc.1
    exact hp.1.trans hp.2
  have htau_pos : 0 < delayedCritTau (1 / 4) 3 (-1) :=
    (div_pos Real.pi_pos hω_pos).trans htau.1
  have hroot : delayedCharPoly (1 / 4) 3 (-1) (delayedCritTau (1 / 4) 3 (-1))
      ((delayedCrossFreqPlus (1 / 4) 3 (-1) : ℂ) * Complex.I) = 0 :=
    delayedCharPoly_purelyImag_critTau_eq_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hk_disc.1
  have hnot : ¬ (∀ z : ℂ, delayedCharPoly (1 / 4) 3 (-1) (delayedCritTau (1 / 4) 3 (-1)) z = 0 →
      z.re < 0) := fun hall ↦ by
    have hre := hall _ hroot
    simp at hre
  let e0 : C(Set.Icc (0 : ℝ) 0, ℝ) ≃ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f ⟨0, le_rfl, le_rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ContinuousMap.const _ c
      left_inv := fun f ↦ ContinuousMap.ext fun ⟨t, ht⟩ ↦ by
        obtain rfl : t = 0 := le_antisymm ht.2 ht.1; rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨h1, ⟨htau_pos, hroot, hnot⟩,
    fun τ hτ ↦ exists_pos_of_delayedCharPoly_eq_zero_of_add_neg 1 (by norm_num) hτ,
    not_finiteDimensional_continuousMap_Icc (by norm_num), LinearEquiv.finiteDimensional e0.symm⟩

end Witnesses

end ODE

end

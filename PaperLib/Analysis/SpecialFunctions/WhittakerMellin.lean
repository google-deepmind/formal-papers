module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Whittaker
public import Mathlib.Analysis.MellinInversion

import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Whittaker Mellin–Barnes Representation, Shifted Laplace Integrals, and Symmetry

This module extends `PaperLib.Analysis.SpecialFunctions.Whittaker` with integral transforms,
Mellin–Barnes representations, and parameter symmetries of Whittaker's functions
$M_{\kappa, \mu}(z)$ and $W_{\kappa, \mu}(z)$, following Olver et al., *NIST Digital Library of
Mathematical Functions*, §13.14 and §13.16, and Gradshteyn and Ryzhik, *Table of Integrals, Series,
and Products*, §9.22:

1. **Kummer bridge, real-axis compatibility, holomorphicity, and specializations**:
   `Complex.whittakerW_eq_kummerU` and `Real.whittakerW_eq_kummerU` on
   $0 < \mathrm{Re}(\mu - \kappa + 1/2)$, nonnegative real-axis compatibility
   `Complex.whittakerM_ofReal_im`, `Complex.whittakerW_ofReal_im`, `Real.complex_whittakerM_ofReal`,
   `Real.complex_whittakerW_ofReal`, `Real.whittakerM_of_nonneg`, `Real.whittakerW_of_nonneg`,
   positivity `Real.whittakerW_pos`, holomorphicity `Complex.differentiableOn_whittakerM` and
   `Complex.differentiableOn_whittakerW`, and the elementary specialization
   `whittakerW_one_half_sub`.
2. **Shifted Laplace power integrals**: evaluation of
   $\int_0^\infty \mathrm{e}^{-\lambda y} (x + y)^{-s_1 - 1} y^{-s_2 - 1}\,\mathrm{d}y$ in terms
   of $W_{(s_2 - s_1) / 2, -(1 + s_1 + s_2) / 2}(\lambda x)$ for $\lambda, x > 0$ and
   $\mathrm{Re}(s_2) < 0$, together with its real-parameter specialization.
3. **Mellin–Barnes integral representation and parameter symmetry**: the Mellin transform of
   $r \mapsto \mathrm{e}^{r / 2} W_{\kappa, \mu}(r)$ on the open vertical strip
   $-\mathrm{Re}(1 / 2 \pm \mu) < \mathrm{Re}(s) < \mathrm{Re}(-\kappa)$, rapid vertical decay and
   integrability via Stirling bounds, the Mellin–Barnes inversion formula, parameter symmetry
   $W_{\kappa, -\mu}(z) = W_{\kappa, \mu}(z)$, and Kummer's transformation for `Complex.kummerU`.

## Main declarations

- `Complex.whittakerW_eq_kummerU`, `Real.whittakerW_eq_kummerU`, `Real.whittakerW_pos`: Kummer
  identification and positivity on $(0, \infty)$.
- `Complex.integral_Ioi_exp_neg_mul_cpow_add_cpow`,
  `Real.integral_Ioi_exp_neg_mul_rpow_add_rpow`: shifted Laplace power integrals.
- `Complex.mellin_exp_half_mul_whittakerW`, `Complex.whittakerW_ofReal_eq_mellinBarnes`,
  `Complex.whittakerW_neg_symm`, `Complex.kummerU_kummer_transform`: Mellin–Barnes
  representation and $\mu \mapsto -\mu$ parameter symmetry.

## References

* Gaetano Agazzotti, Jean-Philippe Aguilar, *Fast and explicit European option pricing under
  tempered stable processes*, arXiv:2510.01211 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

/-! ### Part 1: Kummer bridge, real-axis compatibility, holomorphicity, and specializations -/

namespace Complex

/-- When $0 < \mathrm{Re}(\mu - \kappa + 1 / 2)$ and $0 < \mathrm{Re}(z)$, `Complex.whittakerW`
equals the Kummer integral formula
$\mathrm{e}^{-z / 2} z^{\mu + 1 / 2} U(\mu - \kappa + 1 / 2, 1 + 2\mu, z)$. -/
theorem whittakerW_eq_kummerU {κ μ z : ℂ} (ha : 0 < (μ - κ + 1 / 2).re) (hz : 0 < z.re) :
    whittakerW κ μ z =
      exp (-z / 2) * z ^ (μ + 1 / 2) * kummerU (μ - κ + 1 / 2) (1 + 2 * μ) z := by
  rw [whittakerW_def, tricomiU_eq_kummerU ha _ hz]

private lemma ofReal_whittaker_prefactor (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    exp (-(x : ℂ) / 2) * (x : ℂ) ^ ((μ : ℂ) + 1 / 2) =
      ((Real.exp (-x / 2) * x ^ (μ + 1 / 2) : ℝ) : ℂ) := by
  rw [ofReal_mul, ofReal_exp, ofReal_cpow hx]
  congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring

private lemma ofReal_whittaker_arg₁ (κ μ : ℝ) :
    (μ : ℂ) - (κ : ℂ) + 1 / 2 = ((μ - κ + 1 / 2 : ℝ) : ℂ) := by push_cast; ring

private lemma ofReal_whittaker_arg₂ (μ : ℝ) :
    (1 : ℂ) + 2 * (μ : ℂ) = ((1 + 2 * μ : ℝ) : ℂ) := by push_cast; ring

/-- On the nonnegative real half-line, `Complex.whittakerM` has zero imaginary part for real
parameters. -/
theorem whittakerM_ofReal_im (κ μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (whittakerM (κ : ℂ) (μ : ℂ) (x : ℂ)).im = 0 := by
  rw [whittakerM_def, ofReal_whittaker_prefactor μ hx, ofReal_whittaker_arg₁,
    ofReal_whittaker_arg₂, Real.complex_kummerM_ofReal, ← ofReal_mul, ofReal_im]

/-- On the nonnegative real half-line, `Complex.whittakerW` has zero imaginary part for real
parameters. -/
theorem whittakerW_ofReal_im (κ μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (whittakerW (κ : ℂ) (μ : ℂ) (x : ℂ)).im = 0 := by
  rw [whittakerW_def, ofReal_whittaker_prefactor μ hx, ofReal_whittaker_arg₁,
    ofReal_whittaker_arg₂, im_ofReal_mul, tricomiU_ofReal_im, mul_zero]

/-- `Complex.whittakerM` is holomorphic on the open right half-plane $\{z : 0 < \mathrm{Re}(z)\}$
whenever $1 + 2\mu$ avoids the nonpositive integers. -/
theorem differentiableOn_whittakerM (κ μ : ℂ) (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) :
    DifferentiableOn ℂ (whittakerM κ μ) {z : ℂ | 0 < z.re} := fun z (hz : 0 < z.re) ↦
  (hasDerivAt_whittakerM κ hμ (Or.inl hz)).differentiableAt.differentiableWithinAt

/-- `Complex.whittakerW` is holomorphic on the open right half-plane $\{z : 0 < \mathrm{Re}(z)\}$
for all $\kappa, \mu \in \mathbb{C}$. -/
theorem differentiableOn_whittakerW (κ μ : ℂ) :
    DifferentiableOn ℂ (whittakerW κ μ) {z : ℂ | 0 < z.re} := fun z (hz : 0 < z.re) ↦
  (hasDerivAt_whittakerW κ μ hz).differentiableAt.differentiableWithinAt

/-- Elementary specialization $W_{\kappa, 1 / 2 - \kappa}(z) = \mathrm{e}^{-z / 2} z^\kappa$
on the open right half-plane for all $\kappa \in \mathbb{C}$. -/
theorem whittakerW_one_half_sub (κ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    whittakerW κ (1 / 2 - κ) z = exp (-z / 2) * z ^ κ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [whittakerW_def, show 1 / 2 - κ - κ + 1 / 2 = 1 - 2 * κ by ring,
    show 1 + 2 * (1 / 2 - κ) = (1 - 2 * κ) + 1 by ring,
    tricomiU_add_one_middle (1 - 2 * κ) hz, mul_assoc, ← cpow_add _ _ hz0]
  congr 2; ring

end Complex

namespace Real

/-- Compatibility of `Complex.whittakerM` and `Real.whittakerM` on $[0, \infty)$. -/
theorem complex_whittakerM_ofReal (κ μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Complex.whittakerM (κ : ℂ) (μ : ℂ) (x : ℂ) = (whittakerM κ μ x : ℂ) := by
  rw [whittakerM_def]
  exact Complex.ext rfl (by simp [Complex.whittakerM_ofReal_im κ μ hx])

/-- Compatibility of `Complex.whittakerW` and `Real.whittakerW` on $[0, \infty)$. -/
theorem complex_whittakerW_ofReal (κ μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Complex.whittakerW (κ : ℂ) (μ : ℂ) (x : ℂ) = (whittakerW κ μ x : ℂ) := by
  rw [whittakerW_def]
  exact Complex.ext rfl (by simp [Complex.whittakerW_ofReal_im κ μ hx])

/-- Real factored formula for `Real.whittakerM` on $[0, \infty)$. -/
theorem whittakerM_of_nonneg (κ μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    whittakerM κ μ x =
      Real.exp (-x / 2) * x ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) x := by
  rw [whittakerM_def, Complex.whittakerM_def, Complex.ofReal_whittaker_prefactor μ hx,
    Complex.ofReal_whittaker_arg₁, Complex.ofReal_whittaker_arg₂, complex_kummerM_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real factored formula for `Real.whittakerW` on $[0, \infty)$ via `Complex.tricomiU`. -/
theorem whittakerW_of_nonneg (κ μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    whittakerW κ μ x =
      Real.exp (-x / 2) * x ^ (μ + 1 / 2) *
        (Complex.tricomiU ((μ - κ + 1 / 2 : ℝ) : ℂ) ((1 + 2 * μ : ℝ) : ℂ) (x : ℂ)).re := by
  rw [whittakerW_def, Complex.whittakerW_def, Complex.ofReal_whittaker_prefactor μ hx,
    Complex.ofReal_whittaker_arg₁, Complex.ofReal_whittaker_arg₂, Complex.re_ofReal_mul]

/-- Real Kummer integral formula for `Real.whittakerW` on $(0, \infty)$ when
$0 < \mu - \kappa + 1 / 2$. -/
theorem whittakerW_eq_kummerU {κ μ x : ℝ} (ha : 0 < μ - κ + 1 / 2) (hx : 0 < x) :
    whittakerW κ μ x =
      Real.exp (-x / 2) * x ^ (μ + 1 / 2) *
        (Complex.kummerU ((μ - κ + 1 / 2 : ℝ) : ℂ) ((1 + 2 * μ : ℝ) : ℂ) (x : ℂ)).re := by
  rw [whittakerW_of_nonneg κ μ hx.le,
    Complex.tricomiU_eq_kummerU (by simpa using ha) _ (by simpa using hx)]

/-- Strict positivity of `Real.whittakerW` on $(0, \infty)$ when $0 < \mu - \kappa + 1 / 2$. -/
theorem whittakerW_pos {κ μ x : ℝ} (ha : 0 < μ - κ + 1 / 2) (hx : 0 < x) :
    0 < whittakerW κ μ x := by
  rw [whittakerW_eq_kummerU ha hx]
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _))
    (Complex.kummerU_ofReal_re_pos ha (1 + 2 * μ) hx)

/-- Real elementary specialization $W_{\kappa, 1 / 2 - \kappa}(x) = \mathrm{e}^{-x / 2} x^\kappa$
for all $\kappa \in \mathbb{R}$ and $0 < x$. -/
theorem whittakerW_one_half_sub (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    whittakerW κ (1 / 2 - κ) x = Real.exp (-x / 2) * x ^ κ := by
  have h := Complex.whittakerW_one_half_sub (κ := (κ : ℂ)) (z := (x : ℂ)) (by simpa using hx)
  rw [show (1 / 2 : ℂ) - (κ : ℂ) = ((1 / 2 - κ : ℝ) : ℂ) by push_cast; ring,
    complex_whittakerW_ofReal κ (1 / 2 - κ) hx.le] at h
  have hr : Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ (κ : ℂ) =
      ((Real.exp (-x / 2) * x ^ κ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow hx.le]
    congr 1; congr 1; push_cast; ring
  exact Complex.ofReal_injective (h.trans hr)

end Real

/-! ### Part 2: Shifted Laplace power integrals -/

namespace Complex

private lemma one_add_rpow_le_const_mul_exp_whittaker {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → (1 + t) ^ c ≤ C * Real.exp (r * t) := by
  rcases le_or_gt c 0 with hc | hc
  · exact ⟨1, zero_lt_one, fun t _ ↦ by
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ 1 + t) hc,
        Real.one_le_exp (by positivity : (0 : ℝ) ≤ r * t)]⟩
  let n : ℕ := Nat.ceil c
  refine ⟨(2 : ℝ) ^ n * (1 + (n ! : ℝ) * r⁻¹ ^ n), by positivity, fun t ht ↦ ?_⟩
  have h1t : (1 + t) ^ c ≤ (1 + t) ^ n := (Real.rpow_natCast (1 + t) n) ▸
    Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil c)
  have hpow_le : (1 + t) ^ n ≤ (2 : ℝ) ^ n * (1 + t ^ n) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + t) (by linarith : 1 + t ≤ 2) n
      nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) n, pow_nonneg ht.le n]
    · calc (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = 2 ^ n * t ^ n := mul_pow 2 t n
        _ ≤ 2 ^ n * (1 + t ^ n) := by gcongr; linarith
  have hexp_ge : 1 ≤ Real.exp (r * t) := Real.one_le_exp (by positivity)
  have htn : t ^ n ≤ (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t) := by
    have h := Real.pow_div_factorial_le_exp (r * t) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at h
    calc t ^ n = (r ^ n * t ^ n) * r⁻¹ ^ n := by rw [inv_pow]; field_simp [(pow_pos hr n).ne']
      _ ≤ (Real.exp (r * t) * (n ! : ℝ)) * r⁻¹ ^ n := by gcongr
      _ = (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t) := by ring
  calc (1 + t) ^ c ≤ (2 : ℝ) ^ n * (1 + t ^ n) := h1t.trans hpow_le
    _ ≤ (2 : ℝ) ^ n * (Real.exp (r * t) + (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t)) := by gcongr
    _ = _ := by ring

/-- Integrability of the shifted Laplace power kernel
$y \mapsto \mathrm{e}^{-\lambda y} (x + y)^{-s_1 - 1} y^{-s_2 - 1}$ on $(0, \infty)$ for
$0 < \lambda$, $0 < x$, and $\mathrm{Re}(s_2) < 0$. -/
theorem integrableOn_Ioi_exp_neg_mul_cpow_add_cpow {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x)
    (s₁ : ℂ) {s₂ : ℂ} (hs₂ : s₂.re < 0) :
    IntegrableOn
      (fun y : ℝ ↦ exp (-(lam : ℂ) * y) * ((x : ℂ) + y) ^ (-s₁ - 1) * (y : ℂ) ^ (-s₂ - 1))
      (Ioi 0) := by
  obtain ⟨C, _, hbound⟩ :=
    one_add_rpow_le_const_mul_exp_whittaker (by positivity : 0 < lam * x / 2) (-s₁.re - 1)
  have hmeas : ContinuousOn
      (fun y : ℝ ↦ exp (-(lam : ℂ) * y) * ((x : ℂ) + y) ^ (-s₁ - 1) * (y : ℂ) ^ (-s₂ - 1))
      (Ioi 0) :=
    (((continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn).mul
      ((continuousOn_const.add continuous_ofReal.continuousOn).cpow_const fun _ (hy : 0 < _) ↦
        Or.inl (by simp; linarith))).mul
      (continuous_ofReal.continuousOn.cpow_const fun _ (hy : 0 < _) ↦ Or.inl (by simpa using hy))
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by simp; linarith : 0 < (-s₂).re)
    (half_pos hlam)).const_mul (C * x ^ (-s₁.re - 1))).mono'
    (hmeas.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [norm_mul, norm_mul, Complex.norm_exp, show (-(lam : ℂ) * (y : ℂ)).re = -(lam * y) by simp,
    show (x : ℂ) + (y : ℂ) = ((x + y : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp only [sub_re, neg_re, one_re]
  rw [show (x + y) ^ (-s₁.re - 1) = x ^ (-s₁.re - 1) * (1 + y / x) ^ (-s₁.re - 1) by
    rw [← Real.mul_rpow hx.le (by positivity)]; congr 1; field_simp [hx.ne']]
  calc Real.exp (-(lam * y)) * (x ^ (-s₁.re - 1) * (1 + y / x) ^ (-s₁.re - 1)) * y ^ (-s₂.re - 1)
      ≤ Real.exp (-(lam * y)) * (x ^ (-s₁.re - 1) * (C * Real.exp ((lam * x / 2) * (y / x)))) *
          y ^ (-s₂.re - 1) := by gcongr; exact hbound (y / x) (div_pos hy hx)
    _ = C * x ^ (-s₁.re - 1) * (y ^ ((-s₂).re - 1) * Real.exp (-(lam / 2 * y))) := by
        rw [show -(lam / 2 * y) = -(lam * y) + (lam * x / 2) * (y / x) by
          field_simp [hx.ne']; ring, Real.exp_add]; simp only [neg_re]; ring

/-- **Shifted Laplace power integral** (Gradshteyn & Ryzhik 9.222.2; *DLMF* 13.16.5): for
$0 < \lambda$, $0 < x$, and $s_1, s_2 \in \mathbb{C}$ with $\mathrm{Re}(s_2) < 0$,
$$\int_0^\infty \mathrm{e}^{-\lambda y} (x + y)^{-s_1 - 1} y^{-s_2 - 1}\,\mathrm{d}y
  = \Gamma(-s_2)\,\lambda^{(s_1 + s_2) / 2}\,x^{-(s_1 + s_2) / 2 - 1}\,
    \mathrm{e}^{\lambda x / 2}\,W_{(s_2 - s_1) / 2, -(1 + s_1 + s_2) / 2}(\lambda x).$$ -/
theorem integral_Ioi_exp_neg_mul_cpow_add_cpow {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x)
    (s₁ : ℂ) {s₂ : ℂ} (hs₂ : s₂.re < 0) :
    ∫ y in Ioi (0 : ℝ), exp (-(lam : ℂ) * y) * ((x : ℂ) + y) ^ (-s₁ - 1) * (y : ℂ) ^ (-s₂ - 1) =
      Gamma (-s₂) * (lam : ℂ) ^ ((s₁ + s₂) / 2) * (x : ℂ) ^ (-(s₁ + s₂) / 2 - 1) *
        exp ((lam : ℂ) * x / 2) *
        whittakerW ((s₂ - s₁) / 2) (-(1 + s₁ + s₂) / 2) ((lam : ℂ) * x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hlam0 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  let F : ℝ → ℂ := fun y ↦
    exp (-(lam : ℂ) * y) * ((x : ℂ) + y) ^ (-s₁ - 1) * (y : ℂ) ^ (-s₂ - 1)
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi' F 0 hx
  simp only [mul_zero] at hscale; rw [← hscale, Complex.real_smul]
  have hcongr : ∫ t in Ioi (0 : ℝ), F (x * t) = (x : ℂ) ^ (-s₁ - 1 + (-s₂ - 1)) *
      ∫ t in Ioi (0 : ℝ), exp (-((lam : ℂ) * x) * t) * (t : ℂ) ^ (-s₂ - 1) *
        (1 + (t : ℂ)) ^ ((-s₁ - s₂) - (-s₂) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [F]
    rw [show (x : ℂ) + ((x * t : ℝ) : ℂ) = (x : ℂ) * ((1 + t : ℝ) : ℂ) by push_cast; ring,
      ofReal_mul_cpow hx.le,
      show ((x * t : ℝ) : ℂ) = (x : ℂ) * (t : ℂ) by push_cast; rfl,
      ofReal_mul_cpow hx.le, cpow_add _ _ hx0,
      show ((1 + t : ℝ) : ℂ) = 1 + (t : ℂ) by push_cast; rfl,
      show exp (-(lam : ℂ) * ((x : ℂ) * (t : ℂ))) = exp (-((lam : ℂ) * x) * t) by congr 1; ring,
      show (-s₁ - s₂) - (-s₂) - 1 = -s₁ - 1 by ring]
    ring
  rw [hcongr, show ∫ t in Ioi (0 : ℝ), exp (-((lam : ℂ) * x) * t) * (t : ℂ) ^ (-s₂ - 1) *
        (1 + (t : ℂ)) ^ ((-s₁ - s₂) - (-s₂) - 1) =
      Gamma (-s₂) * kummerU (-s₂) (-s₁ - s₂) ((lam : ℂ) * x) from by
    rw [kummerU_def, ← mul_assoc, mul_inv_cancel₀ (Gamma_ne_zero_of_re_pos (by simp; linarith)),
      one_mul], whittakerW_def,
    show -(1 + s₁ + s₂) / 2 - (s₂ - s₁) / 2 + 1 / 2 = -s₂ by ring,
    show 1 + 2 * (-(1 + s₁ + s₂) / 2) = -s₁ - s₂ by ring,
    show -(1 + s₁ + s₂) / 2 + 1 / 2 = -(s₁ + s₂) / 2 by ring,
    ofReal_mul_cpow hlam.le]
  have hlam_canc : (lam : ℂ) ^ ((s₁ + s₂) / 2) * (lam : ℂ) ^ (-(s₁ + s₂) / 2) = 1 := by
    rw [← cpow_add _ _ hlam0, show (s₁ + s₂) / 2 + -(s₁ + s₂) / 2 = 0 by ring, cpow_zero]
  have hx_comb : (x : ℂ) ^ (-(s₁ + s₂) / 2 - 1) * (x : ℂ) ^ (-(s₁ + s₂) / 2) =
      (x : ℂ) * (x : ℂ) ^ (-s₁ - 1 + (-s₂ - 1)) := by
    rw [← cpow_add _ _ hx0, show -(s₁ + s₂) / 2 - 1 + -(s₁ + s₂) / 2 =
      1 + (-s₁ - 1 + (-s₂ - 1)) by ring, cpow_add _ _ hx0, cpow_one]
  have hexp_canc : exp ((lam : ℂ) * x / 2) * exp (-((lam : ℂ) * x) / 2) = 1 := by
    rw [← exp_add, show (lam : ℂ) * x / 2 + -((lam : ℂ) * x) / 2 = 0 by ring, exp_zero]
  set U := Gamma (-s₂) * kummerU (-s₂) (-s₁ - s₂) ((lam : ℂ) * x)
  have hU : U = Gamma (-s₂) * tricomiU (-s₂) (-s₁ - s₂) ((lam : ℂ) * x) := by
    dsimp [U]; rw [← tricomiU_eq_kummerU (by simp [hs₂]) _ (by simp [mul_pos hlam hx])]
  calc (x : ℂ) * ((x : ℂ) ^ (-s₁ - 1 + (-s₂ - 1)) * U)
      = 1 * ((x : ℂ) * (x : ℂ) ^ (-s₁ - 1 + (-s₂ - 1))) * 1 * U := by ring
    _ = ((lam : ℂ) ^ ((s₁ + s₂) / 2) * (lam : ℂ) ^ (-(s₁ + s₂) / 2)) *
          ((x : ℂ) ^ (-(s₁ + s₂) / 2 - 1) * (x : ℂ) ^ (-(s₁ + s₂) / 2)) *
          (exp ((lam : ℂ) * x / 2) * exp (-((lam : ℂ) * x) / 2)) * U := by
        rw [hlam_canc, hx_comb, hexp_canc]
    _ = _ := by rw [hU]; ring

end Complex

namespace Real

private lemma complex_shifted_laplace_integrand_eq_ofReal (lam x p q : ℝ) (hx : 0 < x) {y : ℝ}
    (hy : 0 < y) :
    Complex.exp (-(lam : ℂ) * y) * ((x : ℂ) + y) ^ (-(-p : ℂ) - 1) *
        (y : ℂ) ^ (-(-q : ℂ) - 1) =
      ((Real.exp (-lam * y) * (x + y) ^ (p - 1) * y ^ (q - 1) : ℝ) : ℂ) := by
  rw [show Complex.exp (-(lam : ℂ) * y) = ((Real.exp (-lam * y) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
    show ((x : ℂ) + y) ^ (-(-p : ℂ) - 1) = (((x + y) ^ (p - 1) : ℝ) : ℂ) by
      rw [show (x : ℂ) + (y : ℂ) = ((x + y : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow (by linarith)]; congr 1; push_cast; ring,
    show (y : ℂ) ^ (-(-q : ℂ) - 1) = ((y ^ (q - 1) : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow hy.le]; congr 1; push_cast; ring,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]

/-- Real integrability of the shifted Laplace power kernel
$y \mapsto \mathrm{e}^{-\lambda y} (x + y)^{p - 1} y^{q - 1}$ on $(0, \infty)$ for
$0 < \lambda$, $0 < x$, arbitrary $p \in \mathbb{R}$, and $0 < q$. -/
theorem integrableOn_Ioi_exp_neg_mul_rpow_add_rpow {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x)
    (p : ℝ) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-lam * y) * (x + y) ^ (p - 1) * y ^ (q - 1)) (Ioi 0) := by
  refine ((Complex.integrableOn_Ioi_exp_neg_mul_cpow_add_cpow hlam hx (-p : ℂ)
    (s₂ := (-q : ℂ)) (by simp [hq])).re).congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  change (Complex.exp (-(lam : ℂ) * y) * ((x : ℂ) + y) ^ (-(-p : ℂ) - 1) *
    (y : ℂ) ^ (-(-q : ℂ) - 1)).re = _
  rw [complex_shifted_laplace_integrand_eq_ofReal lam x p q hx hy, Complex.ofReal_re]

/-- **Real shifted Laplace power integral** (Gradshteyn & Ryzhik 9.222.2; *DLMF* 13.16.5): for
$0 < \lambda$, $0 < x$, $p \in \mathbb{R}$, and $0 < q$,
$$\int_0^\infty \mathrm{e}^{-\lambda y} (x + y)^{p - 1} y^{q - 1}\,\mathrm{d}y
  = \Gamma(q)\,\lambda^{-(p + q) / 2}\,x^{(p + q) / 2 - 1}\,
    \mathrm{e}^{\lambda x / 2}\,W_{(p - q) / 2, (p + q - 1) / 2}(\lambda x).$$ -/
theorem integral_Ioi_exp_neg_mul_rpow_add_rpow {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x)
    (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-lam * y) * (x + y) ^ (p - 1) * y ^ (q - 1) =
      Real.Gamma q * lam ^ (-(p + q) / 2) * x ^ ((p + q) / 2 - 1) *
        Real.exp (lam * x / 2) *
        whittakerW ((p - q) / 2) ((p + q - 1) / 2) (lam * x) := by
  have hc := Complex.integral_Ioi_exp_neg_mul_cpow_add_cpow hlam hx (-p : ℂ)
    (s₂ := (-q : ℂ)) (by simp [hq])
  have hlhs : ∫ y in Ioi (0 : ℝ), Complex.exp (-(lam : ℂ) * y) * ((x : ℂ) + y) ^ (-(-p : ℂ) - 1) *
      (y : ℂ) ^ (-(-q : ℂ) - 1) =
      ((∫ y in Ioi (0 : ℝ), Real.exp (-lam * y) * (x + y) ^ (p - 1) * y ^ (q - 1) : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      complex_shifted_laplace_integrand_eq_ofReal lam x p q hx hy]
    exact integral_ofReal
  have hrhs : Complex.Gamma (-(-q : ℂ)) * (lam : ℂ) ^ (((-p : ℂ) + (-q : ℂ)) / 2) *
        (x : ℂ) ^ (-((-p : ℂ) + (-q : ℂ)) / 2 - 1) * Complex.exp ((lam : ℂ) * x / 2) *
        Complex.whittakerW (((-q : ℂ) - (-p : ℂ)) / 2)
          (-(1 + (-p : ℂ) + (-q : ℂ)) / 2) ((lam : ℂ) * x) =
      ((Real.Gamma q * lam ^ (-(p + q) / 2) * x ^ ((p + q) / 2 - 1) *
        Real.exp (lam * x / 2) * whittakerW ((p - q) / 2) ((p + q - 1) / 2) (lam * x) : ℝ) :
        ℂ) := by
    rw [neg_neg, Complex.Gamma_ofReal,
      show (((-p : ℂ) + (-q : ℂ)) / 2) = ((-(p + q) / 2 : ℝ) : ℂ) by push_cast; ring,
      show (-((-p : ℂ) + (-q : ℂ)) / 2 - 1) = (((p + q) / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      show (lam : ℂ) * (x : ℂ) / 2 = ((lam * x / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((-q : ℂ) - (-p : ℂ)) / 2 = (((p - q) / 2 : ℝ) : ℂ) by push_cast; ring,
      show -(1 + (-p : ℂ) + (-q : ℂ)) / 2 = (((p + q - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
      show (lam : ℂ) * (x : ℂ) = ((lam * x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hlam.le, ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_exp,
      complex_whittakerW_ofReal _ _ (by positivity)]
    push_cast; rfl
  exact Complex.ofReal_injective (hlhs.symm.trans (hc.trans hrhs))

end Real

/-! ### Part 3: Mellin–Barnes integral representation and parameter symmetry -/

namespace Complex

private lemma ofReal_inv_cpow_eq_cpow_neg {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r⁻¹ : ℝ) : ℂ) ^ w = (r : ℂ) ^ (-w) := by
  have h1 : ((r⁻¹ : ℝ) : ℂ) ^ w * (r : ℂ) ^ w = 1 := by
    rw [← ofReal_mul_cpow (inv_nonneg.mpr hr.le), ← ofReal_mul,
      inv_mul_cancel₀ hr.ne', ofReal_one, one_cpow]
  calc ((r⁻¹ : ℝ) : ℂ) ^ w = (((r⁻¹ : ℝ) : ℂ) ^ w * (r : ℂ) ^ w) * (r : ℂ) ^ (-w) := by
        rw [mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'), add_neg_cancel,
          cpow_zero, mul_one]
    _ = (r : ℂ) ^ (-w) := by rw [h1, one_mul]

private lemma integral_Ioi_exp_neg_ofReal_mul_cpow {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 < t) :
    ∫ r in Ioi (0 : ℝ), exp (-(t : ℂ) * r) * (r : ℂ) ^ (w - 1) =
      Gamma w * (t : ℂ) ^ (-w) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  let G : ℝ → ℂ := fun u ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (w - 1)
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi G 0 ht
  simp only [mul_zero] at hscale
  have hG_eq : ∫ r in Ioi (0 : ℝ), G (t * r) =
      (t : ℂ) ^ (w - 1) * ∫ r in Ioi (0 : ℝ), exp (-(t : ℂ) * r) * (r : ℂ) ^ (w - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp [G]; rw [ofReal_exp, show ((-(t * r) : ℝ) : ℂ) = -(t : ℂ) * (r : ℂ) by push_cast; ring,
      show ((t * r : ℝ) : ℂ) = (t : ℂ) * (r : ℂ) by push_cast; rfl,
      ofReal_mul_cpow ht.le]; ring
  rw [hG_eq, show ∫ u in Ioi (0 : ℝ), G u = Gamma w from by
      rw [Gamma_eq_integral hw, GammaIntegral], Complex.real_smul] at hscale
  calc ∫ r in Ioi (0 : ℝ), exp (-(t : ℂ) * r) * (r : ℂ) ^ (w - 1)
      = (t : ℂ) ^ (1 - w) * ((t : ℂ) ^ (w - 1) *
          ∫ r in Ioi (0 : ℝ), exp (-(t : ℂ) * r) * (r : ℂ) ^ (w - 1)) := by
        rw [← mul_assoc, ← cpow_add _ _ ht0, show 1 - w + (w - 1) = 0 by ring, cpow_zero, one_mul]
    _ = Gamma w * (((t⁻¹ : ℝ) : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (1 - w)) := by
        rw [hscale, cpow_one]; ring
    _ = Gamma w * (t : ℂ) ^ (-w) := by
        rw [ofReal_inv_cpow_eq_cpow_neg ht 1, ← cpow_add _ _ ht0]; congr 2; ring

private lemma integral_Ioi_cpow_mul_one_add_cpow {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v)) =
      Gamma u * Gamma v / Gamma (u + v) := by
  have hchart : (fun x : ℝ ↦ x / (1 - x)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
  rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt hx.2)).hasDerivWithinAt)
    ((StrictMonoOn.injOn TauCeti.strictMonoOn_div_one_sub).mono Ioo_subset_Iio_self)]
  have hcongr : ∫ x in Ioo (0 : ℝ) 1, |((1 - x) ^ 2)⁻¹| •
        (((x / (1 - x) : ℝ) : ℂ) ^ (u - 1) * (1 + ((x / (1 - x) : ℝ) : ℂ)) ^ (-(u + v))) =
      ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x ⟨hx0, hx1⟩ ↦ ?_
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have h1x_ne : ((1 - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1x.ne'
    have hdiv : ((x / (1 - x) : ℝ) : ℂ) ^ (u - 1) =
        (x : ℂ) ^ (u - 1) * ((1 - x : ℝ) : ℂ) ^ (1 - u) := by
      rw [div_eq_mul_inv, ofReal_mul, ofReal_mul_cpow hx0.le,
        ofReal_inv_cpow_eq_cpow_neg h1x, show -(u - 1) = 1 - u by ring]
    have hbase : (1 + ((x / (1 - x) : ℝ) : ℂ)) ^ (-(u + v)) = ((1 - x : ℝ) : ℂ) ^ (u + v) := by
      rw [show 1 + ((x / (1 - x) : ℝ) : ℂ) = (((1 - x)⁻¹ : ℝ) : ℂ) from by
        exact_mod_cast (by field_simp [h1x.ne']; ring : (1 : ℝ) + x / (1 - x) = (1 - x)⁻¹),
        ofReal_inv_cpow_eq_cpow_neg h1x, neg_neg]
    have hjac : (((|((1 - x) ^ 2)⁻¹| : ℝ)) : ℂ) = ((1 - x : ℝ) : ℂ) ^ (-2 : ℂ) := by
      rw [abs_of_nonneg (by positivity), ← inv_pow, sq, ofReal_mul,
        ← cpow_one (((1 - x)⁻¹ : ℝ) : ℂ), ofReal_inv_cpow_eq_cpow_neg h1x 1,
        ← cpow_add _ _ h1x_ne]
      congr 1; norm_num
    rw [Complex.real_smul, hjac, hdiv, hbase,
      show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl]
    calc ((1 - x : ℝ) : ℂ) ^ (-2 : ℂ) *
          ((x : ℂ) ^ (u - 1) * ((1 - x : ℝ) : ℂ) ^ (1 - u) * ((1 - x : ℝ) : ℂ) ^ (u + v))
        = (x : ℂ) ^ (u - 1) * (((1 - x : ℝ) : ℂ) ^ (-2 : ℂ) *
            ((1 - x : ℝ) : ℂ) ^ (1 - u) * ((1 - x : ℝ) : ℂ) ^ (u + v)) := by ring
      _ = (x : ℂ) ^ (u - 1) * ((1 - x : ℝ) : ℂ) ^ (v - 1) := by
          rw [← cpow_add _ _ h1x_ne, ← cpow_add _ _ h1x_ne]; congr 2; ring
  rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact betaIntegral_eq_Gamma_mul_div u v hu hv

private lemma integrable_whittaker_mellin_prod {κ μ s : ℂ}
    (hs₁ : -(1 / 2 + μ).re < s.re) (hs₂ : -(1 / 2 - μ).re < s.re) (hs₃ : s.re < (-κ).re) :
    Integrable (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (1 / 2 + μ + s - 1) * exp (-(p.2 : ℂ) * p.1) *
        (p.1 : ℂ) ^ (μ - κ - 1 / 2) * (1 + (p.1 : ℂ)) ^ (μ + κ - 1 / 2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let α : ℝ := (1 / 2 + μ + s).re - 1
  have h1 : -1 < α := by dsimp [α]; simp at hs₁ ⊢; linarith
  have h2 : 0 < (-κ).re - s.re := by simp at hs₃ ⊢; linarith
  have h3 : 0 < (1 / 2 - μ + s).re := by simp at hs₂ ⊢; linarith
  have hg_int : IntegrableOn (fun t : ℝ ↦
      t ^ (-(α + 1)) • (t ^ (μ.re - κ.re - 1 / 2) * (1 + t) ^ (μ.re + κ.re - 1 / 2)))
      (Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_one_add_rpow h2 h3).congr_fun
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    symm; dsimp [α]; rw [← mul_assoc, ← Real.rpow_add ht]; congr 2 <;> simp <;> ring
  refine (TauCeti.integrable_rpow_mul_exp_neg_mul_smul_prod h1 hg_int).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)),
      p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioi (0 : ℝ) := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)]
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hr ↦ ⟨ht, hr⟩
  filter_upwards [hae] with p ⟨(ht : 0 < p.1), (hr : 0 < p.2)⟩
  dsimp [Function.uncurry, α]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp,
    show (-(p.2 : ℂ) * (p.1 : ℂ)).re = -(p.1 * p.2) by simp [mul_comm],
    Complex.norm_cpow_eq_rpow_re_of_pos ht,
    show (1 : ℂ) + (p.1 : ℂ) = ((1 + p.1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  apply le_of_eq; simp only [sub_re, add_re, one_re, div_ofNat_re]; ring

private lemma whittaker_mellin_integrand_eq {κ μ : ℂ} (ha : 0 < (1 / 2 + μ - κ).re) (s : ℂ)
    {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ (s - 1) • (exp ((r : ℂ) / 2) * whittakerW κ μ (r : ℂ)) =
      (Gamma (1 / 2 + μ - κ))⁻¹ * ∫ t in Ioi (0 : ℝ), (r : ℂ) ^ (1 / 2 + μ + s - 1) *
        exp (-(r : ℂ) * t) * (t : ℂ) ^ (μ - κ - 1 / 2) * (1 + (t : ℂ)) ^ (μ + κ - 1 / 2) := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have ha' : 0 < (μ - κ + 1 / 2).re := by
    convert ha using 1; simp only [add_re, sub_re, one_re, div_ofNat_re]; ring
  rw [smul_eq_mul, whittakerW_eq_kummerU ha' (by simpa using hr), kummerU_def]
  have hexp : exp ((r : ℂ) / 2) * exp (-(r : ℂ) / 2) = 1 := by
    rw [← exp_add, show (r : ℂ) / 2 + -(r : ℂ) / 2 = 0 by ring, exp_zero]
  have hpow : (r : ℂ) ^ (s - 1) * (r : ℂ) ^ (μ + 1 / 2) = (r : ℂ) ^ (1 / 2 + μ + s - 1) := by
    rw [← cpow_add _ _ hr0]; congr 1; ring
  have hint : (r : ℂ) ^ (1 / 2 + μ + s - 1) * ∫ t in Ioi (0 : ℝ), exp (-(r : ℂ) * t) *
        (t : ℂ) ^ (μ - κ + 1 / 2 - 1) * (1 + (t : ℂ)) ^ (1 + 2 * μ - (μ - κ + 1 / 2) - 1) =
      ∫ t in Ioi (0 : ℝ), (r : ℂ) ^ (1 / 2 + μ + s - 1) * exp (-(r : ℂ) * t) *
        (t : ℂ) ^ (μ - κ - 1 / 2) * (1 + (t : ℂ)) ^ (μ + κ - 1 / 2) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show μ - κ + 1 / 2 - 1 = μ - κ - 1 / 2 by ring,
      show 1 + 2 * μ - (μ - κ + 1 / 2) - 1 = μ + κ - 1 / 2 by ring]; ring
  rw [← hint, show 1 / 2 + μ - κ = μ - κ + 1 / 2 by ring]
  calc (r : ℂ) ^ (s - 1) * (exp ((r : ℂ) / 2) * (exp (-(r : ℂ) / 2) * (r : ℂ) ^ (μ + 1 / 2) *
        ((Gamma (μ - κ + 1 / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), exp (-(r : ℂ) * t) *
          (t : ℂ) ^ (μ - κ + 1 / 2 - 1) * (1 + (t : ℂ)) ^ (1 + 2 * μ - (μ - κ + 1 / 2) - 1))))
      = (Gamma (μ - κ + 1 / 2))⁻¹ * ((exp ((r : ℂ) / 2) * exp (-(r : ℂ) / 2)) *
          ((r : ℂ) ^ (s - 1) * (r : ℂ) ^ (μ + 1 / 2)) * ∫ t in Ioi (0 : ℝ), exp (-(r : ℂ) * t) *
            (t : ℂ) ^ (μ - κ + 1 / 2 - 1) *
            (1 + (t : ℂ)) ^ (1 + 2 * μ - (μ - κ + 1 / 2) - 1)) := by ring
    _ = _ := by rw [hexp, one_mul, hpow]

/-- Mellin convergence of $r \mapsto \mathrm{e}^{r / 2} W_{\kappa, \mu}(r)$ on the open strip
$-\mathrm{Re}(1 / 2 \pm \mu) < \mathrm{Re}(s) < \mathrm{Re}(-\kappa)$. -/
theorem mellinConvergent_exp_half_mul_whittakerW {κ μ s : ℂ}
    (hs₁ : -(1 / 2 + μ).re < s.re) (hs₂ : -(1 / 2 - μ).re < s.re) (hs₃ : s.re < (-κ).re) :
    MellinConvergent (fun r : ℝ ↦ exp ((r : ℂ) / 2) * whittakerW κ μ (r : ℂ)) s :=
  ((integrable_whittaker_mellin_prod hs₁ hs₂ hs₃).integral_prod_right.const_mul
    (Gamma (1 / 2 + μ - κ))⁻¹).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hr ↦
      (whittaker_mellin_integrand_eq (by simp at hs₁ hs₃ ⊢; linarith) s hr).symm)

/-- **Mellin transform of $\mathrm{e}^{r / 2} W_{\kappa, \mu}(r)$** (*DLMF* 13.16.11): on the open
vertical strip $-\mathrm{Re}(1 / 2 \pm \mu) < \mathrm{Re}(s) < \mathrm{Re}(-\kappa)$,
$$\mathcal{M}\bigl(r \mapsto \mathrm{e}^{r / 2} W_{\kappa, \mu}(r)\bigr)(s)
  = \frac{\Gamma(1 / 2 + \mu + s)\,\Gamma(1 / 2 - \mu + s)\,\Gamma(-\kappa - s)}
         {\Gamma(1 / 2 + \mu - \kappa)\,\Gamma(1 / 2 - \mu - \kappa)}.$$ -/
theorem mellin_exp_half_mul_whittakerW {κ μ s : ℂ}
    (hs₁ : -(1 / 2 + μ).re < s.re) (hs₂ : -(1 / 2 - μ).re < s.re) (hs₃ : s.re < (-κ).re) :
    mellin (fun r : ℝ ↦ exp ((r : ℂ) / 2) * whittakerW κ μ (r : ℂ)) s =
      Gamma (1 / 2 + μ + s) * Gamma (1 / 2 - μ + s) * Gamma (-κ - s) /
        (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ)) := by
  have hw : 0 < (1 / 2 + μ + s).re := by simp at hs₁ ⊢; linarith
  have hu : 0 < (-κ - s).re := by simp at hs₃ ⊢; linarith
  have hv : 0 < (1 / 2 - μ + s).re := by simp at hs₂ ⊢; linarith
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦
    whittaker_mellin_integrand_eq (by simp at hs₁ hs₃ ⊢; linarith) s hr), integral_const_mul,
    ← integral_integral_swap (integrable_whittaker_mellin_prod hs₁ hs₂ hs₃)]
  have hinner : ∫ t in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (1 / 2 + μ + s - 1) *
        exp (-(r : ℂ) * t) * (t : ℂ) ^ (μ - κ - 1 / 2) * (1 + (t : ℂ)) ^ (μ + κ - 1 / 2) =
      Gamma (1 / 2 + μ + s) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((-κ - s) - 1) *
        (1 + (t : ℂ)) ^ (-((-κ - s) + (1 / 2 - μ + s))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hpull : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (1 / 2 + μ + s - 1) * exp (-(r : ℂ) * t) *
          (t : ℂ) ^ (μ - κ - 1 / 2) * (1 + (t : ℂ)) ^ (μ + κ - 1 / 2) =
        ((t : ℂ) ^ (μ - κ - 1 / 2) * (1 + (t : ℂ)) ^ (μ + κ - 1 / 2)) *
          ∫ r in Ioi (0 : ℝ), exp (-(t : ℂ) * r) * (r : ℂ) ^ (1 / 2 + μ + s - 1) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [show -(r : ℂ) * (t : ℂ) = -(t : ℂ) * (r : ℂ) by ring]; ring
    rw [hpull, integral_Ioi_exp_neg_ofReal_mul_cpow hw ht,
      show μ + κ - 1 / 2 = -((-κ - s) + (1 / 2 - μ + s)) by ring]
    have htp : (t : ℂ) ^ (μ - κ - 1 / 2) * (t : ℂ) ^ (-(1 / 2 + μ + s)) =
        (t : ℂ) ^ ((-κ - s) - 1) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]; congr 1; ring
    linear_combination (Gamma (1 / 2 + μ + s) *
      (1 + (t : ℂ)) ^ (-((-κ - s) + (1 / 2 - μ + s)))) * htp
  rw [hinner, integral_Ioi_cpow_mul_one_add_cpow hu hv,
    show -κ - s + (1 / 2 - μ + s) = 1 / 2 - μ - κ by ring]
  ring

/-- Exponential vertical decay of the Whittaker Mellin–Barnes Gamma product: via Stirling's
vertical bounds, for any $\kappa, \mu \in \mathbb{C}$ and $c \in \mathbb{R}$ there exists $C > 0$
such that for all $|y| \ge 2 (1 + |\mathrm{Im}(\mu)| + |\mathrm{Im}(\kappa)|)$,
$$\|\Gamma(1 / 2 + \mu + c + \mathrm{i} y)\,\Gamma(1 / 2 - \mu + c + \mathrm{i} y)\,
    \Gamma(-\kappa - c - \mathrm{i} y)\|
  \le C\,|y|^{c - \mathrm{Re}(\kappa) - 1 / 2}\,\mathrm{e}^{-3\pi |y| / 2}.$$ -/
theorem exists_whittakerW_mellinBarnes_vertical_bound (κ μ : ℂ) (c : ℝ) :
    ∃ C > 0, ∀ y : ℝ, 2 * (1 + |μ.im| + |κ.im|) ≤ |y| →
      ‖Gamma (1 / 2 + μ + ((c : ℂ) + y * I)) * Gamma (1 / 2 - μ + ((c : ℂ) + y * I)) *
        Gamma (-κ - ((c : ℂ) + y * I))‖ ≤
        C * |y| ^ (c - κ.re - 1 / 2) * Real.exp (-3 * Real.pi * |y| / 2) := by
  let a₁ : ℝ := 1 / 2 + μ.re + c; let a₂ : ℝ := 1 / 2 - μ.re + c; let a₃ : ℝ := -κ.re - c
  obtain ⟨_, C₁, _, hC₁, hb₁⟩ := exists_vertical_Gamma_bounds a₁
  obtain ⟨_, C₂, _, hC₂, hb₂⟩ := exists_vertical_Gamma_bounds a₂
  obtain ⟨_, C₃, _, hC₃, hb₃⟩ := exists_vertical_Gamma_bounds a₃
  let S : ℝ := |μ.im| + |κ.im|
  let M : ℝ → ℝ := fun a ↦ max ((1 / 2 : ℝ) ^ (a - 1 / 2)) ((2 : ℝ) ^ (a - 1 / 2))
  refine ⟨C₁ * C₂ * C₃ * (M a₁ * M a₂ * M a₃) * Real.exp (Real.pi * S), by positivity,
    fun y hy ↦ ?_⟩
  have hy_pos : 0 < |y| := by linarith [abs_nonneg μ.im, abs_nonneg κ.im]
  have hbd : ∀ a C δ : ℝ, (∀ b : ℝ, 1 ≤ |b| → ‖Gamma (↑a + ↑b * I)‖ ≤ C * |b| ^ (a - 1 / 2) *
      Real.exp (-Real.pi * |b| / 2)) → 0 < C → |δ| ≤ S →
      ‖Gamma (↑a + ↑(y + δ) * I)‖ ≤
        C * (M a * |y| ^ (a - 1 / 2)) * Real.exp (-Real.pi * (|y| - |δ|) / 2) :=
    fun a C δ hb _ hδ ↦ by
      have ht1 : |y| - |δ| ≤ |y + δ| := by
        simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub y (-δ)
      have ht2 : |y + δ| ≤ |y| + |δ| := abs_add_le y δ
      have hqp : (|y + δ| / |y|) ^ (a - 1 / 2) ≤ M a := by
        rcases le_or_gt 0 (a - 1 / 2) with hp | hp
        · exact le_max_of_le_right (Real.rpow_le_rpow (by positivity)
            ((div_le_iff₀ hy_pos).mpr (by linarith)) hp)
        · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos (by norm_num)
            ((le_div_iff₀ hy_pos).mpr (by linarith)) hp.le)
      have hp : |y + δ| ^ (a - 1 / 2) ≤ M a * |y| ^ (a - 1 / 2) := by
        calc |y + δ| ^ (a - 1 / 2)
            = (|y + δ| / |y|) ^ (a - 1 / 2) * |y| ^ (a - 1 / 2) := by
              rw [Real.div_rpow (abs_nonneg _) hy_pos.le, div_mul_cancel₀ _ (by positivity)]
          _ ≤ M a * |y| ^ (a - 1 / 2) := mul_le_mul_of_nonneg_right hqp (by positivity)
      have he : Real.exp (-Real.pi * |y + δ| / 2) ≤ Real.exp (-Real.pi * (|y| - |δ|) / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      exact (hb _ (by linarith)).trans (by gcongr)
  have h1 := hbd a₁ C₁ μ.im (fun b hb ↦ (hb₁ b hb).2) hC₁
    (by dsimp [S]; linarith [abs_nonneg κ.im])
  have h2 := hbd a₂ C₂ (-μ.im) (fun b hb ↦ (hb₂ b hb).2) hC₂
    (by dsimp [S]; rw [abs_neg]; linarith [abs_nonneg κ.im])
  have h3 := hbd a₃ C₃ κ.im (fun b hb ↦ (hb₃ b hb).2) hC₃
    (by dsimp [S]; linarith [abs_nonneg μ.im])
  have h3' : ‖Gamma (↑a₃ + ↑(-y - κ.im) * I)‖ = ‖Gamma (↑a₃ + ↑(y + κ.im) * I)‖ := by
    rw [show (↑a₃ + ↑(-y - κ.im) * I : ℂ) = starRingEnd ℂ (↑a₃ + ↑(y + κ.im) * I) by
      apply Complex.ext <;> simp; ring, Complex.Gamma_conj, Complex.norm_conj]
  rw [norm_mul, norm_mul,
    show 1 / 2 + μ + ((c : ℂ) + y * I) = (a₁ : ℂ) + ((y + μ.im : ℝ) : ℂ) * I by
      apply Complex.ext <;> simp [a₁]; ring,
    show 1 / 2 - μ + ((c : ℂ) + y * I) = (a₂ : ℂ) + ((y + -μ.im : ℝ) : ℂ) * I by
      apply Complex.ext <;> simp [a₂]; ring,
    show -κ - ((c : ℂ) + y * I) = (a₃ : ℂ) + ((-y - κ.im : ℝ) : ℂ) * I by
      apply Complex.ext <;> simp [a₃]; ring, h3']
  have hexp : Real.exp (-Real.pi * (|y| - |μ.im|) / 2) *
      Real.exp (-Real.pi * (|y| - |-μ.im|) / 2) *
      Real.exp (-Real.pi * (|y| - |κ.im|) / 2) ≤
      Real.exp (Real.pi * S) * Real.exp (-3 * Real.pi * |y| / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    rw [abs_neg]; have hpi := Real.pi_pos; dsimp [S]; nlinarith [abs_nonneg κ.im]
  have hy_pow : |y| ^ (a₁ - 1 / 2) * |y| ^ (a₂ - 1 / 2) * |y| ^ (a₃ - 1 / 2) =
      |y| ^ (c - κ.re - 1 / 2) := by
    rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; congr 1; dsimp [a₁, a₂, a₃]; ring
  calc ‖Gamma (↑a₁ + ↑(y + μ.im) * I)‖ * ‖Gamma (↑a₂ + ↑(y + -μ.im) * I)‖ *
        ‖Gamma (↑a₃ + ↑(y + κ.im) * I)‖
      ≤ (C₁ * (M a₁ * |y| ^ (a₁ - 1 / 2)) * Real.exp (-Real.pi * (|y| - |μ.im|) / 2)) *
          (C₂ * (M a₂ * |y| ^ (a₂ - 1 / 2)) * Real.exp (-Real.pi * (|y| - |-μ.im|) / 2)) *
          (C₃ * (M a₃ * |y| ^ (a₃ - 1 / 2)) * Real.exp (-Real.pi * (|y| - |κ.im|) / 2)) :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
          (by positivity)
    _ = C₁ * C₂ * C₃ * (M a₁ * M a₂ * M a₃) *
          (|y| ^ (a₁ - 1 / 2) * |y| ^ (a₂ - 1 / 2) * |y| ^ (a₃ - 1 / 2)) *
          (Real.exp (-Real.pi * (|y| - |μ.im|) / 2) *
            Real.exp (-Real.pi * (|y| - |-μ.im|) / 2) *
            Real.exp (-Real.pi * (|y| - |κ.im|) / 2)) := by ring
    _ ≤ C₁ * C₂ * C₃ * (M a₁ * M a₂ * M a₃) * |y| ^ (c - κ.re - 1 / 2) *
          (Real.exp (Real.pi * S) * Real.exp (-3 * Real.pi * |y| / 2)) := by
        rw [hy_pow]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

private lemma integrable_whittaker_gamma_triple {κ μ : ℂ} {c : ℝ}
    (hc₁ : -(1 / 2 + μ).re < c) (hc₂ : -(1 / 2 - μ).re < c) (hc₃ : c < (-κ).re) :
    Integrable (fun y : ℝ ↦
      Gamma (1 / 2 + μ + ((c : ℂ) + y * I)) * Gamma (1 / 2 - μ + ((c : ℂ) + y * I)) *
        Gamma (-κ - ((c : ℂ) + y * I)) / (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ))) := by
  let σ₁ : ℝ := (1 / 2 + μ).re + c; let σ₂ : ℝ := (1 / 2 - μ).re + c; let σ₃ : ℝ := (-κ).re - c
  have hσ₁ : 0 < σ₁ := by dsimp [σ₁]; simp at hc₁ ⊢; linarith
  have hσ₂ : 0 < σ₂ := by dsimp [σ₂]; simp at hc₂ ⊢; linarith
  obtain ⟨C, hC⟩ := exists_norm_Gamma_le_mul_inv_one_add_sq_pow
    (σ := σ₃) (fun n ↦ by dsimp [σ₃]; simp at hc₃; linarith [Nat.cast_nonneg (α := ℝ) n]) 1
  let D : ℝ := ‖(Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ))⁻¹‖
  have hdom : Integrable (fun y : ℝ ↦
      Real.Gamma σ₁ * Real.Gamma σ₂ * C * D * (1 + (-κ.im - y) ^ 2)⁻¹) :=
    (((TauCeti.integrable_one_add_sq_rpow (s := (1 : ℝ)) (by norm_num)).congr
      (Filter.Eventually.of_forall fun t ↦ Real.rpow_neg_one (1 + t ^ 2))).comp_sub_left
      (-κ.im)).const_mul _
  have hcont : Continuous (fun y : ℝ ↦
      Gamma (1 / 2 + μ + ((c : ℂ) + y * I)) * Gamma (1 / 2 - μ + ((c : ℂ) + y * I)) *
        Gamma (-κ - ((c : ℂ) + y * I)) / (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ))) := by
    refine ((Continuous.mul ?_ ?_).mul ?_).div_const _ <;>
    · refine continuous_iff_continuousAt.mpr fun y ↦
        (differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
      have hre := congr_arg Complex.re hm
      simp at hc₁ hc₂ hc₃ hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  have b1 : ‖Gamma (1 / 2 + μ + ((c : ℂ) + y * I))‖ ≤ Real.Gamma σ₁ := by
    simpa [σ₁, add_assoc] using norm_Gamma_le_Gamma_re (s := 1 / 2 + μ + ((c : ℂ) + y * I))
      (by simp only [add_re, one_re, div_ofNat_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_zero, add_zero]; simp at hc₁; linarith)
  have b2 : ‖Gamma (1 / 2 - μ + ((c : ℂ) + y * I))‖ ≤ Real.Gamma σ₂ := by
    simpa [σ₂, sub_eq_add_neg, add_assoc] using norm_Gamma_le_Gamma_re
      (s := 1 / 2 - μ + ((c : ℂ) + y * I))
      (by simp only [add_re, sub_re, one_re, div_ofNat_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_zero, add_zero]; simp at hc₂; linarith)
  have b3 : ‖Gamma (-κ - ((c : ℂ) + y * I))‖ ≤ C * (1 + (-κ.im - y) ^ 2)⁻¹ := by
    rw [show -κ - ((c : ℂ) + y * I) = (σ₃ : ℂ) + ((-κ.im - y : ℝ) : ℂ) * I by
      apply Complex.ext <;> simp [σ₃]]
    simpa [pow_one] using hC (-κ.im - y)
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
  calc ‖Gamma (1 / 2 + μ + ((c : ℂ) + y * I))‖ * ‖Gamma (1 / 2 - μ + ((c : ℂ) + y * I))‖ *
        ‖Gamma (-κ - ((c : ℂ) + y * I))‖ * D
      ≤ Real.Gamma σ₁ * Real.Gamma σ₂ * (C * (1 + (-κ.im - y) ^ 2)⁻¹) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _)
          (Real.Gamma_pos_of_pos hσ₁).le) b3 (norm_nonneg _)
          (mul_nonneg (Real.Gamma_pos_of_pos hσ₁).le (Real.Gamma_pos_of_pos hσ₂).le))
          (norm_nonneg _)
    _ = Real.Gamma σ₁ * Real.Gamma σ₂ * C * D * (1 + (-κ.im - y) ^ 2)⁻¹ := by ring

/-- Vertical integrability of the Whittaker Mellin–Barnes integrand along $\mathrm{Re}(s) = c$ for
$-\mathrm{Re}(1 / 2 \pm \mu) < c < \mathrm{Re}(-\kappa)$ and $0 < x$. -/
theorem integrable_whittakerW_mellinBarnes_kernel {κ μ : ℂ} {c x : ℝ}
    (hc₁ : -(1 / 2 + μ).re < c) (hc₂ : -(1 / 2 - μ).re < c) (hc₃ : c < (-κ).re)
    (hx : 0 < x) :
    Integrable (fun y : ℝ ↦
      (Gamma (1 / 2 + μ + ((c : ℂ) + y * I)) * Gamma (1 / 2 - μ + ((c : ℂ) + y * I)) *
        Gamma (-κ - ((c : ℂ) + y * I)) / (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ))) *
        (x : ℂ) ^ (-((c : ℂ) + y * I))) := by
  have hbase := integrable_whittaker_gamma_triple hc₁ hc₂ hc₃
  refine (hbase.norm.const_mul (x ^ (-c))).mono'
    (hbase.aestronglyMeasurable.mul (by fun_prop : Measurable _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    show (-((c : ℂ) + (y : ℂ) * I)).re = -c by simp, mul_comm]

/-- **Mellin–Barnes integral representation of $\mathrm{e}^{x / 2} W_{\kappa, \mu}(x)$** (*DLMF*
13.16.11): for $0 < x$ and any $c \in \mathbb{R}$ in the open strip
$-\mathrm{Re}(1 / 2 \pm \mu) < c < \mathrm{Re}(-\kappa)$,
$$\mathrm{e}^{x / 2}\,W_{\kappa, \mu}(x)
  = \frac{1}{2\pi} \int_{-\infty}^{\infty}
      \frac{\Gamma(1 / 2 + \mu + c + \mathrm{i} y)\,
            \Gamma(1 / 2 - \mu + c + \mathrm{i} y)\,
            \Gamma(-\kappa - c - \mathrm{i} y)}
           {\Gamma(1 / 2 + \mu - \kappa)\,\Gamma(1 / 2 - \mu - \kappa)}\,
      x^{-(c + \mathrm{i} y)}\,\mathrm{d}y.$$ -/
theorem exp_half_mul_whittakerW_eq_mellinBarnes {κ μ : ℂ} {c x : ℝ}
    (hc₁ : -(1 / 2 + μ).re < c) (hc₂ : -(1 / 2 - μ).re < c) (hc₃ : c < (-κ).re)
    (hx : 0 < x) :
    exp ((x : ℂ) / 2) * whittakerW κ μ (x : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ,
          (Gamma (1 / 2 + μ + ((c : ℂ) + y * I)) * Gamma (1 / 2 - μ + ((c : ℂ) + y * I)) *
            Gamma (-κ - ((c : ℂ) + y * I)) / (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ))) *
            (x : ℂ) ^ (-((c : ℂ) + y * I)) := by
  let f : ℝ → ℂ := fun r ↦ exp ((r : ℂ) / 2) * whittakerW κ μ (r : ℂ)
  have hmellin_line : ∀ y : ℝ, mellin f ((c : ℂ) + y * I) =
      Gamma (1 / 2 + μ + ((c : ℂ) + y * I)) * Gamma (1 / 2 - μ + ((c : ℂ) + y * I)) *
        Gamma (-κ - ((c : ℂ) + y * I)) / (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ)) :=
    fun y ↦ mellin_exp_half_mul_whittakerW (by simp at hc₁ ⊢; linarith)
      (by simp at hc₂ ⊢; linarith) (by simp at hc₃ ⊢; linarith)
  have hinv := mellinInv_mellin_eq c f hx
    (mellinConvergent_exp_half_mul_whittakerW (by simpa using hc₁) (by simpa using hc₂)
      (by simpa using hc₃))
    ((integrable_whittaker_gamma_triple hc₁ hc₂ hc₃).congr
      (Filter.Eventually.of_forall fun y ↦ (hmellin_line y).symm))
    (((Complex.continuous_exp.comp (continuous_ofReal.div_const 2)).continuousAt).mul
      (((differentiableOn_whittakerW κ μ).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simpa using hx))).continuousAt.comp continuous_ofReal.continuousAt))
  change f x = _; rw [← hinv, mellinInv, Complex.real_smul,
    show (((1 / (2 * Real.pi) : ℝ)) : ℂ) = (2 * Real.pi : ℂ)⁻¹ by push_cast; ring]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, hmellin_line y, mul_comm]

/-- **Mellin–Barnes integral representation of $W_{\kappa, \mu}(x)$** (*DLMF* 13.16.11) on
$(0, \infty)$. -/
theorem whittakerW_ofReal_eq_mellinBarnes {κ μ : ℂ} {c x : ℝ}
    (hc₁ : -(1 / 2 + μ).re < c) (hc₂ : -(1 / 2 - μ).re < c) (hc₃ : c < (-κ).re)
    (hx : 0 < x) :
    whittakerW κ μ (x : ℂ) =
      exp (-(x : ℂ) / 2) * (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ,
          (Gamma (1 / 2 + μ + ((c : ℂ) + y * I)) * Gamma (1 / 2 - μ + ((c : ℂ) + y * I)) *
            Gamma (-κ - ((c : ℂ) + y * I)) / (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ))) *
            (x : ℂ) ^ (-((c : ℂ) + y * I)) := by
  have hmb := congr_arg (exp (-(x : ℂ) / 2) * ·)
    (exp_half_mul_whittakerW_eq_mellinBarnes (κ := κ) (μ := μ) hc₁ hc₂ hc₃ hx)
  rw [← mul_assoc, ← exp_add, show -(x : ℂ) / 2 + (x : ℂ) / 2 = 0 by ring,
    exp_zero, one_mul] at hmb
  simpa only [mul_assoc] using hmb

private lemma tendsto_add_div_nhdsNE {a δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ((a + δ / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (a : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n h ↦ ?_⟩
  · have h0 : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (continuous_ofReal.tendsto a).comp
      (by simpa using (tendsto_const_nhds (x := a)).add h0)
  · have hr := Complex.ofReal_injective h; have hp : 0 < δ / ((n : ℝ) + 1) := by positivity
    linarith

private lemma eqOn_right_halfPlane_of_ofReal_eq {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    (hreal : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) :
    EqOn f g {z : ℂ | 0 < z.re} := by
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (hf.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected
    (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})
    ((tendsto_add_div_nhdsNE (a := 1) (δ := 1) zero_lt_one).frequently
      ((Filter.Eventually.of_forall fun n : ℕ ↦
        hreal (1 + 1 / ((n : ℝ) + 1)) (by positivity)).frequently))

/-- **Parameter symmetry of `Complex.whittakerW`** (*DLMF* 13.14.31):
$W_{\kappa, -\mu}(z) = W_{\kappa, \mu}(z)$ on the open right half-plane whenever
$0 < \mathrm{Re}(\mu - \kappa + 1 / 2)$ and $0 < \mathrm{Re}(-\mu - \kappa + 1 / 2)$. -/
theorem whittakerW_neg_symm {κ μ z : ℂ}
    (h₁ : 0 < (μ - κ + 1 / 2).re) (h₂ : 0 < (-μ - κ + 1 / 2).re) (hz : 0 < z.re) :
    whittakerW κ (-μ) z = whittakerW κ μ z := by
  refine eqOn_right_halfPlane_of_ofReal_eq (differentiableOn_whittakerW κ (-μ))
    (differentiableOn_whittakerW κ μ) (fun x hx ↦ ?_) hz
  let lo : ℝ := max (-(1 / 2 + μ.re)) (-(1 / 2 - μ.re)); let c : ℝ := (lo - κ.re) / 2
  have hlo_lt : lo < -κ.re := max_lt (by simp at h₁; linarith) (by simp at h₂; linarith)
  have hc₁ : -(1 / 2 + μ).re < c := by
    have := le_max_left (-(1 / 2 + μ.re)) (-(1 / 2 - μ.re))
    simp only [add_re, one_re, div_ofNat_re]; dsimp [lo, c] at this ⊢; linarith
  have hc₂ : -(1 / 2 - μ).re < c := by
    have := le_max_right (-(1 / 2 + μ.re)) (-(1 / 2 - μ.re))
    simp only [sub_re, one_re, div_ofNat_re]; dsimp [lo, c] at this ⊢; linarith
  have hc₃ : c < (-κ).re := by simp only [neg_re]; dsimp [c]; linarith
  rw [whittakerW_ofReal_eq_mellinBarnes (by simpa [sub_eq_add_neg] using hc₂)
      (by simpa using hc₁) hc₃ hx,
    whittakerW_ofReal_eq_mellinBarnes hc₁ hc₂ hc₃ hx]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; congr 1
  rw [show 1 / 2 + -μ + ((c : ℂ) + y * I) = 1 / 2 - μ + ((c : ℂ) + y * I) by ring,
    show 1 / 2 - -μ + ((c : ℂ) + y * I) = 1 / 2 + μ + ((c : ℂ) + y * I) by ring,
    show 1 / 2 + -μ - κ = 1 / 2 - μ - κ by ring, show 1 / 2 - -μ - κ = 1 / 2 + μ - κ by ring]
  ring

/-- **Kummer's transformation for Tricomi's confluent hypergeometric function** (*DLMF* 13.2.40):
for $0 < \mathrm{Re}(a)$, $0 < \mathrm{Re}(a - b + 1)$, and $0 < \mathrm{Re}(z)$,
$U(a, b, z) = z^{1 - b}\,U(a - b + 1, 2 - b, z)$. -/
theorem kummerU_kummer_transform {a b z : ℂ}
    (ha : 0 < a.re) (hab : 0 < (a - b + 1).re) (hz : 0 < z.re) :
    kummerU a b z = z ^ (1 - b) * kummerU (a - b + 1) (2 - b) z := by
  let μ : ℂ := (b - 1) / 2; let κ : ℂ := b / 2 - a
  have h₁ : μ - κ + 1 / 2 = a := by dsimp [μ, κ]; ring
  have h₂ : -μ - κ + 1 / 2 = a - b + 1 := by dsimp [μ, κ]; ring
  have ha₁ : 0 < (μ - κ + 1 / 2).re := h₁.symm ▸ ha
  have ha₂ : 0 < (-μ - κ + 1 / 2).re := h₂.symm ▸ hab
  have hsym := (whittakerW_neg_symm ha₁ ha₂ hz).symm
  have hL := whittakerW_eq_kummerU (κ := κ) (μ := μ) ha₁ hz
  have hR := whittakerW_eq_kummerU (κ := κ) (μ := -μ) ha₂ hz
  rw [hL, hR, h₁, show 1 + 2 * μ = b by dsimp [μ]; ring,
    show -μ - κ + 1 / 2 = a - b + 1 by dsimp [μ, κ]; ring,
    show 1 + 2 * -μ = 2 - b by dsimp [μ]; ring, show μ + 1 / 2 = b / 2 by dsimp [μ]; ring,
    show -μ + 1 / 2 = 1 - b / 2 by dsimp [μ]; ring] at hsym
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have he : exp (z / 2) * exp (-z / 2) = 1 := by
    rw [← exp_add, show z / 2 + -z / 2 = 0 by ring, exp_zero]
  have hp : z ^ (-(b / 2)) * z ^ (b / 2) = 1 := by
    rw [← cpow_add _ _ hz0, neg_add_cancel, cpow_zero]
  calc kummerU a b z
      = (exp (z / 2) * z ^ (-(b / 2))) * (exp (-z / 2) * z ^ (b / 2) * kummerU a b z) := by
        linear_combination (-kummerU a b z * (exp (z / 2) * exp (-z / 2))) * hp -
          kummerU a b z * he
    _ = (exp (z / 2) * exp (-z / 2)) * (z ^ (-(b / 2)) * z ^ (1 - b / 2)) *
          kummerU (a - b + 1) (2 - b) z := by rw [hsym]; ring
    _ = z ^ (1 - b) * kummerU (a - b + 1) (2 - b) z := by
        rw [he, one_mul, ← cpow_add _ _ hz0, show -(b / 2) + (1 - b / 2) = 1 - b by ring]

end Complex

namespace Real

/-- **Parameter symmetry of `Real.whittakerW`** (*DLMF* 13.14.31):
$W_{\kappa, -\mu}(x) = W_{\kappa, \mu}(x)$ for $0 < x$ whenever $0 < \mu - \kappa + 1 / 2$ and
$0 < -\mu - \kappa + 1 / 2$. -/
theorem whittakerW_neg_symm {κ μ x : ℝ}
    (h₁ : 0 < μ - κ + 1 / 2) (h₂ : 0 < -μ - κ + 1 / 2) (hx : 0 < x) :
    whittakerW κ (-μ) x = whittakerW κ μ x := by
  have hc := Complex.whittakerW_neg_symm (κ := (κ : ℂ)) (μ := (μ : ℂ)) (z := (x : ℂ))
    (by simp; linarith) (by simp; linarith) (by simpa using hx)
  rw [← Complex.ofReal_neg, complex_whittakerW_ofReal κ (-μ) hx.le,
    complex_whittakerW_ofReal κ μ hx.le] at hc
  exact Complex.ofReal_injective hc

end Real

end

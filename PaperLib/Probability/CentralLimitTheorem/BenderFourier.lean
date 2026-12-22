module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Fourier-Analytic Engine for Bender's Local Limit Theorem

This module provides the characteristic-function estimates and Gaussian Fourier-integral bounds
underlying Bender's local limit theorem for sums of independent Bernoulli random variables with
parameters $p_j \in [0, 1]$ and total variance $\sigma^2 = \sum_j p_j (1 - p_j)$.

## Main declarations

- `ProbabilityTheory.bernoulliChar`, `ProbabilityTheory.bernoulliProdChar`: centered
  characteristic function of a single $\mathrm{Bernoulli}(p)$ random variable and of a finite
  independent sum (`bernoulliChar_def`, `bernoulliProdChar_def`, `bernoulliChar_eq_add`,
  `norm_bernoulliChar_sq`, `norm_bernoulliChar_le_one`).
- `ProbabilityTheory.scaledCharIntegrand`, `ProbabilityTheory.gaussFourierIntegrand`: scaled
  characteristic-function integrand on $[-\pi \sigma, \pi \sigma]$ and the standard Gaussian
  Fourier integrand on $\mathbb{R}$ (`scaledCharIntegrand_def`, `gaussFourierIntegrand_def`,
  `norm_gaussFourierIntegrand`, `integrable_gaussFourierIntegrand`).
- `ProbabilityTheory.gaussianPDFReal_zero_one_apply`,
  `ProbabilityTheory.gaussianPDFReal_zero_one_le_one`,
  `ProbabilityTheory.continuous_gaussianPDFReal_zero_one`,
  `ProbabilityTheory.abs_gaussianPDFReal_zero_one_sub_le`,
  `ProbabilityTheory.gaussianPDFReal_zero_one_eq_fourierIntegral`: closed form, uniform bound,
  continuity, global $2$-Lipschitz regularity, and Fourier integral representation of
  `ProbabilityTheory.gaussianPDFReal 0 1`.
- `ProbabilityTheory.norm_bernoulliChar_le_exp`, `ProbabilityTheory.norm_bernoulliProdChar_le_exp`:
  sharp global Gaussian decay bounds on $[-\pi, \pi]$ with optimal exponent $2 / \pi^2$.
- `ProbabilityTheory.norm_bernoulliChar_sub_quad_le`,
  `ProbabilityTheory.norm_bernoulliChar_sub_exp_le`,
  `ProbabilityTheory.norm_bernoulliProdChar_sub_exp_le`: local cubic cumulant approximation bounds
  on $[-1, 1]$.
- `ProbabilityTheory.norm_scaledCharIntegrand_le_exp`,
  `ProbabilityTheory.norm_scaledCharIntegrand_sub_gauss_le`,
  `ProbabilityTheory.norm_intervalIntegral_scaledCharIntegrand_sub_integral_gauss_le`,
  `ProbabilityTheory.tendsto_integral_sub_intervalIntegral_exp_neg_mul_sq`: scaled integrand
  estimates, uniform three-part Fourier integral discrepancy bound for $0 \le R \le \sigma$, and
  vanishing of Gaussian tail integrals as $R \to +\infty$.

## References

* Huyile Liang, Yaling Wang, Yi Wang, *Analytic aspects of generalized central trinomial
  coefficients*, arXiv:2303.06922 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Complex Filter MeasureTheory Real Set

open scoped Topology

section GaussianPdfFourier

private lemma inv_sqrt_two_mul_pi_le_one : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
  rw [div_le_one (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)),
    Real.le_sqrt zero_le_one (mul_pos two_pos Real.pi_pos).le]
  linarith [Real.two_le_pi]

/-- Explicit closed form for the standard normal density `ProbabilityTheory.gaussianPDFReal 0 1`.
-/
lemma gaussianPDFReal_zero_one_apply (x : ℝ) :
    gaussianPDFReal 0 1 x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, one_div, neg_div]

/-- The standard normal density `ProbabilityTheory.gaussianPDFReal 0 1` is bounded above by $1$.
-/
lemma gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal_zero_one_apply]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  calc (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2)
      ≤ (1 / Real.sqrt (2 * Real.pi)) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 1 / Real.sqrt (2 * Real.pi) := mul_one _
    _ ≤ 1 := inv_sqrt_two_mul_pi_le_one

/-- The standard normal density `ProbabilityTheory.gaussianPDFReal 0 1` is continuous on
$\mathbb{R}$. -/
lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun x ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one_apply
  rw [h]
  fun_prop

/-- The standard normal density `ProbabilityTheory.gaussianPDFReal 0 1` is globally $2$-Lipschitz
on $\mathbb{R}$. -/
lemma abs_gaussianPDFReal_zero_one_sub_le (x y : ℝ) :
    |gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 y| ≤ 2 * |x - y| := by
  let f : ℝ → ℝ := gaussianPDFReal 0 1
  let f' : ℝ → ℝ := fun t ↦ -t * gaussianPDFReal 0 1 t
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    simpa [f, f'] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
  have hbound : ∀ t : ℝ, ‖f' t‖ ≤ 2 := fun t ↦ by
    dsimp only [f']
    rw [gaussianPDFReal_zero_one_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi)),
      abs_of_pos (Real.exp_pos _)]
    have hte : |t| * Real.exp (-t ^ 2 / 2) ≤ 1 := by
      have h1 : |t| ≤ t ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      have h2 : t ^ 2 / 2 + 1 ≤ Real.exp (t ^ 2 / 2) := Real.add_one_le_exp (t ^ 2 / 2)
      have h3 : Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      nlinarith [Real.exp_pos (-t ^ 2 / 2)]
    have hc : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := inv_sqrt_two_mul_pi_le_one
    have hmul : |t| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-t ^ 2 / 2)) =
        (1 / Real.sqrt (2 * Real.pi)) * (|t| * Real.exp (-t ^ 2 / 2)) := by ring
    rw [hmul]
    nlinarith [show 0 ≤ |t| * Real.exp (-t ^ 2 / 2) by positivity]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := Set.univ) (C := 2)
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) (fun t _ ↦ hbound t)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [f, Real.norm_eq_abs] using hmv

end GaussianPdfFourier

section Definitions

/-- The centered characteristic function $\psi_p(t) = e^{-i p t} ((1 - p) + p e^{i t})$ of a
$\mathrm{Bernoulli}(p)$ random variable. -/
noncomputable def bernoulliChar (p t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
    ((1 - p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * (t : ℂ)))

/-- Definitional unfolding of `ProbabilityTheory.bernoulliChar`. -/
lemma bernoulliChar_def (p t : ℝ) :
    bernoulliChar p t =
      Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
        ((1 - p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * (t : ℂ))) :=
  rfl

/-- Expansion of `ProbabilityTheory.bernoulliChar p t` as
$(1 - p) e^{-i p t} + p e^{i (1 - p) t}$. -/
lemma bernoulliChar_eq_add (p t : ℝ) :
    bernoulliChar p t =
      (1 - p : ℂ) * Complex.exp (Complex.I * ((-p * t : ℝ) : ℂ)) +
        (p : ℂ) * Complex.exp (Complex.I * (((1 - p) * t : ℝ) : ℂ)) := by
  rw [bernoulliChar_def, mul_add]
  congr 1
  · rw [mul_comm]
    congr 2
    push_cast
    ring
  · rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

@[simp, grind =]
lemma bernoulliChar_zero (p : ℝ) : bernoulliChar p 0 = 1 := by
  simp [bernoulliChar_def]

@[simp, grind =]
lemma bernoulliChar_zero_param (t : ℝ) : bernoulliChar 0 t = 1 := by
  simp [bernoulliChar_def]

@[simp, grind =]
lemma bernoulliChar_one_param (t : ℝ) : bernoulliChar 1 t = 1 := by
  rw [bernoulliChar_def]
  simp only [ofReal_one, mul_one, sub_self, zero_add, one_mul, ← Complex.exp_add]
  have h : -Complex.I * (t : ℂ) + Complex.I * (t : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

@[fun_prop]
lemma continuous_bernoulliChar (p : ℝ) : Continuous (bernoulliChar p) := by
  rw [show bernoulliChar p = fun t : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
      ((1 - p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * (t : ℂ))) from
    funext (bernoulliChar_def p)]
  fun_prop

/-- Exact formula for the squared norm of `ProbabilityTheory.bernoulliChar p t`:
$\|\psi_p(t)\|^2 = 1 - 2 p (1 - p) (1 - \cos t)$. -/
lemma norm_bernoulliChar_sq (p t : ℝ) :
    ‖bernoulliChar p t‖ ^ 2 = 1 - 2 * p * (1 - p) * (1 - Real.cos t) := by
  rw [bernoulliChar_def]
  have hexp1 : -Complex.I * (p : ℂ) * (t : ℂ) = ((-p * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hexp2 : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
  rw [norm_mul, hexp1, Complex.norm_exp_ofReal_mul_I, one_mul, hexp2, Complex.exp_ofReal_mul_I,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, one_re, ofReal_re, add_re, mul_re, I_re, I_im,
    sub_im, one_im, ofReal_im, add_im, mul_im]
  linear_combination (p ^ 2) * Real.sin_sq_add_cos_sq t

/-- For $p \in [0, 1]$ and any $t \in \mathbb{R}$, $\|\psi_p(t)\| \le 1$. -/
lemma norm_bernoulliChar_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    ‖bernoulliChar p t‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_bernoulliChar_sq]
  have hcos : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hterm : 0 ≤ 2 * p * (1 - p) * (1 - Real.cos t) := by positivity
  linarith

/-- The centered characteristic function $\prod_{p \in L} \psi_p(t)$ of a sum of independent
Bernoulli random variables with parameters in $L$. -/
noncomputable def bernoulliProdChar (L : List ℝ) (t : ℝ) : ℂ :=
  (L.map fun p ↦ bernoulliChar p t).prod

/-- Definitional unfolding of `ProbabilityTheory.bernoulliProdChar`. -/
lemma bernoulliProdChar_def (L : List ℝ) (t : ℝ) :
    bernoulliProdChar L t = (L.map fun p ↦ bernoulliChar p t).prod :=
  rfl

@[simp, grind =]
lemma bernoulliProdChar_nil (t : ℝ) : bernoulliProdChar [] t = 1 := by
  simp [bernoulliProdChar_def]

@[simp, grind =]
lemma bernoulliProdChar_cons (p : ℝ) (L : List ℝ) (t : ℝ) :
    bernoulliProdChar (p :: L) t = bernoulliChar p t * bernoulliProdChar L t := by
  simp [bernoulliProdChar_def]

/-- Multiplicativity of `ProbabilityTheory.bernoulliProdChar` under list concatenation. -/
lemma bernoulliProdChar_append (L₁ L₂ : List ℝ) (t : ℝ) :
    bernoulliProdChar (L₁ ++ L₂) t = bernoulliProdChar L₁ t * bernoulliProdChar L₂ t := by
  simp [bernoulliProdChar_def, List.map_append, List.prod_append]

@[simp, grind =]
lemma bernoulliProdChar_zero (L : List ℝ) : bernoulliProdChar L 0 = 1 := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]

@[fun_prop]
lemma continuous_bernoulliProdChar (L : List ℝ) : Continuous (bernoulliProdChar L) := by
  induction L with
  | nil =>
    have h : bernoulliProdChar [] = fun _ ↦ 1 := by ext; simp
    rw [h]
    exact continuous_const
  | cons p L ih =>
    have h : bernoulliProdChar (p :: L) = fun t ↦ bernoulliChar p t * bernoulliProdChar L t := by
      ext t
      simp
    rw [h]
    exact (continuous_bernoulliChar p).mul ih

/-- The scaled characteristic-function integrand
$\left(\prod_{p \in L} \psi_p(u / \sigma)\right) e^{-i y u}$. -/
noncomputable def scaledCharIntegrand (L : List ℝ) (σ y u : ℝ) : ℂ :=
  bernoulliProdChar L (u / σ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))

/-- Definitional unfolding of `ProbabilityTheory.scaledCharIntegrand`. -/
lemma scaledCharIntegrand_def (L : List ℝ) (σ y u : ℝ) :
    scaledCharIntegrand L σ y u =
      bernoulliProdChar L (u / σ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) :=
  rfl

@[fun_prop]
lemma continuous_scaledCharIntegrand (L : List ℝ) (σ y : ℝ) :
    Continuous (scaledCharIntegrand L σ y) := by
  rw [show scaledCharIntegrand L σ y =
      fun u : ℝ ↦ bernoulliProdChar L (u / σ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) from
    funext (scaledCharIntegrand_def L σ y)]
  fun_prop

/-- The standard Gaussian Fourier integrand $e^{-u^2 / 2} e^{-i y u}$. -/
noncomputable def gaussFourierIntegrand (y u : ℝ) : ℂ :=
  (Real.exp (-(1 / 2) * u ^ 2) : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))

/-- Definitional unfolding of `ProbabilityTheory.gaussFourierIntegrand`. -/
lemma gaussFourierIntegrand_def (y u : ℝ) :
    gaussFourierIntegrand y u =
      (Real.exp (-(1 / 2) * u ^ 2) : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) :=
  rfl

@[fun_prop]
lemma continuous_gaussFourierIntegrand (y : ℝ) : Continuous (gaussFourierIntegrand y) := by
  rw [show gaussFourierIntegrand y =
      fun u : ℝ ↦ (Real.exp (-(1 / 2) * u ^ 2) : ℂ) *
        Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) from
    funext (gaussFourierIntegrand_def y)]
  fun_prop

private lemma norm_cexp_neg_I_mul (y u : ℝ) :
    ‖Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))‖ = 1 := by
  have h : -Complex.I * (y : ℂ) * (u : ℂ) = ((-y * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The norm of `ProbabilityTheory.gaussFourierIntegrand y u` equals $\exp(-\frac{1}{2} u^2)$. -/
lemma norm_gaussFourierIntegrand (y u : ℝ) :
    ‖gaussFourierIntegrand y u‖ = Real.exp (-(1 / 2) * u ^ 2) := by
  rw [gaussFourierIntegrand_def, norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `ProbabilityTheory.gaussFourierIntegrand y` is integrable on $\mathbb{R}$. -/
lemma integrable_gaussFourierIntegrand (y : ℝ) : Integrable (gaussFourierIntegrand y) := by
  refine Integrable.mono' (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2))
    (continuous_gaussFourierIntegrand y).aestronglyMeasurable ?_
  filter_upwards with u
  rw [norm_gaussFourierIntegrand]

/-- Fourier integral representation of the standard normal density
`ProbabilityTheory.gaussianPDFReal 0 1`:
$\phi(y) = \frac{1}{2\pi} \int_{-\infty}^\infty e^{-u^2 / 2} e^{-i y u}\, du$. -/
theorem gaussianPDFReal_zero_one_eq_fourierIntegral (y : ℝ) :
    (gaussianPDFReal 0 1 y : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ, gaussFourierIntegrand y u := by
  have hb : 0 < (1 / 2 : ℂ).re := by norm_num
  have hgauss := fourierIntegral_gaussian hb (-y : ℂ)
  have hlhs : gaussFourierIntegrand y = fun u : ℝ ↦
      Complex.exp (Complex.I * (-y : ℂ) * (u : ℂ)) *
        Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2) := by
    ext u
    rw [gaussFourierIntegrand_def, Complex.ofReal_exp, mul_comm]
    congr 2
    · ring
    · push_cast
      ring
  rw [hlhs, hgauss]
  have hpi_div : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  have hcpow : (((2 * Real.pi : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (mul_nonneg zero_le_two Real.pi_pos.le)]
    push_cast
    rfl
  have hexp : Complex.exp (-(-y : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) = (Real.exp (-y ^ 2 / 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hpi_div, hcpow, hexp, gaussianPDFReal_def]
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (mul_nonneg zero_le_two Real.pi_pos.le)
  have hreal : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) =
      (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) * Real.exp (-y ^ 2 / 2)) := by
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)
        = (Real.sqrt (2 * Real.pi) / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
            Real.exp (-y ^ 2 / 2) := by
          rw [div_mul_cancel_left₀ hsqrt_ne]
      _ = (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) * Real.exp (-y ^ 2 / 2)) := by
          rw [hsq]
          ring
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [hreal]
  push_cast
  ring

end Definitions

section CharacteristicFunctionEstimates

/-- Global Gaussian decay bound for `ProbabilityTheory.bernoulliChar p t`: for $p \in [0, 1]$ and
$|t| \le \pi$, $\|\psi_p(t)\| \le \exp(-\frac{2}{\pi^2} p(1 - p) t^2)$. -/
theorem norm_bernoulliChar_le_exp {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ Real.pi) :
    ‖bernoulliChar p t‖ ≤ Real.exp (-(2 / Real.pi ^ 2) * (p * (1 - p)) * t ^ 2) := by
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1cos : (2 / Real.pi ^ 2) * t ^ 2 ≤ 1 - Real.cos t := by
    linarith [Real.cos_le_one_sub_mul_cos_sq ht]
  have hsq : ‖bernoulliChar p t‖ ^ 2 ≤ 1 - (4 / Real.pi ^ 2) * (p * (1 - p)) * t ^ 2 := by
    rw [norm_bernoulliChar_sq]
    have hmul : 2 * p * (1 - p) * ((2 / Real.pi ^ 2) * t ^ 2) ≤
        2 * p * (1 - p) * (1 - Real.cos t) :=
      mul_le_mul_of_nonneg_left h1cos (by positivity)
    have hcoeff : 2 * p * (1 - p) * ((2 / Real.pi ^ 2) * t ^ 2) =
        (4 / Real.pi ^ 2) * (p * (1 - p)) * t ^ 2 := by ring
    linarith
  have hexp : 1 - (4 / Real.pi ^ 2) * (p * (1 - p)) * t ^ 2 ≤
      (Real.exp (-(2 / Real.pi ^ 2) * (p * (1 - p)) * t ^ 2)) ^ 2 := by
    have h1 := Real.add_one_le_exp (-(4 / Real.pi ^ 2) * (p * (1 - p)) * t ^ 2)
    have h2 : Real.exp (-(4 / Real.pi ^ 2) * (p * (1 - p)) * t ^ 2) =
        (Real.exp (-(2 / Real.pi ^ 2) * (p * (1 - p)) * t ^ 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp (hsq.trans hexp)

/-- Global Gaussian decay bound for `ProbabilityTheory.bernoulliProdChar L t`: for $p \in [0, 1]$
for all $p \in L$ and $|t| \le \pi$,
$\|\prod_{p \in L} \psi_p(t)\| \le \exp(-\frac{2}{\pi^2} (\sum p(1 - p)) t^2)$. -/
theorem norm_bernoulliProdChar_le_exp {L : List ℝ} (hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1)
    {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖bernoulliProdChar L t‖ ≤
      Real.exp (-(2 / Real.pi ^ 2) * (L.map fun p ↦ p * (1 - p)).sum * t ^ 2) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [bernoulliProdChar_cons, norm_mul, List.map_cons, List.sum_cons]
    have hp := hL p List.mem_cons_self
    have h1 := norm_bernoulliChar_le_exp hp.1 hp.2 ht
    have h2 := ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
    have hexp : Real.exp
        (-(2 / Real.pi ^ 2) * (p * (1 - p) + (L.map fun q ↦ q * (1 - q)).sum) * t ^ 2) =
        Real.exp (-(2 / Real.pi ^ 2) * (p * (1 - p)) * t ^ 2) *
          Real.exp (-(2 / Real.pi ^ 2) * (L.map fun q ↦ q * (1 - q)).sum * t ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le

private lemma norm_cexp_I_mul_sub_quad_le {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (Complex.I * (x : ℂ)) -
        (((1 - x ^ 2 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖ ≤ |x| ^ 3 := by
  have hnx : ‖Complex.I * (x : ℂ)‖ = |x| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbd := Complex.exp_bound (x := Complex.I * (x : ℂ)) (by rwa [hnx]) (n := 3) (by decide)
  rw [hnx] at hbd
  have hsum : ∑ m ∈ Finset.range 3, (Complex.I * (x : ℂ)) ^ m / (m.factorial : ℂ) =
      (((1 - x ^ 2 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hsum] at hbd
  refine hbd.trans ?_
  have hcoeff : ((3 : ℕ).succ : ℝ) * (((3 : ℕ).factorial * (3 : ℕ) : ℝ))⁻¹ ≤ 1 := by
    norm_num [Nat.factorial]
  have hx3 : 0 ≤ |x| ^ 3 := by positivity
  nlinarith

/-- Cubic remainder bound for `ProbabilityTheory.bernoulliChar p t` against
$1 - \frac{1}{2} p(1 - p) t^2$ for $p \in [0, 1]$ and $|t| \le 1$. -/
lemma norm_bernoulliChar_sub_quad_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ 1) :
    ‖bernoulliChar p t - ((1 - (1 / 2) * p * (1 - p) * t ^ 2 : ℝ) : ℂ)‖ ≤
      p * (1 - p) * |t| ^ 3 := by
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  let q : ℝ → ℂ := fun x ↦ (((1 - x ^ 2 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I)
  have hcancel : (1 - p : ℂ) * q (-p * t) + (p : ℂ) * q ((1 - p) * t) =
      ((1 - (1 / 2) * p * (1 - p) * t ^ 2 : ℝ) : ℂ) := by
    dsimp [q]
    push_cast
    ring
  have hsplit : bernoulliChar p t - ((1 - (1 / 2) * p * (1 - p) * t ^ 2 : ℝ) : ℂ) =
      (1 - p : ℂ) * (Complex.exp (Complex.I * ((-p * t : ℝ) : ℂ)) - q (-p * t)) +
        (p : ℂ) * (Complex.exp (Complex.I * (((1 - p) * t : ℝ) : ℂ)) - q ((1 - p) * t)) := by
    rw [bernoulliChar_eq_add, ← hcancel]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hn1 : ‖(1 - p : ℂ)‖ = 1 - p := by
    rw [show (1 - p : ℂ) = ((1 - p : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hp1']
  have hn2 : ‖(p : ℂ)‖ = p := by
    rw [Complex.norm_real, Real.norm_of_nonneg hp0]
  rw [norm_mul, norm_mul, hn1, hn2]
  have hx1 : |-p * t| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp0]
    nlinarith [abs_nonneg t]
  have hx2 : |(1 - p) * t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hp1']
    nlinarith [abs_nonneg t]
  have hb1 : ‖Complex.exp (Complex.I * ((-p * t : ℝ) : ℂ)) - q (-p * t)‖ ≤ p ^ 3 * |t| ^ 3 := by
    refine (norm_cexp_I_mul_sub_quad_le hx1).trans_eq ?_
    rw [abs_mul, abs_neg, abs_of_nonneg hp0, mul_pow]
  have hb2 : ‖Complex.exp (Complex.I * (((1 - p) * t : ℝ) : ℂ)) - q ((1 - p) * t)‖ ≤
      (1 - p) ^ 3 * |t| ^ 3 := by
    refine (norm_cexp_I_mul_sub_quad_le hx2).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hp1', mul_pow]
  have hcomb : (1 - p) * (p ^ 3 * |t| ^ 3) + p * ((1 - p) ^ 3 * |t| ^ 3) ≤
      p * (1 - p) * |t| ^ 3 := by
    have hfactor : (1 - p) * (p ^ 3 * |t| ^ 3) + p * ((1 - p) ^ 3 * |t| ^ 3) =
        p * (1 - p) * |t| ^ 3 * (1 - 2 * p * (1 - p)) := by ring
    rw [hfactor]
    have hle1 : 1 - 2 * p * (1 - p) ≤ 1 := by nlinarith
    have hpos : 0 ≤ p * (1 - p) * |t| ^ 3 := by positivity
    nlinarith
  nlinarith

private lemma abs_exp_neg_sub_one_sub_le_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 := by
  have habs : |-u| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg hu0]
    exact hu1
  have hbd := Real.exp_bound (x := -u) habs (n := 2) (by decide)
  have hsum : ∑ m ∈ Finset.range 2, (-u) ^ m / (m.factorial : ℝ) = 1 - u := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one]
    ring
  rw [hsum, abs_neg, abs_of_nonneg hu0] at hbd
  refine hbd.trans ?_
  have hcoeff : ((2 : ℕ).succ : ℝ) * (((2 : ℕ).factorial * (2 : ℕ) : ℝ))⁻¹ ≤ 1 := by
    norm_num [Nat.factorial]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  nlinarith

/-- Local cubic cumulant approximation of `ProbabilityTheory.bernoulliChar p t` by
$\exp(-\frac{1}{2} p(1 - p) t^2)$ for $p \in [0, 1]$ and $|t| \le 1$. -/
theorem norm_bernoulliChar_sub_exp_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ 1) :
    ‖bernoulliChar p t - (Real.exp (-(1 / 2) * (p * (1 - p)) * t ^ 2) : ℂ)‖ ≤
      2 * (p * (1 - p)) * |t| ^ 3 := by
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hp_prod : p * (1 - p) ≤ 1 := by nlinarith
  set u := (1 / 2) * (p * (1 - p)) * t ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    have ht2 : t ^ 2 ≤ 1 := by rwa [← sq_abs, sq_le_one_iff₀ (abs_nonneg t)]
    nlinarith
  have hsplit : bernoulliChar p t - (Real.exp (-(1 / 2) * (p * (1 - p)) * t ^ 2) : ℂ) =
      (bernoulliChar p t - ((1 - (1 / 2) * p * (1 - p) * t ^ 2 : ℝ) : ℂ)) -
        ((Real.exp (-u) - (1 - u) : ℝ) : ℂ) := by
    have hu1' : -(1 / 2) * (p * (1 - p)) * t ^ 2 = -u := by
      dsimp [u]
      ring
    have hu2' : 1 - (1 / 2) * p * (1 - p) * t ^ 2 = 1 - u := by
      dsimp [u]
      ring
    rw [hu1', hu2']
    push_cast
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_bernoulliChar_sub_quad_le hp0 hp1 ht
  have h2 := abs_exp_neg_sub_one_sub_le_sq hu0 hu1
  have hu2_le : u ^ 2 ≤ p * (1 - p) * |t| ^ 3 := by
    dsimp [u]
    have ht4 : t ^ 4 = |t| * |t| ^ 3 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |t| * |t| ^ 3 := by ring
    have h4 : ((1 / 2) * (p * (1 - p)) * t ^ 2) ^ 2 =
        ((1 / 4) * (p * (1 - p)) * |t|) * (p * (1 - p) * |t| ^ 3) := by
      linear_combination (1 / 4) * (p * (1 - p)) ^ 2 * ht4
    rw [h4]
    have hfac : (1 / 4) * (p * (1 - p)) * |t| ≤ 1 := by nlinarith [abs_nonneg t]
    have hpos : 0 ≤ p * (1 - p) * |t| ^ 3 := by positivity
    nlinarith
  linarith

private lemma norm_list_prod_le_one {α : Type*} (L : List α) (f : α → ℂ)
    (hf : ∀ x ∈ L, ‖f x‖ ≤ 1) : ‖(L.map f).prod‖ ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, norm_mul]
    have ha := hf a List.mem_cons_self
    have hL := ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    nlinarith [norm_nonneg (f a), norm_nonneg (L.map f).prod]

private lemma norm_list_prod_sub_le_sum {α : Type*} (L : List α) (f g : α → ℂ)
    (hf : ∀ x ∈ L, ‖f x‖ ≤ 1) (hg : ∀ x ∈ L, ‖g x‖ ≤ 1) :
    ‖(L.map f).prod - (L.map g).prod‖ ≤ (L.map fun x ↦ ‖f x - g x‖).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hsplit : f a * (L.map f).prod - g a * (L.map g).prod =
        (f a - g a) * (L.map f).prod + g a * ((L.map f).prod - (L.map g).prod) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hprod_f := norm_list_prod_le_one L f fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    have hga := hg a List.mem_cons_self
    have hih := ih (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
      (fun x hx ↦ hg x (List.mem_cons_of_mem a hx))
    nlinarith [norm_nonneg (f a - g a), norm_nonneg ((L.map f).prod - (L.map g).prod)]

private lemma prod_exp_neg_half_bernoulli_eq (L : List ℝ) (t : ℝ) :
    ((Real.exp (-(1 / 2) * (L.map fun p ↦ p * (1 - p)).sum * t ^ 2) : ℝ) : ℂ) =
      (L.map fun p ↦ ((Real.exp (-(1 / 2) * (p * (1 - p)) * t ^ 2) : ℝ) : ℂ)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, ← ih, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2
    ring

private lemma sum_two_mul_bernoulli_mul_abs_cube (L : List ℝ) (t : ℝ) :
    (L.map fun p ↦ 2 * (p * (1 - p)) * |t| ^ 3).sum =
      2 * (L.map fun p ↦ p * (1 - p)).sum * |t| ^ 3 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    ring

/-- Local cubic cumulant approximation of `ProbabilityTheory.bernoulliProdChar L t` by
$\exp(-\frac{1}{2} (\sum_{p \in L} p(1 - p)) t^2)$ for $p \in [0, 1]$ and $|t| \le 1$. -/
theorem norm_bernoulliProdChar_sub_exp_le {L : List ℝ} (hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖bernoulliProdChar L t -
        (Real.exp (-(1 / 2) * (L.map fun p ↦ p * (1 - p)).sum * t ^ 2) : ℂ)‖ ≤
      2 * (L.map fun p ↦ p * (1 - p)).sum * |t| ^ 3 := by
  rw [bernoulliProdChar_def, prod_exp_neg_half_bernoulli_eq]
  refine (norm_list_prod_sub_le_sum L (fun p ↦ bernoulliChar p t)
    (fun p ↦ (Real.exp (-(1 / 2) * (p * (1 - p)) * t ^ 2) : ℂ))
    (fun p hp ↦ norm_bernoulliChar_le_one (hL p hp).1 (hL p hp).2 t)
    (fun p hp ↦ ?_)).trans ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hp0 : 0 ≤ p := (hL p hp).1
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (hL p hp).2
    have hpos : 0 ≤ (1 / 2) * (p * (1 - p)) * t ^ 2 := by positivity
    linarith
  · rw [← sum_two_mul_bernoulli_mul_abs_cube]
    exact List.sum_le_sum fun p hp ↦ norm_bernoulliChar_sub_exp_le (hL p hp).1 (hL p hp).2 ht

/-- Pointwise bound on `ProbabilityTheory.scaledCharIntegrand L σ y u` on
$[-\pi \sigma, \pi \sigma]$ when $\sum_{p \in L} p(1 - p) = \sigma^2$ and $\sigma > 0$. -/
lemma norm_scaledCharIntegrand_le_exp {L : List ℝ} (hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (hvar : (L.map fun p ↦ p * (1 - p)).sum = σ ^ 2)
    (y : ℝ) {u : ℝ} (hu : |u| ≤ Real.pi * σ) :
    ‖scaledCharIntegrand L σ y u‖ ≤ Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) := by
  rw [scaledCharIntegrand_def, norm_mul, norm_cexp_neg_I_mul, mul_one]
  have ht : |u / σ| ≤ Real.pi := by
    rwa [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
  have h1 := norm_bernoulliProdChar_le_exp hL ht
  have h2 : -(2 / Real.pi ^ 2) * (L.map fun p ↦ p * (1 - p)).sum * (u / σ) ^ 2 =
      -(2 / Real.pi ^ 2) * u ^ 2 := by
    rw [hvar, div_pow, mul_assoc, mul_div_cancel₀ _ (sq_pos_of_pos hσ).ne']
  rwa [h2] at h1

/-- Pointwise local discrepancy between `ProbabilityTheory.scaledCharIntegrand L σ y u` and
`ProbabilityTheory.gaussFourierIntegrand y u` for $|u| \le \sigma$. -/
lemma norm_scaledCharIntegrand_sub_gauss_le {L : List ℝ} (hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (hvar : (L.map fun p ↦ p * (1 - p)).sum = σ ^ 2)
    (y : ℝ) {u : ℝ} (hu : |u| ≤ σ) :
    ‖scaledCharIntegrand L σ y u - gaussFourierIntegrand y u‖ ≤ 2 * |u| ^ 3 / σ := by
  have ht_le : |u / σ| ≤ 1 := by
    rwa [abs_div, abs_of_pos hσ, div_le_one hσ]
  rw [scaledCharIntegrand_def, gaussFourierIntegrand_def, ← sub_mul, norm_mul,
    norm_cexp_neg_I_mul, mul_one]
  have h1 := norm_bernoulliProdChar_sub_exp_le hL ht_le
  have h2 : -(1 / 2) * (L.map fun p ↦ p * (1 - p)).sum * (u / σ) ^ 2 = -(1 / 2) * u ^ 2 := by
    rw [hvar, div_pow, mul_assoc, mul_div_cancel₀ _ (sq_pos_of_pos hσ).ne']
  rw [h2, hvar, abs_div, abs_of_pos hσ, div_pow] at h1
  have hrew : 2 * σ ^ 2 * (|u| ^ 3 / σ ^ 3) = 2 * |u| ^ 3 / σ := by
    have hσne : σ ≠ 0 := hσ.ne'
    field_simp [hσne]
  rwa [hrew] at h1

end CharacteristicFunctionEstimates

section FourierIntegralBounds

private lemma norm_integral_sub_intervalIntegral_gaussFourierIntegrand_le
    {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    ‖(∫ u : ℝ, gaussFourierIntegrand y u) -
        ∫ u in (-R)..R, gaussFourierIntegrand y u‖ ≤
      (∫ u : ℝ, Real.exp (-(1 / 2) * u ^ 2)) -
        ∫ u in (-R)..R, Real.exp (-(1 / 2) * u ^ 2) := by
  have hle : -R ≤ R := by linarith
  have hg := integrable_gaussFourierIntegrand y
  have hh := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)
  have hg_compl : (∫ u : ℝ, gaussFourierIntegrand y u) -
      ∫ u in (-R)..R, gaussFourierIntegrand y u =
      ∫ u in (Set.Ioc (-R) R)ᶜ, gaussFourierIntegrand y u := by
    rw [intervalIntegral.integral_of_le hle, ← integral_add_compl measurableSet_Ioc hg,
      add_sub_cancel_left]
  have hh_compl : (∫ u : ℝ, Real.exp (-(1 / 2) * u ^ 2)) -
      ∫ u in (-R)..R, Real.exp (-(1 / 2) * u ^ 2) =
      ∫ u in (Set.Ioc (-R) R)ᶜ, Real.exp (-(1 / 2) * u ^ 2) := by
    rw [intervalIntegral.integral_of_le hle, ← integral_add_compl measurableSet_Ioc hh,
      add_sub_cancel_left]
  rw [hg_compl, hh_compl]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_gaussFourierIntegrand]
  exact le_rfl

private lemma norm_intervalIntegral_sub_scaledCharIntegrand_le {L : List ℝ}
    (hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1) {σ R : ℝ} (hσ : 0 < σ)
    (hvar : (L.map fun p ↦ p * (1 - p)).sum = σ ^ 2)
    (hR0 : 0 ≤ R) (hRσ : R ≤ Real.pi * σ) (y : ℝ) :
    ‖(∫ u in (-Real.pi * σ)..(Real.pi * σ), scaledCharIntegrand L σ y u) -
        ∫ u in (-R)..R, scaledCharIntegrand L σ y u‖ ≤
      (∫ u : ℝ, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) -
        ∫ u in (-R)..R, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) := by
  set B := Real.pi * σ
  have hcont := continuous_scaledCharIntegrand L σ y
  have hcontg : Continuous (fun u : ℝ ↦ Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) := by fun_prop
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-B) (-R))
    (hcont.intervalIntegrable (μ := volume) (-R) R)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-B) R)
    (hcont.intervalIntegrable (μ := volume) R B)
  have hdiff : (∫ u in (-Real.pi * σ)..B, scaledCharIntegrand L σ y u) -
      ∫ u in (-R)..R, scaledCharIntegrand L σ y u =
      (∫ u in (-B)..(-R), scaledCharIntegrand L σ y u) +
        ∫ u in R..B, scaledCharIntegrand L σ y u := by
    rw [show -Real.pi * σ = -B by dsimp [B]; ring, ← hadj2, ← hadj1]
    abel
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  have hb_left : ‖∫ u in (-B)..(-R), scaledCharIntegrand L σ y u‖ ≤
      ∫ u in (-B)..(-R), Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      (hcontg.intervalIntegrable _ _)
    filter_upwards with u hu
    exact norm_scaledCharIntegrand_le_exp hL hσ hvar y (abs_le.mpr ⟨hu.1.le, by linarith [hu.2]⟩)
  have hb_right : ‖∫ u in R..B, scaledCharIntegrand L σ y u‖ ≤
      ∫ u in R..B, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hRσ ?_ (hcontg.intervalIntegrable _ _)
    filter_upwards with u hu
    exact norm_scaledCharIntegrand_le_exp hL hσ hvar y (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)
  have hadjg1 := intervalIntegral.integral_add_adjacent_intervals
    (hcontg.intervalIntegrable (μ := volume) (-B) (-R))
    (hcontg.intervalIntegrable (μ := volume) (-R) R)
  have hadjg2 := intervalIntegral.integral_add_adjacent_intervals
    (hcontg.intervalIntegrable (μ := volume) (-B) R)
    (hcontg.intervalIntegrable (μ := volume) R B)
  have hle_univ : ∫ u in (-B)..B, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) ≤
      ∫ u : ℝ, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral
      (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2 / Real.pi ^ 2))
      (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
  linarith

private lemma norm_intervalIntegral_scaledCharIntegrand_sub_gauss_le {L : List ℝ}
    (hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1) {σ R : ℝ} (hσ : 0 < σ)
    (hvar : (L.map fun p ↦ p * (1 - p)).sum = σ ^ 2)
    (hR0 : 0 ≤ R) (hRσ : R ≤ σ) (y : ℝ) :
    ‖(∫ u in (-R)..R, scaledCharIntegrand L σ y u) -
        ∫ u in (-R)..R, gaussFourierIntegrand y u‖ ≤
      4 * R ^ 4 / σ := by
  have hcont1 := (continuous_scaledCharIntegrand L σ y).intervalIntegrable (μ := volume) (-R) R
  have hcont2 := (continuous_gaussFourierIntegrand y).intervalIntegrable (μ := volume) (-R) R
  rw [← intervalIntegral.integral_sub hcont1 hcont2]
  have hbound : ∀ u ∈ Set.uIoc (-R) R,
      ‖scaledCharIntegrand L σ y u - gaussFourierIntegrand y u‖ ≤ 2 * R ^ 3 / σ := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hu
    have hu_abs : |u| ≤ R := abs_le.mpr ⟨hu.1.le, hu.2⟩
    refine (norm_scaledCharIntegrand_sub_gauss_le hL hσ hvar y (hu_abs.trans hRσ)).trans ?_
    have hu3 : |u| ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_abs 3
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ R - (-R))]
  linarith [show (2 * R ^ 3 / σ) * (R - -R) = 4 * R ^ 4 / σ by ring]

/-- Uniform three-part bound on the Fourier integral discrepancy between
`ProbabilityTheory.scaledCharIntegrand` on $[-\pi \sigma, \pi \sigma]$ and
`ProbabilityTheory.gaussFourierIntegrand` on $\mathbb{R}$ for $0 \le R \le \sigma$. -/
theorem norm_intervalIntegral_scaledCharIntegrand_sub_integral_gauss_le {L : List ℝ}
    (hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1) {σ R : ℝ} (hσ : 0 < σ)
    (hvar : (L.map fun p ↦ p * (1 - p)).sum = σ ^ 2)
    (hR0 : 0 ≤ R) (hRσ : R ≤ σ) (y : ℝ) :
    ‖(∫ u in (-Real.pi * σ)..(Real.pi * σ), scaledCharIntegrand L σ y u) -
        ∫ u : ℝ, gaussFourierIntegrand y u‖ ≤
      4 * R ^ 4 / σ +
        ((∫ u : ℝ, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) -
          ∫ u in (-R)..R, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) +
        ((∫ u : ℝ, Real.exp (-(1 / 2) * u ^ 2)) -
          ∫ u in (-R)..R, Real.exp (-(1 / 2) * u ^ 2)) := by
  have hRpiσ : R ≤ Real.pi * σ := by
    calc R ≤ 1 * σ := by linarith
      _ ≤ Real.pi * σ := mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) hσ.le
  have hsplit3 : (∫ u in (-Real.pi * σ)..(Real.pi * σ), scaledCharIntegrand L σ y u) -
      (∫ u : ℝ, gaussFourierIntegrand y u) =
      ((∫ u in (-Real.pi * σ)..(Real.pi * σ), scaledCharIntegrand L σ y u) -
        ∫ u in (-R)..R, scaledCharIntegrand L σ y u) +
      ((∫ u in (-R)..R, scaledCharIntegrand L σ y u) -
        ∫ u in (-R)..R, gaussFourierIntegrand y u) -
      ((∫ u : ℝ, gaussFourierIntegrand y u) -
        ∫ u in (-R)..R, gaussFourierIntegrand y u) := by
    abel
  rw [hsplit3]
  have h_a := norm_sub_le
    (((∫ u in (-Real.pi * σ)..(Real.pi * σ), scaledCharIntegrand L σ y u) -
      ∫ u in (-R)..R, scaledCharIntegrand L σ y u) +
    ((∫ u in (-R)..R, scaledCharIntegrand L σ y u) -
      ∫ u in (-R)..R, gaussFourierIntegrand y u))
    ((∫ u : ℝ, gaussFourierIntegrand y u) -
      ∫ u in (-R)..R, gaussFourierIntegrand y u)
  have h_b := norm_add_le
    ((∫ u in (-Real.pi * σ)..(Real.pi * σ), scaledCharIntegrand L σ y u) -
      ∫ u in (-R)..R, scaledCharIntegrand L σ y u)
    ((∫ u in (-R)..R, scaledCharIntegrand L σ y u) -
      ∫ u in (-R)..R, gaussFourierIntegrand y u)
  have h1_bd := norm_intervalIntegral_sub_scaledCharIntegrand_le hL hσ hvar hR0 hRpiσ y
  have h2_bd := norm_intervalIntegral_scaledCharIntegrand_sub_gauss_le hL hσ hvar hR0 hRσ y
  have h3_bd := norm_integral_sub_intervalIntegral_gaussFourierIntegrand_le hR0 y
  linarith

/-- For $b > 0$, the Gaussian tail integral
$\int_{\mathbb{R}} e^{-b u^2}\, du - \int_{-R}^R e^{-b u^2}\, du$ tends to $0$ as $R \to +\infty$.
-/
theorem tendsto_integral_sub_intervalIntegral_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ ↦ (∫ u : ℝ, Real.exp (-b * u ^ 2)) -
      ∫ u in (-R)..R, Real.exp (-b * u ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := ∫ u : ℝ, Real.exp (-b * u ^ 2))).sub
    (intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq hb)
      tendsto_neg_atTop_atBot tendsto_id)
  simpa [sub_self] using h

end FourierIntegralBounds

end ProbabilityTheory

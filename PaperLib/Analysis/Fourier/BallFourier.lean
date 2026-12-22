module

public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier Transforms of Symmetric Intervals, Euclidean Balls, and Annuli

This module evaluates explicit Euclidean Fourier transforms (`MeasureTheory.fourierIntegral`,
denoted `𝓕`) of indicator and polynomial-weighted indicator functions on symmetric one-dimensional
intervals $[-a, a]$, open and closed Euclidean balls $B_R(0), \overline{B}_R(0) \subset
\mathbb{R}^d$, and radial annuli $\overline{B}_{r_2}(0) \setminus B_{r_1}(0)$ ($d \ge 2$), together
with the $L^1 \cap L^2$ pointwise-product to frequency-convolution identity:

1. **Symmetric intervals on $\mathbb{R}$**:
   For $a \ge 0$ and $\xi \in \mathbb{R}$, the Fourier transform of $\mathbf{1}_{[-a, a]}$ is
   $2 a \,\mathrm{sinc}(2 \pi a \xi)$, and the second-moment transform of $x \mapsto
   \mathbf{1}_{[-a, a]}(x) x^2$ equals both the closed-form trigonometric combination
   $\frac{a^2 \sin(2\pi a \xi)}{\pi \xi} + \frac{a \cos(2\pi a \xi)}{\pi^2 \xi^2} -
   \frac{\sin(2\pi a \xi)}{2\pi^3 \xi^3}$ ($\xi \ne 0$, with limit $2a^3/3$ at $\xi = 0$) and
   $-(4\pi^2)^{-1} \frac{\mathrm{d}^2}{\mathrm{d}\xi^2}[2a\,\mathrm{sinc}(2\pi a \xi)]$.
2. **Euclidean balls and annuli in dimension $d \ge 2$**:
   Using the Bochner–Hankel radial Fourier formula (`MeasureTheory.fourier_radial`) and the
   hypergeometric ladder antiderivative for $r^{d/2} J_{(d-2)/2}(2\pi r \lVert \xi \rVert)$, the
   Fourier transform of $\mathbf{1}_{B_R(0)}$ ($R > 0$) on `EuclideanSpace ℝ (Fin d)` equals
   `MeasureTheory.ballIndicatorFourier d R ξ`, given by $R^{d/2} J_{d/2}(2\pi R \lVert \xi \rVert) /
   \lVert \xi \rVert^{d/2}$ for $\xi \ne 0$ and the ball volume $R^d \pi^{d/2} / \Gamma(d/2 + 1)$ at
   $\xi = 0$, with $d = 2$ and $d = 3$ specializations, closed-ball agreement (since spheres are
   Haar-null), and radial annulus difference formulas.
3. **$L^1 \cap L^2$ product-to-convolution identity**:
   Applying Plancherel unitarity (`MeasureTheory.Lp.inner_fourier_eq`) to $f_1$ and
   $x \mapsto \overline{f_2(x)} e^{2\pi i \langle x, \xi \rangle}$ yields
   $\mathcal{F}(f_1 f_2)(\xi) = \int \mathcal{F}f_1(\eta)\,
   \mathcal{F}f_2(\xi - \eta)\,\mathrm{d}\eta$
   for all $f_1, f_2 \in L^1(E; \mathbb{C}) \cap L^2(E; \mathbb{C})$ on any finite-dimensional
   real inner product space $E$.

## Main declarations

* `MeasureTheory.fourierIntegral_indicator_Icc_eq_sinc`,
  `MeasureTheory.fourierIntegral_sq_mul_indicator_Icc_eq_trig`,
  `MeasureTheory.fourierIntegral_sq_mul_indicator_Icc`: 1D symmetric interval indicator and
  second-moment Fourier transforms.
* `MeasureTheory.ballIndicatorFourier`, `MeasureTheory.ballIndicatorFourier_def`,
  `MeasureTheory.ballIndicatorFourier_zero`, `MeasureTheory.ballIndicatorFourier_of_ne_zero`,
  `MeasureTheory.ballIndicatorFourier_two`, `MeasureTheory.ballIndicatorFourier_three`:
  Bessel profile of the $d$-dimensional ball indicator Fourier transform and low-dimensional
  specializations.
* `MeasureTheory.fourierIntegral_indicator_ball_eq_besselJ`,
  `MeasureTheory.fourierIntegral_indicator_closedBall_eq_besselJ`,
  `MeasureTheory.fourierIntegral_indicator_annulus_eq_besselJ`: exact Bessel Fourier transforms of
  open balls, closed balls, and radial annuli in `EuclideanSpace ℝ (Fin d)` ($d \ge 2$).
* `MeasureTheory.fourierIntegral_mul_eq_convolution`: $L^1 \cap L^2$ product-to-convolution
  identity on finite-dimensional real inner product spaces.

## References

* Youssef Lazar, *A lattice point counting approach for the study of the number of self-avoiding
  walks on $\mathbb{Z}^{d}$*, arXiv:2504.13093 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform Nat Real RealInnerProductSpace

namespace MeasureTheory

/-! ### Part 1: Symmetric Intervals and Second Moments on ℝ -/

private lemma fourier_real_eq_integral (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * f x := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, RCLike.inner_apply', conj_trivial]
  congr 2
  push_cast
  ring

private lemma fourier_indicator_Icc_eq_intervalIntegral {a : ℝ} (ha : 0 ≤ a)
    (g : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (Set.indicator (Set.Icc (-a) a) g) ξ =
      ∫ x in (-a)..a, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * g x := by
  rw [fourier_real_eq_integral]
  have hind : (fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * x * ξ) *
        Set.indicator (Set.Icc (-a) a) g x) =
      Set.indicator (Set.Icc (-a) a)
        (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * g x) := by
    ext x
    by_cases hx : x ∈ Set.Icc (-a) a <;> simp [hx]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]

/-- **Fourier transform of the symmetric interval indicator**: for `a ≥ 0` and `ξ : ℝ`,
`𝓕 (indicator [-a, a] 1) ξ = 2 * a * Real.sinc (2 * π * a * ξ)`. -/
theorem fourierIntegral_indicator_Icc_eq_sinc {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    𝓕 (Set.indicator (Set.Icc (-a) a) (fun _ ↦ (1 : ℂ))) ξ =
      ((2 * a * Real.sinc (2 * Real.pi * a * ξ) : ℝ) : ℂ) := by
  rw [fourier_indicator_Icc_eq_intervalIntegral ha]
  simp only [mul_one]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, mul_one, Real.sinc_zero]
    rw [Complex.real_smul]
    push_cast
    ring
  · set c : ℂ := -2 * Real.pi * Complex.I * ξ
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, hξ]
    have hderiv : ∀ x ∈ uIcc (-a) a,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c) (Complex.exp (c * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      refine (hlin.cexp.div_const c).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc]
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * t)) volume (-a) a :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * t)).intervalIntegrable (-a) a
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hcongr : (∫ x in (-a)..a, Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) =
        ∫ x in (-a)..a, Complex.exp (c * x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 1
      dsimp only [c]
      ring
    rw [hcongr, hftc]
    set θ : ℝ := 2 * Real.pi * a * ξ
    have hca : c * (a : ℂ) = -(θ : ℂ) * Complex.I := by
      dsimp only [c, θ]
      push_cast
      ring
    have hcna : c * ((-a : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
      dsimp only [c, θ]
      push_cast
      ring
    rw [hca, hcna]
    have hsin_c : Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
        -2 * Complex.I * Complex.sin θ := by
      rw [Complex.exp_mul_I (-(θ : ℂ)), Complex.exp_mul_I (θ : ℂ), Complex.cos_neg, Complex.sin_neg]
      ring
    have hdiv : (-2 * Complex.I * Complex.sin θ) / c =
        ((Real.sin θ / (Real.pi * ξ) : ℝ) : ℂ) := by
      dsimp only [c]
      rw [← Complex.ofReal_sin]
      push_cast
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hξ]
    rw [← sub_div, hsin_c, hdiv]
    congr 1
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [θ]
    · have hθ : θ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha0) hξ
      rw [Real.sinc_of_ne_zero hθ]
      dsimp only [θ]
      field_simp [Real.pi_ne_zero, ha0, hξ]

private lemma intervalIntegral_sq_mul_sin_symm (a ω : ℝ) :
    ∫ x in (-a)..a, x ^ 2 * Real.sin (ω * x) = 0 := by
  have hodd : ∀ x : ℝ, (-x) ^ 2 * Real.sin (ω * (-x)) = -(x ^ 2 * Real.sin (ω * x)) := fun x ↦ by
    rw [neg_sq, mul_neg, Real.sin_neg]
    ring
  have hcomp := intervalIntegral.integral_comp_neg (a := -a) (b := a)
    (fun x : ℝ ↦ x ^ 2 * Real.sin (ω * x))
  simp only [neg_neg] at hcomp
  have hneg : ∫ x in (-a)..a, (-x) ^ 2 * Real.sin (ω * (-x)) =
      -(∫ x in (-a)..a, x ^ 2 * Real.sin (ω * x)) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  linarith

private lemma intervalIntegral_sq_mul_cos_symm (a : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ x in (-a)..a, x ^ 2 * Real.cos (ω * x) =
      2 * ((a ^ 2 / ω - 2 / ω ^ 3) * Real.sin (ω * a) +
        (2 * a / ω ^ 2) * Real.cos (ω * a)) := by
  let H : ℝ → ℝ := fun x ↦
    (x ^ 2 / ω - 2 / ω ^ 3) * Real.sin (ω * x) + (2 * x / ω ^ 2) * Real.cos (ω * x)
  have hderiv : ∀ x ∈ uIcc (-a) a, HasDerivAt H (x ^ 2 * Real.cos (ω * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / ω - 2 / ω ^ 3) (2 * x / ω) x := by
      convert ((hasDerivAt_pow 2 x).div_const ω).sub_const (2 / ω ^ 3) using 1
      push_cast
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (Real.cos (ω * x) * ω) x :=
      (Real.hasDerivAt_sin (ω * x)).comp x
        (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω))
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t / ω ^ 2) (2 / ω ^ 2) x := by
      convert ((hasDerivAt_id' x).const_mul 2).div_const (ω ^ 2) using 1
      ring
    have h4 : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x :=
      (Real.hasDerivAt_cos (ω * x)).comp x
        (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω))
    refine ((h1.mul h2).add (h3.mul h4)).congr_deriv ?_
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 * Real.cos (ω * x)) volume (-a) a :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * Real.cos (ω * x)).intervalIntegrable (-a) a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [H]
  rw [neg_sq, mul_neg, Real.sin_neg, Real.cos_neg]
  ring

/-- **Second-moment 1D symmetric interval Fourier transform (trigonometric closed form)**:
for `a ≥ 0` and `ξ : ℝ`,
`𝓕 (indicator [-a, a] (x ↦ x ^ 2)) ξ` equals `2 * a ^ 3 / 3` at `ξ = 0`, and
`a ^ 2 * sin(2π a ξ) / (π ξ) + a * cos(2π a ξ) / (π^2 ξ^2) - sin(2π a ξ) / (2π^3 ξ^3)`
for `ξ ≠ 0`. -/
theorem fourierIntegral_sq_mul_indicator_Icc_eq_trig {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    𝓕 (Set.indicator (Set.Icc (-a) a) (fun x ↦ ((x ^ 2 : ℝ) : ℂ))) ξ =
      if ξ = 0 then ((2 * a ^ 3 / 3 : ℝ) : ℂ)
      else ((a ^ 2 * Real.sin (2 * Real.pi * a * ξ) / (Real.pi * ξ) +
        a * Real.cos (2 * Real.pi * a * ξ) / (Real.pi ^ 2 * ξ ^ 2) -
        Real.sin (2 * Real.pi * a * ξ) / (2 * Real.pi ^ 3 * ξ ^ 3) : ℝ) : ℂ) := by
  rw [fourier_indicator_Icc_eq_intervalIntegral ha]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [ite_eq_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    have hcongr : (∫ x in (-a)..a, ((x ^ 2 : ℝ) : ℂ)) =
        ((∫ x in (-a)..a, x ^ 2 : ℝ) : ℂ) := intervalIntegral.integral_ofReal
    rw [hcongr, integral_pow]
    push_cast
    ring
  · rw [ite_eq_right hξ]
    set ω : ℝ := 2 * Real.pi * ξ
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
    have hsplit : (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * ((x ^ 2 : ℝ) : ℂ)) =
        fun x : ℝ ↦ ((x ^ 2 * Real.cos (ω * x) : ℝ) : ℂ) -
          Complex.I * ((x ^ 2 * Real.sin (ω * x) : ℝ) : ℂ) := by
      ext x
      have harg : -2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) =
          ((-(ω * x) : ℝ) : ℂ) * Complex.I := by
        dsimp only [ω]
        push_cast
        ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ ((x ^ 2 * Real.cos (ω * x) : ℝ) : ℂ))
        volume (-a) a :=
      (by fun_prop : Continuous fun x : ℝ ↦
        ((x ^ 2 * Real.cos (ω * x) : ℝ) : ℂ)).intervalIntegrable (-a) a
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ Complex.I * ((x ^ 2 * Real.sin (ω * x) : ℝ) : ℂ)) volume (-a) a :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.I * ((x ^ 2 * Real.sin (ω * x) : ℝ) : ℂ)).intervalIntegrable (-a) a
    rw [hsplit, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral_sq_mul_sin_symm a ω, Complex.ofReal_zero, mul_zero, sub_zero,
      intervalIntegral_sq_mul_cos_symm a hω]
    congr 1
    have hwa : ω * a = 2 * Real.pi * a * ξ := by dsimp only [ω]; ring
    rw [hwa]
    dsimp only [ω]
    field_simp [Real.pi_ne_zero, hξ]
    ring

private lemma deriv_deriv_sinc_scaled {a : ℝ} (ha : a ≠ 0) {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (deriv (fun η : ℝ ↦ ((2 * a * Real.sinc (2 * Real.pi * a * η) : ℝ) : ℂ))) ξ =
      (((-4 * Real.pi * a ^ 2 * Real.sin (2 * Real.pi * a * ξ) / ξ -
        4 * a * Real.cos (2 * Real.pi * a * ξ) / ξ ^ 2 +
        2 * Real.sin (2 * Real.pi * a * ξ) / (Real.pi * ξ ^ 3) : ℝ) : ℂ)) := by
  let f : ℝ → ℝ := fun η ↦ Real.sin (2 * Real.pi * a * η) / (Real.pi * η)
  let f' : ℝ → ℝ := fun η ↦
    2 * a * Real.cos (2 * Real.pi * a * η) / η - Real.sin (2 * Real.pi * a * η) / (Real.pi * η ^ 2)
  let f'' : ℝ :=
    -4 * Real.pi * a ^ 2 * Real.sin (2 * Real.pi * a * ξ) / ξ -
      4 * a * Real.cos (2 * Real.pi * a * ξ) / ξ ^ 2 +
      2 * Real.sin (2 * Real.pi * a * ξ) / (Real.pi * ξ ^ 3)
  have hf_eq : ∀ {η : ℝ}, η ≠ 0 →
      ((2 * a * Real.sinc (2 * Real.pi * a * η) : ℝ) : ℂ) = ((f η : ℝ) : ℂ) := fun {η} hη ↦ by
    congr 1
    have harg : 2 * Real.pi * a * η ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha) hη
    rw [Real.sinc_of_ne_zero harg]
    dsimp only [f]
    field_simp [Real.pi_ne_zero, ha, hη]
  have hf_deriv : ∀ {η : ℝ}, η ≠ 0 → HasDerivAt f (f' η) η := fun {η} hη ↦ by
    have hnum : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * a * t))
        (Real.cos (2 * Real.pi * a * η) * (2 * Real.pi * a)) η :=
      (Real.hasDerivAt_sin (2 * Real.pi * a * η)).comp η
        (((hasDerivAt_id' η).const_mul (2 * Real.pi * a)).congr_deriv (mul_one _))
    have hden : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi η :=
      ((hasDerivAt_id' η).const_mul Real.pi).congr_deriv (mul_one _)
    refine (hnum.div hden (mul_ne_zero Real.pi_ne_zero hη)).congr_deriv ?_
    dsimp only [f']
    field_simp [Real.pi_ne_zero, hη]
  have hf'_deriv : HasDerivAt f' f'' ξ := by
    have h1_num : HasDerivAt (fun t : ℝ ↦ 2 * a * Real.cos (2 * Real.pi * a * t))
        (2 * a * (-Real.sin (2 * Real.pi * a * ξ) * (2 * Real.pi * a))) ξ :=
      ((Real.hasDerivAt_cos (2 * Real.pi * a * ξ)).comp ξ
        (((hasDerivAt_id' ξ).const_mul (2 * Real.pi * a)).congr_deriv (mul_one _))).const_mul
        (2 * a)
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * a * Real.cos (2 * Real.pi * a * t) / t) _ ξ :=
      h1_num.div (hasDerivAt_id' ξ) hξ
    have h2_num : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * a * t))
        (Real.cos (2 * Real.pi * a * ξ) * (2 * Real.pi * a)) ξ :=
      (Real.hasDerivAt_sin (2 * Real.pi * a * ξ)).comp ξ
        (((hasDerivAt_id' ξ).const_mul (2 * Real.pi * a)).congr_deriv (mul_one _))
    have h2_den : HasDerivAt (fun t : ℝ ↦ Real.pi * t ^ 2) (Real.pi * (2 * ξ ^ 1)) ξ :=
      (hasDerivAt_pow 2 ξ).const_mul Real.pi
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * a * t) / (Real.pi * t ^ 2)) _ ξ :=
      h2_num.div h2_den (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hξ))
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [f'']
    field_simp [Real.pi_ne_zero, hξ]
    ring
  have hev1 : deriv (fun η : ℝ ↦ ((2 * a * Real.sinc (2 * Real.pi * a * η) : ℝ) : ℂ)) =ᶠ[𝓝 ξ]
      fun η : ℝ ↦ ((f' η : ℝ) : ℂ) := by
    filter_upwards [eventually_ne_nhds hξ] with η hη
    have heq : (fun t : ℝ ↦ ((2 * a * Real.sinc (2 * Real.pi * a * t) : ℝ) : ℂ)) =ᶠ[𝓝 η]
        fun t : ℝ ↦ ((f t : ℝ) : ℂ) :=
      (eventually_ne_nhds hη).mono fun _ ht ↦ hf_eq ht
    exact ((hf_deriv hη).ofReal_comp.congr_of_eventuallyEq heq).deriv
  exact (hf'_deriv.ofReal_comp.congr_of_eventuallyEq hev1).deriv

/-- **Second-moment 1D symmetric interval Fourier transform (second-derivative identity)**:
for `a ≥ 0` and `ξ : ℝ`,
`𝓕 (indicator [-a, a] (x ↦ x ^ 2)) ξ` equals `2 * a ^ 3 / 3` at `ξ = 0`, and
`-(4 * π ^ 2)⁻¹ * deriv (deriv (fun η ↦ 2 * a * Real.sinc (2 * π * a * η))) ξ` for `ξ ≠ 0`. -/
theorem fourierIntegral_sq_mul_indicator_Icc {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    𝓕 (Set.indicator (Set.Icc (-a) a) (fun x ↦ ((x ^ 2 : ℝ) : ℂ))) ξ =
      if ξ = 0 then ((2 * a ^ 3 / 3 : ℝ) : ℂ)
      else -((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        deriv (deriv (fun η : ℝ ↦ ((2 * a * Real.sinc (2 * Real.pi * a * η) : ℝ) : ℂ))) ξ := by
  rw [fourierIntegral_sq_mul_indicator_Icc_eq_trig ha ξ]
  split_ifs with hξ
  · rfl
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rw [deriv_deriv_sinc_scaled ha0 hξ]
      push_cast
      field_simp [Real.pi_ne_zero, hξ]
      ring

/-! ### Part 2: Euclidean Balls and Annuli in Dimension d ≥ 2 -/

/-- Radial Bessel profile for the Fourier transform of the indicator of the radius-`R` ball in
`EuclideanSpace ℝ (Fin d)`: `R ^ d * π ^ (d / 2) / Γ (d / 2 + 1)` at `ξ = 0`, and
`R ^ (d / 2) * J_{d / 2}(2π R ‖ξ‖) / ‖ξ‖ ^ (d / 2)` for `ξ ≠ 0`. -/
noncomputable def ballIndicatorFourier (d : ℕ) (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ξ = 0 then
    ((R ^ d * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) : ℝ) : ℂ)
  else
    ((R ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) /
      ‖ξ‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ)

/-- Unfolding lemma for `MeasureTheory.ballIndicatorFourier`. -/
theorem ballIndicatorFourier_def (d : ℕ) (R : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ballIndicatorFourier d R ξ =
      if ξ = 0 then
        ((R ^ d * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) : ℝ) : ℂ)
      else
        ((R ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) /
          ‖ξ‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ) :=
  rfl

/-- Origin value of `MeasureTheory.ballIndicatorFourier`: the volume `R ^ d * π ^ (d / 2) /
Γ (d / 2 + 1)` of the `d`-dimensional ball of radius `R`. -/
@[simp, grind =]
theorem ballIndicatorFourier_zero (d : ℕ) (R : ℝ) :
    ballIndicatorFourier d R (0 : EuclideanSpace ℝ (Fin d)) =
      ((R ^ d * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) : ℝ) : ℂ) := by
  simp [ballIndicatorFourier]

/-- Nonzero-frequency evaluation of `MeasureTheory.ballIndicatorFourier`. -/
theorem ballIndicatorFourier_of_ne_zero {d : ℕ} (R : ℝ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    ballIndicatorFourier d R ξ =
      ((R ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) /
        ‖ξ‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
  simp [ballIndicatorFourier, hξ]

/-- Two-dimensional specialization of `MeasureTheory.ballIndicatorFourier`: `π * R ^ 2` at `ξ = 0`,
and `R * J_1(2π R ‖ξ‖) / ‖ξ‖` for `ξ ≠ 0`. -/
theorem ballIndicatorFourier_two (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ballIndicatorFourier 2 R ξ =
      if ξ = 0 then ((Real.pi * R ^ 2 : ℝ) : ℂ)
      else ((R * Real.besselJ 1 (2 * Real.pi * R * ‖ξ‖) / ‖ξ‖ : ℝ) : ℂ) := by
  rw [ballIndicatorFourier_def]
  have hdiv : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [hdiv, Real.rpow_one, Real.rpow_one, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.Gamma_two]
  split_ifs with hξ
  · congr 1
    ring
  · rfl

/-- Three-dimensional specialization of `MeasureTheory.ballIndicatorFourier` for `0 ≤ R`:
`4 / 3 * π * R ^ 3` at `ξ = 0`, and
`(sin(2π R ‖ξ‖) - 2π R ‖ξ‖ cos(2π R ‖ξ‖)) / (2π^2 ‖ξ‖^3)` for `ξ ≠ 0`. -/
theorem ballIndicatorFourier_three {R : ℝ} (hR : 0 ≤ R)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ballIndicatorFourier 3 R ξ =
      if ξ = 0 then ((4 / 3 * Real.pi * R ^ 3 : ℝ) : ℂ)
      else (((Real.sin (2 * Real.pi * R * ‖ξ‖) -
        2 * Real.pi * R * ‖ξ‖ * Real.cos (2 * Real.pi * R * ‖ξ‖)) /
        (2 * Real.pi ^ 2 * ‖ξ‖ ^ 3) : ℝ) : ℂ) := by
  rw [ballIndicatorFourier_def]
  have hdim : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
  rw [hdim]
  split_ifs with hξ
  · congr 1
    have hgam : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √Real.pi := by
      rw [Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hgam, hpi]
    have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hs]
  · rcases hR.eq_or_lt with rfl | hR_pos
    · simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    · congr 1
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      set x : ℝ := 2 * Real.pi * R * ‖ξ‖
      have hx : 0 < x := by positivity
      have hrec := Real.two_mul_self_mul_besselJ (1 / 2) x
      rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
        show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hrec
      have hJ32 : Real.besselJ (3 / 2) x =
          √(2 / (Real.pi * x)) * (Real.sin x / x - Real.cos x) := by
        rw [Real.besselJ_one_half hx, Real.besselJ_neg_one_half hx] at hrec
        apply mul_left_cancel₀ hx.ne'
        have hsin : x * (√(2 / (Real.pi * x)) * (Real.sin x / x - Real.cos x)) =
            √(2 / (Real.pi * x)) * Real.sin x - x * (√(2 / (Real.pi * x)) * Real.cos x) := by
          field_simp [hx.ne']
        rw [hsin]
        linear_combination -hrec
      rw [hJ32]
      have hR32 : R ^ ((3 : ℝ) / 2) = R * √R := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hR_pos,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hξ32 : ‖ξ‖ ^ ((3 : ℝ) / 2) = ‖ξ‖ * √‖ξ‖ := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hξ_pos,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hsq : √(2 / (Real.pi * x)) = 1 / (Real.pi * √R * √‖ξ‖) := by
        have hpos_rhs : 0 < 1 / (Real.pi * √R * √‖ξ‖) := by positivity
        rw [← Real.sqrt_sq hpos_rhs.le]
        congr 1
        dsimp only [x]
        rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt hR_pos.le, Real.sq_sqrt hξ_pos.le]
        field_simp [Real.pi_ne_zero, hR_pos.ne', hξ_pos.ne']
      have hsR : √R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
      have hsξ : √‖ξ‖ ≠ 0 := (Real.sqrt_pos.mpr hξ_pos).ne'
      rw [hR32, hξ32, hsq]
      dsimp only [x]
      field_simp [Real.pi_ne_zero, hR_pos.ne', hξ_pos.ne', hsR, hsξ]
      rw [Real.sq_sqrt hξ_pos.le]

private lemma radial_bessel_integrand_eq_hg {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∀ r : ℝ, 0 ≤ r →
      Real.besselJ (((d : ℝ) - 2) / 2) (c * r) * r ^ ((d : ℝ) / 2) =
        (c / 2) ^ (((d : ℝ) - 2) / 2) * r ^ (d - 1) *
          (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)}
            (-(c * r / 2) ^ 2 : ℝ)).re := by
  intro r hr
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hd0 : (d : ℝ) / 2 ≠ 0 := by positivity
    have hd1 : d - 1 ≠ 0 := by omega
    rw [Real.zero_rpow hd0, mul_zero, zero_pow hd1, mul_zero, zero_mul]
  · rw [Real.besselJ_eq_rpow_mul, show (((d : ℝ) - 2) / 2 + 1 : ℝ) = (d : ℝ) / 2 by ring]
    have hcr : (c * r / 2) ^ (((d : ℝ) - 2) / 2) =
        (c / 2) ^ (((d : ℝ) - 2) / 2) * r ^ (((d : ℝ) - 2) / 2) := by
      rw [show c * r / 2 = (c / 2) * r by ring]
      exact Real.mul_rpow (by positivity) hr_pos.le
    have hrpow : r ^ (((d : ℝ) - 2) / 2) * r ^ ((d : ℝ) / 2) = r ^ (d - 1) := by
      rw [← Real.rpow_add hr_pos,
        show (((d : ℝ) - 2) / 2 + (d : ℝ) / 2 : ℝ) = ((d - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          ring,
        Real.rpow_natCast]
    rw [hcr]
    calc (c / 2) ^ (((d : ℝ) - 2) / 2) * r ^ (((d : ℝ) - 2) / 2) *
          (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)}
            (-(c * r / 2) ^ 2 : ℝ)).re * r ^ ((d : ℝ) / 2)
        = (c / 2) ^ (((d : ℝ) - 2) / 2) *
            (r ^ (((d : ℝ) - 2) / 2) * r ^ ((d : ℝ) / 2)) *
            (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)}
              (-(c * r / 2) ^ 2 : ℝ)).re := by ring
      _ = _ := by rw [hrpow]

private lemma radial_bessel_antideriv_eq {d : ℕ} {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r) :
    (c / 2) ^ ((d : ℝ) / 2) * r ^ d *
        (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 + 1 : ℝ) : ℂ)}
          (-(c * r / 2) ^ 2 : ℝ)).re =
      r ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (c * r) := by
  rw [Real.besselJ_eq_rpow_mul,
    show c * r / 2 = (c / 2) * r by ring,
    Real.mul_rpow (by positivity) hr.le]
  have hrpow : r ^ ((d : ℝ) / 2) * r ^ ((d : ℝ) / 2) = r ^ d := by
    rw [← Real.rpow_add hr, show (d : ℝ) / 2 + (d : ℝ) / 2 = (d : ℝ) by ring,
      Real.rpow_natCast]
  calc (c / 2) ^ ((d : ℝ) / 2) * r ^ d *
        (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 + 1 : ℝ) : ℂ)}
          (-(((c / 2) * r) ^ 2) : ℝ)).re
      = (c / 2) ^ ((d : ℝ) / 2) * (r ^ ((d : ℝ) / 2) * r ^ ((d : ℝ) / 2)) *
          (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 + 1 : ℝ) : ℂ)}
            (-(((c / 2) * r) ^ 2) : ℝ)).re := by rw [hrpow]
    _ = r ^ ((d : ℝ) / 2) *
          ((c / 2) ^ ((d : ℝ) / 2) * r ^ ((d : ℝ) / 2) *
            (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 + 1 : ℝ) : ℂ)}
              (-(((c / 2) * r) ^ 2) : ℝ)).re) := by ring

private lemma intervalIntegral_besselJ_mul_rpow {d : ℕ} (hd : 2 ≤ d)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, Real.besselJ (((d : ℝ) - 2) / 2) (c * r) * r ^ ((d : ℝ) / 2) =
      R ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (c * R) / c := by
  set ν : ℝ := (d : ℝ) / 2
  have hν_sub : ν - 1 = ((d : ℝ) - 2) / 2 := by dsimp only [ν]; ring
  let G : ℝ → ℝ := fun r ↦
    (c / 2) ^ ν * r ^ d *
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-(c * r / 2) ^ 2 : ℝ)).re
  have hhg_cont : ∀ b : ℝ, Continuous fun r : ℝ ↦
      (Complex.regularizedHGFun 0 {((b : ℝ) : ℂ)} (-(c * r / 2) ^ 2 : ℝ)).re := fun b ↦
    (continuous_iff_continuousAt.mpr fun y ↦
      (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b y).continuousAt).comp
      (by fun_prop)
  have hG_cont : ContinuousOn G (Set.Icc 0 R) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ (c / 2) ^ ν * r ^ d).mul
      (hhg_cont (ν + 1))).continuousOn
  have hG_deriv : ∀ r ∈ Set.Ioo 0 R,
      HasDerivAt G (c * Real.besselJ (((d : ℝ) - 2) / 2) (c * r) * r ^ ν) r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hev : G =ᶠ[𝓝 r] fun y : ℝ ↦ y ^ ν * Real.besselJ ν (c * y) := by
      filter_upwards [eventually_gt_nhds hr_pos] with y hy
      exact radial_bessel_antideriv_eq hc hy
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ ν) (ν * r ^ (ν - 1)) r := by
      simpa using (hasDerivAt_id' r).rpow_const (p := ν) (Or.inl hr_pos.ne')
    have hJ : HasDerivAt (fun y : ℝ ↦ Real.besselJ ν (c * y))
        (((Real.besselJ (ν - 1) (c * r) - Real.besselJ (ν + 1) (c * r)) / 2) * c) r :=
      (Real.hasDerivAt_besselJ_div ν (mul_pos hc hr_pos)).comp r
        (((hasDerivAt_id' r).const_mul c).congr_deriv (mul_one c))
    refine ((hpow.mul hJ).congr_of_eventuallyEq hev).congr_deriv ?_
    have hrec := Real.two_mul_self_mul_besselJ ν (c * r)
    have hr_sub : r ^ ν = r ^ (ν - 1) * r := by
      rw [← Real.rpow_add_one hr_pos.ne', sub_add_cancel]
    rw [hr_sub, ← hν_sub]
    linear_combination (r ^ (ν - 1) / 2) * hrec
  have hint_contOn : ContinuousOn
      (fun r : ℝ ↦ c * Real.besselJ (((d : ℝ) - 2) / 2) (c * r) * r ^ ν) (Set.Icc 0 R) := by
    refine (((by fun_prop : Continuous fun r : ℝ ↦
      c * ((c / 2) ^ (((d : ℝ) - 2) / 2) * r ^ (d - 1))).mul
      (hhg_cont ((d : ℝ) / 2))).continuousOn).congr fun r hr ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [mul_assoc c, radial_bessel_integrand_eq_hg hd hc r hr.1]
    ring
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ c * Real.besselJ (((d : ℝ) - 2) / 2) (c * r) * r ^ ν) volume 0 R :=
    hint_contOn.intervalIntegrable_of_Icc hR.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hG_cont hG_deriv hint
  have hG0 : G 0 = 0 := by
    have hd0 : d ≠ 0 := by omega
    simp [G, zero_pow hd0]
  have hGR : G R = R ^ ν * Real.besselJ ν (c * R) :=
    radial_bessel_antideriv_eq hc hR
  rw [hG0, sub_zero, hGR] at hftc
  have hmul : c * ∫ r in (0 : ℝ)..R, Real.besselJ (((d : ℝ) - 2) / 2) (c * r) * r ^ ν =
      R ^ ν * Real.besselJ ν (c * R) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans hftc
    ring
  exact (eq_div_iff hc.ne').mpr (by rw [mul_comm]; exact hmul)

/-- **Fourier transform of the open Euclidean ball indicator**: for `d ≥ 2`, `R > 0`, and
`ξ : EuclideanSpace ℝ (Fin d)`,
`𝓕 (indicator (Metric.ball 0 R) 1) ξ = ballIndicatorFourier d R ξ`. -/
theorem fourierIntegral_indicator_ball_eq_besselJ {d : ℕ} (hd : 2 ≤ d) {R : ℝ}
    (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fun _ ↦ (1 : ℂ))) ξ =
      ballIndicatorFourier d R ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [ballIndicatorFourier_zero, Real.fourier_eq]
    have h0 : (fun v : EuclideanSpace ℝ (Fin d) ↦
        𝐞 (-⟪v, (0 : EuclideanSpace ℝ (Fin d))⟫) •
          Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fun _ ↦ (1 : ℂ)) v) =
        Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fun _ ↦ (1 : ℂ)) :=
      funext fun v ↦ by simp
    rw [h0, integral_indicator measurableSet_ball, integral_const, measureReal_restrict_apply_univ,
      Complex.real_smul, mul_one]
    congr 1
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    have hvol := (TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
      (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (R := R)).symm
    rw [finrank_euclideanSpace_fin] at hvol
    have hrad : ∫ s in Set.Ioo 0 R, s ^ (d - 1) = R ^ d / d := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le, integral_pow]
      have hd1 : d - 1 + 1 = d := by omega
      have hd0 : d ≠ 0 := by omega
      rw [hd1, zero_pow hd0, sub_zero, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    have hsph : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ =
        2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
      rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
        ENNReal.toReal_ofReal (by positivity)]
    have hgam : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
      Real.Gamma_add_one (by positivity)
    rw [hvol, hrad, hsph, hgam]
    have hd_pos : (0 : ℝ) < d := by positivity
    have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    field_simp [hd_pos.ne', hgam_pos.ne']
  · rw [ballIndicatorFourier_of_ne_zero R hξ]
    let g : ℝ → ℂ := fun r ↦ if r < R then (1 : ℂ) else 0
    have hind : Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fun _ ↦ (1 : ℂ)) =
        fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖ := by
      ext x
      by_cases hx : ‖x‖ < R
      · simp [g, Metric.mem_ball, dist_zero_right, hx]
      · simp [g, Metric.mem_ball, dist_zero_right, hx]
    have hg : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) volume := by
      rw [← hind]
      exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    rw [hind, MeasureTheory.fourier_radial hd hg hξ]
    have hrad_c : (∫ r in Set.Ioi (0 : ℝ),
        g r * (Real.besselJ (((d : ℝ) - 2) / 2) (2 * Real.pi * r * ‖ξ‖) : ℂ) *
          ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
        ((∫ r in (0 : ℝ)..R,
          Real.besselJ (((d : ℝ) - 2) / 2) (2 * Real.pi * ‖ξ‖ * r) * r ^ ((d : ℝ) / 2) : ℝ) :
          ℂ) := by
      let B : ℝ → ℂ := fun r ↦
        (Real.besselJ (((d : ℝ) - 2) / 2) (2 * Real.pi * r * ‖ξ‖) : ℂ) *
          ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)
      have hB : (fun r : ℝ ↦
          g r * (Real.besselJ (((d : ℝ) - 2) / 2) (2 * Real.pi * r * ‖ξ‖) : ℂ) *
            ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
          Set.indicator (Set.Iio R) B := by
        ext r
        by_cases hr : r < R <;> simp [g, B, hr, mul_assoc]
      rw [hB, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
      have hB_real : (fun r : ℝ ↦ B r) = fun r : ℝ ↦
          ((Real.besselJ (((d : ℝ) - 2) / 2) (2 * Real.pi * ‖ξ‖ * r) *
            r ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
        ext r
        dsimp only [B]
        rw [show 2 * Real.pi * r * ‖ξ‖ = 2 * Real.pi * ‖ξ‖ * r by ring]
        push_cast
        rfl
      rw [hB_real, intervalIntegral.integral_ofReal]
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hc : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
    rw [hrad_c, intervalIntegral_besselJ_mul_rpow hd hc hR,
      show 2 * Real.pi * ‖ξ‖ * R = 2 * Real.pi * R * ‖ξ‖ by ring,
      ← Complex.ofReal_mul]
    congr 1
    have hpow : ‖ξ‖ ^ (-(((d : ℝ) - 2) / 2)) / ‖ξ‖ = (‖ξ‖ ^ ((d : ℝ) / 2))⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hξ_pos, ← Real.rpow_neg hξ_pos.le]
      congr 1
      ring
    calc 2 * Real.pi * ‖ξ‖ ^ (-(((d : ℝ) - 2) / 2)) *
          (R ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) /
            (2 * Real.pi * ‖ξ‖))
        = R ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) *
            (‖ξ‖ ^ (-(((d : ℝ) - 2) / 2)) / ‖ξ‖) := by
          field_simp [Real.pi_ne_zero]
      _ = R ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) /
            ‖ξ‖ ^ ((d : ℝ) / 2) := by
          rw [hpow, ← div_eq_mul_inv]

/-- **Fourier transform of the closed Euclidean ball indicator**: for `d ≥ 2`, `R > 0`, and
`ξ : EuclideanSpace ℝ (Fin d)`,
`𝓕 (indicator (Metric.closedBall 0 R) 1) ξ = ballIndicatorFourier d R ξ`. -/
theorem fourierIntegral_indicator_closedBall_eq_besselJ {d : ℕ} (hd : 2 ≤ d) {R : ℝ}
    (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (fun _ ↦ (1 : ℂ))) ξ = ballIndicatorFourier d R ξ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hs : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 R)
  have hind_ae : Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [hs] with x hx
    by_cases hb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
    · simp [hb, Metric.ball_subset_closedBall hb]
    · have hcb : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [← Metric.ball_union_sphere]
        exact not_or.mpr ⟨hb, hx⟩
      simp [hb, hcb]
  rw [← fourierIntegral_indicator_ball_eq_besselJ hd hR ξ, Real.fourier_eq, Real.fourier_eq]
  exact integral_congr_ae (hind_ae.mono fun v hv ↦ by dsimp only; rw [hv])

/-- **Fourier transform of a radial Euclidean annulus indicator**: for `d ≥ 2`, `0 < r₁ ≤ r₂`,
and `ξ : EuclideanSpace ℝ (Fin d)`,
`𝓕 (indicator (Metric.closedBall 0 r₂ \ Metric.ball 0 r₁) 1) ξ =
ballIndicatorFourier d r₂ ξ - ballIndicatorFourier d r₁ ξ`. -/
theorem fourierIntegral_indicator_annulus_eq_besselJ {d : ℕ} (hd : 2 ≤ d)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₂ \
      Metric.ball 0 r₁) (fun _ ↦ (1 : ℂ))) ξ =
      ballIndicatorFourier d r₂ ξ - ballIndicatorFourier d r₁ ξ := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₂ :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₁₂)
  have hind2 : Integrable
      (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₂) (fun _ ↦ (1 : ℂ)))
      volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hind1 : Integrable
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁) (fun _ ↦ (1 : ℂ)))
      volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hchar_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) := by
    fun_prop
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      𝐞 (-⟪x, ξ⟫) •
        Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₂)
          (fun _ ↦ (1 : ℂ)) x) volume :=
    hind2.bdd_mul hchar_cont.aestronglyMeasurable (c := 1) (Eventually.of_forall fun x ↦ by simp)
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      𝐞 (-⟪x, ξ⟫) •
        Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁)
          (fun _ ↦ (1 : ℂ)) x) volume :=
    hind1.bdd_mul hchar_cont.aestronglyMeasurable (c := 1) (Eventually.of_forall fun x ↦ by simp)
  rw [← fourierIntegral_indicator_closedBall_eq_besselJ hd (hr₁.trans_le hr₁₂) ξ,
    ← fourierIntegral_indicator_ball_eq_besselJ hd hr₁ ξ,
    Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub hint2 hint1]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← smul_sub]
  congr 1
  by_cases hx1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁
  · simp [hx1, hsub hx1]
  · by_cases hx2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₂ <;> simp [hx1, hx2]

/-! ### Part 3: L¹ ∩ L² Product-to-Convolution Identity -/

/-- **Pointwise product to frequency convolution on `L¹ ∩ L²`**: for `f₁, f₂ : E → ℂ` in
`L¹ ∩ L²` on a finite-dimensional real inner product space `E`,
`𝓕 (fun x ↦ f₁ x * f₂ x) ξ = ∫ η, 𝓕 f₁ η * 𝓕 f₂ (ξ - η)`. -/
theorem fourierIntegral_mul_eq_convolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f₁ f₂ : E → ℂ} (hf₁ : Integrable f₁) (hf₁_sq : MemLp f₁ 2)
    (hf₂ : Integrable f₂) (hf₂_sq : MemLp f₂ 2) (ξ : E) :
    𝓕 (fun x ↦ f₁ x * f₂ x) ξ = ∫ η, 𝓕 f₁ η * 𝓕 f₂ (ξ - η) := by
  let g : E → ℂ := fun x ↦ starRingEnd ℂ (f₂ x) * (𝐞 ⟪x, ξ⟫ : ℂ)
  have hf₂_conj_meas : AEStronglyMeasurable (fun x : E ↦ starRingEnd ℂ (f₂ x)) :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hf₂.aestronglyMeasurable
  have hf₂_conj : Integrable (fun x : E ↦ starRingEnd ℂ (f₂ x)) :=
    hf₂.mono hf₂_conj_meas (Eventually.of_forall fun x ↦ by simp)
  have hchar_cont : Continuous fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ) := by
    fun_prop
  have hchar_norm : ∀ x : E, ‖(𝐞 ⟪x, ξ⟫ : ℂ)‖ = 1 := fun x ↦ by
    simp
  have hg_int : Integrable g :=
    (hf₂_conj.bdd_mul hchar_cont.aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun x ↦ by rw [hchar_norm])).congr
      (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hg_sq : MemLp g 2 := by
    refine hf₂_sq.mono (hf₂_conj_meas.mul hchar_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [norm_mul, hchar_norm, mul_one, Complex.norm_conj]
  have hFg : ∀ η : E, 𝓕 g η = starRingEnd ℂ (𝓕 f₂ (ξ - η)) := fun η ↦ by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I, inner_sub_right]
    rw [mul_left_comm (Complex.exp _), ← Complex.exp_add, mul_comm (Complex.exp _)]
    congr 2
    push_cast
    ring
  have hinner_lhs : inner ℂ (hg_sq.toLp g) (hf₁_sq.toLp f₁) =
      𝓕 (fun x ↦ f₁ x * f₂ x) ξ := by
    rw [L2.inner_def, Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [hg_sq.coeFn_toLp, hf₁_sq.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply']
    dsimp only [g]
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply]
    rw [mul_comm _ (f₁ x), ← mul_assoc, mul_comm (f₁ x * f₂ x)]
    congr 2
    push_cast
    ring
  have hinner_rhs : inner ℂ (𝓕 (hg_sq.toLp g)) (𝓕 (hf₁_sq.toLp f₁)) =
      ∫ η, 𝓕 f₁ η * 𝓕 f₂ (ξ - η) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_int.coeFn_fourier_toLp hg_sq,
      hf₁.coeFn_fourier_toLp hf₁_sq] with η hη1 hη2
    rw [hη1, hη2, RCLike.inner_apply', hFg η, RingHomCompTriple.comp_apply, RingHom.id_apply,
      mul_comm]
  rw [← hinner_lhs, ← Lp.inner_fourier_eq, hinner_rhs]

end MeasureTheory

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Real Fourier Series on `[0, T]`

Develops the real trigonometric Fourier system on `[0, T]` (`T > 0`), its exact bridge to
`fourierCoeffOn` and Parseval's `L^2` tail error identity, term-by-term differentiation,
integration by parts, commutation of differentiation and Fourier truncation under periodic endpoint
compatibility, failure of uniform convergence under endpoint mismatch, and interior pointwise
convergence via the Dirichlet kernel and the Riemann--Lebesgue lemma.

## Main declarations

* `FourierSeries.fourierFreq`, `FourierSeries.realFourierCosCoeff`,
  `FourierSeries.realFourierSinCoeff`, `FourierSeries.realFourierPartialSum`: harmonic
  frequencies, Euler--Fourier cosine/sine coefficients, and real truncated Fourier partial sums.
* `FourierSeries.realFourierCosCoeff_eq_two_mul_re_fourierCoeffOn`,
  `FourierSeries.realFourierSinCoeff_eq_neg_two_mul_im_fourierCoeffOn`,
  `FourierSeries.fourierCoeffOn_ofReal_natCast`, `FourierSeries.fourierCoeffOn_ofReal_neg_natCast`,
  `FourierSeries.realFourierPartialSum_eq_re_sum_fourierCoeffOn`,
  `FourierSeries.hasSum_l2_error_realFourierPartialSum`: `fourierCoeffOn` bridge and Parseval tail.
* `FourierSeries.hasDerivAt_realFourierPartialSum`, `FourierSeries.realFourierCosCoeff_deriv`,
  `FourierSeries.realFourierSinCoeff_deriv`,
  `FourierSeries.deriv_realFourierPartialSum_eq_of_endpoint_eq`: differentiation and commutation
  for periodic endpoints (`f T = f 0`).
* `FourierSeries.half_abs_endpoint_sub_le_max_error`,
  `FourierSeries.not_tendstoUniformlyOn_realFourierPartialSum_of_endpoint_ne`: quantitative
  endpoint error lower bound and failure of uniform convergence when `f T ≠ f 0`.
* `FourierSeries.tendsto_realFourierPartialSum_of_hasDerivAt`,
  `FourierSeries.tendsto_realFourierPartialSum_of_contDiff`: interior pointwise convergence on
  `(0, T)`.

## References

* Ricardo García-Pelayo, *Fourier series for the three-dimensional random flight*,
  arXiv:2211.11121 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform Real Topology

namespace FourierSeries

/-! ### 1. Real Fourier System on `[0, T]` -/

/-- The `n`-th harmonic angular frequency `ω_n = 2π n / T` on an interval of length `T`. -/
def fourierFreq (T : ℝ) (n : ℕ) : ℝ := 2 * Real.pi * n / T

lemma fourierFreq_def (T : ℝ) (n : ℕ) : fourierFreq T n = 2 * Real.pi * n / T := rfl

@[simp, grind =] lemma fourierFreq_zero (T : ℝ) : fourierFreq T 0 = 0 := by simp [fourierFreq]

lemma fourierFreq_pos {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : 0 < n) : 0 < fourierFreq T n := by
  rw [fourierFreq_def]; positivity

lemma fourierFreq_nonneg {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : 0 ≤ fourierFreq T n := by
  rw [fourierFreq_def]; positivity

lemma fourierFreq_ne_zero {T : ℝ} {n : ℕ} (hT : T ≠ 0) (hn : n ≠ 0) : fourierFreq T n ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (Nat.cast_ne_zero.mpr hn)) hT

/-- The `n`-th Euler--Fourier cosine coefficient `a_n(f) = (2 / T) ∫_0^T f(t) cos(ω_n t) dt`. -/
def realFourierCosCoeff (T : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (2 / T) * ∫ t in (0 : ℝ)..T, f t * Real.cos (fourierFreq T n * t)

lemma realFourierCosCoeff_def (T : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    realFourierCosCoeff T f n =
      (2 / T) * ∫ t in (0 : ℝ)..T, f t * Real.cos (fourierFreq T n * t) := rfl

@[simp, grind =] lemma realFourierCosCoeff_zero_fun (T : ℝ) (n : ℕ) :
    realFourierCosCoeff T 0 n = 0 := by simp [realFourierCosCoeff]

lemma realFourierCosCoeff_zero_index (T : ℝ) (f : ℝ → ℝ) :
    realFourierCosCoeff T f 0 = (2 / T) * ∫ t in (0 : ℝ)..T, f t := by simp [realFourierCosCoeff]

/-- The `n`-th Euler--Fourier sine coefficient `b_n(f) = (2 / T) ∫_0^T f(t) sin(ω_n t) dt`. -/
def realFourierSinCoeff (T : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (2 / T) * ∫ t in (0 : ℝ)..T, f t * Real.sin (fourierFreq T n * t)

lemma realFourierSinCoeff_def (T : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    realFourierSinCoeff T f n =
      (2 / T) * ∫ t in (0 : ℝ)..T, f t * Real.sin (fourierFreq T n * t) := rfl

@[simp, grind =] lemma realFourierSinCoeff_zero (T : ℝ) (f : ℝ → ℝ) :
    realFourierSinCoeff T f 0 = 0 := by simp [realFourierSinCoeff]

@[simp, grind =] lemma realFourierSinCoeff_zero_fun (T : ℝ) (n : ℕ) :
    realFourierSinCoeff T 0 n = 0 := by simp [realFourierSinCoeff]

private lemma intervalIntegrable_ofReal {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun t ↦ (f t : ℂ)) volume a b :=
  ⟨hf.1.ofReal, hf.2.ofReal⟩

private lemma intervalIntegrable_mul_cos {T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (n : ℕ) :
    IntervalIntegrable (fun t ↦ f t * Real.cos (fourierFreq T n * t)) volume 0 T :=
  hf.mul_continuousOn (Continuous.continuousOn (by fun_prop))

private lemma intervalIntegrable_mul_sin {T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (n : ℕ) :
    IntervalIntegrable (fun t ↦ f t * Real.sin (fourierFreq T n * t)) volume 0 T :=
  hf.mul_continuousOn (Continuous.continuousOn (by fun_prop))

lemma realFourierCosCoeff_add {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) (n : ℕ) :
    realFourierCosCoeff T (fun t ↦ f t + g t) n =
      realFourierCosCoeff T f n + realFourierCosCoeff T g n := by
  simp only [realFourierCosCoeff_def, add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_mul_cos hf n)
    (intervalIntegrable_mul_cos hg n), mul_add]

lemma realFourierCosCoeff_sub {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) (n : ℕ) :
    realFourierCosCoeff T (fun t ↦ f t - g t) n =
      realFourierCosCoeff T f n - realFourierCosCoeff T g n := by
  simp only [realFourierCosCoeff_def, sub_mul]
  rw [intervalIntegral.integral_sub (intervalIntegrable_mul_cos hf n)
    (intervalIntegrable_mul_cos hg n), mul_sub]

lemma realFourierCosCoeff_smul (T c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    realFourierCosCoeff T (fun t ↦ c * f t) n = c * realFourierCosCoeff T f n := by
  simp only [realFourierCosCoeff_def, mul_assoc, intervalIntegral.integral_const_mul]; ring

lemma realFourierCosCoeff_sum {ι : Type*} {T : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 T) (n : ℕ) :
    realFourierCosCoeff T (fun t ↦ ∑ i ∈ s, f i t) n = ∑ i ∈ s, realFourierCosCoeff T (f i) n := by
  simp only [realFourierCosCoeff_def, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun i hi ↦ intervalIntegrable_mul_cos (hf i hi) n,
    Finset.mul_sum]

lemma realFourierSinCoeff_add {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) (n : ℕ) :
    realFourierSinCoeff T (fun t ↦ f t + g t) n =
      realFourierSinCoeff T f n + realFourierSinCoeff T g n := by
  simp only [realFourierSinCoeff_def, add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_mul_sin hf n)
    (intervalIntegrable_mul_sin hg n), mul_add]

lemma realFourierSinCoeff_sub {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) (n : ℕ) :
    realFourierSinCoeff T (fun t ↦ f t - g t) n =
      realFourierSinCoeff T f n - realFourierSinCoeff T g n := by
  simp only [realFourierSinCoeff_def, sub_mul]
  rw [intervalIntegral.integral_sub (intervalIntegrable_mul_sin hf n)
    (intervalIntegrable_mul_sin hg n), mul_sub]

lemma realFourierSinCoeff_smul (T c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    realFourierSinCoeff T (fun t ↦ c * f t) n = c * realFourierSinCoeff T f n := by
  simp only [realFourierSinCoeff_def, mul_assoc, intervalIntegral.integral_const_mul]; ring

lemma realFourierSinCoeff_sum {ι : Type*} {T : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 T) (n : ℕ) :
    realFourierSinCoeff T (fun t ↦ ∑ i ∈ s, f i t) n = ∑ i ∈ s, realFourierSinCoeff T (f i) n := by
  simp only [realFourierSinCoeff_def, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun i hi ↦ intervalIntegrable_mul_sin (hf i hi) n,
    Finset.mul_sum]

/-- Order-`N` real truncated Fourier partial sum
`S_N[f](t) = a_0/2 + ∑_{n=1}^N (a_n cos(ω_n t) + b_n sin(ω_n t))`. -/
def realFourierPartialSum (T : ℝ) (f : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  realFourierCosCoeff T f 0 / 2 +
    ∑ n ∈ Finset.Icc 1 N,
      (realFourierCosCoeff T f n * Real.cos (fourierFreq T n * t) +
        realFourierSinCoeff T f n * Real.sin (fourierFreq T n * t))

lemma realFourierPartialSum_def (T : ℝ) (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    realFourierPartialSum T f N t =
      realFourierCosCoeff T f 0 / 2 +
        ∑ n ∈ Finset.Icc 1 N,
          (realFourierCosCoeff T f n * Real.cos (fourierFreq T n * t) +
            realFourierSinCoeff T f n * Real.sin (fourierFreq T n * t)) := rfl

@[simp, grind =] lemma realFourierPartialSum_zero_fun (T : ℝ) (N : ℕ) (t : ℝ) :
    realFourierPartialSum T 0 N t = 0 := by simp [realFourierPartialSum]

@[simp, grind =] lemma realFourierPartialSum_zero (T : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    realFourierPartialSum T f 0 t = realFourierCosCoeff T f 0 / 2 := by simp [realFourierPartialSum]

@[fun_prop] lemma continuous_realFourierPartialSum (T : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    Continuous (realFourierPartialSum T f N) := by unfold realFourierPartialSum; fun_prop

lemma realFourierPartialSum_add {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) (N : ℕ) (t : ℝ) :
    realFourierPartialSum T (fun s ↦ f s + g s) N t =
      realFourierPartialSum T f N t + realFourierPartialSum T g N t := by
  simp only [realFourierPartialSum_def, realFourierCosCoeff_add hf hg,
    realFourierSinCoeff_add hf hg, add_mul, Finset.sum_add_distrib, add_div]; ring

lemma realFourierPartialSum_sub {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) (N : ℕ) (t : ℝ) :
    realFourierPartialSum T (fun s ↦ f s - g s) N t =
      realFourierPartialSum T f N t - realFourierPartialSum T g N t := by
  simp only [realFourierPartialSum_def, realFourierCosCoeff_sub hf hg,
    realFourierSinCoeff_sub hf hg, sub_mul, sub_div]
  simp_rw [show ∀ a b c d : ℝ, a - b + (c - d) = (a + c) - (b + d) from fun _ _ _ _ ↦ by ring,
    Finset.sum_sub_distrib]; ring

lemma realFourierPartialSum_smul (T c : ℝ) (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    realFourierPartialSum T (fun s ↦ c * f s) N t = c * realFourierPartialSum T f N t := by
  simp only [realFourierPartialSum_def, realFourierCosCoeff_smul, realFourierSinCoeff_smul,
    mul_assoc, ← mul_add, ← Finset.mul_sum]; ring

lemma realFourierPartialSum_sum {ι : Type*} {T : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 T) (N : ℕ) (t : ℝ) :
    realFourierPartialSum T (fun u ↦ ∑ i ∈ s, f i u) N t =
      ∑ i ∈ s, realFourierPartialSum T (f i) N t := by
  simp only [realFourierPartialSum_def, realFourierCosCoeff_sum s hf,
    realFourierSinCoeff_sum s hf, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]

/-- Periodicity of `FourierSeries.realFourierPartialSum` with period `T` for `T ≠ 0`. -/
theorem realFourierPartialSum_periodic {T : ℝ} (hT : T ≠ 0) (f : ℝ → ℝ) (N : ℕ) :
    Function.Periodic (realFourierPartialSum T f N) T := fun t ↦ by
  simp only [realFourierPartialSum_def]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show fourierFreq T n * (t + T) = fourierFreq T n * t + (n : ℕ) * (2 * Real.pi) by
    rw [fourierFreq_def]; field_simp [hT],
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Every real truncated Fourier partial sum takes equal values at `0` and `T` for `T ≠ 0`. -/
theorem realFourierPartialSum_endpoint_eq {T : ℝ} (hT : T ≠ 0) (f : ℝ → ℝ) (N : ℕ) :
    realFourierPartialSum T f N T = realFourierPartialSum T f N 0 := by
  simpa only [zero_add] using realFourierPartialSum_periodic hT f N 0

/-! ### 2. Bridge to Mathlib's `fourierCoeffOn` and Parseval's Identity -/

private lemma fourier_coe_nat_parts (T : ℝ) (n : ℕ) (t : ℝ) :
    AddCircle.fourier (-(n : ℤ)) (t : AddCircle T) =
      (Real.cos (fourierFreq T n * t) : ℂ) - Complex.I * (Real.sin (fourierFreq T n * t) : ℂ) ∧
    AddCircle.fourier (n : ℤ) (t : AddCircle T) =
      (Real.cos (fourierFreq T n * t) : ℂ) + Complex.I * (Real.sin (fourierFreq T n * t) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [AddCircle.fourier_coe_apply,
      show 2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (t : ℂ) / (T : ℂ) =
        ((-(fourierFreq T n * t) : ℝ) : ℂ) * Complex.I by rw [fourierFreq_def]; push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  · rw [AddCircle.fourier_coe_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (t : ℂ) / (T : ℂ) =
      ((fourierFreq T n * t : ℝ) : ℂ) * Complex.I by rw [fourierFreq_def]; push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- Complex Fourier coefficient of a real-valued interval-integrable function at `n : ℕ`. -/
theorem fourierCoeffOn_ofReal_natCast {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (n : ℕ) :
    AddCircle.fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (n : ℤ) =
      ((realFourierCosCoeff T f n : ℂ) - Complex.I * (realFourierSinCoeff T f n : ℂ)) / 2 := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul,
    show (fun t : ℝ ↦ AddCircle.fourier (-(n : ℤ)) (t : AddCircle T) • (f t : ℂ)) =
      fun t ↦ ((f t * Real.cos (fourierFreq T n * t) : ℝ) : ℂ) -
        Complex.I * ((f t * Real.sin (fourierFreq T n * t) : ℝ) : ℂ) by
      ext t; rw [smul_eq_mul, (fourier_coe_nat_parts T n t).1]; push_cast; ring,
    intervalIntegral.integral_sub (intervalIntegrable_ofReal (intervalIntegrable_mul_cos hf n))
      ((intervalIntegrable_ofReal (intervalIntegrable_mul_sin hf n)).const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, realFourierCosCoeff_def, realFourierSinCoeff_def]
  push_cast; ring

/-- Complex Fourier coefficient of a real-valued interval-integrable function at `-(n : ℤ)`. -/
theorem fourierCoeffOn_ofReal_neg_natCast {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (n : ℕ) :
    AddCircle.fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (-(n : ℤ)) =
      ((realFourierCosCoeff T f n : ℂ) + Complex.I * (realFourierSinCoeff T f n : ℂ)) / 2 := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, neg_neg,
    show (fun t : ℝ ↦ AddCircle.fourier (n : ℤ) (t : AddCircle T) • (f t : ℂ)) =
      fun t ↦ ((f t * Real.cos (fourierFreq T n * t) : ℝ) : ℂ) +
        Complex.I * ((f t * Real.sin (fourierFreq T n * t) : ℝ) : ℂ) by
      ext t; rw [smul_eq_mul, (fourier_coe_nat_parts T n t).2]; push_cast; ring,
    intervalIntegral.integral_add (intervalIntegrable_ofReal (intervalIntegrable_mul_cos hf n))
      ((intervalIntegrable_ofReal (intervalIntegrable_mul_sin hf n)).const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, realFourierCosCoeff_def, realFourierSinCoeff_def]
  push_cast; ring

/-- The `n`-th cosine coefficient equals twice the real part of `fourierCoeffOn`. -/
theorem realFourierCosCoeff_eq_two_mul_re_fourierCoeffOn {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (n : ℕ) :
    realFourierCosCoeff T f n =
      2 * (AddCircle.fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (n : ℤ)).re := by
  rw [fourierCoeffOn_ofReal_natCast hT hf n]; simp; ring

/-- The `n`-th sine coefficient equals minus twice the imaginary part of `fourierCoeffOn`. -/
theorem realFourierSinCoeff_eq_neg_two_mul_im_fourierCoeffOn {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (n : ℕ) :
    realFourierSinCoeff T f n =
      -2 * (AddCircle.fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (n : ℤ)).im := by
  rw [fourierCoeffOn_ofReal_natCast hT hf n]; simp; ring

/-- Complexified real Fourier partial sum equals the symmetric complex Fourier partial sum. -/
theorem ofReal_realFourierPartialSum {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (N : ℕ) (t : ℝ) :
    (realFourierPartialSum T f N t : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        AddCircle.fourierCoeffOn hT (fun s ↦ (f s : ℂ)) k * AddCircle.fourier k (t : AddCircle T)
          := by
  induction N with
  | zero =>
    have h0 := fourierCoeffOn_ofReal_natCast hT hf 0
    simp only [Nat.cast_zero, realFourierSinCoeff_zero, Complex.ofReal_zero, mul_zero,
      sub_zero] at h0
    simp [realFourierPartialSum_zero, h0]
  | succ N ih =>
    rw [show Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ)
          (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← ih,
      show realFourierPartialSum T f (N + 1) t = realFourierPartialSum T f N t +
          (realFourierCosCoeff T f (N + 1) * Real.cos (fourierFreq T (N + 1) * t) +
            realFourierSinCoeff T f (N + 1) * Real.sin (fourierFreq T (N + 1) * t)) by
        rw [realFourierPartialSum_def,
          show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), realFourierPartialSum_def]
        ring,
      fourierCoeffOn_ofReal_natCast hT hf (N + 1),
      fourierCoeffOn_ofReal_neg_natCast hT hf (N + 1),
      (fourier_coe_nat_parts T (N + 1) t).2, (fourier_coe_nat_parts T (N + 1) t).1]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination
      (realFourierSinCoeff T f (N + 1) : ℂ) * (Real.sin (fourierFreq T (N + 1) * t) : ℂ) *
        Complex.I_sq

/-- The real Fourier partial sum equals the real part of the symmetric complex Fourier sum. -/
theorem realFourierPartialSum_eq_re_sum_fourierCoeffOn {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (N : ℕ) (t : ℝ) :
    realFourierPartialSum T f N t =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        AddCircle.fourierCoeffOn hT (fun s ↦
          (f s : ℂ)) k * AddCircle.fourier k (t : AddCircle T)).re := by
  rw [← ofReal_realFourierPartialSum hT hf N t, Complex.ofReal_re]

lemma norm_sq_fourierCoeffOn_ofReal {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (n : ℕ) :
    ‖AddCircle.fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (n : ℤ)‖ ^ 2 =
      (realFourierCosCoeff T f n ^ 2 + realFourierSinCoeff T f n ^ 2) / 4 ∧
    ‖AddCircle.fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (-(n : ℤ))‖ ^ 2 =
      (realFourierCosCoeff T f n ^ 2 + realFourierSinCoeff T f n ^ 2) / 4 := by
  rw [fourierCoeffOn_ofReal_natCast hT hf n, fourierCoeffOn_ofReal_neg_natCast hT hf n]
  constructor <;>
  · rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma fourierCoeffOn_sub_realFourierPartialSum {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (N : ℕ) (k : ℤ) :
    AddCircle.fourierCoeffOn hT (fun t ↦ ((f t - realFourierPartialSum T f N t : ℝ) : ℂ)) k =
      if k.natAbs ≤ N then 0 else AddCircle.fourierCoeffOn hT (fun t ↦ (f t : ℂ)) k := by
  set c : ℤ → ℂ := AddCircle.fourierCoeffOn hT (fun s ↦ (f s : ℂ))
  have hterm_int (m : ℤ) : IntervalIntegrable
      (fun t : ℝ ↦ c m * AddCircle.fourier m (t : AddCircle T)) volume 0 T :=
    (((AddCircle.fourier m).continuous.comp
      (AddCircle.continuous_mk' T)).intervalIntegrable 0 T).const_mul _
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        c m * AddCircle.fourier m (t : AddCircle T)) volume 0 T :=
    (IntervalIntegrable.sum (Finset.Icc (-(N : ℤ)) N) fun m _ ↦ hterm_int m).congr fun _ _ ↦ by simp
  rw [show (fun t : ℝ ↦ ((f t - realFourierPartialSum T f N t : ℝ) : ℂ)) =
      fun t ↦ (f t : ℂ) -
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, c m * AddCircle.fourier m (t : AddCircle T) by
      ext t; rw [Complex.ofReal_sub, ofReal_realFourierPartialSum hT hf N t],
    TauCeti.fourierCoeffOn_sub hT (intervalIntegrable_ofReal hf) hsum_int]
  have hsum_coeff : AddCircle.fourierCoeffOn hT
      (fun t : ℝ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N, c m * AddCircle.fourier m (t : AddCircle T)) k =
      if k ∈ Finset.Icc (-(N : ℤ)) N then c k else 0 := by
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
    simp_rw [Finset.smul_sum]
    rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hterm_int m).fourier_smul T (-k),
      Finset.smul_sum]
    have hterm (m : ℤ) : (1 / T) • ∫ x in (0 : ℝ)..T, AddCircle.fourier (-k) (x : AddCircle T) •
          (c m * AddCircle.fourier m (x : AddCircle T)) =
        c m * (Pi.single m (1 : ℂ) : ℤ → ℂ) k := by
      have h1 : (1 / T) • ∫ x in (0 : ℝ)..T, AddCircle.fourier (-k) (x : AddCircle T) •
            (c m * AddCircle.fourier m (x : AddCircle T)) =
          AddCircle.fourierCoeffOn hT (fun x ↦ c m * AddCircle.fourier m (x : AddCircle T)) k := by
        rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
      have h2 := TauCeti.fourierCoeffOn_fourier hT m k; rw [sub_zero] at h2
      rw [h1, AddCircle.fourierCoeffOn_const_mul, h2]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [hsum_coeff]
  have hmem : k ∈ Finset.Icc (-(N : ℤ)) N ↔ k.natAbs ≤ N := by simp only [Finset.mem_Icc]; omega
  by_cases hk : k.natAbs ≤ N
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (hmem.mpr hk)).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hk).elim, sub_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk (hmem.mp h)).elim,
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim, sub_zero]

/-- Exact `L^2` tail error identity for the real Fourier partial sum via Parseval's theorem. -/
theorem hasSum_l2_error_realFourierPartialSum {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) (N : ℕ) :
    HasSum
      (fun n : ℕ ↦ if n ≤ N then 0
        else (T / 2) * (realFourierCosCoeff T f n ^ 2 + realFourierSinCoeff T f n ^ 2))
      (∫ t in (0 : ℝ)..T, (f t - realFourierPartialSum T f N t) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  have hf_int : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hf.integrable one_le_two)
  have hSN_mem : MemLp (realFourierPartialSum T f N) 2 (volume.restrict (Ioc 0 T)) :=
    ((continuous_realFourierPartialSum T f N).continuousOn.memLp_top_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).mono_exponent le_top
  have hdiff_mem : MemLp (fun t : ℝ ↦ ((f t - realFourierPartialSum T f N t : ℝ) : ℂ)) 2
      (volume.restrict (Ioc 0 T)) := Complex.ofRealCLM.comp_memLp' (hf.sub hSN_mem)
  have hparseval := (AddCircle.hasSum_sq_fourierCoeffOn hT hdiff_mem).mul_left T
  rw [sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul,
    show (fun t : ℝ ↦ ‖((f t - realFourierPartialSum T f N t : ℝ) : ℂ)‖ ^ 2) =
      fun t ↦ (f t - realFourierPartialSum T f N t) ^ 2 by
      ext t; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]] at hparseval
  have hnat := hparseval.nat_add_neg
  have hzero : T *
      ‖AddCircle.fourierCoeffOn hT (fun t ↦
        ((f t - realFourierPartialSum T f N t : ℝ) : ℂ)) 0‖ ^ 2 =
        0 := by
    rw [fourierCoeffOn_sub_realFourierPartialSum hT hf_int N 0]; simp
  rw [hzero, add_zero] at hnat
  refine hnat.congr_fun fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp only [Nat.zero_le, ↓reduceIte, Nat.cast_zero, neg_zero, hzero, add_zero]
  · rw [fourierCoeffOn_sub_realFourierPartialSum hT hf_int N (n : ℤ),
      fourierCoeffOn_sub_realFourierPartialSum hT hf_int N (-(n : ℤ))]
    simp only [Int.natAbs_natCast, Int.natAbs_neg]
    split_ifs with hle
    · simp
    · obtain ⟨h1, h2⟩ := norm_sq_fourierCoeffOn_ofReal hT hf_int n; rw [h1, h2]; ring

/-! ### 3. Term-by-Term Differentiation, IBP, and Failure of Uniform Convergence -/

/-- Exact term-by-term derivative of `FourierSeries.realFourierPartialSum`. -/
theorem hasDerivAt_realFourierPartialSum (T : ℝ) (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (realFourierPartialSum T f N)
      (∑ n ∈ Finset.Icc 1 N,
        fourierFreq T n *
          (-realFourierCosCoeff T f n * Real.sin (fourierFreq T n * t) +
            realFourierSinCoeff T f n * Real.cos (fourierFreq T n * t))) t := by
  refine (HasDerivAt.fun_sum fun n _ ↦ ?_).const_add (realFourierCosCoeff T f 0 / 2)
  have hlin : HasDerivAt (fun u ↦ fourierFreq T n * u) (fourierFreq T n) t := by
    simpa using (hasDerivAt_id t).const_mul (fourierFreq T n)
  exact ((((Real.hasDerivAt_cos _).comp t hlin).const_mul (realFourierCosCoeff T f n)).add
    (((Real.hasDerivAt_sin _).comp t hlin).const_mul
      (realFourierSinCoeff T f n))).congr_deriv (by ring)

/-- Formula for `deriv (realFourierPartialSum T f N) t`. -/
theorem deriv_realFourierPartialSum (T : ℝ) (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    deriv (realFourierPartialSum T f N) t =
      ∑ n ∈ Finset.Icc 1 N,
        fourierFreq T n *
          (-realFourierCosCoeff T f n * Real.sin (fourierFreq T n * t) +
            realFourierSinCoeff T f n * Real.cos (fourierFreq T n * t)) :=
  (hasDerivAt_realFourierPartialSum T f N t).deriv

/-- Integration by parts for the cosine Fourier coefficients of a derivative `f'`. -/
theorem realFourierCosCoeff_hasDerivAt {T : ℝ} (hT : 0 < T) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hf' : IntervalIntegrable f' volume 0 T) (n : ℕ) :
    realFourierCosCoeff T f' n =
      (2 / T) * (f T - f 0) + fourierFreq T n * realFourierSinCoeff T f n := by
  have hcos_d : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun u ↦ Real.cos (fourierFreq T n * u))
        (-Real.sin (fourierFreq T n * t) * fourierFreq T n) t := fun t _ ↦
    (Real.hasDerivAt_cos _).comp t (by simpa using (hasDerivAt_id t).const_mul (fourierFreq T n))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hf t (by rwa [uIcc_of_le hT.le] at ht)) hcos_d
    hf' (Continuous.intervalIntegrable (by fun_prop) 0 T)
  rw [show Real.cos (fourierFreq T n * T) = 1 by
      rw [fourierFreq_def, div_mul_cancel₀ _ hT.ne',
        show 2 * Real.pi * (n : ℝ) = 0 + (n : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero],
    mul_one, mul_zero, Real.cos_zero, mul_one,
    show (∫ t in (0 : ℝ)..T, f t * (-Real.sin (fourierFreq T n * t) * fourierFreq T n)) =
      -fourierFreq T n * ∫ t in (0 : ℝ)..T, f t * Real.sin (fourierFreq T n * t) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hibp
  rw [realFourierCosCoeff_def, realFourierSinCoeff_def,
    show (∫ t in (0 : ℝ)..T, f' t * Real.cos (fourierFreq T n * t)) =
      (f T - f 0) + fourierFreq T n * ∫ t in (0 : ℝ)..T, f t * Real.sin (fourierFreq T n * t) by
      linarith]; ring

/-- Integration by parts for the sine Fourier coefficients of a derivative `f'`. -/
theorem realFourierSinCoeff_hasDerivAt {T : ℝ} (hT : 0 < T) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hf' : IntervalIntegrable f' volume 0 T) (n : ℕ) :
    realFourierSinCoeff T f' n = -fourierFreq T n * realFourierCosCoeff T f n := by
  have hsin_d : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun u ↦ Real.sin (fourierFreq T n * u))
        (Real.cos (fourierFreq T n * t) * fourierFreq T n) t := fun t _ ↦
    (Real.hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id t).const_mul (fourierFreq T n))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hf t (by rwa [uIcc_of_le hT.le] at ht)) hsin_d
    hf' (Continuous.intervalIntegrable (by fun_prop) 0 T)
  rw [show Real.sin (fourierFreq T n * T) = 0 by
      rw [fourierFreq_def, div_mul_cancel₀ _ hT.ne',
        show 2 * Real.pi * (n : ℝ) = 0 + (n : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero],
    mul_zero, mul_zero, Real.sin_zero, mul_zero, sub_self,
    show (∫ t in (0 : ℝ)..T, f t * (Real.cos (fourierFreq T n * t) * fourierFreq T n)) =
      fourierFreq T n * ∫ t in (0 : ℝ)..T, f t * Real.cos (fourierFreq T n * t) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hibp
  rw [realFourierSinCoeff_def, realFourierCosCoeff_def,
    show (∫ t in (0 : ℝ)..T, f' t * Real.sin (fourierFreq T n * t)) =
      -fourierFreq T n * ∫ t in (0 : ℝ)..T, f t * Real.cos (fourierFreq T n * t) by linarith]; ring

/-- Cosine Fourier coefficient of `deriv f` on `[0, T]`. -/
theorem realFourierCosCoeff_deriv {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (deriv f t) t)
    (hf' : IntervalIntegrable (deriv f) volume 0 T) (n : ℕ) :
    realFourierCosCoeff T (deriv f) n =
      (2 / T) * (f T - f 0) + fourierFreq T n * realFourierSinCoeff T f n :=
  realFourierCosCoeff_hasDerivAt hT hf hf' n

/-- Sine Fourier coefficient of `deriv f` on `[0, T]`. -/
theorem realFourierSinCoeff_deriv {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (deriv f t) t)
    (hf' : IntervalIntegrable (deriv f) volume 0 T) (n : ℕ) :
    realFourierSinCoeff T (deriv f) n = -fourierFreq T n * realFourierCosCoeff T f n :=
  realFourierSinCoeff_hasDerivAt hT hf hf' n

/-- **Commutation of differentiation and Fourier truncation**: if `f` has an integrable derivative
on `[0, T]` and `f T = f 0`, then `(S_N[f])' = S_N[f']`. -/
theorem deriv_realFourierPartialSum_eq_of_endpoint_eq {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (deriv f t) t)
    (hf' : IntervalIntegrable (deriv f) volume 0 T) (hper : f T = f 0) (N : ℕ) (t : ℝ) :
    deriv (realFourierPartialSum T f N) t = realFourierPartialSum T (deriv f) N t := by
  rw [deriv_realFourierPartialSum, realFourierPartialSum_def,
    realFourierCosCoeff_deriv hT hf hf' 0, hper, sub_self, mul_zero, fourierFreq_zero,
    zero_mul, add_zero, zero_div, zero_add]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [realFourierCosCoeff_deriv hT hf hf' n, realFourierSinCoeff_deriv hT hf hf' n,
    hper, sub_self, mul_zero, zero_add]; ring

/-- Lower bound on the endpoint approximation error of any truncated Fourier partial sum. -/
theorem half_abs_endpoint_sub_le_max_error {T : ℝ} (hT : T ≠ 0) (f : ℝ → ℝ) (N : ℕ) :
    |f T - f 0| / 2 ≤
      max |f T - realFourierPartialSum T f N T| |f 0 - realFourierPartialSum T f N 0| := by
  have htri : |f T - f 0| ≤
      |f T - realFourierPartialSum T f N T| + |f 0 - realFourierPartialSum T f N 0| := by
    simpa [realFourierPartialSum_endpoint_eq hT f N, sub_sub_sub_cancel_right] using
      abs_sub (f T - realFourierPartialSum T f N T) (f 0 - realFourierPartialSum T f N 0)
  linarith [le_max_left |f T - realFourierPartialSum T f N T|
    |f 0 - realFourierPartialSum T f N 0|,
    le_max_right |f T - realFourierPartialSum T f N T| |f 0 - realFourierPartialSum T f N 0|]

/-- **Failure of uniform convergence under endpoint mismatch**: if `0 < T` and `f T ≠ f 0`, then
`S_N[f]` cannot converge uniformly to `f` on `[0, T]`. -/
theorem not_tendstoUniformlyOn_realFourierPartialSum_of_endpoint_ne {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hne : f T ≠ f 0) :
    ¬ TendstoUniformlyOn (realFourierPartialSum T f) f atTop (Icc 0 T) := by
  intro hunif; rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := (hunif (|f T - f 0| / 2)
    (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos)).exists
  exact not_lt_of_ge (half_abs_endpoint_sub_le_max_error hT.ne' f N)
    (max_lt (by simpa [Real.dist_eq] using hN T ⟨hT.le, le_rfl⟩)
      (by simpa [Real.dist_eq] using hN 0 ⟨le_rfl, hT.le⟩))

/-! ### 4. Pointwise Convergence on `(0, T)` via Dirichlet Kernel and Riemann--Lebesgue -/

private lemma sin_mul_realDirichlet (N : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) * (1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ)) =
      Real.sin ((2 * (N : ℝ) + 1) * (θ / 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show Real.sin (θ / 2) * (1 + 2 * (Real.cos (((N + 1 : ℕ) : ℝ) * θ) +
          ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ))) =
        Real.sin (θ / 2) * (1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ)) +
          2 * Real.sin (θ / 2) * Real.cos (((N + 1 : ℕ) : ℝ) * θ) by ring,
      ih, show (2 * ((N + 1 : ℕ) : ℝ) + 1) * (θ / 2) =
        ((N + 1 : ℕ) : ℝ) * θ + θ / 2 by push_cast; ring,
      show (2 * (N : ℝ) + 1) * (θ / 2) = ((N + 1 : ℕ) : ℝ) * θ - θ / 2 by push_cast; ring,
      Real.sin_add, Real.sin_sub]; ring

private lemma realFourierPartialSum_sub_eq_dirichlet_integral {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (N : ℕ) (t : ℝ) :
    realFourierPartialSum T f N t - f t =
      (1 / T) * ∫ s in (0 : ℝ)..T,
        (f s - f t) * (1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (fourierFreq T n * (s - t))) := by
  have hcos2_int (n : ℕ) : IntervalIntegrable
      (fun s : ℝ ↦ f s * (2 * Real.cos (fourierFreq T n * (s - t)))) volume 0 T :=
    hf.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hkernel : realFourierPartialSum T f N t =
      (1 / T) * ∫ s in (0 : ℝ)..T,
        f s * (1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (fourierFreq T n * (s - t))) := by
    rw [realFourierPartialSum_def, realFourierCosCoeff_zero_index,
      Finset.sum_congr rfl fun n (_ : n ∈ Finset.Icc 1 N) ↦ show
        realFourierCosCoeff T f n * Real.cos (fourierFreq T n * t) +
          realFourierSinCoeff T f n * Real.sin (fourierFreq T n * t) =
        (1 / T) * ∫ s in (0 : ℝ)..T, f s * (2 * Real.cos (fourierFreq T n * (s - t))) from by
        rw [show (∫ s in (0 : ℝ)..T, f s * (2 * Real.cos (fourierFreq T n * (s - t)))) =
            2 * ∫ s in (0 : ℝ)..T,
              (f s * Real.cos (fourierFreq T n * s) * Real.cos (fourierFreq T n * t) +
                f s * Real.sin (fourierFreq T n * s) * Real.sin (fourierFreq T n * t)) by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun _ _ ↦ by rw [mul_sub, Real.cos_sub]; ring,
          intervalIntegral.integral_add ((intervalIntegrable_mul_cos hf n).mul_const _)
            ((intervalIntegrable_mul_sin hf n).mul_const _),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
          realFourierCosCoeff_def, realFourierSinCoeff_def]; ring,
      ← Finset.mul_sum,
      show (2 / T) * (∫ s in (0 : ℝ)..T, f s) / 2 = (1 / T) * ∫ s in (0 : ℝ)..T, f s * 1 by
        simp only [mul_one]; ring,
      ← mul_add, ← intervalIntegral.integral_finsetSum fun n _ ↦ hcos2_int n,
      ← intervalIntegral.integral_add (hf.mul_continuousOn continuousOn_const)
        ((IntervalIntegrable.sum (Finset.Icc 1 N) fun n _ ↦ hcos2_int n).congr fun _ _ ↦ by simp)]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  have hcos_int (n : ℕ) : IntervalIntegrable
      (fun s : ℝ ↦ Real.cos (fourierFreq T n * (s - t))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hmass : (1 / T) * ∫ s in (0 : ℝ)..T,
      f t * (1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (fourierFreq T n * (s - t))) = f t := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const ((Continuous.intervalIntegrable (by fun_prop) 0 T).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun n _ ↦ hcos_int n,
      Finset.sum_eq_zero fun n hn ↦ by
        have hω : fourierFreq T n ≠ 0 :=
          fourierFreq_ne_zero hT.ne' (by have := (Finset.mem_Icc.mp hn).1; omega)
        have hsin_d : ∀ s ∈ uIcc (0 : ℝ) T,
            HasDerivAt (fun u : ℝ ↦ Real.sin (fourierFreq T n * (u - t)) / fourierFreq T n)
              (Real.cos (fourierFreq T n * (s - t))) s := fun s _ ↦
          (((Real.hasDerivAt_sin _).comp s (by
            simpa using ((hasDerivAt_id s).sub_const t).const_mul (fourierFreq T n))).div_const
            (fourierFreq T n)).congr_deriv (by field_simp [hω])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsin_d (hcos_int n),
          show fourierFreq T n * (T - t) = fourierFreq T n * (0 - t) + (n : ℕ) * (2 * Real.pi) by
            rw [fourierFreq_def]; field_simp [hT.ne']; ring,
          Real.sin_add_nat_mul_two_pi, sub_self],
      mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    field_simp [hT.ne']
  rw [hkernel]; conv_lhs => rhs; rw [← hmass]
  rw [← mul_sub, ← intervalIntegral.integral_sub
    (hf.mul_continuousOn (Continuous.continuousOn (by fun_prop)))
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- **Interior pointwise convergence (`q = 0`)**: if `f` is continuous on `[0, T]` and
differentiable at an interior point `t ∈ (0, T)`, then `S_N[f](t) → f(t)` as `N → ∞`. -/
theorem tendsto_realFourierPartialSum_of_hasDerivAt {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) {t f' : ℝ} (ht : t ∈ Ioo 0 T) (hft : HasDerivAt f f' t) :
    Tendsto (fun N : ℕ ↦ realFourierPartialSum T f N t) atTop (nhds (f t)) := by
  have hf_int : IntervalIntegrable f volume 0 T := hf.intervalIntegrable_of_Icc hT.le
  let g : ℝ → ℝ := fun s ↦
    if s = t then (T / Real.pi) * f' else (f s - f t) / Real.sin (Real.pi * (s - t) / T)
  have hsin_ne : ∀ s ∈ Icc 0 T, s ≠ t → Real.sin (Real.pi * (s - t) / T) ≠ 0 := fun s hs hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : -Real.pi < Real.pi * (s - t) / T := by
        rw [lt_div_iff₀ hT]; nlinarith [Real.pi_pos, hs.1, ht.2]
      have h2 : Real.pi * (s - t) / T < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hlt)) hT
      have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h2) (by linarith)
      rw [Real.sin_neg] at hpos; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (sub_pos.mpr hgt)) hT)
        (by rw [div_lt_iff₀ hT]; nlinarith [Real.pi_pos, hs.2, ht.1])).ne'
  have hg_cont : ContinuousOn g (Icc 0 T) := fun s hs ↦ by
    by_cases hst : s = t
    · subst hst
      have h1 : Tendsto (fun u : ℝ ↦ (f u - f s) / (u - s)) (nhdsWithin s {s}ᶜ) (nhds f') :=
        (hasDerivAt_iff_tendsto_slope.mp hft).congr fun _ ↦ by rw [slope_def_field]
      have hsin_d : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * (u - s) / T)) (Real.pi / T) s :=
        ((Real.hasDerivAt_sin _).comp s (by
          simpa using (((hasDerivAt_id s).sub_const s).const_mul Real.pi).div_const T)).congr_deriv
          (by rw [sub_self, mul_zero, zero_div, Real.cos_zero, one_mul])
      have h2 : Tendsto (fun u : ℝ ↦ Real.sin (Real.pi * (u - s) / T) / (u - s))
          (nhdsWithin s {s}ᶜ) (nhds (Real.pi / T)) :=
        (hasDerivAt_iff_tendsto_slope.mp hsin_d).congr fun _ ↦ by
          rw [slope_def_field, sub_self, mul_zero, zero_div, Real.sin_zero, sub_zero]
      have hdiv : Tendsto
          (fun u : ℝ ↦ ((f u - f s) / (u - s)) / (Real.sin (Real.pi * (u - s) / T) / (u - s)))
          (nhdsWithin s {s}ᶜ) (nhds (f' / (Real.pi / T))) := h1.div h2 (by positivity)
      rw [show f' / (Real.pi / T) = g s by simp only [g, ↓reduceIte]; field_simp [Real.pi_ne_zero]]
        at hdiv
      refine (continuousAt_iff_punctured_nhds.mpr (hdiv.congr' ?_)).continuousWithinAt
      filter_upwards [self_mem_nhdsWithin] with u (hne : u ≠ s)
      simp only [g, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; field_simp [sub_ne_zero.mpr hne]
    · have hq : ContinuousWithinAt
          (fun u : ℝ ↦ (f u - f t) / Real.sin (Real.pi * (u - t) / T)) (Icc 0 T) s :=
        ((hf s hs).sub continuousWithinAt_const).div
          (Continuous.continuousWithinAt (by fun_prop)) (hsin_ne s hs hst)
      refine hq.congr_of_eventuallyEq ?_ (by simp [g, hst])
      filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hst)] with u hu
      exact ite_eq_right_iff.mpr fun h ↦ (hu h).elim
  have hg_int : Integrable (Set.indicator (Ioc 0 T) (fun s : ℝ ↦ (g s : ℂ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((Complex.continuous_ofReal.comp_continuousOn hg_cont).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
  have hrl := Real.zero_at_infty_fourier (Set.indicator (Ioc 0 T) (fun s : ℝ ↦ (g s : ℂ)))
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hrl
  have hfreq_pos : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1) / (2 * T)) atTop atTop :=
    Tendsto.atTop_div_const (by positivity)
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  have hfreq_neg : Tendsto (fun N : ℕ ↦ -(2 * (N : ℝ) + 1) / (2 * T)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hfreq_pos).congr fun _ ↦ by dsimp [Function.comp]; ring
  have hsub_eq (N : ℕ) :
      ((realFourierPartialSum T f N t - f t : ℝ) : ℂ) =
        (1 / (2 * (T : ℂ) * Complex.I)) *
          (Complex.exp (((-(2 * (N : ℝ) + 1) * Real.pi * t / T : ℝ) : ℂ) * Complex.I) *
              𝓕 (Set.indicator (Ioc 0 T) (fun s : ℝ ↦ (g s : ℂ))) (-(2 * (N : ℝ) + 1) / (2 * T)) -
            Complex.exp ((((2 * (N : ℝ) + 1) * Real.pi * t / T : ℝ) : ℂ) * Complex.I) *
              𝓕 (Set.indicator (Ioc 0 T) (fun s : ℝ ↦ (g s : ℂ)))
                ((2 * (N : ℝ) + 1) / (2 * T))) := by
    rw [realFourierPartialSum_sub_eq_dirichlet_integral hT hf_int N t,
      intervalIntegral.integral_congr fun s hs ↦ show
        (f s - f t) * (1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (fourierFreq T n * (s - t))) =
        g s * Real.sin ((2 * (N : ℝ) + 1) * (Real.pi * (s - t) / T)) from by
        rw [uIcc_of_le hT.le] at hs
        by_cases hst : s = t
        · subst hst; simp
        · have htrig := sin_mul_realDirichlet N (2 * Real.pi * (s - t) / T)
          simp_rw [show 2 * Real.pi * (s - t) / T / 2 = Real.pi * (s - t) / T by ring,
            show ∀ n : ℕ, (n : ℝ) * (2 * Real.pi * (s - t) / T) = fourierFreq T n * (s - t) from
              fun n ↦ by rw [fourierFreq_def]; ring] at htrig
          rw [show g s = (f s - f t) / Real.sin (Real.pi * (s - t) / T) from
            ite_eq_right_iff.mpr fun h ↦ (hst h).elim, ← htrig, div_mul_eq_mul_div,
            mul_left_comm, mul_div_cancel_left₀ _ (hsin_ne s hs hst)],
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      ← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hT.le,
      (MeasureTheory.integral_indicator measurableSet_Ioc (f := fun u : ℝ ↦
        ((g u * Real.sin ((2 * (N : ℝ) + 1) * (Real.pi * (u - t) / T)) : ℝ) : ℂ))).symm,
      ← MeasureTheory.integral_const_mul,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    have hint_exp (w φ : ℝ) : Integrable (fun s : ℝ ↦
        Complex.exp ((φ : ℂ) * Complex.I) *
          (Complex.exp (((-2 * Real.pi * s * w : ℝ) : ℂ) * Complex.I) *
            Set.indicator (Ioc 0 T) (fun u : ℝ ↦ (g u : ℂ)) s)) volume :=
      hg_int.norm.mono' (((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_int.1).const_mul _)
        <| by filter_upwards with s; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
    rw [← integral_sub (hint_exp _ _) (hint_exp _ _), ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioc (0 : ℝ) T
    · simp only [indicator_of_mem hs]
      set θ : ℝ := (2 * (N : ℝ) + 1) * (Real.pi * (s - t) / T)
      have he1 : Complex.exp (((-(2 * (N : ℝ) + 1) * Real.pi * t / T : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-2 * Real.pi * s * (-(2 * (N : ℝ) + 1) / (2 * T)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; field_simp [hT.ne']; ring
      have he2 : Complex.exp ((((2 * (N : ℝ) + 1) * Real.pi * t / T : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-2 * Real.pi * s * ((2 * (N : ℝ) + 1) / (2 * T)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; field_simp [hT.ne']; ring
      rw [← mul_assoc, ← mul_assoc, he1, he2, ← sub_mul, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      push_cast; field_simp [hTC, Complex.I_ne_zero]; ring
    · simp [indicator_of_notMem hs]
  have hnorm0 : Tendsto (fun N : ℕ ↦ ‖((realFourierPartialSum T f N t - f t : ℝ) : ℂ)‖)
      atTop (nhds 0) := by
    have hsum := (((hrl.1.comp hfreq_neg).norm.add (hrl.2.comp hfreq_pos).norm).const_mul
      (1 / (2 * T)))
    simp only [norm_zero, add_zero, mul_zero] at hsum
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hsum
    rw [hsub_eq N, norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq <| by
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        one_mul, one_mul]; rfl) (by positivity)
  have hsub0 : Tendsto (fun N : ℕ ↦ realFourierPartialSum T f N t - f t) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm0.congr fun _ ↦ by rw [Complex.norm_real])
  have hadd := hsub0.add (tendsto_const_nhds (x := f t))
  rw [zero_add] at hadd
  exact hadd.congr fun _ ↦ sub_add_cancel _ _

/-- Interior pointwise convergence specialization for `ContDiff ℝ 1 f`. -/
theorem tendsto_realFourierPartialSum_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Tendsto (fun N : ℕ ↦ realFourierPartialSum T f N t) atTop (nhds (f t)) :=
  tendsto_realFourierPartialSum_of_hasDerivAt hT hf.continuous.continuousOn ht
    (hf.differentiable one_ne_zero t).hasDerivAt

end FourierSeries

end
end

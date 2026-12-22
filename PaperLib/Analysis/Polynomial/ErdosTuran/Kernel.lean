module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Parseval Box-Kernel Identity and Periodic Tent Majorant

This module develops the Fourier-analytic kernels used in Soundararajan's proof of the
Erdős–Turán angular discrepancy inequality:
1. `Real.hasSum_sq_sinc_half_mul`: the exact Parseval identity
   $\sum_{k=1}^{\infty} \left(\frac{\sin(k\delta/2)}{k\delta/2}\right)^2 =
   \frac{\pi}{\delta} - \frac{1}{2}$
   for $0 < \delta \le 2\pi$.
2. `Real.tentBase` and `Real.periodicTentCMap`: the unit-integral continuous $2\pi$-periodic tent
   kernel $\max(\delta^{-1} - |t| / \delta^2, 0)$ supported on $[-\delta, \delta]$ modulo $2\pi$,
   with explicit nonnegative sinc-squared Fourier coefficients.
3. `Real.periodicTentMajorant`: the interval convolution majorant
   $W(a, b, \delta, \theta) = \int_a^b K_\delta(\theta - u)\,\mathrm{d}u$, satisfying $W \ge 0$,
   $W(\theta) \ge 1$ for $\theta \in [a + \delta, b - \delta]$, $2\pi$-periodicity, and a
   pointwise convergent Fourier series.

## Main declarations

- `Real.intervalIntegral_exp_neg_int_mul`: interval integral of $e^{-i n u}$.
- `Real.hasSum_sq_sinc_half_mul`: Parseval box-kernel identity for squared sinc sums.
- `Real.tentBase`, `Real.tentBase_def`, `Real.tentBase_nonneg`, `Real.tentBase_zero`,
  `Real.tentBase_eq_zero_of_le_abs`, `Real.tentBase_continuous`, `Real.tentBase_integral`.
- `Real.periodicTentCMap`, `Real.periodicTentCMap_def`, `Real.periodicTentCMap_nonneg`,
  `Real.periodicTentCMap_coe_of_mem_Icc`, `Real.fourierCoeff_periodicTentCMap_zero`,
  `Real.fourierCoeff_periodicTentCMap_ne_zero`, `Real.summable_fourierCoeff_periodicTentCMap`.
- `Real.periodicTentMajorant`, `Real.periodicTentMajorant_def`,
  `Real.periodicTentMajorant_nonneg`, `Real.one_le_periodicTentMajorant`,
  `Real.periodic_periodicTentMajorant`, `Real.hasSum_periodicTentMajorant_fourier`.

## References

* Tamás Erdélyi, *On the oscillations of the modulus of Rudin-Shapiro polynomials around the
  middle of their ranges*, arXiv:2210.04385 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Real
open MeasureTheory Filter Topology

namespace Real

local instance instFactTwoPiPosErdosTuranKernel : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- Exact interval integral of `fun x ↦ Complex.exp (-(n : ℂ) * x * Complex.I)` for `n ≠ 0`. -/
theorem intervalIntegral_exp_neg_int_mul {a b : ℝ} {n : ℤ} (hn : n ≠ 0) :
    ∫ x in a..b, Complex.exp (-(n : ℂ) * x * Complex.I) =
      (Complex.exp (-(n : ℂ) * b * Complex.I) - Complex.exp (-(n : ℂ) * a * Complex.I)) /
        (-(n : ℂ) * Complex.I) := by
  have hne : -(n : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hn)) Complex.I_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (-(n : ℂ) * t * Complex.I) / (-(n : ℂ) * Complex.I))
        (Complex.exp (-(n : ℂ) * x * Complex.I)) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(n : ℂ) * (t : ℂ) * Complex.I)
        (-(n : ℂ) * Complex.I) x := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(n : ℂ) * Complex.I)
    convert (hd1.cexp).div_const (-(n : ℂ) * Complex.I) using 1
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b), sub_div]

private lemma fourier_two_pi_coe_eq (n : ℤ) (x : ℝ) :
    AddCircle.fourier (T := 2 * Real.pi) n (x : AddCircle (2 * Real.pi)) =
      Complex.exp ((n : ℂ) * x * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [h2pi]

private lemma box_fourierCoeffOn_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2 * Real.pi) :
    AddCircle.fourierCoeffOn (show -Real.pi < Real.pi by linarith [Real.pi_pos])
        (Set.indicator (Set.Ioc (-δ / 2) (δ / 2)) (fun _ ↦ (δ⁻¹ : ℂ))) 0 =
      ((2 * Real.pi)⁻¹ : ℂ) := by
  have hsub : Set.Ioc (-δ / 2) (δ / 2) ⊆ Set.Ioc (-Real.pi) Real.pi :=
    Set.Ioc_subset_Ioc (by linarith) (by linarith)
  rw [AddCircle.fourierCoeffOn_eq_integral, neg_zero, sub_neg_eq_add, ← two_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hfun : (fun x : ℝ ↦ AddCircle.fourier (T := 2 * Real.pi) 0 (x : AddCircle (2 * Real.pi)) •
        Set.indicator (Set.Ioc (-δ / 2) (δ / 2)) (fun _ ↦ (δ⁻¹ : ℂ)) x) =
      Set.indicator (Set.Ioc (-δ / 2) (δ / 2)) (fun _ ↦ (δ⁻¹ : ℂ)) := by
    ext x; simp
  rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
    MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc,
    show δ / 2 - -δ / 2 = δ by ring, ENNReal.toReal_ofReal hδ0.le,
    Complex.real_smul, Complex.real_smul]
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  push_cast
  field_simp [hδc]

private lemma box_fourierCoeffOn_ne_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2 * Real.pi)
    {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourierCoeffOn (show -Real.pi < Real.pi by linarith [Real.pi_pos])
        (Set.indicator (Set.Ioc (-δ / 2) (δ / 2)) (fun _ ↦ (δ⁻¹ : ℂ))) n =
      (((Real.sin ((n : ℝ) * δ / 2) / ((n : ℝ) * δ / 2)) / (2 * Real.pi) : ℝ) : ℂ) := by
  have hsub : Set.Ioc (-δ / 2) (δ / 2) ⊆ Set.Ioc (-Real.pi) Real.pi :=
    Set.Ioc_subset_Ioc (by linarith) (by linarith)
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_neg_eq_add, ← two_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hind : (fun x : ℝ ↦ AddCircle.fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
        Set.indicator (Set.Ioc (-δ / 2) (δ / 2)) (fun _ ↦ (δ⁻¹ : ℂ)) x) =
      Set.indicator (Set.Ioc (-δ / 2) (δ / 2))
        (fun x : ℝ ↦ Complex.exp (-(n : ℂ) * x * Complex.I) * (δ⁻¹ : ℂ)) := by
    ext x
    by_cases hx : x ∈ Set.Ioc (-δ / 2) (δ / 2)
    · rw [smul_eq_mul, Set.indicator_of_mem hx, Set.indicator_of_mem hx, fourier_two_pi_coe_eq]
      push_cast; rfl
    · simp [hx]
  rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
    ← intervalIntegral.integral_of_le (by linarith : -δ / 2 ≤ δ / 2),
    intervalIntegral.integral_mul_const, intervalIntegral_exp_neg_int_mul hn, Complex.real_smul]
  have hsin : Complex.exp (-(n : ℂ) * (δ / 2 : ℝ) * Complex.I) -
        Complex.exp (-(n : ℂ) * (-δ / 2 : ℝ) * Complex.I) =
      -2 * Complex.I * Complex.sin (((n : ℝ) * δ / 2 : ℝ)) := by
    rw [Complex.sin]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hnc : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [hsin, ← Complex.ofReal_sin]
  push_cast
  field_simp [hnc, hδc, h2pi, Complex.I_ne_zero]

/-- **Parseval box-kernel identity**: for every $\delta \in (0, 2\pi]$,
$\sum_{k=1}^\infty \left(\frac{\sin(k\delta/2)}{k\delta/2}\right)^2 =
\frac{\pi}{\delta} - \frac{1}{2}$. -/
theorem hasSum_sq_sinc_half_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ (Real.sin (((k + 1 : ℕ) : ℝ) * δ / 2) /
        (((k + 1 : ℕ) : ℝ) * δ / 2)) ^ 2)
      (Real.pi / δ - 1 / 2) := by
  let hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (-δ / 2) (δ / 2)) (fun _ ↦ (δ⁻¹ : ℂ))
  have hf_mem : MemLp f 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    have hc : MemLp (fun _ : ℝ ↦ (δ⁻¹ : ℂ)) 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      memLp_const _
    exact hc.indicator measurableSet_Ioc.nullMeasurableSet
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn hab hf_mem
  have hrhs : (Real.pi - -Real.pi)⁻¹ • ∫ x in (-Real.pi)..Real.pi, ‖f x‖ ^ 2 =
      (2 * Real.pi * δ)⁻¹ := by
    have hsub : Set.Ioc (-δ / 2) (δ / 2) ⊆ Set.Ioc (-Real.pi) Real.pi :=
      Set.Ioc_subset_Ioc (by linarith) (by linarith)
    rw [sub_neg_eq_add, ← two_mul, smul_eq_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hnorm : (fun x : ℝ ↦ ‖f x‖ ^ 2) =
        Set.indicator (Set.Ioc (-δ / 2) (δ / 2)) (fun _ ↦ δ⁻¹ ^ 2) := by
      ext x
      by_cases hx : x ∈ Set.Ioc (-δ / 2) (δ / 2)
      · simp [f, hx, abs_of_pos hδ0]
      · simp [f, hx]
    rw [hnorm, MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc,
      show δ / 2 - -δ / 2 = δ by ring, ENNReal.toReal_ofReal hδ0.le, smul_eq_mul]
    field_simp [Real.two_pi_pos.ne', hδ0.ne']
  rw [hrhs] at hparseval
  have hpair := hparseval.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hpair
  have hf0_norm : ‖AddCircle.fourierCoeffOn hab f 0‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 := by
    rw [box_fourierCoeffOn_zero hδ0 hδ2,
      show ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero] at hpair
  have hterm : (fun k : ℕ ↦ ‖AddCircle.fourierCoeffOn hab f ((k + 1 : ℕ) : ℤ)‖ ^ 2 +
        ‖AddCircle.fourierCoeffOn hab f (-((k + 1 : ℕ) : ℤ))‖ ^ 2) =
      fun k : ℕ ↦ (2 / (2 * Real.pi) ^ 2) *
        (Real.sin (((k + 1 : ℕ) : ℝ) * δ / 2) / (((k + 1 : ℕ) * δ / 2 : ℝ))) ^ 2 := by
    ext k
    have hk0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hkn0 : (-((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    rw [box_fourierCoeffOn_ne_zero hδ0 hδ2 hk0, box_fourierCoeffOn_ne_zero hδ0 hδ2 hkn0,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    push_cast
    have hodd : Real.sin (-(((k : ℝ) + 1) * δ / 2)) / (-(((k : ℝ) + 1) * δ / 2)) =
        Real.sin (((k : ℝ) + 1) * δ / 2) / (((k : ℝ) + 1) * δ / 2) := by
      rw [Real.sin_neg, neg_div_neg_eq]
    rw [show -((k : ℝ) + 1) * δ / 2 = -(((k : ℝ) + 1) * δ / 2) by ring, hodd]
    ring
  rw [hterm] at hpair
  have hmul := hpair.mul_left ((2 * Real.pi) ^ 2 / 2)
  convert hmul using 1
  · ext k
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi]
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hδne : δ ≠ 0 := hδ0.ne'
    rw [hf0_norm]
    field_simp [hpi, hδne]
    ring

/-- The unit-integral tent kernel $\max(\delta^{-1} - |t| / \delta^2, 0)$ supported on
$[-\delta, \delta]$. -/
@[expose]
def tentBase (δ t : ℝ) : ℝ := max (δ⁻¹ - |t| / δ ^ 2) 0

/-- Unfolding equation for `Real.tentBase`. -/
theorem tentBase_def (δ t : ℝ) : tentBase δ t = max (δ⁻¹ - |t| / δ ^ 2) 0 := rfl

/-- `Real.tentBase` is nonnegative everywhere. -/
theorem tentBase_nonneg (δ t : ℝ) : 0 ≤ tentBase δ t := le_max_right _ _

/-- `Real.tentBase` vanishes when `δ = 0`. -/
@[simp, grind =]
theorem tentBase_zero (t : ℝ) : tentBase 0 t = 0 := by simp [tentBase_def]

/-- Outside $(-\delta, \delta)$, `Real.tentBase` vanishes identically. -/
theorem tentBase_eq_zero_of_le_abs {δ t : ℝ} (hδ0 : 0 < δ) (ht : δ ≤ |t|) :
    tentBase δ t = 0 := by
  rw [tentBase_def, max_eq_right_iff]
  have hdiv : δ⁻¹ ≤ |t| / δ ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
    nlinarith
  linarith

/-- `Real.tentBase δ` is continuous on `ℝ`. -/
theorem tentBase_continuous {δ : ℝ} : Continuous (tentBase δ) := by
  rw [show tentBase δ = fun t ↦ max (δ⁻¹ - |t| / δ ^ 2) 0 from funext (tentBase_def δ)]
  fun_prop

private lemma tentBase_ge_zero_left {δ t : ℝ} (hδ0 : 0 < δ) (ht2 : t ≤ 0) (ht1 : -δ ≤ t) :
    0 ≤ δ⁻¹ - |t| / δ ^ 2 := by
  rw [abs_of_nonpos ht2, neg_div, sub_neg_eq_add, inv_eq_one_div]
  have hdiv : (-1 : ℝ) / δ ≤ t / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
    nlinarith
  linarith [show (-1 : ℝ) / δ = -(1 / δ) by ring]

private lemma tentBase_ge_zero_right {δ t : ℝ} (hδ0 : 0 < δ) (ht1 : 0 ≤ t) (ht2 : t ≤ δ) :
    0 ≤ δ⁻¹ - |t| / δ ^ 2 := by
  rw [abs_of_nonneg ht1, inv_eq_one_div, sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hδ0) hδ0]
  nlinarith

/-- The tent kernel `Real.tentBase δ` integrates to `1` over `[-δ, δ]`. -/
theorem tentBase_integral {δ : ℝ} (hδ0 : 0 < δ) : ∫ t in (-δ)..δ, tentBase δ t = 1 := by
  have hsplit : ∫ t in (-δ)..δ, tentBase δ t =
      (∫ t in (-δ)..(0 : ℝ), (δ⁻¹ + t / δ ^ 2)) + ∫ t in (0 : ℝ)..δ, (δ⁻¹ - t / δ ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable tentBase_continuous (-δ) 0)
      (Continuous.intervalIntegrable tentBase_continuous 0 δ)]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [tentBase_def, max_eq_left (tentBase_ge_zero_left hδ0 ht.2 ht.1), abs_of_nonpos ht.2,
        neg_div, sub_neg_eq_add]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hδ0.le] at ht
      rw [tentBase_def, max_eq_left (tentBase_ge_zero_right hδ0 ht.1 ht.2), abs_of_nonneg ht.1]
  have hint1 : ∫ t in (-δ)..(0 : ℝ), (δ⁻¹ + t / δ ^ 2) = (2 : ℝ)⁻¹ := by
    have hd : ∀ x ∈ Set.uIcc (-δ) 0,
        HasDerivAt (fun t : ℝ ↦ δ⁻¹ * t + t ^ 2 / (2 * δ ^ 2)) (δ⁻¹ + x / δ ^ 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ δ⁻¹ * t) (δ⁻¹ * 1) x := (hasDerivAt_id x).const_mul δ⁻¹
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * δ ^ 2))
          ((1 * x + x * 1) / (2 * δ ^ 2)) x := by
        rw [show (fun t : ℝ ↦ t ^ 2 / (2 * δ ^ 2)) = fun t : ℝ ↦ (t * t) / (2 * δ ^ 2) from
          funext fun t ↦ by rw [sq]]
        exact ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const (2 * δ ^ 2)
      convert h1.add h2 using 1
      field_simp [hδ0.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) (-δ) 0)]
    field_simp [hδ0.ne']; ring
  have hint2 : ∫ t in (0 : ℝ)..δ, (δ⁻¹ - t / δ ^ 2) = (2 : ℝ)⁻¹ := by
    have hd : ∀ x ∈ Set.uIcc 0 δ,
        HasDerivAt (fun t : ℝ ↦ δ⁻¹ * t - t ^ 2 / (2 * δ ^ 2)) (δ⁻¹ - x / δ ^ 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ δ⁻¹ * t) (δ⁻¹ * 1) x := (hasDerivAt_id x).const_mul δ⁻¹
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * δ ^ 2))
          ((1 * x + x * 1) / (2 * δ ^ 2)) x := by
        rw [show (fun t : ℝ ↦ t ^ 2 / (2 * δ ^ 2)) = fun t : ℝ ↦ (t * t) / (2 * δ ^ 2) from
          funext fun t ↦ by rw [sq]]
        exact ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const (2 * δ ^ 2)
      convert h1.sub h2 using 1
      field_simp [hδ0.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 δ)]
    field_simp [hδ0.ne']; ring
  rw [hsplit, hint1, hint2]
  norm_num

private lemma tentBase_fourier_integral {δ : ℝ} (hδ0 : 0 < δ) {n : ℤ} (hn : n ≠ 0) :
    ∫ t in (-δ)..δ, Complex.exp (-(n : ℂ) * t * Complex.I) * (tentBase δ t : ℂ) =
      (((Real.sin ((n : ℝ) * δ / 2) / ((n : ℝ) * δ / 2)) ^ 2 : ℝ) : ℂ) := by
  have hnc : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  have hne : -(n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hnc) Complex.I_ne_zero
  let E : ℝ → ℂ := fun t ↦ Complex.exp (-(n : ℂ) * t * Complex.I)
  have hsplit : ∫ t in (-δ)..δ, E t * (tentBase δ t : ℂ) =
      (∫ t in (-δ)..(0 : ℝ), E t * ((δ⁻¹ + t / δ ^ 2 : ℝ) : ℂ)) +
        ∫ t in (0 : ℝ)..δ, E t * ((δ⁻¹ - t / δ ^ 2 : ℝ) : ℂ) := by
    have hc : Continuous fun t : ℝ ↦ E t * (tentBase δ t : ℂ) :=
      (by fun_prop : Continuous E).mul (Complex.continuous_ofReal.comp tentBase_continuous)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-δ) 0) (hc.intervalIntegrable 0 δ)]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [tentBase_def, max_eq_left (tentBase_ge_zero_left hδ0 ht.2 ht.1), abs_of_nonpos ht.2,
        neg_div, sub_neg_eq_add]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hδ0.le] at ht
      rw [tentBase_def, max_eq_left (tentBase_ge_zero_right hδ0 ht.1 ht.2), abs_of_nonneg ht.1]
  let a : ℂ := -(n : ℂ) * Complex.I
  have ha_ne : a ≠ 0 := hne
  have hprim : ∀ (c₁ c₂ : ℂ) (p q : ℝ),
      ∫ t in p..q, E t * (c₁ + c₂ * (t : ℂ)) =
        (E q * (c₁ / a + c₂ * ((q : ℂ) / a - 1 / a ^ 2))) -
          (E p * (c₁ / a + c₂ * ((p : ℂ) / a - 1 / a ^ 2))) := fun c₁ c₂ p q ↦ by
    have hd : ∀ x ∈ Set.uIcc p q,
        HasDerivAt (fun t : ℝ ↦ E t * (c₁ / a + c₂ * ((t : ℂ) / a - 1 / a ^ 2)))
          (E x * (c₁ + c₂ * (x : ℂ))) x := fun x _ ↦ by
      have hdE : HasDerivAt E (E x * a) x := by
        have hd1 : HasDerivAt (fun t : ℝ ↦ -(n : ℂ) * (t : ℂ) * Complex.I) a x := by
          simpa [a, mul_assoc, mul_comm, mul_left_comm] using
            (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
        simpa [E, mul_comm] using hd1.cexp
      have hdL : HasDerivAt (fun t : ℝ ↦ c₁ / a + c₂ * ((t : ℂ) / a - 1 / a ^ 2))
          (c₂ / a) x := by
        have hdt : HasDerivAt (fun t : ℝ ↦ (t : ℂ) / a - 1 / a ^ 2) (1 / a) x := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).div_const a).sub_const (1 / a ^ 2)
        simpa [div_eq_mul_inv, mul_assoc] using (hdt.const_mul c₂).const_add (c₁ / a)
      convert hdE.mul hdL using 1
      field_simp [ha_ne]
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) p q)
  have hp1 := hprim (δ⁻¹ : ℂ) ((δ ^ 2 : ℝ)⁻¹ : ℂ) (-δ) 0
  have hp2 := hprim (δ⁻¹ : ℂ) (-((δ ^ 2 : ℝ)⁻¹ : ℂ)) 0 δ
  have hcast1 : (fun t : ℝ ↦ E t * ((δ⁻¹ + t / δ ^ 2 : ℝ) : ℂ)) =
      fun t : ℝ ↦ E t * ((δ⁻¹ : ℂ) + ((δ ^ 2 : ℝ)⁻¹ : ℂ) * (t : ℂ)) := by
    ext t; push_cast; ring
  have hcast2 : (fun t : ℝ ↦ E t * ((δ⁻¹ - t / δ ^ 2 : ℝ) : ℂ)) =
      fun t : ℝ ↦ E t * ((δ⁻¹ : ℂ) + (-((δ ^ 2 : ℝ)⁻¹ : ℂ)) * (t : ℂ)) := by
    ext t; push_cast; ring
  rw [hcast1, hcast2, hp1, hp2] at hsplit
  rw [hsplit]
  have hE0 : E 0 = 1 := by simp [E]
  have hsin_sq : (2 : ℂ) - E δ - E (-δ) =
      4 * ((Real.sin ((n : ℝ) * δ / 2) : ℂ)) ^ 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    dsimp [E]
    have hexp1 : Complex.exp (-(n : ℂ) * (δ : ℂ) * Complex.I) =
        (Complex.exp (-(((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 := by
      rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (-(n : ℂ) * ((-δ : ℝ) : ℂ) * Complex.I) =
        (Complex.exp ((((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 := by
      rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have hmul_one : Complex.exp ((((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hexp1, hexp2]
    calc
      (2 : ℂ) - (Complex.exp (-(((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 -
          (Complex.exp ((((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2
        = 2 * (Complex.exp ((((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I)) -
            (Complex.exp (-(((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 -
            (Complex.exp ((((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 := by
          rw [hmul_one, mul_one]
      _ = 4 * ((Complex.exp (-(((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp ((((n : ℝ) * δ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) ^ 2 := by
          ring_nf; rw [Complex.I_sq]; ring
  have ha_sq : a ^ 2 = -((n : ℂ) ^ 2) := by
    dsimp [a]; rw [mul_pow, Complex.I_sq]; ring
  rw [hE0]
  have halg :
      (1 * ((δ⁻¹ : ℂ) / a + ((δ ^ 2 : ℝ)⁻¹ : ℂ) * (((0 : ℝ) : ℂ) / a - 1 / a ^ 2)) -
          E (-δ) * ((δ⁻¹ : ℂ) / a + ((δ ^ 2 : ℝ)⁻¹ : ℂ) * (((-δ : ℝ) : ℂ) / a - 1 / a ^ 2))) +
        (E δ * ((δ⁻¹ : ℂ) / a + -((δ ^ 2 : ℝ)⁻¹ : ℂ) * (((δ : ℝ) : ℂ) / a - 1 / a ^ 2)) -
          1 * ((δ⁻¹ : ℂ) / a + -((δ ^ 2 : ℝ)⁻¹ : ℂ) * (((0 : ℝ) : ℂ) / a - 1 / a ^ 2))) =
      -((δ ^ 2 : ℝ)⁻¹ : ℂ) * ((2 : ℂ) - E δ - E (-δ)) / a ^ 2 := by
    push_cast
    field_simp [ha_ne, hδc]
    ring
  rw [halg, hsin_sq, ha_sq]
  push_cast
  field_simp [hnc, hδc]
  ring

/-- The $2\pi$-periodic continuous tent kernel on `AddCircle (2 * Real.pi)` generated from
`Real.tentBase δ` on $(-\pi, \pi]$. -/
@[expose]
def periodicTentCMap (δ : ℝ) : C(AddCircle (2 * Real.pi), ℂ) where
  toFun := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun t ↦ (tentBase δ t : ℂ))
  continuous_toFun := by
    refine AddCircle.liftIoc_continuous ?_ ?_
    · rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, tentBase_def, tentBase_def]
      simp [abs_of_pos Real.pi_pos]
    · exact (Complex.continuous_ofReal.comp tentBase_continuous).continuousOn

/-- Unfolding equation for `Real.periodicTentCMap`. -/
theorem periodicTentCMap_def (δ : ℝ) (x : AddCircle (2 * Real.pi)) :
    periodicTentCMap δ x =
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun t ↦ (tentBase δ t : ℂ)) x := rfl

/-- `Real.periodicTentCMap` takes nonnegative real values everywhere. -/
theorem periodicTentCMap_nonneg {δ : ℝ} (x : AddCircle (2 * Real.pi)) :
    0 ≤ (periodicTentCMap δ x).re ∧ (periodicTentCMap δ x).im = 0 := by
  rw [periodicTentCMap_def, AddCircle.liftIoc]
  exact ⟨tentBase_nonneg δ _, rfl⟩

/-- On $[-\pi, \pi]$, `Real.periodicTentCMap δ` evaluates directly to `Real.tentBase δ t` when
$0 < \delta < \pi$. -/
theorem periodicTentCMap_coe_of_mem_Icc {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    periodicTentCMap δ (t : AddCircle (2 * Real.pi)) = (tentBase δ t : ℂ) := by
  rw [periodicTentCMap_def]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · have h1 : ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
      have hp := AddCircle.coe_add_period (2 * Real.pi) (-Real.pi)
      rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, eq_comm] at hp
    rw [h1, AddCircle.liftIoc_coe_apply (by constructor <;> linarith [Real.pi_pos] :
        Real.pi ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))]
    rw [tentBase_eq_zero_of_le_abs hδ0 (by rw [abs_of_pos Real.pi_pos]; exact hδpi.le),
      tentBase_eq_zero_of_le_abs hδ0
        (by rw [abs_of_neg (neg_neg_of_pos Real.pi_pos), neg_neg]; exact hδpi.le)]
  · exact AddCircle.liftIoc_coe_apply (by constructor <;> linarith [ht.2] :
      t ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))

/-- Zeroth Fourier coefficient of `Real.periodicTentCMap δ`: `(2π)⁻¹`. -/
theorem fourierCoeff_periodicTentCMap_zero {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    AddCircle.fourierCoeff (periodicTentCMap δ) 0 = ((2 * Real.pi)⁻¹ : ℂ) := by
  have hfun : (periodicTentCMap δ : AddCircle (2 * Real.pi) → ℂ) =
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun t ↦ (tentBase δ t : ℂ)) :=
    funext (periodicTentCMap_def δ)
  rw [hfun, AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral]
  simp only [neg_zero, AddCircle.fourier_zero, one_smul, show -Real.pi + 2 * Real.pi =
      Real.pi by ring,
    show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hc : Continuous fun x : ℝ ↦ (tentBase δ x : ℂ) :=
    Complex.continuous_ofReal.comp tentBase_continuous
  have htrim : ∫ x in (-Real.pi)..Real.pi, (tentBase δ x : ℂ) =
      ∫ x in (-δ)..δ, (tentBase δ x : ℂ) := by
    have hz1 : ∫ x in (-Real.pi)..(-δ), (tentBase δ x : ℂ) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith : -Real.pi ≤ -δ)] at hx
      rw [tentBase_eq_zero_of_le_abs hδ0
        (by rw [abs_of_nonpos (by linarith [hx.2, hδ0])]; linarith [hx.2])]
      rfl
    have hz2 : ∫ x in δ..Real.pi, (tentBase δ x : ℂ) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hδpi.le] at hx
      rw [tentBase_eq_zero_of_le_abs hδ0
        (by rw [abs_of_nonneg (by linarith [hx.1, hδ0])]; exact hx.1)]
      rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-Real.pi) (-δ)) (hc.intervalIntegrable (-δ) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-δ) δ) (hc.intervalIntegrable δ Real.pi),
      hz1, hz2, zero_add, add_zero]
  rw [htrim, intervalIntegral.integral_ofReal, tentBase_integral hδ0, Complex.real_smul]
  push_cast; ring

/-- Nonzero Fourier coefficients of `Real.periodicTentCMap δ`:
`c_n = (2π)⁻¹ (sin(nδ/2)/(nδ/2))²`. -/
theorem fourierCoeff_periodicTentCMap_ne_zero {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourierCoeff (periodicTentCMap δ) n =
      (((Real.sin ((n : ℝ) * δ / 2) / ((n : ℝ) * δ / 2)) ^ 2 / (2 * Real.pi) : ℝ) : ℂ) := by
  have hfun : (periodicTentCMap δ : AddCircle (2 * Real.pi) → ℂ) =
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun t ↦ (tentBase δ t : ℂ)) :=
    funext (periodicTentCMap_def δ)
  rw [hfun, AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral]
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-(n : ℂ) * x * Complex.I) * (tentBase δ x : ℂ)
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-(n : ℂ) * x * Complex.I)).mul
      (Complex.continuous_ofReal.comp tentBase_continuous)
  have hcongr :
      ∫ x in (-Real.pi)..(-Real.pi + 2 * Real.pi),
        AddCircle.fourier (T := -Real.pi + 2 * Real.pi - -Real.pi) (-n)
          (x : AddCircle (-Real.pi + 2 * Real.pi - -Real.pi)) • (tentBase δ x : ℂ) =
      ∫ x in (-Real.pi)..(-Real.pi + 2 * Real.pi), g x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [smul_eq_mul, AddCircle.fourier_coe_apply]
    have h2pi : (-Real.pi + 2 * Real.pi - -Real.pi : ℂ) ≠ 0 := by
      rw [show (-Real.pi + 2 * Real.pi - -Real.pi : ℂ) = 2 * Real.pi by ring]
      exact_mod_cast Real.two_pi_pos.ne'
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ↑(-n) * ↑x /
        ↑(-Real.pi + 2 * Real.pi - -Real.pi)) = Complex.exp (-(n : ℂ) * x * Complex.I) := by
      congr 1; push_cast; field_simp [h2pi]; ring
    rw [hexp]
  have htrim : ∫ x in (-Real.pi)..Real.pi, g x = ∫ x in (-δ)..δ, g x := by
    have hz1 : ∫ x in (-Real.pi)..(-δ), g x = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith : -Real.pi ≤ -δ)] at hx
      dsimp [g]
      rw [tentBase_eq_zero_of_le_abs hδ0
        (by rw [abs_of_nonpos (by linarith [hx.2, hδ0] : x ≤ 0)]; linarith [hx.2])]
      simp
    have hz2 : ∫ x in δ..Real.pi, g x = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith : δ ≤ Real.pi)] at hx
      dsimp [g]
      rw [tentBase_eq_zero_of_le_abs hδ0
        (by rw [abs_of_nonneg (by linarith [hx.1, hδ0] : 0 ≤ x)]; exact hx.1)]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-Real.pi) (-δ)) (hg_cont.intervalIntegrable (-δ) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-δ) δ) (hg_cont.intervalIntegrable δ Real.pi),
      hz1, hz2, zero_add, add_zero]
  rw [Complex.real_smul, hcongr, show -Real.pi + 2 * Real.pi = Real.pi by ring, htrim,
    tentBase_fourier_integral hδ0 hn,
    show (Real.pi - -Real.pi : ℝ) = 2 * Real.pi by ring]
  push_cast; ring

private lemma fourierCoeff_periodicTentCMap_norm_le {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {n : ℤ} (hn : n ≠ 0) :
    ‖AddCircle.fourierCoeff (periodicTentCMap δ) n‖ ≤
      (2 * Real.pi * (δ / 2) ^ 2)⁻¹ * (1 / ((n : ℝ) ^ 2)) := by
  rw [fourierCoeff_periodicTentCMap_ne_zero hδ0 hδpi hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) Real.two_pi_pos.le)]
  have hsin_le : (Real.sin ((n : ℝ) * δ / 2)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have hden : 0 < (2 * Real.pi * (δ / 2) ^ 2) * (n : ℝ) ^ 2 := by
    have hn_sq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
    positivity
  calc
    (Real.sin ((n : ℝ) * δ / 2) / ((n : ℝ) * δ / 2)) ^ 2 / (2 * Real.pi)
      = (Real.sin ((n : ℝ) * δ / 2)) ^ 2 / ((2 * Real.pi * (δ / 2) ^ 2) * (n : ℝ) ^ 2) := by
        rw [div_pow]; ring
    _ ≤ 1 / ((2 * Real.pi * (δ / 2) ^ 2) * (n : ℝ) ^ 2) := by gcongr
    _ = (2 * Real.pi * (δ / 2) ^ 2)⁻¹ * (1 / ((n : ℝ) ^ 2)) := by ring

/-- Absolute summability of the Fourier coefficients of `Real.periodicTentCMap δ`. -/
theorem summable_fourierCoeff_periodicTentCMap {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    Summable (AddCircle.fourierCoeff (periodicTentCMap δ)) := by
  have hp2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hbound_nat : Summable (fun k : ℕ ↦ ‖AddCircle.fourierCoeff (periodicTentCMap δ) (k : ℤ)‖)
    := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr hp2).mul_left ((2 * Real.pi * (δ / 2) ^ 2)⁻¹))
    simpa using fourierCoeff_periodicTentCMap_norm_le hδ0 hδpi (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0)
  have hbound_neg : Summable (fun k : ℕ ↦ ‖AddCircle.fourierCoeff (periodicTentCMap δ) (-(k +
    1 : ℤ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr hp2).mul_left ((2 * Real.pi * (δ / 2) ^ 2)⁻¹))
    have hle := fourierCoeff_periodicTentCMap_norm_le hδ0 hδpi (by omega : -(k + 1 : ℤ) ≠ 0)
    have hsq : (((-(k + 1 : ℤ) : ℤ) : ℝ)) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    refine hle.trans_eq ?_
    rw [hsq]
  exact Summable.of_norm (Summable.of_nat_of_neg_add_one hbound_nat hbound_neg)

/-- The double-box convolution majorant
$W(a, b, \delta, \theta) = \int_a^b K_\delta(\theta - u)\,\mathrm{d}u$. -/
@[expose]
def periodicTentMajorant (δ a b θ : ℝ) : ℝ :=
  ∫ u in a..b, (periodicTentCMap δ ((θ - u : ℝ) : AddCircle (2 * Real.pi))).re

/-- Unfolding equation for `Real.periodicTentMajorant`. -/
theorem periodicTentMajorant_def (δ a b θ : ℝ) :
    periodicTentMajorant δ a b θ =
      ∫ u in a..b, (periodicTentCMap δ ((θ - u : ℝ) : AddCircle (2 * Real.pi))).re := rfl

/-- When `a ≤ b`, `Real.periodicTentMajorant δ a b` is nonnegative everywhere. -/
theorem periodicTentMajorant_nonneg {δ a b : ℝ} (hab : a ≤ b) (θ : ℝ) :
    0 ≤ periodicTentMajorant δ a b θ :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ (periodicTentCMap_nonneg _).1

/-- On $[a + \delta, b - \delta]$, `Real.periodicTentMajorant δ a b` is at least `1`. -/
theorem one_le_periodicTentMajorant {δ a b : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (a + δ) (b - δ)) :
    1 ≤ periodicTentMajorant δ a b θ := by
  let g : ℝ → ℝ := fun u ↦ (periodicTentCMap δ ((θ - u : ℝ) : AddCircle (2 * Real.pi))).re
  have hg_cont : Continuous g := by
    dsimp [g]
    exact Complex.continuous_re.comp ((periodicTentCMap δ).continuous.comp
      ((AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_const.sub continuous_id)))
  have ha_le : a ≤ θ - δ := by linarith [hθ.1]
  have hθ_le : θ + δ ≤ b := by linarith [hθ.2]
  have hleft : 0 ≤ ∫ u in a..(θ - δ), g u :=
    intervalIntegral.integral_nonneg ha_le fun _ _ ↦ (periodicTentCMap_nonneg _).1
  have hright : 0 ≤ ∫ u in (θ + δ)..b, g u :=
    intervalIntegral.integral_nonneg hθ_le fun _ _ ↦ (periodicTentCMap_nonneg _).1
  have hmid : ∫ u in (θ - δ)..(θ + δ), g u = 1 := by
    have hcongr : ∫ u in (θ - δ)..(θ + δ), g u = ∫ u in (θ - δ)..(θ + δ), tentBase δ (θ - u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hmem : θ - u ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      dsimp [g]
      have hcoe : ((θ : AddCircle (2 * Real.pi)) - (u : AddCircle (2 * Real.pi))) =
          ((θ - u : ℝ) : AddCircle (2 * Real.pi)) := rfl
      rw [hcoe, periodicTentCMap_coe_of_mem_Icc hδ0 hδpi hmem, Complex.ofReal_re]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (tentBase δ) θ]
    simpa [show θ - (θ + δ) = -δ by ring, show θ - (θ - δ) = δ by ring] using
      tentBase_integral hδ0
  rw [periodicTentMajorant_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable a (θ - δ)) (hg_cont.intervalIntegrable (θ - δ) b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (θ - δ) (θ + δ)) (hg_cont.intervalIntegrable (θ + δ) b)]
  change 1 ≤ (∫ u in a..(θ - δ), g u) + ((∫ u in (θ - δ)..(θ + δ), g u) +
    ∫ u in (θ + δ)..b, g u)
  linarith

/-- `Real.periodicTentMajorant δ a b` is `2 * π`-periodic in `θ`. -/
theorem periodic_periodicTentMajorant (δ a b : ℝ) :
    Function.Periodic (periodicTentMajorant δ a b) (2 * Real.pi) := fun θ ↦ by
  rw [periodicTentMajorant_def, periodicTentMajorant_def]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hp : ((θ + 2 * Real.pi - u : ℝ) : AddCircle (2 * Real.pi)) =
      ((θ - u : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [show θ + 2 * Real.pi - u = (θ - u) + 2 * Real.pi by ring, AddCircle.coe_add_period]
  rw [hp]

/-- Pointwise Fourier series representation of `Real.periodicTentMajorant δ a b θ`. -/
theorem hasSum_periodicTentMajorant_fourier {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (a b θ : ℝ) :
    HasSum (fun n : ℤ ↦
        (AddCircle.fourierCoeff (periodicTentCMap δ) n *
          (∫ u in a..b, Complex.exp (-(n : ℂ) * u * Complex.I)) *
          Complex.exp ((n : ℂ) * θ * Complex.I)).re)
      (periodicTentMajorant δ a b θ) := by
  have hsum_coeff := summable_fourierCoeff_periodicTentCMap hδ0 hδpi
  have hpt : ∀ u : ℝ,
      HasSum (fun n : ℤ ↦ AddCircle.fourierCoeff (periodicTentCMap δ) n *
          Complex.exp ((n : ℂ) * ((θ - u : ℝ) : ℂ) * Complex.I))
        (periodicTentCMap δ ((θ - u : ℝ) : AddCircle (2 * Real.pi))) := fun u ↦ by
    refine (AddCircle.hasSum_fourier_series_apply_of_summable hsum_coeff
      ((θ - u : ℝ) : AddCircle (2 * Real.pi))).congr_fun fun n ↦ ?_
    rw [smul_eq_mul, fourier_two_pi_coe_eq]
  have hnorm_sum : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff (periodicTentCMap δ) n‖ * |b -
    a|) :=
    hsum_coeff.norm.mul_right |b - a|
  let μ : Measure ℝ := volume.restrict (Set.uIoc a b)
  let F : ℤ → ℝ → ℂ := fun n u ↦
    AddCircle.fourierCoeff (periodicTentCMap δ) n * Complex.exp ((n : ℂ) * ((θ -
      u : ℝ) : ℂ) * Complex.I)
  have hF_cont : ∀ n : ℤ, Continuous (F n) := fun n ↦ by
    dsimp [F]; fun_prop
  have hF_int : ∀ n : ℤ, Integrable (F n) μ := fun n ↦ (hF_cont n).integrableOn_uIoc
  have hF_sum : Summable (fun n : ℤ ↦ ∫ u, ‖F n u‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hnorm_sum
    have hnorm_eq : ∀ u : ℝ, ‖F n u‖ = ‖AddCircle.fourierCoeff (periodicTentCMap δ) n‖ := fun u ↦ by
      dsimp [F]
      rw [norm_mul, show (n : ℂ) * ((θ - u : ℝ) : ℂ) * Complex.I =
        (((n : ℝ) * (θ - u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hnorm_eq, MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, μ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_uIoc,
      ENNReal.toReal_ofReal (abs_nonneg _), mul_comm]
    exact le_rfl
  have hinter := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_fn : (fun u : ℝ ↦ ∑' n : ℤ, F n u) =
      fun u : ℝ ↦ periodicTentCMap δ ((θ - u : ℝ) : AddCircle (2 * Real.pi)) :=
    funext fun u ↦ (hpt u).tsum_eq
  rw [htsum_fn] at hinter
  have hsign := hinter.const_smul (if a ≤ b then (1 : ℝ) else -1)
  rw [← intervalIntegral.intervalIntegral_eq_integral_uIoc] at hsign
  have hc_has :
      HasSum (fun n : ℤ ↦
          AddCircle.fourierCoeff (periodicTentCMap δ) n *
            (∫ u in a..b, Complex.exp (-(n : ℂ) * u * Complex.I)) *
            Complex.exp ((n : ℂ) * θ * Complex.I))
        (∫ u in a..b, periodicTentCMap δ ((θ - u : ℝ) : AddCircle (2 * Real.pi))) := by
    refine hsign.congr_fun fun n ↦ ?_
    have hfn_eq : (if a ≤ b then (1 : ℝ) else -1) • ∫ u, F n u ∂μ = ∫ u in a..b, F n u :=
      (intervalIntegral.intervalIntegral_eq_integral_uIoc (F n) a b volume).symm
    rw [hfn_eq]
    have hsplit_exp : (fun u : ℝ ↦ F n u) =
        fun u : ℝ ↦
          (AddCircle.fourierCoeff (periodicTentCMap δ) n * Complex.exp ((n : ℂ) * θ * Complex.I)) *
          Complex.exp (-(n : ℂ) * u * Complex.I) := by
      ext u; dsimp [F]
      have hexp_split : Complex.exp ((n : ℂ) * ((θ - u : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((n : ℂ) * θ * Complex.I) * Complex.exp (-(n : ℂ) * u * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_split]; ring
    rw [hsplit_exp, intervalIntegral.integral_const_mul]
    ring
  have hre_has := Complex.reCLM.hasSum hc_has
  have hcont_re : Continuous fun u : ℝ ↦
      periodicTentCMap δ ((θ - u : ℝ) : AddCircle (2 * Real.pi)) :=
    (periodicTentCMap δ).continuous.comp
      ((AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_const.sub continuous_id))
  have hre_int : Complex.reCLM (∫ u in a..b,
      periodicTentCMap δ ((θ - u : ℝ) : AddCircle (2 * Real.pi))) =
      periodicTentMajorant δ a b θ := by
    rw [periodicTentMajorant_def]
    exact (Complex.reCLM.intervalIntegral_comp_comm (hcont_re.intervalIntegrable a b)).symm
  rwa [hre_int] at hre_has

end Real
end

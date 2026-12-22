module

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.DiscreteGaussian.Moments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Probability.Moments.SubGaussian.AntiConcentration
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments
import TauCeti.Probability.Moments.SubGaussian.FiniteHoeffding
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Multivariate
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.Moments.SubGaussian.IsotropicRows
import TauCeti.Probability.Moments.SubGaussian.LinearForms
import TauCeti.Probability.Moments.SubGaussian.Matrix
import TauCeti.Probability.Moments.SubGaussian.Matrix.SmallBall
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.Moments.SubGaussian.Net
import TauCeti.Probability.Moments.SubGaussian.SquaredSum
import TauCeti.Probability.Moments.SubGaussian.SubExponential
import TauCeti.Probability.Moments.SubGaussian.Vector

/-!
# Discrete Gaussian Sub-Gaussianity, Characteristic Function, and Cumulants

This module develops Poisson-summation, tail-concentration, characteristic-function, and cumulant
properties of the centered discrete Gaussian law `TauCeti.Probability.discreteGaussianMeasure`
on `ℤ`:

1. **Lattice-sum maximization at zero** (via `Real.gaussianLatticeSum_eq_fourier`):
   `Real.gaussianLatticeSum_le_zero`, `Real.gaussianLatticeSum_lt_zero`.
2. **Sub-Gaussianity and tail bounds** (Canonne--Kamath--Steinke Lemmas 16--17):
   `ProbabilityTheory.hasSubgaussianMGF_discreteGaussianMeasure` and one- and two-sided tail bounds.
3. **Entire characteristic function and monotonicity**:
   `ProbabilityTheory.discreteGaussianCharFun`, `differentiable_discreteGaussianCharFun`,
   `discreteGaussianCharFun_eq_poisson`, `discreteGaussianCharFun_re_pos`,
   `discreteGaussianCharFun_strictAntiOn_Icc`, `discreteGaussianCharFun_strictMonoOn_Icc`.
4. **Positivity of variance and fourth cumulant**:
   `ProbabilityTheory.variance_pos_discreteGaussianMeasure`,
   `ProbabilityTheory.cumulant_four_pos_discreteGaussianMeasure`, and witnesses.

## Source correspondence

- C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential Privacy*,
  EUROCRYPT 2020, LNCS 12105, Springer, 2020, pp. 552--578 (Lemmas 16--17).

## References

* Buxin Su, Weijie Su, Chendi Wang, *A Sieve-Accelerated Quadrature Method for Exact Privacy
  Accounting in the 2020 U.S. Decennial Census*, arXiv:2606.29835 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped BigOperators ContDiff ENNReal NNReal ProbabilityTheory Topology

namespace Real

private lemma inv_cpow_half_gaussian {s : ℝ} (hs : s ≠ 0) :
    (1 : ℂ) / ((1 / (2 * π * s ^ 2) : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
      ((sqrt (2 * π) * |s| : ℝ) : ℂ) := by
  have ha_pos : 0 < 1 / (2 * π * s ^ 2) := by positivity
  have hpow : ((1 / (2 * π * s ^ 2) : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
      ((sqrt (1 / (2 * π * s ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow ha_pos.le, Real.sqrt_eq_rpow]
  rw [hpow, ← Complex.ofReal_one, ← Complex.ofReal_div, sqrt_div (by positivity), sqrt_one,
    one_div_div, div_one, sqrt_mul (by positivity), sqrt_sq_eq_abs]

/-- **Lattice-sum maximization at zero**: for every real center `c` and nonzero width `s`,
`gaussianLatticeSum c s ≤ gaussianLatticeSum 0 s`. -/
theorem gaussianLatticeSum_le_zero (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    gaussianLatticeSum c s ≤ gaussianLatticeSum 0 s := by
  rw [gaussianLatticeSum_eq_fourier c s, gaussianLatticeSum_eq_fourier 0 s]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (summable_gaussianLatticeFourier c hs).tsum_le_tsum (fun n ↦ ?_)
    (summable_gaussianLatticeFourier 0 hs)
  simp only [mul_zero, cos_zero, mul_one]
  exact mul_le_of_le_one_right (exp_pos _).le (cos_le_one _)

/-- **Strict lattice-sum maximization at zero**: for every non-integer center `c` and nonzero
width `s`, `gaussianLatticeSum c s < gaussianLatticeSum 0 s`. -/
theorem gaussianLatticeSum_lt_zero {c s : ℝ} (hs : s ≠ 0) (hc : ∀ k : ℤ, c ≠ k) :
    gaussianLatticeSum c s < gaussianLatticeSum 0 s := by
  rw [gaussianLatticeSum_eq_fourier c s, gaussianLatticeSum_eq_fourier 0 s]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (sqrt_pos.mpr (by positivity)) (abs_pos.mpr hs))
  refine (summable_gaussianLatticeFourier c hs).tsum_lt_tsum (fun n ↦ ?_)
    (i := (1 : ℤ)) ?_ (summable_gaussianLatticeFourier 0 hs)
  · simp only [mul_zero, cos_zero, mul_one]
    exact mul_le_of_le_one_right (exp_pos _).le (cos_le_one _)
  · simp only [mul_zero, cos_zero, mul_one, Int.cast_one]
    refine mul_lt_of_lt_one_right (exp_pos _) (lt_of_le_of_ne (cos_le_one _) fun hcos ↦ ?_)
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp hcos
    exact hc k (mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by linarith))

end Real

namespace ProbabilityTheory

open TauCeti.Probability

section SubGaussianTails

/-- **Sub-Gaussianity of the discrete Gaussian** (Canonne--Kamath--Steinke Lemma 16): for every
`s ≥ 0`, `(Int.cast : ℤ → ℝ)` has a sub-Gaussian MGF with variance proxy `s ^ 2` under
`discreteGaussianMeasure 0 s`. -/
theorem hasSubgaussianMGF_discreteGaussianMeasure {s : ℝ} (hs : 0 ≤ s) :
    HasSubgaussianMGF (Int.cast : ℤ → ℝ) ⟨s ^ 2, sq_nonneg s⟩
      (discreteGaussianMeasure 0 s) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · simp [discreteGaussianMeasure_of_nonpos]
    · simp only [discreteGaussianMeasure_of_nonpos 0 le_rfl, mgf_zero_measure]; positivity
  · refine ⟨fun t ↦ integrable_exp_mul_intCast_discreteGaussianMeasure 0 s t, fun t ↦ ?_⟩
    rw [mgf_intCast_discreteGaussianMeasure 0 hs_pos t, zero_mul, zero_add, zero_add]
    change _ ≤ Real.exp (s ^ 2 * t ^ 2 / 2)
    rw [div_le_iff₀ (gaussianLatticeSum_pos 0 hs_pos.ne')]
    exact mul_le_mul_of_nonneg_left (gaussianLatticeSum_le_zero (s ^ 2 * t) hs_pos.ne')
      (exp_pos _).le

/-- Right-tail non-strict concentration bound for the discrete Gaussian (`s > 0`, `t ≥ 0`). -/
theorem discreteGaussianMeasure_real_ge_le {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    (discreteGaussianMeasure 0 s).real {k : ℤ | t ≤ (k : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * s ^ 2)) :=
  (hasSubgaussianMGF_discreteGaussianMeasure hs.le).measure_ge_le ht

/-- Right-tail strict concentration bound for the discrete Gaussian (`s > 0`, `t ≥ 0`). -/
theorem discreteGaussianMeasure_real_gt_le {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    (discreteGaussianMeasure 0 s).real {k : ℤ | t < (k : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * s ^ 2)) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hs
  exact (measureReal_mono fun _ hk ↦ by
    simp only [Set.mem_ofPred_eq] at hk ⊢; exact hk.le).trans
      (discreteGaussianMeasure_real_ge_le hs ht)

/-- Two-sided non-strict tail bound for the discrete Gaussian (`s > 0`, `t ≥ 0`). -/
theorem discreteGaussianMeasure_real_abs_ge_le {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    (discreteGaussianMeasure 0 s).real {k : ℤ | t ≤ |(k : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * s ^ 2)) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hs
  have hsub : {k : ℤ | t ≤ |(k : ℝ)|} = {k : ℤ | t ≤ (k : ℝ)} ∪ {k : ℤ | t ≤ -(k : ℝ)} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact le_abs
  have hneg := (hasSubgaussianMGF_discreteGaussianMeasure hs.le).neg.measure_ge_le ht
  calc (discreteGaussianMeasure 0 s).real {k : ℤ | t ≤ |(k : ℝ)|}
      ≤ (discreteGaussianMeasure 0 s).real {k : ℤ | t ≤ (k : ℝ)} +
          (discreteGaussianMeasure 0 s).real {k : ℤ | t ≤ -(k : ℝ)} := by
        rw [hsub]; exact measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * s ^ 2)) + Real.exp (-t ^ 2 / (2 * s ^ 2)) :=
        add_le_add (discreteGaussianMeasure_real_ge_le hs ht) hneg
    _ = 2 * Real.exp (-t ^ 2 / (2 * s ^ 2)) := by ring

/-- Two-sided strict tail bound for the discrete Gaussian (`s > 0`, `t ≥ 0`). -/
theorem discreteGaussianMeasure_real_abs_gt_le {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    (discreteGaussianMeasure 0 s).real {k : ℤ | t < |(k : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * s ^ 2)) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hs
  exact (measureReal_mono fun _ hk ↦ by
    simp only [Set.mem_ofPred_eq] at hk ⊢; exact hk.le).trans
      (discreteGaussianMeasure_real_abs_ge_le hs ht)

/-- Pushforward right-tail bound on `[t, ∞)` for the real-cast discrete Gaussian. -/
theorem map_intCast_discreteGaussianMeasure_real_Ici_le {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : 0 ≤ t) :
    ((discreteGaussianMeasure 0 s).map (Int.cast : ℤ → ℝ)).real (Set.Ici t) ≤
      Real.exp (-t ^ 2 / (2 * s ^ 2)) := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
  exact discreteGaussianMeasure_real_ge_le hs ht

/-- Pushforward right-tail bound on `(t, ∞)` for the real-cast discrete Gaussian. -/
theorem map_intCast_discreteGaussianMeasure_real_Ioi_le {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : 0 ≤ t) :
    ((discreteGaussianMeasure 0 s).map (Int.cast : ℤ → ℝ)).real (Set.Ioi t) ≤
      Real.exp (-t ^ 2 / (2 * s ^ 2)) := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  exact discreteGaussianMeasure_real_gt_le hs ht

end SubGaussianTails

section CharFun

/-- Analytic characteristic function of the centered discrete Gaussian with width `s`, defined for
`z : ℂ` when `s > 0` by `Z(0, s)⁻¹ ∑' k : ℤ, exp (-k^2 / (2s^2)) exp (i z k)` and `0` when
`s ≤ 0`. -/
def discreteGaussianCharFun (s : ℝ) (z : ℂ) : ℂ :=
  if 0 < s then
    (∑' k : ℤ, ((Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * z * k)) / (Real.gaussianLatticeSum 0 s : ℂ)
  else 0

/-- Definitional formula for `ProbabilityTheory.discreteGaussianCharFun`. -/
theorem discreteGaussianCharFun_def (s : ℝ) (z : ℂ) :
    discreteGaussianCharFun s z =
      if 0 < s then
        (∑' k : ℤ, ((Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * k)) / (Real.gaussianLatticeSum 0 s : ℂ)
      else 0 := rfl

/-- At nonpositive width `s ≤ 0`, `discreteGaussianCharFun s z` vanishes identically. -/
@[simp]
theorem discreteGaussianCharFun_of_nonpos {s : ℝ} (hs : s ≤ 0) (z : ℂ) :
    discreteGaussianCharFun s z = 0 := by
  simp [discreteGaussianCharFun_def, hs.not_gt]

private lemma summable_charFun_term_bound {s : ℝ} (hs : 0 < s) (R : ℝ) :
    Summable fun k : ℤ ↦
      Real.exp (R ^ 2 * s ^ 2 / 2) *
        (|(k : ℝ)| * Real.exp (-((k : ℝ) - R * s ^ 2) ^ 2 / (2 * s ^ 2)) +
          |(k : ℝ)| * Real.exp (-((k : ℝ) + R * s ^ 2) ^ 2 / (2 * s ^ 2))) := by
  have hb : 0 < 2 * s ^ 2 := by positivity
  have h1 := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 1 (R * s ^ 2) hb
  have h2 := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 1 (-(R * s ^ 2)) hb
  simp only [pow_one, sub_neg_eq_add] at h1 h2
  exact (h1.add h2).mul_left _

/-- For every positive width `s > 0`, `discreteGaussianCharFun s` is entire (complex differentiable
on all of `ℂ`). -/
theorem differentiable_discreteGaussianCharFun {s : ℝ} (hs : 0 < s) :
    Differentiable ℂ (discreteGaussianCharFun s) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  let f : ℤ → ℂ → ℂ := fun k z ↦
    ((Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) * Complex.exp (Complex.I * z * k)
  let f' : ℤ → ℂ → ℂ := fun k z ↦
    ((Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) *
      (Complex.I * k * Complex.exp (Complex.I * z * k))
  let u : ℤ → ℝ := fun k ↦
    Real.exp (R ^ 2 * s ^ 2 / 2) *
      (|(k : ℝ)| * Real.exp (-((k : ℝ) - R * s ^ 2) ^ 2 / (2 * s ^ 2)) +
        |(k : ℝ)| * Real.exp (-((k : ℝ) + R * s ^ 2) ^ 2 / (2 * s ^ 2)))
  have hf : ∀ k z, z ∈ Metric.ball (0 : ℂ) R → HasDerivAt (f k) (f' k z) z := by
    intro k z _
    have harg : HasDerivAt (fun w : ℂ ↦ Complex.I * w * k) (Complex.I * k) z :=
      (((hasDerivAt_id z).const_mul Complex.I).mul_const (k : ℂ)).congr_deriv (by simp)
    exact (harg.cexp.const_mul _).congr_deriv (by ring)
  have hf' : ∀ k z, z ∈ Metric.ball (0 : ℂ) R → ‖f' k z‖ ≤ u k := by
    intro k z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : (Complex.I * z * k).re ≤ R * |(k : ℝ)| :=
      (Complex.re_le_norm _).trans (by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        exact mul_le_mul_of_nonneg_right hz.le (abs_nonneg _))
    have hexp_bound : Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2) + R * |(k : ℝ)|) ≤
        Real.exp (R ^ 2 * s ^ 2 / 2) *
          (Real.exp (-((k : ℝ) - R * s ^ 2) ^ 2 / (2 * s ^ 2)) +
            Real.exp (-((k : ℝ) + R * s ^ 2) ^ 2 / (2 * s ^ 2))) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      rcases le_total 0 (k : ℝ) with hk | hk
      · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        rw [abs_of_nonneg hk]; field_simp; nlinarith
      · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
        rw [abs_of_nonpos hk]; field_simp; nlinarith
    have hnorm : ‖f' k z‖ =
        |(k : ℝ)| * Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) * Real.exp (Complex.I * z * k).re := by
      simp only [f', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_exp]; ring
    rw [hnorm]
    calc
      |(k : ℝ)| * Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) * Real.exp (Complex.I * z * k).re
          ≤ |(k : ℝ)| * Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) * Real.exp (R * |(k : ℝ)|) := by
            gcongr
      _ = |(k : ℝ)| * Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2) + R * |(k : ℝ)|) := by
            rw [mul_assoc, ← Real.exp_add]
      _ ≤ u k := by
            dsimp [u]
            linarith [mul_le_mul_of_nonneg_left hexp_bound (abs_nonneg (k : ℝ))]
  have h0 : Summable (f · 0) :=
    (Complex.summable_ofReal.mpr
      (by simpa using Real.summable_pow_mul_exp_neg_sub_sq 0 0 hs.ne')).congr
        fun k ↦ by simp [f]
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected (summable_charFun_term_bound hs R)
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hf hf'
    (Metric.mem_ball_self (by positivity : 0 < R)) h0
    (show z₀ ∈ Metric.ball (0 : ℂ) R from by simp [R])
  have hd_fun : discreteGaussianCharFun s =
      fun z ↦ (∑' k : ℤ, f k z) / (Real.gaussianLatticeSum 0 s : ℂ) := by
    ext z; simp [discreteGaussianCharFun_def, hs, f]
  rw [hd_fun]
  exact (hd_tsum.div_const _).differentiableAt

/-- At `z = 0` and positive width `s > 0`, `discreteGaussianCharFun s 0 = 1`. -/
@[simp, grind =]
theorem discreteGaussianCharFun_zero {s : ℝ} (hs : 0 < s) :
    discreteGaussianCharFun s 0 = 1 := by
  simp only [discreteGaussianCharFun_def, hs, ↓reduceIte, mul_zero, zero_mul, Complex.exp_zero,
    mul_one]
  rw [← Complex.ofReal_tsum]
  have hsum : (∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2))) = Real.gaussianLatticeSum 0 s := by
    simp [Real.gaussianLatticeSum_def]
  rw [hsum, div_self]
  exact Complex.ofReal_ne_zero.mpr (Real.gaussianLatticeSum_pos 0 hs.ne').ne'

/-- Complex `2π`-periodicity of `discreteGaussianCharFun s`. -/
theorem discreteGaussianCharFun_periodic (s : ℝ) :
    Function.Periodic (discreteGaussianCharFun s) (2 * Real.pi : ℂ) := by
  intro z
  by_cases hs : 0 < s
  · simp only [discreteGaussianCharFun_def, hs, ↓reduceIte]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have harg : Complex.I * (z + 2 * Real.pi) * k =
        Complex.I * z * k + k * (2 * Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [discreteGaussianCharFun_of_nonpos (not_lt.mp hs)]

/-- Real `2π`-periodicity of `t ↦ discreteGaussianCharFun s t`. -/
theorem discreteGaussianCharFun_real_periodic (s : ℝ) :
    Function.Periodic (fun t : ℝ ↦ discreteGaussianCharFun s (t : ℂ)) (2 * Real.pi) := fun t ↦ by
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    discreteGaussianCharFun_periodic s (t : ℂ)

/-- Evenness of `discreteGaussianCharFun s` on `ℂ`. -/
@[simp, grind =]
theorem discreteGaussianCharFun_neg (s : ℝ) (z : ℂ) :
    discreteGaussianCharFun s (-z) = discreteGaussianCharFun s z := by
  by_cases hs : 0 < s
  · simp only [discreteGaussianCharFun_def, hs, ↓reduceIte]
    congr 1
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, neg_sq]
    ring_nf
  · simp [discreteGaussianCharFun_of_nonpos (not_lt.mp hs)]

/-- On the real axis, `discreteGaussianCharFun s t` coincides with the probability-theoretic
characteristic function of the real-cast discrete Gaussian measure. -/
theorem discreteGaussianCharFun_real_eq_charFun {s : ℝ} (hs : 0 < s) (t : ℝ) :
    discreteGaussianCharFun s (t : ℂ) =
      charFun ((discreteGaussianMeasure 0 s).map (Int.cast : ℤ → ℝ)) t := by
  have hsum := hasSum_charFun_map_intCast_discreteGaussianMeasure 0 hs t
  rw [← hsum.tsum_eq]
  simp only [discreteGaussianCharFun_def, hs, ↓reduceIte]
  rw [← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [discreteGaussianWeightReal_def, sub_zero, Complex.ofReal_div]
  have hexp : ((t * (k : ℝ) : ℝ) * Complex.I) = Complex.I * (t : ℂ) * (k : ℂ) := by
    push_cast; ring
  rw [hexp]; ring

/-- Along the real axis, `discreteGaussianCharFun s t` has zero imaginary part. -/
theorem discreteGaussianCharFun_im_eq_zero (s t : ℝ) :
    (discreteGaussianCharFun s (t : ℂ)).im = 0 := by
  by_cases hs : 0 < s
  · have hconj : star (discreteGaussianCharFun s (t : ℂ)) = discreteGaussianCharFun s (t : ℂ) := by
      calc
        star (discreteGaussianCharFun s (t : ℂ))
            = star (charFun ((discreteGaussianMeasure 0 s).map (Int.cast : ℤ → ℝ)) t) := by
              rw [discreteGaussianCharFun_real_eq_charFun hs t]
        _ = charFun ((discreteGaussianMeasure 0 s).map (Int.cast : ℤ → ℝ)) (-t) :=
              (charFun_neg t).symm
        _ = discreteGaussianCharFun s ((-t : ℝ) : ℂ) :=
              (discreteGaussianCharFun_real_eq_charFun hs (-t)).symm
        _ = discreteGaussianCharFun s (t : ℂ) := by
              rw [Complex.ofReal_neg, discreteGaussianCharFun_neg]
    exact Complex.conj_eq_iff_im.mp hconj
  · simp [discreteGaussianCharFun_of_nonpos (not_lt.mp hs)]

/-- **Poisson-summation identity for the discrete Gaussian characteristic function**:
for `s > 0` and `z : ℂ`, `discreteGaussianCharFun s z` equals
`(√(2π) * s / Z(0, s)) * ∑' n : ℤ, exp (-s^2 (z - 2π n)^2 / 2)`. -/
theorem discreteGaussianCharFun_eq_poisson {s : ℝ} (hs : 0 < s) (z : ℂ) :
    discreteGaussianCharFun s z =
      ((Real.sqrt (2 * Real.pi) * s / Real.gaussianLatticeSum 0 s : ℝ) : ℂ) *
        ∑' n : ℤ, Complex.exp (-((s : ℂ) ^ 2 * (z - 2 * Real.pi * (n : ℂ)) ^ 2 / 2)) := by
  let a : ℂ := ((1 / (2 * Real.pi * s ^ 2) : ℝ) : ℂ)
  let b : ℂ := Complex.I * z / (2 * Real.pi)
  have ha_re : 0 < a.re := by rw [Complex.ofReal_re]; positivity
  have hps := Complex.tsum_exp_neg_quadratic ha_re b
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsqrt : (1 : ℂ) / a ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) * s : ℝ) : ℂ) := by
    dsimp [a]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    simpa [abs_of_pos hs] using Real.inv_cpow_half_gaussian hs.ne'
  have hlhs_term (k : ℤ) :
      Complex.exp (-Real.pi * a * (k : ℂ) ^ 2 + 2 * Real.pi * b * (k : ℂ)) =
        ((Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (k : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp only [a, b]; push_cast; field_simp
  have hIb : Complex.I * b = -z / (2 * Real.pi) := by
    simp only [b]; ring_nf; simp [Complex.I_sq]; ring
  have hrhs_term (n : ℤ) :
      Complex.exp (-Real.pi / a * ((n : ℂ) + Complex.I * b) ^ 2) =
        Complex.exp (-((s : ℂ) ^ 2 * (z - 2 * Real.pi * (n : ℂ)) ^ 2 / 2)) := by
    congr 1; simp only [a]; rw [hIb]; push_cast; field_simp; ring
  simp_rw [hlhs_term, hrhs_term, hsqrt] at hps
  simp only [discreteGaussianCharFun_def, hs, ↓reduceIte]
  rw [hps]; push_cast; ring

/-- Along the real axis, `discreteGaussianCharFun s t` has strictly positive real part when
`s > 0`. -/
theorem discreteGaussianCharFun_re_pos {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 < (discreteGaussianCharFun s (t : ℂ)).re := by
  rw [discreteGaussianCharFun_eq_poisson hs (t : ℂ)]
  have hterm (n : ℤ) :
      Complex.exp (-((s : ℂ) ^ 2 * ((t : ℂ) - 2 * Real.pi * (n : ℂ)) ^ 2 / 2)) =
        ((Real.exp (-s ^ 2 * (t - 2 * Real.pi * (n : ℝ)) ^ 2 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  simp_rw [hterm, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpre : 0 < Real.sqrt (2 * Real.pi) * s / Real.gaussianLatticeSum 0 s :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hs) (Real.gaussianLatticeSum_pos 0 hs.ne')
  have hsum : Summable fun n : ℤ ↦ Real.exp (-s ^ 2 * (t - 2 * Real.pi * (n : ℝ)) ^ 2 / 2) := by
    refine (Real.summable_pow_mul_exp_neg_sub_sq 0 (t / (2 * Real.pi))
      (by positivity : 1 / (2 * Real.pi * s) ≠ 0)).congr fun n ↦ ?_
    simp only [pow_zero, one_mul]; congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  exact mul_pos hpre (hsum.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _))

/-- Along the real axis, `‖discreteGaussianCharFun s t‖ ≤ 1` when `s > 0`. -/
theorem norm_discreteGaussianCharFun_le_one {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ‖discreteGaussianCharFun s (t : ℂ)‖ ≤ 1 := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hs
  rw [discreteGaussianCharFun_real_eq_charFun hs t]; exact norm_charFun_le_one t

/-- Along the real axis, `(discreteGaussianCharFun s t).re ≤ 1` when `s > 0`. -/
theorem discreteGaussianCharFun_re_le_one {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (discreteGaussianCharFun s (t : ℂ)).re ≤ 1 :=
  (Complex.re_le_norm _).trans (norm_discreteGaussianCharFun_le_one hs t)

end CharFun

section Monotonicity

private lemma tsum_pnat_intCast (f : ℝ → ℝ) :
    (∑' k : ℕ+, f ((k : ℤ) : ℝ)) = ∑' k : ℕ, f ((k : ℝ) + 1) := by
  simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℝ))

private lemma exp_neg_nat_lt {k : ℕ} (hk : k ≠ 0) :
    Real.exp (-(k : ℝ)) < ((2.7 : ℝ) ^ k)⁻¹ := by
  have he : (2.7 : ℝ) ^ k < (Real.exp 1) ^ k :=
    pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) hk
  rw [← Real.exp_natCast_mul, mul_one] at he
  rw [Real.exp_neg]; exact (inv_lt_inv₀ (Real.exp_pos _) (by positivity)).mpr he

private lemma abs_sin_nat_mul_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    |Real.sin ((n : ℝ) * x)| ≤ (n : ℝ) * Real.sin x := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((n : ℝ) * x) * Real.cos x + Real.cos ((n : ℝ) * x) * Real.sin x|
        ≤ |Real.sin ((n : ℝ) * x)| * |Real.cos x| +
            |Real.cos ((n : ℝ) * x)| * |Real.sin x| := by
          simpa [abs_mul] using abs_add_le
            (Real.sin ((n : ℝ) * x) * Real.cos x) (Real.cos ((n : ℝ) * x) * Real.sin x)
      _ ≤ (n : ℝ) * Real.sin x * 1 + 1 * Real.sin x := by
          rw [abs_of_pos hsin]; gcongr <;> exact Real.abs_cos_le_one _
      _ = ((n : ℝ) + 1) * Real.sin x := by ring

private lemma nat_add_two_sq_le_four_mul_three_pow (m : ℕ) :
    ((m : ℝ) + 2) ^ 2 ≤ 4 * (3 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 4 * (3 : ℝ) ^ (m + 1) = 3 * (4 * (3 : ℝ) ^ m) by ring, Nat.cast_succ]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private lemma sq_mul_exp_neg_sq_sub_one_le (m : ℕ) :
    ((m : ℝ) + 2) ^ 2 * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1)) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
  have hexp : Real.exp (-(((m : ℝ) + 2) ^ 2 - 1)) ≤ Real.exp (-3) * Real.exp (-4) ^ m := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]; nlinarith
  have h1 : Real.exp (-3) ≤ 1 / 16 := (exp_neg_nat_lt (k := 3) (by norm_num)).le.trans (by norm_num)
  have h2 : 3 * Real.exp (-4) ≤ 1 / 2 := by
    have hle := (exp_neg_nat_lt (k := 4) (by norm_num)).le; norm_num at hle ⊢; linarith
  calc ((m : ℝ) + 2) ^ 2 * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1))
      ≤ (4 * (3 : ℝ) ^ m) * (Real.exp (-3) * Real.exp (-4) ^ m) :=
        mul_le_mul (nat_add_two_sq_le_four_mul_three_pow m) hexp (Real.exp_pos _).le (by positivity)
    _ = (4 * Real.exp (-3)) * (3 * Real.exp (-4)) ^ m := by rw [mul_pow]; ring
    _ ≤ (4 * (1 / 16 : ℝ)) * (1 / 2 : ℝ) ^ m := by gcongr
    _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by norm_num

private lemma summable_sq_mul_exp_neg_sq_sub_one :
    Summable fun m : ℕ ↦ ((m : ℝ) + 2) ^ 2 * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1)) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)).of_nonneg_of_le
    (fun _ ↦ by positivity) sq_mul_exp_neg_sq_sub_one_le

private lemma tsum_sq_mul_exp_neg_sq_sub_one_lt_one :
    ∑' m : ℕ, ((m : ℝ) + 2) ^ 2 * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1)) < 1 := by
  have hgeom : Summable fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' m : ℕ, ((m : ℝ) + 2) ^ 2 * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1))
      ≤ ∑' m : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m :=
        summable_sq_mul_exp_neg_sq_sub_one.tsum_le_tsum sq_mul_exp_neg_sq_sub_one_le hgeom
    _ = 1 / 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ < 1 := by norm_num

private lemma summable_charFun_cos_nat {s : ℝ} (hs : s ≠ 0) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) := by
  have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 1 0 (by positivity : 0 < 2 * s ^ 2)
  refine (h.comp_injective (Nat.cast_injective.comp (add_left_injective 1))).congr fun k ↦ ?_
  simp only [Function.comp_apply, pow_one, sub_zero]; push_cast
  rw [abs_of_nonneg (by positivity)]

private lemma deriv_discreteGaussianCharFun_re_neg_small {s x : ℝ} (hs : 0 < s)
    (hs2 : s ^ 2 ≤ 1 / 2) (hx : x ∈ Set.Ioo 0 Real.pi) :
    ∃ d < 0, HasDerivAt (fun t : ℝ ↦ (discreteGaussianCharFun s (t : ℂ)).re) d x := by
  let g : ℕ → ℝ → ℝ := fun k t ↦
    Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) * Real.cos (((k : ℝ) + 1) * t)
  let g' : ℕ → ℝ → ℝ := fun k t ↦
    -(((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) * Real.sin (((k : ℝ) + 1) * t))
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2))
  have hg : ∀ k t, HasDerivAt (g k) (g' k t) t := fun k t ↦
    ((((hasDerivAt_id t).const_mul ((k : ℝ) + 1)).cos).const_mul _).congr_deriv
      (by simp [g']; ring)
  have hg' : ∀ k t, ‖g' k t‖ ≤ u k := fun k t ↦ by
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hg0 : Summable (g · 0) :=
    (summable_charFun_cos_nat hs.ne').of_norm_bounded fun k ↦ by
      simp only [g, mul_zero, Real.cos_zero, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  have htsum_deriv := hasDerivAt_tsum (summable_charFun_cos_nat hs.ne') hg hg' hg0 x
  have hfun : (fun t : ℝ ↦ (discreteGaussianCharFun s (t : ℂ)).re) =
      fun t : ℝ ↦ (1 + 2 * ∑' k : ℕ, g k t) / Real.gaussianLatticeSum 0 s := by
    ext t
    have hint_sum : Summable fun k : ℤ ↦
        Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) * Real.cos ((k : ℝ) * t) :=
      (Real.summable_pow_mul_exp_neg_sub_sq 0 0 hs.ne').of_norm_bounded fun k ↦ by
        simp only [pow_zero, one_mul, sub_zero, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat
      (fun k : ℤ ↦ by simp [Real.cos_neg]) hint_sum
    have hpnat : (∑' k : ℕ+, Real.exp (-((k : ℤ) : ℝ) ^ 2 / (2 * s ^ 2)) *
        Real.cos (((k : ℤ) : ℝ) * t)) = ∑' k : ℕ, g k t :=
      tsum_pnat_intCast (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * s ^ 2)) * Real.cos (r * t))
    have hre_char : (discreteGaussianCharFun s (t : ℂ)).re =
        (∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) * Real.cos ((k : ℝ) * t)) /
          Real.gaussianLatticeSum 0 s := by
      have hc : Summable fun k : ℤ ↦
          ((Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) := by
        refine (Real.summable_pow_mul_exp_neg_sub_sq 0 0 hs.ne').of_norm_bounded fun k ↦ ?_
        have harg : Complex.I * (t : ℂ) * (k : ℂ) = ((t * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, harg,
          Complex.norm_exp_ofReal_mul_I, mul_one]; simp
      simp only [discreteGaussianCharFun_def, hs, ↓reduceIte]
      rw [Complex.div_ofReal_re, Complex.re_tsum hc]
      refine congrArg (· / _) (tsum_congr fun k ↦ ?_)
      have harg : Complex.I * (t : ℂ) * (k : ℂ) = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [hre_char, hsplit, hpnat]; simp
  have hderiv : HasDerivAt (fun t : ℝ ↦ (discreteGaussianCharFun s (t : ℂ)).re)
      ((2 * ∑' k : ℕ, g' k x) / Real.gaussianLatticeSum 0 s) x := by
    rw [hfun]; exact (((htsum_deriv.const_mul 2).const_add 1).div_const _).congr_deriv (by ring)
  refine ⟨_, ?_, hderiv⟩
  suffices hpos : 0 < ∑' k : ℕ, ((k : ℝ) + 1) *
      Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) * Real.sin (((k : ℝ) + 1) * x) by
    rw [show (∑' k : ℕ, g' k x) = -(∑' k : ℕ, ((k : ℝ) + 1) *
        Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) * Real.sin (((k : ℝ) + 1) * x)) by
      rw [← tsum_neg]]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (neg_lt_zero.mpr hpos))
      (Real.gaussianLatticeSum_pos 0 hs.ne')
  have hsum_a : Summable fun k : ℕ ↦ ((k : ℝ) + 1) *
      Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) * Real.sin (((k : ℝ) + 1) * x) :=
    (summable_charFun_cos_nat hs.ne').of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  rw [hsum_a.tsum_eq_zero_add]
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h0_pos : 0 < Real.exp (-1 / (2 * s ^ 2)) * Real.sin x := mul_pos (Real.exp_pos _) hsin
  have hsum_tail : Summable fun m : ℕ ↦ ((m : ℝ) + 2) *
      Real.exp (-((m : ℝ) + 2) ^ 2 / (2 * s ^ 2)) * Real.sin (((m : ℝ) + 2) * x) :=
    (hsum_a.comp_injective (add_left_injective 1)).congr fun m ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  have hterm_le (m : ℕ) :
      ‖((m : ℝ) + 2) * Real.exp (-((m : ℝ) + 2) ^ 2 / (2 * s ^ 2)) *
          Real.sin (((m : ℝ) + 2) * x)‖ ≤
        Real.exp (-1 / (2 * s ^ 2)) * Real.sin x *
          (((m : ℝ) + 2) ^ 2 * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1))) := by
    have hsin_m : |Real.sin (((m : ℝ) + 2) * x)| ≤ ((m : ℝ) + 2) * Real.sin x := by
      simpa [Nat.cast_add] using abs_sin_nat_mul_le (m + 2) hx
    have hs2_ge : 1 ≤ 1 / (2 * s ^ 2) := (one_le_div (by positivity)).mpr (by linarith)
    have hexp_split : Real.exp (-((m : ℝ) + 2) ^ 2 / (2 * s ^ 2)) ≤
        Real.exp (-1 / (2 * s ^ 2)) * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonneg_left hs2_ge (by nlinarith : 0 ≤ ((m : ℝ) + 2) ^ 2 - 1)
      have hlhs : -((m : ℝ) + 2) ^ 2 / (2 * s ^ 2) =
          -1 / (2 * s ^ 2) - (((m : ℝ) + 2) ^ 2 - 1) * (1 / (2 * s ^ 2)) := by field_simp; ring
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (Real.exp_pos _)]
    calc
      ((m : ℝ) + 2) * Real.exp (-((m : ℝ) + 2) ^ 2 / (2 * s ^ 2)) *
          |Real.sin (((m : ℝ) + 2) * x)|
          ≤ ((m : ℝ) + 2) * (Real.exp (-1 / (2 * s ^ 2)) * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1))) *
              (((m : ℝ) + 2) * Real.sin x) := by gcongr
      _ = Real.exp (-1 / (2 * s ^ 2)) * Real.sin x *
            (((m : ℝ) + 2) ^ 2 * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1))) := by ring
  have hnorm_sum :
      |∑' m : ℕ, ((m : ℝ) + 2) * Real.exp (-((m : ℝ) + 2) ^ 2 / (2 * s ^ 2)) *
          Real.sin (((m : ℝ) + 2) * x)| ≤
        ∑' m : ℕ, ‖((m : ℝ) + 2) * Real.exp (-((m : ℝ) + 2) ^ 2 / (2 * s ^ 2)) *
          Real.sin (((m : ℝ) + 2) * x)‖ := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_tail.norm
  have htail_bound :
      |∑' m : ℕ, ((m : ℝ) + 2) * Real.exp (-((m : ℝ) + 2) ^ 2 / (2 * s ^ 2)) *
          Real.sin (((m : ℝ) + 2) * x)| ≤
        Real.exp (-1 / (2 * s ^ 2)) * Real.sin x *
          ∑' m : ℕ, ((m : ℝ) + 2) ^ 2 * Real.exp (-(((m : ℝ) + 2) ^ 2 - 1)) :=
    hnorm_sum.trans ((hsum_tail.norm.tsum_le_tsum hterm_le
      (summable_sq_mul_exp_neg_sq_sub_one.mul_left _)).trans_eq tsum_mul_left)
  have hlt := mul_lt_mul_of_pos_left tsum_sq_mul_exp_neg_sq_sub_one_lt_one h0_pos
  have hle_neg := (abs_le.mp htail_bound).1
  simp only [Nat.cast_zero, zero_add, one_pow, one_mul, Nat.cast_add, Nat.cast_one] at hle_neg ⊢
  rw [show (∑' m : ℕ, (((m : ℝ) + 1) + 1) * Real.exp (-(((m : ℝ) + 1) + 1) ^ 2 / (2 * s ^ 2)) *
      Real.sin ((((m : ℝ) + 1) + 1) * x)) =
      ∑' m : ℕ, ((m : ℝ) + 2) * Real.exp (-((m : ℝ) + 2) ^ 2 / (2 * s ^ 2)) *
        Real.sin (((m : ℝ) + 2) * x) from tsum_congr fun m ↦ by ring_nf]
  linarith

private lemma poisson_kernel_strictAntiOn {s : ℝ} (hs2 : 1 / 2 ≤ s ^ 2) :
    StrictAntiOn (fun y : ℝ ↦ y * Real.exp (-s ^ 2 * y ^ 2 / 2)) (Set.Ici (Real.sqrt 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop) fun y hy ↦ ?_
  rw [interior_Ici] at hy
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-s ^ 2 * t ^ 2 / 2))
      ((1 - s ^ 2 * y ^ 2) * Real.exp (-s ^ 2 * y ^ 2 / 2)) y :=
    ((hasDerivAt_id y).mul
      ((((hasDerivAt_id y).pow 2).const_mul (-s ^ 2)).div_const 2).exp).congr_deriv
        (by simp; ring)
  rw [hd.deriv]
  have hy_gt : Real.sqrt 2 < y := hy
  have hsqrt2 : 2 < y ^ 2 := by
    nlinarith [hy_gt, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)

private lemma poisson_weight_antitone_right {u c : ℝ} (hu : 1 / 2 ≤ u) :
    AntitoneOn (fun w : ℝ ↦ u * w * Real.exp (-u * (w - c) / 2)) (Set.Ici 4) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop) (by fun_prop) fun w hw ↦ ?_
  rw [interior_Ici] at hw
  have hd : HasDerivAt (fun t : ℝ ↦ u * t * Real.exp (-u * (t - c) / 2))
      (u * (1 - u * w / 2) * Real.exp (-u * (w - c) / 2)) w :=
    (((hasDerivAt_id w).const_mul u).mul
      ((((hasDerivAt_id w).sub_const c).const_mul (-u)).div_const 2).exp).congr_deriv
        (by simp; ring)
  rw [hd.deriv]
  have hw4 : 4 < w := hw
  have hmul : 1 ≤ u * w / 2 := by nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    (Real.exp_pos _).le

private lemma poisson_weight_antitone_left {w c : ℝ} (hwc : 4 ≤ w - c) (hw : 0 ≤ w) :
    AntitoneOn (fun u : ℝ ↦ u * w * Real.exp (-u * (w - c) / 2)) (Set.Ici (1 / 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hd : HasDerivAt (fun t : ℝ ↦ t * w * Real.exp (-t * (w - c) / 2))
      ((1 - u * (w - c) / 2) * w * Real.exp (-u * (w - c) / 2)) u :=
    (((hasDerivAt_id u).mul_const w).mul
      ((((hasDerivAt_id u).neg.mul_const (w - c)).div_const 2).exp)).congr_deriv (by simp; ring)
  rw [hd.deriv]
  have hu_gt : 1 / 2 < u := hu
  have hmul : 1 ≤ u * (w - c) / 2 := by nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw) (Real.exp_pos _).le

private lemma two_mul_add_three_halves_sq_le_six_pow (m : ℕ) :
    (2 * (m : ℝ) + 3 / 2) ^ 2 ≤ (9 / 4 : ℝ) * (6 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show (9 / 4 : ℝ) * (6 : ℝ) ^ (m + 1) = 6 * ((9 / 4 : ℝ) * (6 : ℝ) ^ m) by ring,
      Nat.cast_succ]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private lemma poisson_tail_factor_le (m : ℕ) :
    ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
        Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2) ≤
      (9 / 20 : ℝ) * (1 / 2 : ℝ) ^ m := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2 : (4 : ℝ) < Real.pi ^ 2 / 2 := by nlinarith
  have hsq : ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 ≤
      (9 * Real.pi ^ 2 / 4) * (6 : ℝ) ^ m := by
    rw [show 2 * ((m : ℝ) + 1) - 1 / 2 = 2 * (m : ℝ) + 3 / 2 by ring, mul_pow]
    nlinarith [two_mul_add_three_halves_sq_le_six_pow m, sq_nonneg Real.pi]
  have hexp : Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2) ≤
      Real.exp (-4) * Real.exp (-12) ^ m := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have hmn : 1 + 3 * (m : ℝ) ≤ ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hpi2.le (by positivity : 0 ≤ 1 + 3 * (m : ℝ))]
  have hfront : 9 * Real.pi ^ 2 / 4 * Real.exp (-4) ≤ 9 / 20 := by
    have hpi_b : 9 * Real.pi ^ 2 / 4 ≤ 9 * (3.15 : ℝ) ^ 2 / 4 := by nlinarith
    exact (mul_le_mul hpi_b (exp_neg_nat_lt (k := 4) (by norm_num)).le
      (by positivity) (by positivity)).trans (by norm_num)
  have hratio : 6 * Real.exp (-12) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (exp_neg_nat_lt (k := 12) (by norm_num)).le
      (by norm_num)).trans (by norm_num)
  calc ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
        Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2)
      ≤ ((9 * Real.pi ^ 2 / 4) * (6 : ℝ) ^ m) * (Real.exp (-4) * Real.exp (-12) ^ m) :=
        mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
    _ = (9 * Real.pi ^ 2 / 4 * Real.exp (-4)) * (6 * Real.exp (-12)) ^ m := by rw [mul_pow]; ring
    _ ≤ (9 / 20 : ℝ) * (1 / 2 : ℝ) ^ m := by gcongr

private lemma summable_poisson_tail_factor :
    Summable fun m : ℕ ↦ ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
      Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (9 / 20 : ℝ)).of_nonneg_of_le
    (fun _ ↦ by positivity) poisson_tail_factor_le

private lemma tsum_poisson_tail_factor_lt_one :
    ∑' m : ℕ, ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
        Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2) < 1 := by
  have hgeom : Summable fun m : ℕ ↦ (9 / 20 : ℝ) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' m : ℕ, ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
        Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2)
      ≤ ∑' m : ℕ, (9 / 20 : ℝ) * (1 / 2 : ℝ) ^ m :=
        summable_poisson_tail_factor.tsum_le_tsum poisson_tail_factor_le hgeom
    _ = 9 / 10 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ < 1 := by norm_num

private lemma summable_poisson_deriv {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Summable fun n : ℤ ↦ (x - 2 * Real.pi * (n : ℝ)) *
      Real.exp (-s ^ 2 * (x - 2 * Real.pi * (n : ℝ)) ^ 2 / 2) := by
  let σ : ℝ := 1 / (2 * Real.pi * s)
  have hσ : σ ≠ 0 := by positivity
  have h0 := (Real.summable_pow_mul_exp_neg_sub_sq 0 (x / (2 * Real.pi)) hσ).mul_left x
  have h1 := (Real.summable_pow_mul_exp_neg_sub_sq 1 (x / (2 * Real.pi)) hσ).mul_left
    (-(2 * Real.pi))
  refine (h0.add h1).congr fun n ↦ ?_
  have hexp : Real.exp (-((n : ℝ) - x / (2 * Real.pi)) ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-s ^ 2 * (x - 2 * Real.pi * (n : ℝ)) ^ 2 / 2) := by
    congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; simp only [σ]; field_simp; ring
  simp only [pow_zero, one_mul, pow_one, hexp]; ring

private lemma poisson_deriv_pair_bound {s x : ℝ} (hs2 : 1 / 2 ≤ s ^ 2)
    (hx_pos : 0 < x) (hx_lt : x < Real.pi / 2) (m : ℕ) :
    ((2 * Real.pi * ((m : ℝ) + 1) - x) *
        Real.exp (-s ^ 2 * (2 * Real.pi * ((m : ℝ) + 1) - x) ^ 2 / 2) -
      (2 * Real.pi * ((m : ℝ) + 1) + x) *
        Real.exp (-s ^ 2 * (2 * Real.pi * ((m : ℝ) + 1) + x) ^ 2 / 2)) ≤
      (x * Real.exp (-s ^ 2 * x ^ 2 / 2)) *
        (((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
          Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2)) := by
  let K : ℝ → ℝ := fun y ↦ y * Real.exp (-s ^ 2 * y ^ 2 / 2)
  let yL : ℝ := 2 * Real.pi * ((m : ℝ) + 1) - x
  let yR : ℝ := 2 * Real.pi * ((m : ℝ) + 1) + x
  have hy0 : (2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi ≤ yL := by simp only [yL]; linarith
  have hK_deriv : ∀ y, HasDerivAt K
      (-(s ^ 2 * y ^ 2 - 1) * Real.exp (-s ^ 2 * y ^ 2 / 2)) y := fun y ↦
    ((hasDerivAt_id y).mul
      ((((hasDerivAt_id y).pow 2).const_mul (-s ^ 2)).div_const 2).exp).congr_deriv
        (by simp; ring)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope K _ (by linarith : yL < yR)
    (fun y _ ↦ (hK_deriv y).continuousAt.continuousWithinAt) fun y _ ↦ hK_deriv y
  have hpi_gt3 : (3 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d2
  have hy0_gt : 3 * Real.pi / 2 ≤ (2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi := by
    nlinarith [Real.pi_pos]
  have hξ_ge : (2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi ≤ ξ := hy0.trans hξ_mem.1.le
  have hξ2_ge : ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 ≤ ξ ^ 2 := by
    nlinarith [hy0_gt, Real.pi_pos]
  have hc_eq : ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 - Real.pi ^ 2 / 4 =
      2 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 := by ring
  have h_4le : 4 ≤ ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 := by nlinarith [hy0_gt, hpi_gt3]
  have h_4le_diff : 4 ≤ ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 - Real.pi ^ 2 / 4 := by
    rw [hc_eq]; nlinarith [hpi_gt3, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hF := (poisson_weight_antitone_right (c := Real.pi ^ 2 / 4) hs2 h_4le
    (h_4le.trans hξ2_ge) hξ2_ge).trans
      (poisson_weight_antitone_left h_4le_diff (by positivity) le_rfl hs2 hs2)
  have hx2_le : x ^ 2 ≤ Real.pi ^ 2 / 4 := by nlinarith
  have hexp_x : Real.exp (-s ^ 2 * ξ ^ 2 / 2) ≤
      Real.exp (-s ^ 2 * (ξ ^ 2 - Real.pi ^ 2 / 4) / 2) * Real.exp (-s ^ 2 * x ^ 2 / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg s]
  have h_deriv_neg_bound :
      (s ^ 2 * ξ ^ 2 - 1) * Real.exp (-s ^ 2 * ξ ^ 2 / 2) ≤
        (1 / 2) * (((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
          Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2)) *
          Real.exp (-s ^ 2 * x ^ 2 / 2) :=
    calc (s ^ 2 * ξ ^ 2 - 1) * Real.exp (-s ^ 2 * ξ ^ 2 / 2)
        ≤ s ^ 2 * ξ ^ 2 * Real.exp (-s ^ 2 * ξ ^ 2 / 2) := by gcongr; linarith
      _ ≤ (s ^ 2 * ξ ^ 2 * Real.exp (-s ^ 2 * (ξ ^ 2 - Real.pi ^ 2 / 4) / 2)) *
            Real.exp (-s ^ 2 * x ^ 2 / 2) := by
            linarith [mul_le_mul_of_nonneg_left hexp_x (by positivity : 0 ≤ s ^ 2 * ξ ^ 2)]
      _ ≤ ((1 / 2) * ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
            Real.exp (-(1 / 2) * (((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 -
              Real.pi ^ 2 / 4) / 2)) * Real.exp (-s ^ 2 * x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hF (Real.exp_pos _).le
      _ = _ := by
          rw [hc_eq, show -(1 / 2 : ℝ) * (2 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) *
              Real.pi ^ 2) / 2 =
            -((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2 by ring]; ring
  have hdiff_y : yR - yL = 2 * x := by simp only [yR, yL]; ring
  have h_slope : K yL - K yR = (2 * x) * ((s ^ 2 * ξ ^ 2 - 1) * Real.exp (-s ^ 2 * ξ ^ 2 / 2)) := by
    have h := (eq_div_iff (by linarith : yR - yL ≠ 0)).mp hξ_eq; linarith
  change K yL - K yR ≤ _; rw [h_slope]
  calc 2 * x * ((s ^ 2 * ξ ^ 2 - 1) * Real.exp (-s ^ 2 * ξ ^ 2 / 2))
      ≤ 2 * x * ((1 / 2) * (((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
          Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2)) *
          Real.exp (-s ^ 2 * x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h_deriv_neg_bound (by linarith)
    _ = (x * Real.exp (-s ^ 2 * x ^ 2 / 2)) * (((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
          Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2)) := by ring

private lemma poisson_deriv_sum_pos {s x : ℝ} (hs : 0 < s) (hs2 : 1 / 2 ≤ s ^ 2)
    (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 < ∑' n : ℤ, (x - 2 * Real.pi * (n : ℝ)) *
      Real.exp (-s ^ 2 * (x - 2 * Real.pi * (n : ℝ)) ^ 2 / 2) := by
  let K : ℝ → ℝ := fun y ↦ y * Real.exp (-s ^ 2 * y ^ 2 / 2)
  let a : ℤ → ℝ := fun n ↦ K (x - 2 * Real.pi * (n : ℝ))
  have ha_sum : Summable a := summable_poisson_deriv hs x
  have hK_odd (y : ℝ) : K (-y) = -K y := by simp [K]
  have hsqrt2_lt_pi2 : Real.sqrt 2 < Real.pi / 2 := by
    have hpi : (3 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hK_anti := poisson_kernel_strictAntiOn hs2
  rcases le_or_gt (Real.pi / 2) x with hx_hi | hx_lo
  · let b : ℤ → ℝ := fun n ↦ a (-n)
    have hb_pos : Summable fun k : ℕ ↦ b (k : ℤ) :=
      ha_sum.comp_injective (neg_injective.comp Nat.cast_injective)
    have hb_neg : Summable fun k : ℕ ↦ b (-((k : ℤ) + 1)) :=
      (ha_sum.comp_injective (add_left_injective 1 |>.comp Nat.cast_injective)).congr
        fun k ↦ by simp [b]
    have hsplit : ∑' n : ℤ, a n = ∑' k : ℕ, (a (-(k : ℤ)) + a ((k : ℤ) + 1)) := by
      calc ∑' n : ℤ, a n = ∑' n : ℤ, b n := ((Equiv.neg ℤ).tsum_eq a).symm
        _ = (∑' k : ℕ, b (k : ℤ)) + ∑' k : ℕ, b (-((k : ℤ) + 1)) :=
              tsum_of_nat_of_neg_add_one hb_pos hb_neg
        _ = ∑' k : ℕ, (a (-(k : ℤ)) + a ((k : ℤ) + 1)) := by
              rw [← hb_pos.tsum_add hb_neg]; exact tsum_congr fun k ↦ by simp [b]
    have hpair_pos (k : ℕ) : 0 < a (-(k : ℤ)) + a ((k : ℤ) + 1) := by
      have h1 : Real.sqrt 2 ≤ 2 * Real.pi * (k : ℝ) + x := by
        have hk : (0 : ℝ) ≤ 2 * Real.pi * (k : ℝ) := by positivity
        linarith [hsqrt2_lt_pi2]
      have h2 : 2 * Real.pi * (k : ℝ) + x < 2 * Real.pi * ((k : ℝ) + 1) - x := by linarith [hx.2]
      have hlt := hK_anti h1 (h1.trans h2.le) h2
      have ha1 : a (-(k : ℤ)) = K (2 * Real.pi * (k : ℝ) + x) := by
        simp only [a, Int.cast_neg, Int.cast_natCast]; congr 1; ring
      have ha2 : a ((k : ℤ) + 1) = -K (2 * Real.pi * ((k : ℝ) + 1) - x) := by
        simp only [a, Int.cast_add, Int.cast_natCast, Int.cast_one]; rw [← hK_odd]; congr 1; ring
      rw [ha1, ha2]; linarith
    rw [hsplit]
    exact (hb_pos.add (hb_neg.congr fun k ↦ by simp [b])).tsum_pos
      (fun k ↦ (hpair_pos k).le) 0 (hpair_pos 0)
  · have hpos_sum : Summable fun m : ℕ ↦ a ((m : ℤ) + 1) :=
      ha_sum.comp_injective (add_left_injective 1 |>.comp Nat.cast_injective)
    have hneg_sum : Summable fun m : ℕ ↦ a (-((m : ℤ) + 1)) :=
      ha_sum.comp_injective fun m n h ↦ by omega
    have hsplit : ∑' n : ℤ, a n =
        a 0 + ∑' m : ℕ, (a (-((m : ℤ) + 1)) + a ((m : ℤ) + 1)) := by
      rw [tsum_of_add_one_of_neg_add_one hpos_sum hneg_sum]
      calc (∑' m : ℕ, a ((m : ℤ) + 1)) + a 0 + ∑' m : ℕ, a (-((m : ℤ) + 1))
          = a 0 + ((∑' m : ℕ, a (-((m : ℤ) + 1))) + ∑' m : ℕ, a ((m : ℤ) + 1)) := by abel
        _ = a 0 + ∑' m : ℕ, (a (-((m : ℤ) + 1)) + a ((m : ℤ) + 1)) := by
            rw [hneg_sum.tsum_add hpos_sum]
    rw [hsplit]
    have ha0 : a 0 = K x := by simp [a, K]
    have hKx_pos : 0 < K x := mul_pos hx.1 (Real.exp_pos _)
    let c_fac : ℕ → ℝ := fun m ↦
      ((2 * ((m : ℝ) + 1) - 1 / 2) * Real.pi) ^ 2 *
        Real.exp (-((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) * Real.pi ^ 2 / 2)
    have hpair_bound (m : ℕ) : -(a (-((m : ℤ) + 1)) + a ((m : ℤ) + 1)) ≤ K x * c_fac m := by
      have h1 : a (-((m : ℤ) + 1)) = K (2 * Real.pi * ((m : ℝ) + 1) + x) := by
        simp only [a, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]; congr 1; ring
      have h2 : a ((m : ℤ) + 1) = -K (2 * Real.pi * ((m : ℝ) + 1) - x) := by
        simp only [a, Int.cast_add, Int.cast_natCast, Int.cast_one]; rw [← hK_odd]; congr 1; ring
      rw [h1, h2, show -(K (2 * Real.pi * ((m : ℝ) + 1) + x) +
          -K (2 * Real.pi * ((m : ℝ) + 1) - x)) =
          K (2 * Real.pi * ((m : ℝ) + 1) - x) - K (2 * Real.pi * ((m : ℝ) + 1) + x) by ring]
      exact poisson_deriv_pair_bound hs2 hx.1 hx_lo m
    have htsum_bound : -(∑' m : ℕ, (a (-((m : ℤ) + 1)) + a ((m : ℤ) + 1))) ≤
        K x * ∑' m : ℕ, c_fac m := by
      rw [← tsum_neg, ← tsum_mul_left]
      exact (hneg_sum.add hpos_sum).neg.tsum_le_tsum hpair_bound
        (summable_poisson_tail_factor.mul_left (K x))
    have hlt_kx : K x * ∑' m : ℕ, c_fac m < K x := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left tsum_poisson_tail_factor_lt_one hKx_pos
    rw [ha0]; linarith

private lemma deriv_discreteGaussianCharFun_re_neg_large {s x : ℝ} (hs : 0 < s)
    (hs2 : 1 / 2 ≤ s ^ 2) (hx : x ∈ Set.Ioo 0 Real.pi) :
    ∃ d < 0, HasDerivAt (fun t : ℝ ↦ (discreteGaussianCharFun s (t : ℂ)).re) d x := by
  let g : ℤ → ℝ → ℝ := fun n t ↦ Real.exp (-s ^ 2 * (t - 2 * Real.pi * (n : ℝ)) ^ 2 / 2)
  let g' : ℤ → ℝ → ℝ := fun n t ↦
    -s ^ 2 * (t - 2 * Real.pi * (n : ℝ)) * Real.exp (-s ^ 2 * (t - 2 * Real.pi * (n : ℝ)) ^ 2 / 2)
  let u : ℤ → ℝ := fun n ↦
    s ^ 2 * (2 * Real.pi * |(n : ℝ)| + Real.pi) *
      Real.exp (Real.pi ^ 2 * s ^ 2 / 2) * Real.exp (-s ^ 2 * Real.pi ^ 2 * (n : ℝ) ^ 2)
  have hu_sum : Summable u := by
    have hb : 0 < 1 / (s ^ 2 * Real.pi ^ 2) := by positivity
    have h0 := (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 0 hb).mul_left
      (s ^ 2 * Real.pi * Real.exp (Real.pi ^ 2 * s ^ 2 / 2))
    have h1 := (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 1 0 hb).mul_left
      (s ^ 2 * 2 * Real.pi * Real.exp (Real.pi ^ 2 * s ^ 2 / 2))
    refine (h0.add h1).congr fun n ↦ ?_
    have hexp : Real.exp (-((n : ℝ) - 0) ^ 2 / (1 / (s ^ 2 * Real.pi ^ 2))) =
        Real.exp (-s ^ 2 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by congr 1; field_simp; ring
    simp only [pow_zero, pow_one, one_mul, hexp]; ring
  have hg : ∀ n t, t ∈ Set.Ioo 0 Real.pi → HasDerivAt (g n) (g' n t) t := fun n t _ ↦
    ((((((hasDerivAt_id t).sub_const (2 * Real.pi * (n : ℝ))).pow 2).const_mul
      (-s ^ 2)).div_const 2).exp).congr_deriv (by simp [g']; ring)
  have hg' : ∀ n t, t ∈ Set.Ioo 0 Real.pi → ‖g' n t‖ ≤ u n := fun n t ht ↦ by
    have hdist : |t - 2 * Real.pi * (n : ℝ)| ≤ 2 * Real.pi * |(n : ℝ)| + Real.pi := by
      calc |t - 2 * Real.pi * (n : ℝ)| ≤ |t| + |2 * Real.pi * (n : ℝ)| := abs_sub _ _
        _ ≤ Real.pi + 2 * Real.pi * |(n : ℝ)| := by
            rw [abs_of_pos ht.1, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            linarith [ht.2]
        _ = 2 * Real.pi * |(n : ℝ)| + Real.pi := add_comm _ _
    have hexp : Real.exp (-s ^ 2 * (t - 2 * Real.pi * (n : ℝ)) ^ 2 / 2) ≤
        Real.exp (Real.pi ^ 2 * s ^ 2 / 2) * Real.exp (-s ^ 2 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsq : (2 * Real.pi * (n : ℝ)) ^ 2 ≤ 2 * (t - 2 * Real.pi * (n : ℝ)) ^ 2 + 2 * t ^ 2 :=
        by nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ) - 2 * t)]
      have ht2 : t ^ 2 ≤ Real.pi ^ 2 := by nlinarith [ht.1, ht.2]
      nlinarith [sq_nonneg s]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_ne_zero hs.ne'),
      abs_of_pos (Real.exp_pos _)]
    calc s ^ 2 * |t - 2 * Real.pi * (n : ℝ)| *
          Real.exp (-s ^ 2 * (t - 2 * Real.pi * (n : ℝ)) ^ 2 / 2)
        ≤ s ^ 2 * (2 * Real.pi * |(n : ℝ)| + Real.pi) *
            (Real.exp (Real.pi ^ 2 * s ^ 2 / 2) *
              Real.exp (-s ^ 2 * Real.pi ^ 2 * (n : ℝ) ^ 2)) := by gcongr
      _ = u n := by dsimp [u]; ring
  have hsum0 : Summable (g · (Real.pi / 2)) := by
    refine (Real.summable_pow_mul_exp_neg_sub_sq 0 (1 / 4)
      (by positivity : 1 / (2 * Real.pi * s) ≠ 0)).congr fun n ↦ ?_
    simp only [g, pow_zero, one_mul]
    congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hg hg' ⟨by positivity, by linarith [Real.pi_pos]⟩ hsum0 hx
  have hfun : (fun t : ℝ ↦ (discreteGaussianCharFun s (t : ℂ)).re) =
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi) * s / Real.gaussianLatticeSum 0 s) *
        ∑' n : ℤ, g n t := by
    ext t; rw [discreteGaussianCharFun_eq_poisson hs (t : ℂ)]
    have hterm (n : ℤ) :
        Complex.exp (-((s : ℂ) ^ 2 * ((t : ℂ) - 2 * Real.pi * (n : ℂ)) ^ 2 / 2)) =
          ((g n t : ℝ) : ℂ) := by
      simp only [g]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp_rw [hterm, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hderiv := (htsum_deriv.const_mul
    (Real.sqrt (2 * Real.pi) * s / Real.gaussianLatticeSum 0 s)).congr_deriv rfl
  rw [← hfun] at hderiv; refine ⟨_, ?_, hderiv⟩
  have hpre : 0 < Real.sqrt (2 * Real.pi) * s / Real.gaussianLatticeSum 0 s :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hs) (Real.gaussianLatticeSum_pos 0 hs.ne')
  have hsum_neg : ∑' n : ℤ, g' n x = -s ^ 2 * ∑' n : ℤ, (x - 2 * Real.pi * (n : ℝ)) *
      Real.exp (-s ^ 2 * (x - 2 * Real.pi * (n : ℝ)) ^ 2 / 2) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by simp only [g']; ring
  rw [hsum_neg]
  exact mul_neg_of_pos_of_neg hpre
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hs.ne'))
      (poisson_deriv_sum_pos hs hs2 hx))

/-- On `[0, π]`, the real characteristic function `t ↦ (discreteGaussianCharFun s t).re` is
strictly decreasing for every `s > 0`. -/
theorem discreteGaussianCharFun_strictAntiOn_Icc {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (fun t : ℝ ↦ (discreteGaussianCharFun s (t : ℂ)).re) (Set.Icc 0 Real.pi) := by
  have hcont : Continuous fun t : ℝ ↦ (discreteGaussianCharFun s (t : ℂ)).re :=
    Complex.continuous_re.comp ((differentiable_discreteGaussianCharFun hs).continuous.comp
      Complex.continuous_ofReal)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rcases le_total (s ^ 2) (1 / 2) with hs2 | hs2
  · obtain ⟨d, hd_neg, hd⟩ := deriv_discreteGaussianCharFun_re_neg_small hs hs2 hx
    rwa [hd.deriv]
  · obtain ⟨d, hd_neg, hd⟩ := deriv_discreteGaussianCharFun_re_neg_large hs hs2 hx
    rwa [hd.deriv]

/-- On `[-π, 0]`, the real characteristic function `t ↦ (discreteGaussianCharFun s t).re` is
strictly increasing for every `s > 0`. -/
theorem discreteGaussianCharFun_strictMonoOn_Icc {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (fun t : ℝ ↦ (discreteGaussianCharFun s (t : ℂ)).re)
      (Set.Icc (-Real.pi) 0) := by
  intro x hx y hy hxy
  have hneg_x : -x ∈ Set.Icc 0 Real.pi := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hneg_y : -y ∈ Set.Icc 0 Real.pi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [Complex.ofReal_neg, discreteGaussianCharFun_neg] using
    discreteGaussianCharFun_strictAntiOn_Icc hs hneg_y hneg_x (by linarith)

end Monotonicity

section VarianceAndCumulant

/-- For every `s > 0`, the variance of `(Int.cast : ℤ → ℝ)` under `discreteGaussianMeasure 0 s`
is strictly positive. -/
theorem variance_pos_discreteGaussianMeasure {s : ℝ} (hs : 0 < s) :
    0 < variance (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 s) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hs
  have hmean : ∫ k : ℤ, (k : ℝ) ∂discreteGaussianMeasure 0 s = 0 :=
    integral_intCast_discreteGaussianMeasure_of_two_mul_eq_intCast 0 hs (m := 0) (by norm_num)
  have hL2 : MemLp (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 s) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (integrable_pow_intCast_discreteGaussianMeasure 0 s 2)
  rw [variance_eq_sub hL2, hmean]
  have hsq : ((Int.cast : ℤ → ℝ) ^ 2) = fun k : ℤ ↦ (k : ℝ) ^ 2 := rfl
  rw [hsq, integral_pow_intCast_discreteGaussianMeasure 0 hs 2]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  have hsum := Real.summable_pow_mul_exp_neg_sub_sq 2 0 hs.ne'
  refine div_pos ?_ (Real.gaussianLatticeSum_pos 0 hs.ne')
  simpa only [sub_zero] using
    hsum.tsum_pos (fun k ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) 1 (by positivity)

private lemma k_pow_four_ge_sq (k : ℤ) : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs k).mpr (Int.one_le_abs hk)
    nlinarith [sq_nonneg (k : ℝ)]

private lemma nat_succ_sq_le_four_pow (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k by ring, Nat.cast_succ]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma second_moment_lt_one_third {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 ≤ 1 / 4) :
    ∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s < 1 / 3 := by
  rw [integral_pow_intCast_discreteGaussianMeasure 0 hs 2]
  have hZ_ge_one : 1 ≤ Real.gaussianLatticeSum 0 s := by
    rw [Real.gaussianLatticeSum_def]
    have hsum : Summable fun n : ℤ ↦ Real.exp (-(n : ℝ) ^ 2 / (2 * s ^ 2)) :=
      (Real.summable_pow_mul_exp_neg_sub_sq 0 0 hs.ne').congr fun n ↦ by simp
    simpa using hsum.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le
  have hnum_lt : (∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * s ^ 2))) < 1 / 3 := by
    have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k : ℤ ↦ by simp)
      (Real.summable_pow_mul_exp_neg_sub_sq 2 0 hs.ne')
    have hpnat : (∑' k : ℕ+, ((k : ℤ) : ℝ) ^ 2 *
        Real.exp (-(((k : ℤ) : ℝ) - 0) ^ 2 / (2 * s ^ 2))) =
        ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) := by
      simpa [sub_zero] using
        tsum_pnat_intCast (fun r : ℝ ↦ r ^ 2 * Real.exp (-r ^ 2 / (2 * s ^ 2)))
    rw [hsplit, hpnat]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self,
      neg_zero, zero_div, Real.exp_zero, mul_one, zero_add, nsmul_eq_mul, Nat.cast_ofNat]
    have hterm (k : ℕ) :
        ((k : ℝ) + 1) ^ 2 * Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) ≤
          Real.exp (-2) * (1 / 10 : ℝ) ^ k := by
      have hs2_ge : 2 ≤ 1 / (2 * s ^ 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hexp1 : Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) ≤
          Real.exp (-2 * ((k : ℝ) + 1) ^ 2) := by
        rw [Real.exp_le_exp]
        have hmul := mul_le_mul_of_nonneg_left hs2_ge (sq_nonneg ((k : ℝ) + 1))
        linarith [show -((k : ℝ) + 1) ^ 2 / (2 * s ^ 2) =
          -(((k : ℝ) + 1) ^ 2 * (1 / (2 * s ^ 2))) by ring]
      have hexp2 : Real.exp (-2 * ((k : ℝ) + 1) ^ 2) ≤ Real.exp (-2) * Real.exp (-4) ^ k := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]; nlinarith
      have hratio : 4 * Real.exp (-4) ≤ 1 / 10 :=
        (mul_le_mul_of_nonneg_left (exp_neg_nat_lt (k := 4) (by norm_num)).le
          (by norm_num)).trans (by norm_num)
      calc
        ((k : ℝ) + 1) ^ 2 * Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2))
            ≤ (4 : ℝ) ^ k * (Real.exp (-2) * Real.exp (-4) ^ k) :=
              mul_le_mul (nat_succ_sq_le_four_pow k) (hexp1.trans hexp2) (Real.exp_pos _).le
                (by positivity)
        _ = Real.exp (-2) * (4 * Real.exp (-4)) ^ k := by rw [mul_pow]; ring
        _ ≤ Real.exp (-2) * (1 / 10 : ℝ) ^ k := by gcongr
    have hgeom : Summable fun k : ℕ ↦ Real.exp (-2) * (1 / 10 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h_tsum_le :
        ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2)) ≤
          Real.exp (-2) * (10 / 9 : ℝ) :=
      ((hgeom.of_nonneg_of_le (fun _ ↦ by positivity) hterm).tsum_le_tsum hterm hgeom).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    have he_b : Real.exp (-2) ≤ ((2.7 : ℝ) ^ 2)⁻¹ := by
      simpa using (exp_neg_nat_lt (k := 2) (by norm_num)).le
    calc
      2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * Real.exp (-((k : ℝ) + 1) ^ 2 / (2 * s ^ 2))
          ≤ 2 * (Real.exp (-2) * (10 / 9 : ℝ)) := mul_le_mul_of_nonneg_left h_tsum_le two_pos.le
      _ ≤ 2 * (((2.7 : ℝ) ^ 2)⁻¹ * (10 / 9 : ℝ)) := by gcongr
      _ < 1 / 3 := by norm_num
  exact (div_le_div_of_nonneg_left (tsum_nonneg fun _ ↦ by positivity) one_pos
    hZ_ge_one).trans_lt (by rwa [div_one])

private lemma iteratedDeriv_tsum_of_contDiff_bound {f : ℕ → ℝ → ℝ} {v : ℕ → ℕ → ℝ} {N : ℕ∞}
    (hf : ∀ n, ContDiff ℝ N (f n)) (hv : ∀ k : ℕ, (k : ℕ∞) ≤ N → Summable (v k))
    (h'f : ∀ (k n : ℕ) (x : ℝ), (k : ℕ∞) ≤ N → ‖iteratedDeriv k (f n) x‖ ≤ v k n)
    {k : ℕ} (hk : (k : ℕ∞) ≤ N) (x : ℝ) :
    iteratedDeriv k (fun y ↦ ∑' n : ℕ, f n y) x = ∑' n : ℕ, iteratedDeriv k (f n) x := by
  have hF := iteratedFDeriv_tsum_apply hf hv (fun k' n x' hk' ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact h'f k' n x' hk') hk x
  have hsumF : Summable fun n : ℕ ↦ iteratedFDeriv ℝ k (f n) x :=
    (hv k hk).of_norm_bounded fun n ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact h'f k n x hk
  change (iteratedFDeriv ℝ k (fun y ↦ ∑' n : ℕ, f n y) x) (fun _ ↦ 1) =
    ∑' n : ℕ, (iteratedFDeriv ℝ k (f n) x) (fun _ ↦ 1)
  rw [hF]; exact tsum_apply hsumF fun _ ↦ 1

private lemma summable_theta_series {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * q ^ ((n + 1) ^ 2) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hgeom : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * q ^ (n + 1) :=
    ((summable_pow_mul_geometric_of_norm_lt_one k hnorm).comp_injective
      (add_left_injective 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  exact hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)) (by positivity)

private lemma iteratedDeriv_cos (k : ℕ) :
    iteratedDeriv k Real.cos = fun x ↦ Real.cos (x + (k : ℝ) * (Real.pi / 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext x
    have hd : HasDerivAt (fun y ↦ Real.cos (y + (k : ℝ) * (Real.pi / 2)))
        (-Real.sin (x + (k : ℝ) * (Real.pi / 2))) x :=
      (((hasDerivAt_id x).add_const _).cos).congr_deriv (by simp)
    rw [hd.deriv, Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi_div_two]

private lemma log_iteratedDeriv_four_at_zero {h : ℝ → ℝ} (h_cd : ContDiff ℝ ∞ h)
    (h_pos : ∀ c, 0 < h c) (hh1 : iteratedDeriv 1 h 0 = 0) (hh3 : iteratedDeriv 3 h 0 = 0) :
    (h 0) ^ 2 * iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 =
      h 0 * iteratedDeriv 4 h 0 - 3 * (iteratedDeriv 2 h 0) ^ 2 := by
  have h_log_cd : ContDiff ℝ ∞ (fun c ↦ Real.log (h c)) := h_cd.log fun c ↦ (h_pos c).ne'
  let u : ℝ → ℝ := deriv (fun c ↦ Real.log (h c))
  have hu_cd : ContDiff ℝ ∞ u := h_log_cd.iterate_deriv 1
  have hmul_eq : deriv h = h * u := by
    ext c
    have hd_log : HasDerivAt (fun x ↦ Real.log (h x)) (deriv h c / h c) c :=
      ((h_cd.differentiable (by simp)).differentiableAt.hasDerivAt).log (h_pos c).ne'
    change deriv h c = h c * deriv (fun x ↦ Real.log (h x)) c
    rw [hd_log.deriv, mul_div_cancel₀ _ (h_pos c).ne']
  have hu0 : u 0 = 0 := by
    have h0 := congrFun hmul_eq 0
    rw [Pi.mul_apply, ← iteratedDeriv_one, hh1] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (h_pos 0).ne'
  have h_cd_at (n : ℕ) : ContDiffAt ℝ n h 0 :=
    (h_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hu_cd_at (n : ℕ) : ContDiffAt ℝ n u 0 :=
    (hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hu1 : iteratedDeriv 1 u 0 = iteratedDeriv 2 h 0 / h 0 := by
    have h1 := congrFun (congrArg (iteratedDeriv 1) hmul_eq) 0
    rw [← iteratedDeriv_succ', iteratedDeriv_mul (h_cd_at 1) (hu_cd_at 1),
      Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, one_mul, Nat.choose_self,
      tsub_self, iteratedDeriv_zero, hh1, zero_mul, add_zero] at h1
    exact eq_div_of_mul_eq (h_pos 0).ne' (by linarith)
  have h3 := congrFun (congrArg (iteratedDeriv 3) hmul_eq) 0
  rw [← iteratedDeriv_succ', iteratedDeriv_mul (h_cd_at 3) (hu_cd_at 3),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h3
  have hc31 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
  have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
  simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, one_mul, hc31, hc32,
    Nat.choose_self, tsub_self, show (3 - 1 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl,
    iteratedDeriv_zero, hh1, hh3, hu0, zero_mul, mul_zero, add_zero] at h3
  have hu3 : iteratedDeriv 3 u 0 = iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 :=
    congrFun (iteratedDeriv_succ' (n := 3) (f := fun c ↦ Real.log (h c))).symm 0
  rw [hu1, hu3] at h3
  have hmul := congrArg (fun t ↦ h 0 * t) h3
  field_simp [(h_pos 0).ne'] at hmul; linarith

private lemma cumulant_four_pos_large {s : ℝ} (hs : 0 < s) (hs2 : 1 / 5 ≤ s ^ 2) :
    0 < cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianMeasure 0 s) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hs
  let q : ℝ := Real.exp (-2 * Real.pi ^ 2 * s ^ 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt_one : q < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_mul, neg_mul, neg_lt_zero]; positivity)
  have hq_le : q ≤ 1 / 19 := by
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
    have h_exp : -2 * Real.pi ^ 2 * s ^ 2 ≤ -((3 : ℕ) : ℝ) := by norm_num; nlinarith
    exact (Real.exp_le_exp.mpr h_exp).trans
      ((exp_neg_nat_lt (k := 3) (by norm_num)).le.trans (by norm_num))
  let hterm : ℕ → ℝ → ℝ := fun n c ↦
    q ^ ((n + 1) ^ 2) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * c)
  let h : ℝ → ℝ := fun c ↦ 1 + 2 * ∑' n : ℕ, hterm n c
  let S : ℕ → ℝ := fun p ↦ ∑' n : ℕ, ((n : ℝ) + 1) ^ p * q ^ ((n + 1) ^ 2)
  have hterm_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (hterm n) := fun n ↦ by dsimp [hterm]; fun_prop
  let v : ℕ → ℕ → ℝ := fun k n ↦ (2 * Real.pi) ^ k * (((n : ℝ) + 1) ^ k * q ^ ((n + 1) ^ 2))
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → Summable (v k) := fun k _ ↦
    (summable_theta_series hq_pos.le hq_lt_one k).mul_left _
  have hterm_bound : ∀ (k n : ℕ) (x : ℝ), (k : ℕ∞) ≤ ⊤ →
      ‖iteratedDeriv k (hterm n) x‖ ≤ v k n := fun k n x _ ↦ by
    have hid : iteratedDeriv k (hterm n) x =
        q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ k *
          iteratedDeriv k Real.cos (2 * Real.pi * ((n : ℝ) + 1) * x) := by
      change iteratedDeriv k (fun y ↦ q ^ ((n + 1) ^ 2) *
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * y)) x = _
      rw [iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_comp_const_mul Real.contDiff_cos (2 * Real.pi * ((n : ℝ) + 1))) x]
      ring
    rw [hid, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), iteratedDeriv_cos]
    refine (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq ?_
    dsimp [v]; rw [mul_pow]; ring
  have hsum_cd : ContDiff ℝ ∞ fun c ↦ ∑' n : ℕ, hterm n c :=
    contDiff_tsum hterm_cd hv_sum fun k n x hk ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hterm_bound k n x hk
  have h_cd : ContDiff ℝ ∞ h := contDiff_const.add (contDiff_const.mul hsum_cd)
  have h_eq_lattice (c : ℝ) :
      Real.gaussianLatticeSum c s = (Real.sqrt (2 * Real.pi) * s) * h c := by
    rw [Real.gaussianLatticeSum_eq_cosineSeries c s, abs_of_pos hs]
    congr 1; simp only [h, hterm, q]
    congr 2; refine tsum_congr fun n ↦ ?_
    rw [← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have h_pos (c : ℝ) : 0 < h c := by
    have h1 := Real.gaussianLatticeSum_pos c hs.ne'; rw [h_eq_lattice c] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have h_log_cd : ContDiff ℝ ∞ (fun c ↦ Real.log (h c)) := h_cd.log fun c ↦ (h_pos c).ne'
  have h_cgf_eq : cgf (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 s) =
      fun t : ℝ ↦ (s ^ 2 / 2 * t ^ 2 + (Real.log (Real.sqrt (2 * Real.pi) * s) -
        Real.log (Real.gaussianLatticeSum 0 s))) + Real.log (h (s ^ 2 * t)) := by
    ext t
    rw [cgf_intCast_discreteGaussianMeasure 0 hs t, zero_mul, zero_add, zero_add,
      h_eq_lattice (s ^ 2 * t), Real.log_mul (by positivity) (h_pos _).ne']; ring
  have h_quad_4 : iteratedDeriv 4 (fun t : ℝ ↦ s ^ 2 / 2 * t ^ 2 +
      (Real.log (Real.sqrt (2 * Real.pi) * s) - Real.log (Real.gaussianLatticeSum 0 s))) 0 = 0 := by
    rw [iteratedDeriv_fun_add (by fun_prop) contDiffAt_const, iteratedDeriv_const,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; simp
  have h_cum : cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianMeasure 0 s) =
      (s ^ 2) ^ 4 * iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 := by
    have h_log_4 : ContDiff ℝ 4 (fun c ↦ Real.log (h c)) :=
      h_log_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    have h_sum_4 : iteratedDeriv 4 (fun t : ℝ ↦ (s ^ 2 / 2 * t ^ 2 +
        (Real.log (Real.sqrt (2 * Real.pi) * s) - Real.log (Real.gaussianLatticeSum 0 s))) +
        Real.log (h (s ^ 2 * t))) 0 =
        iteratedDeriv 4 (fun t : ℝ ↦ s ^ 2 / 2 * t ^ 2 +
          (Real.log (Real.sqrt (2 * Real.pi) * s) - Real.log (Real.gaussianLatticeSum 0 s))) 0 +
        iteratedDeriv 4 (fun t : ℝ ↦ Real.log (h (s ^ 2 * t))) 0 :=
      iteratedDeriv_fun_add (by fun_prop)
        ((h_log_4.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    have h_comp : iteratedDeriv 4 (fun t : ℝ ↦ Real.log (h (s ^ 2 * t))) 0 =
        (s ^ 2) ^ 4 * iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 := by
      simpa only [mul_zero] using congrFun (iteratedDeriv_comp_const_mul h_log_4 (s ^ 2)) 0
    rw [cumulant_def, h_cgf_eq, h_sum_4, h_quad_4, zero_add, h_comp]
  have h_deriv_k (k : ℕ) :
      iteratedDeriv k h 0 = (if k = 0 then 1 else 0) +
        2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ k *
          iteratedDeriv k Real.cos 0 := by
    have hts := iteratedDeriv_tsum_of_contDiff_bound hterm_cd hv_sum hterm_bound
      (le_top : (k : ℕ∞) ≤ ⊤) 0
    have hterm_val (n : ℕ) : iteratedDeriv k (hterm n) 0 =
        q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ k * iteratedDeriv k Real.cos 0 := by
      change iteratedDeriv k (fun y ↦ q ^ ((n + 1) ^ 2) *
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * y)) 0 = _
      rw [iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_comp_const_mul Real.contDiff_cos (2 * Real.pi * ((n : ℝ) + 1))) 0,
        mul_zero]; ring
    have hcd_sum : ContDiffAt ℝ k (fun c ↦ 2 * ∑' n : ℕ, hterm n c) 0 :=
      (contDiff_const.mul (hsum_cd.of_le (WithTop.coe_le_coe.mpr le_top))).contDiffAt
    change iteratedDeriv k (fun c ↦ 1 + 2 * ∑' n : ℕ, hterm n c) 0 = _
    rw [iteratedDeriv_fun_add contDiffAt_const hcd_sum, iteratedDeriv_const_mul_field, hts]
    simp_rw [hterm_val]
    rcases eq_or_ne k 0 with rfl | hk <;> simp [iteratedDeriv_const, *]
  have hcos2 : iteratedDeriv 2 Real.cos 0 = -1 := by
    rw [iteratedDeriv_cos]; dsimp
    rw [zero_add, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have hcos4 : iteratedDeriv 4 Real.cos 0 = 1 := by
    rw [iteratedDeriv_cos]; dsimp
    rw [zero_add, show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi]
  have hh1 : iteratedDeriv 1 h 0 = 0 := by rw [h_deriv_k 1, iteratedDeriv_cos]; simp
  have hh2 : iteratedDeriv 2 h 0 = -8 * Real.pi ^ 2 * S 2 := by
    rw [h_deriv_k 2, hcos2]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]
    rw [show (∑' n : ℕ, q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ 2 * (-1)) =
      -4 * Real.pi ^ 2 * S 2 by rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring]; ring
  have hh3 : iteratedDeriv 3 h 0 = 0 := by
    rw [h_deriv_k 3, iteratedDeriv_cos]
    simp [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hh4 : iteratedDeriv 4 h 0 = 32 * Real.pi ^ 4 * S 4 := by
    rw [h_deriv_k 4, hcos4]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]
    rw [show (∑' n : ℕ, q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ 4 * 1) =
      16 * Real.pi ^ 4 * S 4 by rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring]; ring
  have h_log4 : (h 0) ^ 2 * iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 =
      32 * Real.pi ^ 4 * (h 0 * S 4 - 6 * S 2 ^ 2) := by
    rw [log_iteratedDeriv_four_at_zero h_cd h_pos hh1 hh3, hh4, hh2]; ring
  have hS0_nonneg : 0 ≤ S 0 := tsum_nonneg fun _ ↦ by positivity
  have hh0_ge_one : 1 ≤ h 0 := by linarith [show h 0 = 1 + 2 * S 0 by simp [h, hterm, S]]
  have hS4_ge_q : q ≤ S 4 := by
    simpa [S] using (summable_theta_series hq_pos.le hq_lt_one 4).le_tsum 0 fun _ _ ↦ by positivity
  have hS2_le : S 2 ≤ 11 / 10 * q := by
    have hterm2 (n : ℕ) : ((n : ℝ) + 1) ^ 2 * q ^ ((n + 1) ^ 2) ≤ q * (1 / 100 : ℝ) ^ n := by
      have hq_pow : q ^ ((n + 1) ^ 2) ≤ q * (q ^ 3) ^ n := by
        rw [← pow_mul, ← pow_succ']
        exact pow_le_pow_of_le_one hq_pos.le hq_lt_one.le
          (by rw [sq]; nlinarith [Nat.le_mul_self n])
      have hratio : 4 * q ^ 3 ≤ 1 / 100 := by linarith [pow_le_pow_left₀ hq_pos.le hq_le 3]
      calc ((n : ℝ) + 1) ^ 2 * q ^ ((n + 1) ^ 2)
          ≤ (4 : ℝ) ^ n * (q * (q ^ 3) ^ n) :=
            mul_le_mul (nat_succ_sq_le_four_pow n) hq_pow (by positivity) (by positivity)
        _ = q * (4 * q ^ 3) ^ n := by rw [mul_pow]; ring
        _ ≤ q * (1 / 100 : ℝ) ^ n := by gcongr
    have hgeom : Summable fun n : ℕ ↦ q * (1 / 100 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc S 2 ≤ ∑' n : ℕ, q * (1 / 100 : ℝ) ^ n :=
          (summable_theta_series hq_pos.le hq_lt_one 2).tsum_le_tsum hterm2 hgeom
      _ = q * (100 / 99 : ℝ) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      _ ≤ 11 / 10 * q := by linarith
  have hS2_nonneg : 0 ≤ S 2 := tsum_nonneg fun _ ↦ by positivity
  have hdiff_pos : 0 < h 0 * S 4 - 6 * S 2 ^ 2 := by
    have h6 : 6 * S 2 ^ 2 ≤ 6 * (11 / 10 * q) ^ 2 := by gcongr
    have hsq : q ^ 2 ≤ (1 / 19 : ℝ) * q := by nlinarith
    nlinarith [mul_le_mul hh0_ge_one hS4_ge_q hq_pos.le (by linarith)]
  have hlog4_pos : 0 < iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 := by
    have hmul_pos : 0 < (h 0) ^ 2 * iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 := by
      rw [h_log4]; exact mul_pos (by positivity) hdiff_pos
    exact pos_of_mul_pos_right hmul_pos (sq_nonneg _)
  rw [h_cum]; exact mul_pos (pow_pos (sq_pos_of_ne_zero hs.ne') 4) hlog4_pos

/-- **Strict positivity of the discrete Gaussian fourth cumulant**: for every `s > 0`,
`0 < cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianMeasure 0 s)`. -/
theorem cumulant_four_pos_discreteGaussianMeasure {s : ℝ} (hs : 0 < s) :
    0 < cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianMeasure 0 s) := by
  rcases le_or_gt (s ^ 2) (1 / 4) with hs2 | hs2
  · have := isProbabilityMeasure_discreteGaussianMeasure 0 hs
    have hzero : 0 ∈ interior
        (integrableExpSet (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 s)) := by simp
    have hmean : ∫ k : ℤ, (k : ℝ) ∂discreteGaussianMeasure 0 s = 0 :=
      integral_intCast_discreteGaussianMeasure_of_two_mul_eq_intCast 0 hs (m := 0) (by norm_num)
    rw [cumulant_four_eq_centralMoment hzero]
    have hc4 : centralMoment (Int.cast : ℤ → ℝ) 4 (discreteGaussianMeasure 0 s) =
        ∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 s := by simp [centralMoment, hmean]
    have hc2 : centralMoment (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 s) =
        ∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s := by simp [centralMoment, hmean]
    rw [hc4, hc2]
    have h2_le_4 : ∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s ≤
        ∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 s :=
      integral_mono (integrable_pow_intCast_discreteGaussianMeasure 0 s 2)
        (integrable_pow_intCast_discreteGaussianMeasure 0 s 4) k_pow_four_ge_sq
    have hm2_pos : 0 < ∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s := by
      have hvar := variance_pos_discreteGaussianMeasure hs
      have hL2 : MemLp (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 s) :=
        (memLp_two_iff_integrable_sq (by fun_prop)).mpr
          (integrable_pow_intCast_discreteGaussianMeasure 0 s 2)
      rw [variance_eq_sub hL2, hmean] at hvar; simpa using hvar
    nlinarith [second_moment_lt_one_third hs hs2]
  · exact cumulant_four_pos_large hs (by linarith)

end VarianceAndCumulant

section Witnesses

/-- Positive non-vacuity witness at `s = 1`: `discreteGaussianMeasure 0 1` has sub-Gaussian MGF
with variance proxy `1`, exponential tail at `t = 1`, positive real characteristic function,
strict decrease from `0` to `π`, positive variance, and positive fourth cumulant. -/
theorem discreteGaussianSubgaussian_witness :
    HasSubgaussianMGF (Int.cast : ℤ → ℝ) 1 (discreteGaussianMeasure 0 1) ∧
    (discreteGaussianMeasure 0 1).real {k : ℤ | (1 : ℝ) < (k : ℝ)} ≤ Real.exp (-1 / 2) ∧
    0 < (discreteGaussianCharFun 1 (1 : ℂ)).re ∧
    (discreteGaussianCharFun 1 (Real.pi : ℂ)).re < (discreteGaussianCharFun 1 0).re ∧
    0 < variance (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 1) ∧
    0 < cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianMeasure 0 1) := by
  have h1 : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := Nonneg.ext (by norm_num)
  refine ⟨h1 ▸ hasSubgaussianMGF_discreteGaussianMeasure zero_le_one, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using discreteGaussianMeasure_real_gt_le zero_lt_one zero_le_one
  · exact discreteGaussianCharFun_re_pos zero_lt_one 1
  · exact discreteGaussianCharFun_strictAntiOn_Icc zero_lt_one ⟨le_rfl, Real.pi_pos.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos
  · exact variance_pos_discreteGaussianMeasure zero_lt_one
  · exact cumulant_four_pos_discreteGaussianMeasure zero_lt_one

/-- Negative and boundary sharpness witnesses: at `s = 0` the characteristic function collapses to
`0` while variance and fourth cumulant vanish; at `s = 1` and `t = -1 < 0` the one-sided tail
probability strictly exceeds `exp (-(-1)^2 / 2)`. -/
theorem discreteGaussianCharFun_nonpos_witness :
    discreteGaussianCharFun 0 (1 : ℂ) = 0 ∧
    variance (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 0) = 0 ∧
    cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianMeasure 0 0) = 0 ∧
    Real.exp (-(-1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) <
      (discreteGaussianMeasure 0 1).real {k : ℤ | (-1 : ℝ) ≤ (k : ℝ)} := by
  refine ⟨discreteGaussianCharFun_of_nonpos le_rfl _, ?_, ?_, ?_⟩
  · simp [discreteGaussianMeasure_of_nonpos]
  · simp [discreteGaussianMeasure_of_nonpos]
  · have := isProbabilityMeasure_discreteGaussianMeasure 0 zero_lt_one
    have hcomp_set : ({k : ℤ | (-1 : ℝ) ≤ (k : ℝ)})ᶜ = {k : ℤ | (k : ℝ) ≤ -2} := by
      ext k; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      refine ⟨fun hk ↦ ?_, fun hk ↦ by linarith⟩
      have hk' : k < -1 := by exact_mod_cast hk
      exact_mod_cast (by omega : k ≤ -2)
    have hsymm : (discreteGaussianMeasure 0 1).real {k : ℤ | (k : ℝ) ≤ -2} =
        (discreteGaussianMeasure 0 1).real {k : ℤ | (2 : ℝ) ≤ (k : ℝ)} := by
      have hmap : (discreteGaussianMeasure 0 1).map Neg.neg = discreteGaussianMeasure 0 1 := by
        simp [map_neg_discreteGaussianMeasure 0 1]
      have hpre : Neg.neg ⁻¹' {k : ℤ | (k : ℝ) ≤ -2} = {k : ℤ | (2 : ℝ) ≤ (k : ℝ)} := by
        ext k; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Int.cast_neg]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      conv_lhs => rw [← hmap]
      rw [map_measureReal_apply (by fun_prop) (MeasurableSet.of_discrete), hpre]
    have htail2 : (discreteGaussianMeasure 0 1).real {k : ℤ | (2 : ℝ) ≤ (k : ℝ)} ≤
        Real.exp (-2) := by
      have h := discreteGaussianMeasure_real_ge_le zero_lt_one (t := 2) (by norm_num)
      norm_num at h; exact h
    have hcompl_eq : (discreteGaussianMeasure 0 1).real {k : ℤ | (-1 : ℝ) ≤ (k : ℝ)} =
        1 - (discreteGaussianMeasure 0 1).real {k : ℤ | (2 : ℝ) ≤ (k : ℝ)} := by
      have hm := measureReal_compl (μ := discreteGaussianMeasure 0 1)
        (s := {k : ℤ | (-1 : ℝ) ≤ (k : ℝ)}) MeasurableSet.of_discrete
      rw [probReal_univ, hcomp_set, hsymm] at hm; linarith
    have hexp_neg2 : Real.exp (-2) < 1 / 7 :=
      (exp_neg_nat_lt (k := 2) (by norm_num)).trans (by norm_num)
    have hexp_neg_half : Real.exp (-1 / 2) < 6 / 7 := by
      have hsq : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by rw [← Real.exp_natCast_mul]; ring_nf
      have hlt : Real.exp (-1) < (6 / 7 : ℝ) ^ 2 := by
        simpa using (exp_neg_nat_lt (k := 1) (by norm_num)).trans
          (by norm_num : ((2.7 : ℝ) ^ 1)⁻¹ < (6 / 7 : ℝ) ^ 2)
      nlinarith [Real.exp_pos (-1 / 2)]
    rw [hcompl_eq, show -(-1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -1 / 2 by norm_num]
    linarith

end Witnesses

end ProbabilityTheory

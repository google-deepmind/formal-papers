module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.IrwinHall.PDF
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rayleigh Three-Dimensional Unit-Sphere Random Walk Radial Density

This module defines the probability distribution of the sum of `n` independent uniformly
distributed unit vectors on the two-sphere `S² ⊂ EuclideanSpace ℝ (Fin 3)` (Rayleigh's freely
jointed chain / random flight in `ℝ³`), together with its closed-form piecewise polynomial radial
density and oscillatory `sinc`-integral representation, and establishes global continuity, compact
support, strict interior positivity, nonnegativity, and the spherical-shell radial recursion
connecting successive step counts via the Irwin–Hall spline density.

## Main declarations

* `ProbabilityTheory.uniformSphereSumMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_uniformSphereSumMeasure`: distribution of the sum
  `∑ i : Fin n, x i` of `n` independent uniform points on the unit sphere in
  `EuclideanSpace ℝ (Fin 3)` and its `IsProbabilityMeasure` instance.
* `ProbabilityTheory.rayleighWalkDensity`: Rayleigh–Treloar closed-form radial density on `ℝ³`
  for `n ≥ 3` unit steps.
* `ProbabilityTheory.rayleighWalkIntegralDensity`: Rayleigh's `sinc`-integral representation of
  the radial density on `ℝ³`.
* `ProbabilityTheory.rayleighWalkDensity_neg`,
  `ProbabilityTheory.rayleighWalkDensity_eq_zero_of_natCast_le`,
  `ProbabilityTheory.continuous_rayleighWalkDensity`,
  `ProbabilityTheory.rayleighWalkDensity_pos_of_lt`,
  `ProbabilityTheory.rayleighWalkDensity_nonneg`: evenness, compact support in `(-n, n)`, global
  continuity on `ℝ`, strict positivity on `[0, n)`, and nonnegativity on `[0, ∞)`.
* `ProbabilityTheory.intervalIntegral_mul_rayleighWalkDensity`,
  `ProbabilityTheory.rayleighWalkDensity_succ_eq_intervalIntegral`: antiderivative formula for
  `s ↦ s * rayleighWalkDensity n s` in terms of `TauCeti.Probability.irwinHallPDFReal` and the
  spherical-shell convolution recursion expressing `rayleighWalkDensity (n + 1) r` as an interval
  integral of `s * rayleighWalkDensity n s` over `[|r - 1|, r + 1]`.

## References

* Jason Cantarella, Tetsuo Deguchi, Clayton Shonkwiler, Erica Uehara, *Random graph embeddings
  with general edge potentials*, arXiv:2205.09049 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Section 1: Definitions and basic API -/

/-- Distribution on `EuclideanSpace ℝ (Fin 3)` of the sum `∑ i : Fin n, x i` of `n` independent
uniformly distributed vectors on the unit two-sphere `S² ⊂ ℝ³`. -/
def uniformSphereSumMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (Measure.pi fun _ : Fin n ↦
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
    (fun x ↦ ∑ i, (x i : EuclideanSpace ℝ (Fin 3)))

/-- Unapplied unfolding formula for `ProbabilityTheory.uniformSphereSumMeasure`. -/
theorem uniformSphereSumMeasure_def (n : ℕ) :
    uniformSphereSumMeasure n =
      (Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
        (fun x ↦ ∑ i, (x i : EuclideanSpace ℝ (Fin 3))) := by
  rfl

private lemma continuous_sum_unitSphere_coe (n : ℕ) :
    Continuous (fun x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ∑ i, (x i : EuclideanSpace ℝ (Fin 3))) := by
  fun_prop

@[simp]
theorem uniformSphereSumMeasure_apply {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : MeasurableSet s) :
    uniformSphereSumMeasure n s =
      (Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
        ((fun x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ∑ i, (x i : EuclideanSpace ℝ (Fin 3))) ⁻¹' s) :=
  Measure.map_apply (continuous_sum_unitSphere_coe n).measurable hs

/-- The `n`-step unit-sphere random walk law on `ℝ³` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_uniformSphereSumMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformSphereSumMeasure n) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := by infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (continuous_sum_unitSphere_coe n).aemeasurable).mpr
    inferInstance

/-- Rayleigh–Treloar radial Lebesgue density on `ℝ³` of the `n`-step uniform unit-sphere walk
evaluated at radius `r`. For `n < 3` the walk has no three-dimensional Lebesgue density and the
chosen value is `0`. At `r = 0` and `n ≥ 3`, the truncated powers `(x)_+^(n - 3)` use the standard
positive-part convention `if 0 < x then x ^ (n - 3) else 0`, which coincides with
`max x 0 ^ (n - 3)` for all `n ≥ 4` and avoids `0 ^ 0 = 1` at `n = 3`. -/
def rayleighWalkDensity (n : ℕ) (r : ℝ) : ℝ :=
  if n < 3 then 0
  else if r = 0 then
    ((n - 1 : ℝ) * (n - 2 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi)) *
      ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
          ((if 0 < (n : ℝ) - 2 * k - 2 then ((n : ℝ) - 2 * k - 2) ^ (n - 3) else 0) -
            (if 0 < (n : ℝ) - 2 * k then ((n : ℝ) - 2 * k) ^ (n - 3) else 0))
  else
    ((n - 1 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi * r)) *
      ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
          (max ((n : ℝ) + r - 2 * k - 2) 0 ^ (n - 2) - max ((n : ℝ) + r - 2 * k) 0 ^ (n - 2))

/-- Unapplied unfolding formula for `ProbabilityTheory.rayleighWalkDensity`. -/
theorem rayleighWalkDensity_def (n : ℕ) :
    rayleighWalkDensity n = fun r ↦
      if n < 3 then 0
      else if r = 0 then
        ((n - 1 : ℝ) * (n - 2 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi)) *
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
              ((if 0 < (n : ℝ) - 2 * k - 2 then ((n : ℝ) - 2 * k - 2) ^ (n - 3) else 0) -
                (if 0 < (n : ℝ) - 2 * k then ((n : ℝ) - 2 * k) ^ (n - 3) else 0))
      else
        ((n - 1 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi * r)) *
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
              (max ((n : ℝ) + r - 2 * k - 2) 0 ^ (n - 2) -
                max ((n : ℝ) + r - 2 * k) 0 ^ (n - 2)) := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.rayleighWalkDensity`. -/
theorem rayleighWalkDensity_apply (n : ℕ) (r : ℝ) :
    rayleighWalkDensity n r =
      if n < 3 then 0
      else if r = 0 then
        ((n - 1 : ℝ) * (n - 2 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi)) *
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
              ((if 0 < (n : ℝ) - 2 * k - 2 then ((n : ℝ) - 2 * k - 2) ^ (n - 3) else 0) -
                (if 0 < (n : ℝ) - 2 * k then ((n : ℝ) - 2 * k) ^ (n - 3) else 0))
      else
        ((n - 1 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi * r)) *
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
              (max ((n : ℝ) + r - 2 * k - 2) 0 ^ (n - 2) -
                max ((n : ℝ) + r - 2 * k) 0 ^ (n - 2)) := by
  rfl

/-- For `n < 3`, `rayleighWalkDensity n` vanishes identically. -/
@[simp]
theorem rayleighWalkDensity_of_lt_three {n : ℕ} (hn : n < 3) (r : ℝ) :
    rayleighWalkDensity n r = 0 := by
  simp [rayleighWalkDensity, hn]

private lemma ite_pos_pow_eq_max_pow {m : ℕ} (hm : m ≠ 0) (x : ℝ) :
    (if 0 < x then x ^ m else 0) = max x 0 ^ m := by
  split_ifs with hx
  · rw [max_eq_left hx.le]
  · rw [max_eq_right (not_lt.mp hx), zero_pow hm]

/-- At `r = 0` and `4 ≤ n`, `rayleighWalkDensity n 0` is given by the differentiated alternating
sum of positive-part powers `max _ 0 ^ (n - 3)`. -/
theorem rayleighWalkDensity_zero_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    rayleighWalkDensity n 0 =
      ((n - 1 : ℝ) * (n - 2 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi)) *
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
            (max ((n : ℝ) - 2 * k - 2) 0 ^ (n - 3) - max ((n : ℝ) - 2 * k) 0 ^ (n - 3)) := by
  have hlt : ¬ n < 3 := by omega
  have hm : n - 3 ≠ 0 := by omega
  simp only [rayleighWalkDensity, hlt, ↓reduceIte, ite_pos_pow_eq_max_pow hm]

/-- Away from the origin (`r ≠ 0`) for `3 ≤ n`, `rayleighWalkDensity n r` is given by the
alternating sum of positive-part powers `max _ 0 ^ (n - 2)`. -/
theorem rayleighWalkDensity_of_ne_zero {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : r ≠ 0) :
    rayleighWalkDensity n r =
      ((n - 1 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi * r)) *
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
            (max ((n : ℝ) + r - 2 * k - 2) 0 ^ (n - 2) -
              max ((n : ℝ) + r - 2 * k) 0 ^ (n - 2)) := by
  have hlt : ¬ n < 3 := by omega
  simp [rayleighWalkDensity, hlt, hr]

/-- At `n = 3` and `r = 0`, the three-step walk radial density equals `1 / (8 * π)`. -/
@[simp]
theorem rayleighWalkDensity_three_zero :
    rayleighWalkDensity 3 0 = 1 / (8 * Real.pi) := by
  simp only [rayleighWalkDensity, show ¬ (3 : ℕ) < 3 by decide, ↓reduceIte, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

/-- On the unit core `|r| ≤ 1`, the three-step walk radial density is constant and equal to
`1 / (8 * π)`. -/
theorem rayleighWalkDensity_three_of_abs_le_one {r : ℝ} (hr : |r| ≤ 1) :
    rayleighWalkDensity 3 r = 1 / (8 * Real.pi) := by
  by_cases hr0 : r = 0
  · subst hr0
    exact rayleighWalkDensity_three_zero
  · obtain ⟨hr_ge, hr_le⟩ := abs_le.mp hr
    rw [rayleighWalkDensity_of_ne_zero (by decide) hr0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, pow_one]
    norm_num
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 3 + r - 2),
      max_eq_left (by linarith : (0 : ℝ) ≤ 3 + r),
      max_eq_right (by linarith : 3 + r - 2 - 2 ≤ 0),
      max_eq_right (by linarith : 3 + r - 4 - 2 ≤ 0),
      max_eq_right (by linarith : 3 + r - 4 ≤ 0)]
    field_simp [Real.pi_ne_zero, hr0]
    ring

/-- Rayleigh's Fourier-integral representation of the radial density on `ℝ³` for `n ≥ 3` steps:
for `r ≠ 0` it is the Bochner integral `(2 π² r)⁻¹ ∫_{0}^{∞} s sin(r s) sinc(s)ⁿ ds`, while at
`r = 0` it is the improper limit `lim_{R → ∞} (2 π²)⁻¹ ∫_{0}^{R} s² sinc(s)ⁿ ds` (which coincides
with the Bochner integral `(2 π²)⁻¹ ∫_{0}^{∞} s² sinc(s)ⁿ ds` for all `n ≥ 4`, and equals
`1 / (8 π)` at the conditionally convergent case `n = 3`). -/
def rayleighWalkIntegralDensity (n : ℕ) (r : ℝ) : ℝ :=
  if n < 3 then 0
  else if r = 0 then
    limUnder atTop fun R : ℝ ↦
      (1 / (2 * Real.pi ^ 2)) * ∫ s in (0 : ℝ)..R, s ^ 2 * Real.sinc s ^ n
  else
    (1 / (2 * Real.pi ^ 2 * r)) *
      ∫ s in Set.Ioi (0 : ℝ), s * Real.sin (r * s) * Real.sinc s ^ n

/-- Unapplied unfolding formula for `ProbabilityTheory.rayleighWalkIntegralDensity`. -/
theorem rayleighWalkIntegralDensity_def (n : ℕ) :
    rayleighWalkIntegralDensity n = fun r ↦
      if n < 3 then 0
      else if r = 0 then
        limUnder atTop fun R : ℝ ↦
          (1 / (2 * Real.pi ^ 2)) * ∫ s in (0 : ℝ)..R, s ^ 2 * Real.sinc s ^ n
      else
        (1 / (2 * Real.pi ^ 2 * r)) *
          ∫ s in Set.Ioi (0 : ℝ), s * Real.sin (r * s) * Real.sinc s ^ n := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.rayleighWalkIntegralDensity`. -/
theorem rayleighWalkIntegralDensity_apply (n : ℕ) (r : ℝ) :
    rayleighWalkIntegralDensity n r =
      if n < 3 then 0
      else if r = 0 then
        limUnder atTop fun R : ℝ ↦
          (1 / (2 * Real.pi ^ 2)) * ∫ s in (0 : ℝ)..R, s ^ 2 * Real.sinc s ^ n
      else
        (1 / (2 * Real.pi ^ 2 * r)) *
          ∫ s in Set.Ioi (0 : ℝ), s * Real.sin (r * s) * Real.sinc s ^ n := by
  rfl

/-- For `n < 3`, `rayleighWalkIntegralDensity n` vanishes identically. -/
@[simp]
theorem rayleighWalkIntegralDensity_of_lt_three {n : ℕ} (hn : n < 3) (r : ℝ) :
    rayleighWalkIntegralDensity n r = 0 := by
  simp [rayleighWalkIntegralDensity, hn]

/-- Away from the origin (`r ≠ 0`) for `3 ≤ n`, `rayleighWalkIntegralDensity n r` is given by
`(1 / (2 * π ^ 2 * r)) * ∫ s in Ioi 0, s * sin(r * s) * sinc(s) ^ n`. -/
theorem rayleighWalkIntegralDensity_of_ne_zero {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : r ≠ 0) :
    rayleighWalkIntegralDensity n r =
      (1 / (2 * Real.pi ^ 2 * r)) *
        ∫ s in Set.Ioi (0 : ℝ), s * Real.sin (r * s) * Real.sinc s ^ n := by
  have hlt : ¬ n < 3 := by omega
  simp [rayleighWalkIntegralDensity, hlt, hr]

/-! ### Section 2: Irwin–Hall derivative reduction, support, continuity, and strict positivity -/

private def irwinHallPDFDeriv (n : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) *
    max (x - j) 0 ^ (n - 2)) / (n - 2).factorial

private lemma hasDerivAt_max_sub_zero_pow {m : ℕ} (hm : 2 ≤ m) (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max (y - c) 0 ^ m) ((m : ℝ) * max (x - c) 0 ^ (m - 1)) x := by
  rcases lt_trichotomy c x with hcx | rfl | hxc
  · have hev : (fun y : ℝ ↦ (y - c) ^ m) =ᶠ[𝓝 x] fun y : ℝ ↦ max (y - c) 0 ^ m := by
      filter_upwards [isOpen_Ioi.mem_nhds hcx] with y hy
      rw [max_eq_left (sub_nonneg.mpr (le_of_lt hy))]
    have hd : HasDerivAt (fun y : ℝ ↦ (y - c) ^ m) ((m : ℝ) * (x - c) ^ (m - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const c).pow m
    rw [mul_one, ← max_eq_left (sub_nonneg.mpr hcx.le)] at hd
    exact hd.congr_of_eventuallyEq hev.symm
  · rw [sub_self, max_self, zero_pow (by omega : m - 1 ≠ 0), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| ^ (m - 1)) := continuous_abs.pow (m - 1)
      have hc0 : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (m - 1))) :=
        hc.continuousAt.tendsto
      rw [abs_zero, zero_pow (by omega : m - 1 ≠ 0)] at hc0
      exact tendsto_nhdsWithin_of_tendsto_nhds hc0
    refine squeeze_zero_norm (fun t ↦ ?_) h0
    simp only [smul_eq_mul, add_sub_cancel_left, sub_self, max_self,
      zero_pow (by omega : m ≠ 0), sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases ht : 0 < t
    · rw [max_eq_left ht.le, abs_of_pos (pow_pos ht m), abs_of_pos ht]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      simp only [Nat.add_sub_cancel, pow_succ', inv_mul_cancel_left₀ ht.ne', le_refl]
    · rw [max_eq_right (not_lt.mp ht), zero_pow (by omega : m ≠ 0), abs_zero, mul_zero]
      positivity
  · have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 x] fun y : ℝ ↦ max (y - c) 0 ^ m := by
      filter_upwards [isOpen_Iio.mem_nhds hxc] with y hy
      rw [max_eq_right (sub_nonpos.mpr (le_of_lt hy)), zero_pow (by omega : m ≠ 0)]
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have h0 : (m : ℝ) * max (x - c) 0 ^ (m - 1) = 0 := by
      rw [max_eq_right (sub_nonpos.mpr hxc.le), zero_pow (by omega : m - 1 ≠ 1 - 1), mul_zero]
    rw [h0]
    exact hd.congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_irwinHallPDFReal {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (TauCeti.Probability.irwinHallPDFReal n) (irwinHallPDFDeriv n x) x := by
  rw [funext (TauCeti.Probability.irwinHallPDFReal_eq (by omega))]
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * (n.choose j : ℝ) * max (y - j) 0 ^ (n - 1))
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * (n.choose j : ℝ) * (((n - 1 : ℕ) : ℝ) * max (x - j) 0 ^ (n - 2))) x := by
    have hsub : n - 1 - 1 = n - 2 := by omega
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    simpa [hsub] using (hasDerivAt_max_sub_zero_pow (by omega : 2 ≤ n - 1) (j : ℝ) x).const_mul
      ((-1 : ℝ) ^ j * (n.choose j : ℝ))
  convert hsum.div_const ((n - 1).factorial : ℝ) using 1
  unfold irwinHallPDFDeriv
  have hfac : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
    have h1 : (n - 1) * (n - 1 - 1).factorial = (n - 1).factorial :=
      Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)
    have h2 : n - 1 - 1 = n - 2 := by omega
    rw [h2] at h1
    exact_mod_cast h1.symm
  have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := by positivity
  rw [hfac, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hne1, hne2]

private lemma irwinHallPDFDeriv_succ {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    irwinHallPDFDeriv (n + 1) x =
      TauCeti.Probability.irwinHallPDFReal n x -
        TauCeti.Probability.irwinHallPDFReal n (x - 1) := by
  unfold irwinHallPDFDeriv
  rw [TauCeti.Probability.irwinHallPDFReal_eq hn x,
    TauCeti.Probability.irwinHallPDFReal_eq hn (x - 1)]
  have hsub : n + 1 - 2 = n - 1 := by omega
  rw [hsub, ← sub_div]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero]
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (k + 1) * (((n + 1).choose (k + 1) : ℝ)) *
            max (x - ↑(k + 1)) 0 ^ (n - 1)) =
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (k + 1) * (n.choose (k + 1) : ℝ) * max (x - ↑(k + 1)) 0 ^ (n - 1)) -
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (n.choose k : ℝ) * max (x - 1 - ↑k) 0 ^ (n - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    have hx1 : x - (↑(k + 1) : ℝ) = x - 1 - ↑k := by push_cast; ring
    rw [hch, hx1, pow_succ, mul_neg_one]
    ring
  rw [hsplit]
  have hfirst :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (k + 1) * (n.choose (k + 1) : ℝ) * max (x - ↑(k + 1)) 0 ^ (n - 1)) +
        max x 0 ^ (n - 1) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * (n.choose j : ℝ) * max (x - ↑j) 0 ^ (n - 1) := by
    rw [Finset.sum_range_succ (f := fun k ↦
      (-1 : ℝ) ^ (k + 1) * (n.choose (k + 1) : ℝ) * max (x - ↑(k + 1)) 0 ^ (n - 1))]
    simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (f := fun j ↦
      (-1 : ℝ) ^ j * (n.choose j : ℝ) * max (x - ↑j) 0 ^ (n - 1)) n]
    simp
  linarith

private lemma irwinHallPDFReal_two (x : ℝ) :
    TauCeti.Probability.irwinHallPDFReal 2 x =
      max x 0 - 2 * max (x - 1) 0 + max (x - 2) 0 := by
  rw [TauCeti.Probability.irwinHallPDFReal_eq (by decide) x]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, pow_one]
  norm_num
  ring

private lemma irwinHallPDFReal_sub_self {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    TauCeti.Probability.irwinHallPDFReal n ((n : ℝ) - x) =
      TauCeti.Probability.irwinHallPDFReal n x := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  clear hn
  induction d generalizing x with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_ofNat, irwinHallPDFReal_two]
    rcases le_total x 0 with hx0 | hx0
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 2 - x),
        max_eq_left (by linarith : (0 : ℝ) ≤ 2 - x - 1),
        max_eq_left (by linarith : (0 : ℝ) ≤ 2 - x - 2),
        max_eq_right (hx0 : x ≤ 0),
        max_eq_right (by linarith : x - 1 ≤ 0),
        max_eq_right (by linarith : x - 2 ≤ 0)]
      ring
    · rcases le_total x 1 with hx1 | hx1
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 2 - x),
          max_eq_left (by linarith : (0 : ℝ) ≤ 2 - x - 1),
          max_eq_right (by linarith : 2 - x - 2 ≤ 0),
          max_eq_left (hx0 : 0 ≤ x),
          max_eq_right (by linarith : x - 1 ≤ 0),
          max_eq_right (by linarith : x - 2 ≤ 0)]
        ring
      · rcases le_total x 2 with hx2 | hx2
        · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 2 - x),
            max_eq_right (by linarith : 2 - x - 1 ≤ 0),
            max_eq_right (by linarith : 2 - x - 2 ≤ 0),
            max_eq_left (hx0 : 0 ≤ x),
            max_eq_left (by linarith : 0 ≤ x - 1),
            max_eq_right (by linarith : x - 2 ≤ 0)]
          ring
        · rw [max_eq_right (by linarith : 2 - x ≤ 0),
            max_eq_right (by linarith : 2 - x - 1 ≤ 0),
            max_eq_right (by linarith : 2 - x - 2 ≤ 0),
            max_eq_left (hx0 : 0 ≤ x),
            max_eq_left (by linarith : 0 ≤ x - 1),
            max_eq_left (by linarith : 0 ≤ x - 2)]
          ring
  | succ d ih =>
    set m := d + 2
    have hm : 2 ≤ m := by omega
    let g : ℝ → ℝ := fun y ↦
      TauCeti.Probability.irwinHallPDFReal (m + 1) (((m + 1 : ℕ) : ℝ) - y) -
        TauCeti.Probability.irwinHallPDFReal (m + 1) y
    have hg_deriv : ∀ y : ℝ, HasDerivAt g 0 y := by
      intro y
      have h1 : HasDerivAt (fun z : ℝ ↦ ((m + 1 : ℕ) : ℝ) - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub ((m + 1 : ℕ) : ℝ)
      have h2 : HasDerivAt
          (fun z : ℝ ↦ TauCeti.Probability.irwinHallPDFReal (m + 1) (((m + 1 : ℕ) : ℝ) - z))
          (irwinHallPDFDeriv (m + 1) (((m + 1 : ℕ) : ℝ) - y) * (-1)) y :=
        (hasDerivAt_irwinHallPDFReal (by omega : 3 ≤ m + 1)
          (((m + 1 : ℕ) : ℝ) - y)).comp y h1
      have h3 := hasDerivAt_irwinHallPDFReal (by omega : 3 ≤ m + 1) y
      have hsub := h2.sub h3
      have hval : irwinHallPDFDeriv (m + 1) (((m + 1 : ℕ) : ℝ) - y) * (-1) -
          irwinHallPDFDeriv (m + 1) y = 0 := by
        rw [irwinHallPDFDeriv_succ hm, irwinHallPDFDeriv_succ hm]
        have ha : ((m + 1 : ℕ) : ℝ) - y = (m : ℝ) - (y - 1) := by push_cast; ring
        have hb : ((m + 1 : ℕ) : ℝ) - y - 1 = (m : ℝ) - y := by push_cast; ring
        rw [hb, ha, ih (y - 1), ih y]
        ring
      rw [hval] at hsub
      exact hsub
    have hconst : g x = g 0 :=
      is_const_of_deriv_eq_zero (fun y ↦ (hg_deriv y).differentiableAt)
        (fun y ↦ (hg_deriv y).deriv) x 0
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [sub_zero,
        TauCeti.Probability.irwinHallPDFReal_of_natCast_le (n := m + 1) (by omega) le_rfl,
        TauCeti.Probability.irwinHallPDFReal_of_nonpos _ le_rfl, sub_self]
    exact sub_eq_zero.mp (hconst.trans hg0)

private lemma irwinHallPDFDeriv_sub_self {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    irwinHallPDFDeriv n ((n : ℝ) - x) = -irwinHallPDFDeriv n x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (n : ℝ) - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (n : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ TauCeti.Probability.irwinHallPDFReal n ((n : ℝ) - y))
      (irwinHallPDFDeriv n ((n : ℝ) - x) * (-1)) x :=
    (hasDerivAt_irwinHallPDFReal hn ((n : ℝ) - x)).comp x h1
  have h3 : HasDerivAt (fun y : ℝ ↦ TauCeti.Probability.irwinHallPDFReal n ((n : ℝ) - y))
      (irwinHallPDFDeriv n x) x := by
    rw [funext (irwinHallPDFReal_sub_self (by omega))]
    exact hasDerivAt_irwinHallPDFReal hn x
  have heq := h2.unique h3
  linarith

private lemma irwinHallPDFDeriv_half {n : ℕ} (hn : 3 ≤ n) :
    irwinHallPDFDeriv n ((n : ℝ) / 2) = 0 := by
  have h := irwinHallPDFDeriv_sub_self hn ((n : ℝ) / 2)
  rw [show (n : ℝ) - (n : ℝ) / 2 = (n : ℝ) / 2 by ring] at h
  linarith

private lemma irwinHall_unimodal_aux {n : ℕ} (hn : 2 ≤ n) :
    (∀ x ∈ Ioo (0 : ℝ) n, 0 < TauCeti.Probability.irwinHallPDFReal n x) ∧
      StrictAntiOn (TauCeti.Probability.irwinHallPDFReal n) (Icc ((n : ℝ) / 2) n) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  clear hn
  induction d with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_ofNat]
    constructor
    · rintro x ⟨hx0, hx2⟩
      rw [irwinHallPDFReal_two]
      rcases le_total x 1 with hx1 | hx1
      · rw [max_eq_left hx0.le, max_eq_right (by linarith), max_eq_right (by linarith)]
        linarith
      · rw [max_eq_left hx0.le, max_eq_left (by linarith), max_eq_right (by linarith)]
        linarith
    · intro x hx y hy hxy
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      rw [irwinHallPDFReal_two, irwinHallPDFReal_two,
        max_eq_left (by linarith : (0 : ℝ) ≤ x), max_eq_left (by linarith : (0 : ℝ) ≤ x - 1),
        max_eq_right (by linarith : x - 2 ≤ 0),
        max_eq_left (by linarith : (0 : ℝ) ≤ y), max_eq_left (by linarith : (0 : ℝ) ≤ y - 1),
        max_eq_right (by linarith : y - 2 ≤ 0)]
      linarith
  | succ d ih =>
    obtain ⟨hpos, hanti⟩ := ih
    set m := d + 2
    have hm : 2 ≤ m := by omega
    have hderiv_neg :
        ∀ x ∈ Ioo (((m + 1 : ℕ) : ℝ) / 2) ((m + 1 : ℕ) : ℝ),
          irwinHallPDFDeriv (m + 1) x < 0 := by
      rintro x ⟨hx_lo, hx_hi⟩
      rw [irwinHallPDFDeriv_succ hm]
      have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm_cast] at hx_lo hx_hi
      rcases le_or_gt (m : ℝ) x with hmx | hxm
      · rw [TauCeti.Probability.irwinHallPDFReal_of_natCast_le hm hmx, zero_sub, neg_lt_zero]
        apply hpos
        refine ⟨?_, by linarith⟩
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      · rcases le_or_gt ((m : ℝ) / 2) (x - 1) with hx_mid | hx_mid
        · exact sub_neg.mpr (hanti ⟨hx_mid, by linarith⟩ ⟨by linarith, hxm.le⟩ (by linarith))
        · have hsym := irwinHallPDFReal_sub_self hm (x - 1)
          rw [← hsym]
          refine sub_neg.mpr (hanti ⟨by linarith, by linarith⟩ ⟨by linarith, hxm.le⟩ (by linarith))
    have hanti_succ :
        StrictAntiOn (TauCeti.Probability.irwinHallPDFReal (m + 1))
          (Icc (((m + 1 : ℕ) : ℝ) / 2) ((m + 1 : ℕ) : ℝ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (TauCeti.Probability.continuous_irwinHallPDFReal (by omega)).continuousOn ?_
      rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_irwinHallPDFReal (by omega) x).deriv]
      exact hderiv_neg x hx
    refine ⟨?_, hanti_succ⟩
    rintro x ⟨hx0, hxm1⟩
    have hhalf_le : (((m + 1 : ℕ) : ℝ) / 2) ≤ ((m + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    rcases le_or_gt (((m + 1 : ℕ) : ℝ) / 2) x with hx_ge | hx_lt
    · have hend : TauCeti.Probability.irwinHallPDFReal (m + 1) ((m + 1 : ℕ) : ℝ) = 0 :=
        TauCeti.Probability.irwinHallPDFReal_of_natCast_le (by omega) le_rfl
      rw [← hend]
      exact hanti_succ ⟨hx_ge, hxm1.le⟩ ⟨hhalf_le, le_rfl⟩ hxm1
    · rw [← irwinHallPDFReal_sub_self (by omega) x]
      have hend : TauCeti.Probability.irwinHallPDFReal (m + 1) ((m + 1 : ℕ) : ℝ) = 0 :=
        TauCeti.Probability.irwinHallPDFReal_of_natCast_le (by omega) le_rfl
      rw [← hend]
      exact hanti_succ ⟨by linarith, by linarith⟩ ⟨hhalf_le, le_rfl⟩ (by linarith)

private lemma irwinHallPDFDeriv_neg_of_mem_Ioo {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo ((n : ℝ) / 2) (n : ℝ)) :
    irwinHallPDFDeriv n x < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨hpos, hanti⟩ := irwinHall_unimodal_aux hm
  rcases hx with ⟨hx_lo, hx_hi⟩
  rw [irwinHallPDFDeriv_succ hm]
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hm_cast] at hx_lo hx_hi
  rcases le_or_gt (m : ℝ) x with hmx | hxm
  · rw [TauCeti.Probability.irwinHallPDFReal_of_natCast_le hm hmx, zero_sub, neg_lt_zero]
    refine hpos (x - 1) ⟨?_, by linarith⟩
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · rcases le_or_gt ((m : ℝ) / 2) (x - 1) with hx_mid | hx_mid
    · exact sub_neg.mpr (hanti ⟨hx_mid, by linarith⟩ ⟨by linarith, hxm.le⟩ (by linarith))
    · rw [← irwinHallPDFReal_sub_self hm (x - 1)]
      exact sub_neg.mpr (hanti ⟨by linarith, by linarith⟩ ⟨by linarith, hxm.le⟩ (by linarith))

private lemma rayleighSum_eq_neg_irwinHallPDFDeriv {n : ℕ} (hn : 3 ≤ n) (r : ℝ) :
    (∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
          (max ((n : ℝ) + r - 2 * k - 2) 0 ^ (n - 2) - max ((n : ℝ) + r - 2 * k) 0 ^ (n - 2))) =
      -((2 : ℝ) ^ (n - 2) / ((n - 1 : ℕ) : ℝ)) * irwinHallPDFDeriv n (((n : ℝ) + r) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 2 ≤ m := by omega
  rw [irwinHallPDFDeriv_succ hm, TauCeti.Probability.irwinHallPDFReal_eq hm,
    TauCeti.Probability.irwinHallPDFReal_eq hm, ← sub_div, ← Finset.sum_sub_distrib]
  simp only [Nat.add_sub_cancel]
  set x := (((m + 1 : ℕ) : ℝ) + r) / 2
  have hmax (u : ℝ) : max (2 * u) 0 = 2 * max u 0 := by
    rcases le_total 0 u with hu | hu
    · rw [max_eq_left (by linarith), max_eq_left hu]
    · rw [max_eq_right (by linarith), max_eq_right hu, mul_zero]
  have hfac_m : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm1_ne : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hchoose : (m.choose k : ℝ) =
      (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hkm
    rw [mul_assoc] at hnat
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hmk_ne : ((m - k).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff (mul_ne_zero hk_ne hmk_ne)]
    exact_mod_cast hnat
  have ha : ((m + 1 : ℕ) : ℝ) + r - 2 * ↑k - 2 = 2 * (x - 1 - ↑k) := by
    simp only [x]; push_cast; ring
  have hb : ((m + 1 : ℕ) : ℝ) + r - 2 * ↑k = 2 * (x - ↑k) := by
    simp only [x]; push_cast; ring
  have hsub1 : m + 1 - k - 1 = m - k := by omega
  have hsub2 : m + 1 - 2 = m - 1 := by omega
  rw [hsub1, hsub2, ha, hb, hmax, hmax, mul_pow, mul_pow, hchoose, hfac_m]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  have hmk_ne : ((m - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hm_ne, hm1_ne, hk_ne, hmk_ne]
  ring

private lemma rayleighWalkDensity_eq_neg_irwinHallPDFDeriv {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hr : r ≠ 0) :
    rayleighWalkDensity n r =
      -(1 / (8 * Real.pi * r)) * irwinHallPDFDeriv n (((n : ℝ) + r) / 2) := by
  rw [rayleighWalkDensity_of_ne_zero hn hr, rayleighSum_eq_neg_irwinHallPDFDeriv hn r]
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow : (2 : ℝ) ^ (n + 1) = 8 * (2 : ℝ) ^ (n - 2) := by
    have heq : n + 1 = 3 + (n - 2) := by omega
    rw [heq, pow_add]
    norm_num
  have h2_ne : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
  rw [hn1_cast, hpow]
  field_simp [Real.pi_ne_zero, hr, hn1_ne, h2_ne]

/-- `rayleighWalkDensity n` is an even function on `ℝ`. -/
@[simp]
theorem rayleighWalkDensity_neg (n : ℕ) (r : ℝ) :
    rayleighWalkDensity n (-r) = rayleighWalkDensity n r := by
  by_cases hn : n < 3
  · simp [hn]
  push Not at hn
  by_cases hr : r = 0
  · simp [hr]
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  rw [rayleighWalkDensity_eq_neg_irwinHallPDFDeriv hn hnr,
    rayleighWalkDensity_eq_neg_irwinHallPDFDeriv hn hr]
  have harg : ((n : ℝ) + -r) / 2 = (n : ℝ) - ((n : ℝ) + r) / 2 := by ring
  rw [harg, irwinHallPDFDeriv_sub_self hn]
  field_simp [Real.pi_ne_zero, hr]

/-- Compact-support vanishing: for `3 ≤ n` and `(n : ℝ) ≤ |r|`, `rayleighWalkDensity n r = 0`. -/
theorem rayleighWalkDensity_eq_zero_of_natCast_le {n : ℕ} {r : ℝ} (hn : 3 ≤ n)
    (hr : (n : ℝ) ≤ |r|) :
    rayleighWalkDensity n r = 0 := by
  have hr_abs_pos : 0 < |r| := lt_of_lt_of_le (by positivity) hr
  have h_pos_case : ∀ s : ℝ, (n : ℝ) ≤ s → rayleighWalkDensity n s = 0 := by
    intro s hs
    have hs0 : s ≠ 0 := by
      have : (0 : ℝ) < n := by positivity
      linarith
    rw [rayleighWalkDensity_eq_neg_irwinHallPDFDeriv hn hs0]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [irwinHallPDFDeriv_succ (by omega)]
    have h1 : (m : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + s) / 2 := by push_cast at hs ⊢; linarith
    have h2 : (m : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + s) / 2 - 1 := by push_cast at hs ⊢; linarith
    rw [TauCeti.Probability.irwinHallPDFReal_of_natCast_le (by omega) h1,
      TauCeti.Probability.irwinHallPDFReal_of_natCast_le (by omega) h2, sub_self, mul_zero]
  rcases le_or_gt 0 r with hr0 | hr0
  · rw [abs_of_nonneg hr0] at hr
    exact h_pos_case r hr
  · rw [abs_of_neg hr0] at hr
    rw [← rayleighWalkDensity_neg]
    exact h_pos_case (-r) hr

private lemma tendsto_rayleighWalkDensity_nhdsNE_zero {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (rayleighWalkDensity n) (𝓝[≠] 0) (𝓝 (rayleighWalkDensity n 0)) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [rayleighWalkDensity_three_zero]
    have hev : (fun _ : ℝ ↦ 1 / (8 * Real.pi)) =ᶠ[𝓝[≠] (0 : ℝ)] rayleighWalkDensity 3 := by
      have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hmem] with r hr
      exact (rayleighWalkDensity_three_of_abs_le_one (abs_le.mpr ⟨hr.1.le, hr.2.le⟩)).symm
    exact tendsto_const_nhds.congr' hev
  · have hm : 2 ≤ n - 2 := by omega
    have hsub : n - 2 - 1 = n - 3 := by omega
    let S : ℝ → ℝ := fun r ↦
      ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
          (max ((n : ℝ) + r - 2 * k - 2) 0 ^ (n - 2) - max ((n : ℝ) + r - 2 * k) 0 ^ (n - 2))
    have hS0 : S 0 = 0 := by
      simp only [S]
      rw [rayleighSum_eq_neg_irwinHallPDFDeriv hn 0, add_zero, irwinHallPDFDeriv_half hn, mul_zero]
    let S' : ℝ :=
      ((n - 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
          (max ((n : ℝ) - 2 * k - 2) 0 ^ (n - 3) - max ((n : ℝ) - 2 * k) 0 ^ (n - 3))
    have hderiv : HasDerivAt S S' 0 := by
      simp only [S, S', Finset.mul_sum]
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hd1 : HasDerivAt (fun r : ℝ ↦ max (r - (2 * (k : ℝ) + 2 - n)) 0 ^ (n - 2))
          (((n - 2 : ℕ) : ℝ) * max ((0 : ℝ) - (2 * (k : ℝ) + 2 - n)) 0 ^ (n - 3)) 0 := by
        simpa [hsub] using hasDerivAt_max_sub_zero_pow hm (2 * (k : ℝ) + 2 - n) 0
      have hd1' : HasDerivAt (fun r : ℝ ↦ max ((n : ℝ) + r - 2 * k - 2) 0 ^ (n - 2))
          (((n - 2 : ℕ) : ℝ) * max ((n : ℝ) - 2 * k - 2) 0 ^ (n - 3)) 0 := by
        have hfun : (fun r : ℝ ↦ max ((n : ℝ) + r - 2 * k - 2) 0 ^ (n - 2)) =
            fun r : ℝ ↦ max (r - (2 * (k : ℝ) + 2 - n)) 0 ^ (n - 2) := by
          ext r; congr 2; ring
        have hval : (n : ℝ) - 2 * k - 2 = (0 : ℝ) - (2 * (k : ℝ) + 2 - n) := by ring
        rwa [hfun, hval]
      have hd2 : HasDerivAt (fun r : ℝ ↦ max (r - (2 * (k : ℝ) - n)) 0 ^ (n - 2))
          (((n - 2 : ℕ) : ℝ) * max ((0 : ℝ) - (2 * (k : ℝ) - n)) 0 ^ (n - 3)) 0 := by
        simpa [hsub] using hasDerivAt_max_sub_zero_pow hm (2 * (k : ℝ) - n) 0
      have hd2' : HasDerivAt (fun r : ℝ ↦ max ((n : ℝ) + r - 2 * k) 0 ^ (n - 2))
          (((n - 2 : ℕ) : ℝ) * max ((n : ℝ) - 2 * k) 0 ^ (n - 3)) 0 := by
        have hfun : (fun r : ℝ ↦ max ((n : ℝ) + r - 2 * k) 0 ^ (n - 2)) =
            fun r : ℝ ↦ max (r - (2 * (k : ℝ) - n)) 0 ^ (n - 2) := by
          ext r; congr 2; ring
        have hval : (n : ℝ) - 2 * k = (0 : ℝ) - (2 * (k : ℝ) - n) := by ring
        rwa [hfun, hval]
      convert (hd1'.sub hd2').const_mul
        ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ))) using 1
      ring
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    simp only [zero_add, hS0, sub_zero, smul_eq_mul] at hslope
    have hconst := hslope.const_mul (((n - 1 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi)))
    have htarget : ((n - 1 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi)) * S' =
        rayleighWalkDensity n 0 := by
      rw [rayleighWalkDensity_zero_of_four_le hn4]
      have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      simp only [S', hn2]
      ring
    rw [htarget] at hconst
    refine hconst.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
    rw [rayleighWalkDensity_of_ne_zero hn hr]
    simp only [S]
    ring

/-- For `3 ≤ n`, `rayleighWalkDensity n` is continuous on all of `ℝ` (including across the
removable singularity at `r = 0`). -/
theorem continuous_rayleighWalkDensity {n : ℕ} (hn : 3 ≤ n) :
    Continuous (rayleighWalkDensity n) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [continuousAt_iff_punctured_nhds]
    exact tendsto_rayleighWalkDensity_nhdsNE_zero hn
  · have hcont_away : ContinuousAt
        (fun s : ℝ ↦ ((n - 1 : ℝ) / ((2 : ℝ) ^ (n + 1) * Real.pi * s)) *
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) *
              (max ((n : ℝ) + s - 2 * k - 2) 0 ^ (n - 2) -
                max ((n : ℝ) + s - 2 * k) 0 ^ (n - 2))) r := by
      have hden : ((2 : ℝ) ^ (n + 1) * Real.pi * r) ≠ 0 := by
        exact mul_ne_zero (by positivity) hr
      fun_prop (disch := assumption)
    refine hcont_away.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hr] with s hs
    exact (rayleighWalkDensity_of_ne_zero hn hs).symm

private lemma rayleighWalkDensity_zero_eq_neg_irwinHallPDFDeriv {n : ℕ} (hn : 4 ≤ n) :
    rayleighWalkDensity n 0 =
      -(1 / (8 * Real.pi)) * irwinHallPDFDeriv (n - 1) ((n : ℝ) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 3 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  let G : ℝ → ℝ := fun r ↦ irwinHallPDFDeriv (m + 1) ((((m + 1 : ℕ) : ℝ) + r) / 2)
  have hG0 : G 0 = 0 := by
    simp only [G, add_zero]
    exact irwinHallPDFDeriv_half (by omega)
  have hG_deriv : HasDerivAt G (irwinHallPDFDeriv m (((m + 1 : ℕ) : ℝ) / 2)) 0 := by
    have hGe : G = fun r ↦
        TauCeti.Probability.irwinHallPDFReal m ((((m + 1 : ℕ) : ℝ) + r) / 2) -
          TauCeti.Probability.irwinHallPDFReal m ((((m + 1 : ℕ) : ℝ) + r) / 2 - 1) := by
      ext r
      exact irwinHallPDFDeriv_succ (by omega) _
    rw [hGe]
    have ha1 : HasDerivAt (fun r : ℝ ↦ ((((m + 1 : ℕ) : ℝ) + r) / 2)) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add ((m + 1 : ℕ) : ℝ)).div_const 2
    have ha2 : HasDerivAt (fun r : ℝ ↦ ((((m + 1 : ℕ) : ℝ) + r) / 2 - 1)) (1 / 2) 0 := by
      simpa using ha1.sub_const 1
    have hd1 : HasDerivAt
        (fun r : ℝ ↦ TauCeti.Probability.irwinHallPDFReal m ((((m + 1 : ℕ) : ℝ) + r) / 2))
        (irwinHallPDFDeriv m ((((m + 1 : ℕ) : ℝ) + 0) / 2) * (1 / 2)) 0 :=
      (hasDerivAt_irwinHallPDFReal hm ((((m + 1 : ℕ) : ℝ) + 0) / 2)).comp 0 ha1
    have hd2 : HasDerivAt
        (fun r : ℝ ↦ TauCeti.Probability.irwinHallPDFReal m ((((m + 1 : ℕ) : ℝ) + r) / 2 - 1))
        (irwinHallPDFDeriv m ((((m + 1 : ℕ) : ℝ) + 0) / 2 - 1) * (1 / 2)) 0 :=
      (hasDerivAt_irwinHallPDFReal hm ((((m + 1 : ℕ) : ℝ) + 0) / 2 - 1)).comp 0 ha2
    have hsub := hd1.sub hd2
    have hval : irwinHallPDFDeriv m ((((m + 1 : ℕ) : ℝ) + 0) / 2) * (1 / 2) -
        irwinHallPDFDeriv m ((((m + 1 : ℕ) : ℝ) + 0) / 2 - 1) * (1 / 2) =
        irwinHallPDFDeriv m (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [add_zero]
      have href : (((m + 1 : ℕ) : ℝ) / 2 - 1) = (m : ℝ) - (((m + 1 : ℕ) : ℝ) / 2) := by
        push_cast; ring
      rw [href, irwinHallPDFDeriv_sub_self hm]
      ring
    rw [hval] at hsub
    exact hsub
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hG_deriv
  simp only [zero_add, hG0, sub_zero, smul_eq_mul] at hslope
  have hlim1 := hslope.const_mul (-(1 / (8 * Real.pi)))
  have hlim2 : Tendsto (fun r : ℝ ↦ -(1 / (8 * Real.pi)) * (r⁻¹ * G r)) (𝓝[≠] 0)
      (𝓝 (rayleighWalkDensity (m + 1) 0)) := by
    refine (tendsto_rayleighWalkDensity_nhdsNE_zero (by omega)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
    rw [rayleighWalkDensity_eq_neg_irwinHallPDFDeriv (by omega) hr]
    simp only [G]
    field_simp [Real.pi_ne_zero, hr]
  exact tendsto_nhds_unique hlim2 hlim1

/-- Strict interior positivity: for `3 ≤ n` and `0 ≤ r < n`, `0 < rayleighWalkDensity n r`. -/
theorem rayleighWalkDensity_pos_of_lt {n : ℕ} {r : ℝ} (hn : 3 ≤ n) (hr0 : 0 ≤ r)
    (hrn : r < n) :
    0 < rayleighWalkDensity n r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rcases eq_or_lt_of_le hn with rfl | hn4
    · rw [rayleighWalkDensity_three_zero]
      positivity
    · rw [rayleighWalkDensity_zero_eq_neg_irwinHallPDFDeriv hn4]
      have hmem : ((n : ℝ) / 2) ∈ Ioo (((n - 1 : ℕ) : ℝ) / 2) ((n - 1 : ℕ) : ℝ) := by
        have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hn4_real : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        rw [hn_cast]
        exact ⟨by linarith, by linarith⟩
      have hneg := irwinHallPDFDeriv_neg_of_mem_Ioo (by omega : 3 ≤ n - 1) hmem
      have hpi : 0 < 1 / (8 * Real.pi) := by positivity
      nlinarith
  · rw [rayleighWalkDensity_eq_neg_irwinHallPDFDeriv hn hr_pos.ne']
    have hmem : (((n : ℝ) + r) / 2) ∈ Ioo ((n : ℝ) / 2) (n : ℝ) := ⟨by linarith, by linarith⟩
    have hneg := irwinHallPDFDeriv_neg_of_mem_Ioo hn hmem
    have hpi : 0 < 1 / (8 * Real.pi * r) := by positivity
    nlinarith

/-- Nonnegativity: for `3 ≤ n` and `0 ≤ r`, `0 ≤ rayleighWalkDensity n r`. -/
theorem rayleighWalkDensity_nonneg {n : ℕ} {r : ℝ} (hn : 3 ≤ n) (hr0 : 0 ≤ r) :
    0 ≤ rayleighWalkDensity n r := by
  rcases lt_or_ge r n with hrn | hrn
  · exact (rayleighWalkDensity_pos_of_lt hn hr0 hrn).le
  · rw [rayleighWalkDensity_eq_zero_of_natCast_le hn (by rwa [abs_of_nonneg hr0])]

private lemma mul_rayleighWalkDensity_eq_neg_irwinHallPDFDeriv {n : ℕ} (hn : 3 ≤ n) (s : ℝ) :
    s * rayleighWalkDensity n s =
      -(1 / (8 * Real.pi)) * irwinHallPDFDeriv n (((n : ℝ) + s) / 2) := by
  by_cases hs : s = 0
  · subst hs
    rw [add_zero, zero_mul, irwinHallPDFDeriv_half hn, mul_zero]
  · rw [rayleighWalkDensity_eq_neg_irwinHallPDFDeriv hn hs]
    field_simp [Real.pi_ne_zero, hs]

/-- Exact antiderivative formula for `s ↦ s * rayleighWalkDensity n s` in terms of the `n`-fold
Irwin–Hall spline density `TauCeti.Probability.irwinHallPDFReal n`. -/
theorem intervalIntegral_mul_rayleighWalkDensity {n : ℕ} (hn : 3 ≤ n) (a b : ℝ) :
    ∫ s in a..b, s * rayleighWalkDensity n s =
      -(1 / (4 * Real.pi)) *
        (TauCeti.Probability.irwinHallPDFReal n (((n : ℝ) + b) / 2) -
          TauCeti.Probability.irwinHallPDFReal n (((n : ℝ) + a) / 2)) := by
  let F : ℝ → ℝ := fun s ↦
    -(1 / (4 * Real.pi)) * TauCeti.Probability.irwinHallPDFReal n (((n : ℝ) + s) / 2)
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt F (s * rayleighWalkDensity n s) s := by
    intro s _
    have hlin : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + t) / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id s).const_add (n : ℝ)).div_const 2
    have hcomp :=
      ((hasDerivAt_irwinHallPDFReal hn (((n : ℝ) + s) / 2)).comp s hlin).const_mul
        (-(1 / (4 * Real.pi)))
    have hval :
        -(1 / (4 * Real.pi)) * (irwinHallPDFDeriv n (((n : ℝ) + s) / 2) * (1 / 2)) =
          s * rayleighWalkDensity n s := by
      rw [mul_rayleighWalkDensity_eq_neg_irwinHallPDFDeriv hn s]
      ring
    rwa [hval] at hcomp
  have hint : IntervalIntegrable (fun s ↦ s * rayleighWalkDensity n s) volume a b :=
    (continuous_id.mul (continuous_rayleighWalkDensity hn)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

/-- Spherical-shell radial convolution recursion: for `3 ≤ n` and `0 < r`, the `(n + 1)`-step
radial density at radius `r` equals `(2 r)⁻¹ ∫_{|r - 1|}^{r + 1} s * rayleighWalkDensity n s ds`. -/
theorem rayleighWalkDensity_succ_eq_intervalIntegral {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hr : 0 < r) :
    rayleighWalkDensity (n + 1) r =
      (1 / (2 * r)) * ∫ s in |r - 1|..(r + 1), s * rayleighWalkDensity n s := by
  rw [intervalIntegral_mul_rayleighWalkDensity hn,
    rayleighWalkDensity_eq_neg_irwinHallPDFDeriv (by omega : 3 ≤ n + 1) hr.ne',
    irwinHallPDFDeriv_succ (by omega : 2 ≤ n)]
  have hb : ((n : ℝ) + (r + 1)) / 2 = (((n + 1 : ℕ) : ℝ) + r) / 2 := by
    push_cast
    ring
  have ha :
      TauCeti.Probability.irwinHallPDFReal n (((n : ℝ) + |r - 1|) / 2) =
        TauCeti.Probability.irwinHallPDFReal n ((((n + 1 : ℕ) : ℝ) + r) / 2 - 1) := by
    rcases le_or_gt 1 r with hr1 | hr1
    · rw [abs_of_nonneg (sub_nonneg.mpr hr1)]
      congr 1
      push_cast
      ring
    · rw [abs_of_neg (sub_neg.mpr hr1)]
      have harg : ((n : ℝ) + -(r - 1)) / 2 =
          (n : ℝ) - ((((n + 1 : ℕ) : ℝ) + r) / 2 - 1) := by
        push_cast
        ring
      rw [harg, irwinHallPDFReal_sub_self (by omega : 2 ≤ n)]
  rw [hb, ha]
  field_simp [Real.pi_ne_zero, hr.ne']
  ring

end ProbabilityTheory

end

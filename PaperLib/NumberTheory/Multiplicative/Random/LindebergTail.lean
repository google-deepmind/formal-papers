module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Quantitative Lindeberg Upper-Tail Inequality

Probabilistic infrastructure for critical multiplicative chaos moment bounds, proved completely
under standard Lean axioms:

- explicit $C^2$ smooth cutoff $\psi$ with Lipschitz second derivative and cubic Taylor remainder;
- quantitative 1D Lindeberg upper-tail bound via Gaussian heat-semigroup telescoping.

## Main results

- `PaperLib.RandomMultiplicative.lindeberg_upper_tail_le`:
  uniform upper bound $\mathbb{P}(\sum_j \xi_j \le 0.10 \sqrt{V}) \le 0.65$ for independent
  mean-zero random variables with bounded variances and third moments once $V \ge V_0$.

## References

- J. W. Lindeberg, *Eine neue Herleitung des Exponentialgesetzes in der
  Wahrscheinlichkeitsrechnung*, Math. Z. **15** (1922), 211–225.
- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot
  cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi **8** (2020), e1,
  DOI: `10.1017/fmp.2019.7`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real

namespace PaperLib.RandomMultiplicative

private lemma abs_integral_le_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : |∫ a, f a ∂μ| ≤ ∫ a, |f a| ∂μ := by
  have h := norm_integral_le_integral_norm (μ := μ) f
  simp_rw [Real.norm_eq_abs] at h
  exact h

/-! ### 1. Smooth Cutoff Function and Cubic Taylor Bound -/

private def clampUnit (x : ℝ) : ℝ := max 0 (min 1 ((x - 1 / 10) / (3 / 20)))

private lemma clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x := le_max_left _ _

private lemma clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma clampUnit_eq_zero_of_le {x : ℝ} (hx : x ≤ 1 / 10) : clampUnit x = 0 := by
  unfold clampUnit
  have h1 : (x - 1 / 10) / (3 / 20) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private lemma clampUnit_eq_one_of_ge {x : ℝ} (hx : 1 / 4 ≤ x) : clampUnit x = 1 := by
  unfold clampUnit
  have h1 : 1 ≤ (x - 1 / 10) / (3 / 20) := by
    rw [one_le_div (by norm_num : (0 : ℝ) < 3 / 20)]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma clampUnit_eq_of_Icc {x : ℝ} (hlo : 1 / 10 ≤ x) (hhi : x ≤ 1 / 4) :
    clampUnit x = (x - 1 / 10) / (3 / 20) := by
  unfold clampUnit
  have h0 : 0 ≤ (x - 1 / 10) / (3 / 20) := div_nonneg (by linarith) (by norm_num)
  have h1 : (x - 1 / 10) / (3 / 20) ≤ 1 := by
    rw [div_le_one (by norm_num : (0 : ℝ) < 3 / 20)]; linarith
  rw [min_eq_right h1, max_eq_right h0]

private lemma continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit
  fun_prop

private lemma abs_clampUnit_sub_le (x y : ℝ) :
    |clampUnit y - clampUnit x| ≤ (20 / 3 : ℝ) * |y - x| := by
  have hmax : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := fun a b c ↦ by
    rw [abs_le]; constructor <;> [skip; skip] <;>
      cases le_total c a <;> cases le_total c b <;>
      simp_all <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmin : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c ↦ by
    rw [abs_le]; constructor <;> [skip; skip] <;>
      cases le_total c a <;> cases le_total c b <;>
      simp_all <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  unfold clampUnit
  calc |max 0 (min 1 ((y - 1 / 10) / (3 / 20))) - max 0 (min 1 ((x - 1 / 10) / (3 / 20)))|
      ≤ |min 1 ((y - 1 / 10) / (3 / 20)) - min 1 ((x - 1 / 10) / (3 / 20))| := hmax _ _ _
    _ ≤ |(y - 1 / 10) / (3 / 20) - (x - 1 / 10) / (3 / 20)| := hmin _ _ _
    _ = (20 / 3 : ℝ) * |y - x| := by
        rw [show (y - 1 / 10) / (3 / 20) - (x - 1 / 10) / (3 / 20) = (20 / 3 : ℝ) * (y - x) by ring,
          abs_mul, abs_of_pos (by norm_num)]

private def smoothStep (x : ℝ) : ℝ :=
  let u := clampUnit x
  1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)

private def smoothStep1 (x : ℝ) : ℝ :=
  let u := clampUnit x
  (20 / 3 : ℝ) * (-30 * u ^ 2 + 60 * u ^ 3 - 30 * u ^ 4)

private def smoothStep2 (x : ℝ) : ℝ :=
  let u := clampUnit x
  (20 / 3 : ℝ) ^ 2 * (-60 * u + 180 * u ^ 2 - 120 * u ^ 3)

private lemma continuous_smoothStep : Continuous smoothStep := by
  unfold smoothStep
  exact continuous_const.sub (((continuous_const.mul (continuous_clampUnit.pow 3)).sub
    (continuous_const.mul (continuous_clampUnit.pow 4))).add
    (continuous_const.mul (continuous_clampUnit.pow 5)))

private lemma continuous_smoothStep1 : Continuous smoothStep1 := by
  unfold smoothStep1
  exact continuous_const.mul (((continuous_const.mul (continuous_clampUnit.pow 2)).add
    (continuous_const.mul (continuous_clampUnit.pow 3))).sub
    (continuous_const.mul (continuous_clampUnit.pow 4)))

private lemma continuous_smoothStep2 : Continuous smoothStep2 := by
  unfold smoothStep2
  exact continuous_const.mul (((continuous_const.mul continuous_clampUnit).add
    (continuous_const.mul (continuous_clampUnit.pow 2))).sub
    (continuous_const.mul (continuous_clampUnit.pow 3)))

private lemma smoothStep_eq_one_of_le {x : ℝ} (hx : x ≤ 1 / 10) : smoothStep x = 1 := by
  simp [smoothStep, clampUnit_eq_zero_of_le hx]

private lemma smoothStep_eq_zero_of_ge {x : ℝ} (hx : 1 / 4 ≤ x) : smoothStep x = 0 := by
  simp [smoothStep, clampUnit_eq_one_of_ge hx]
  norm_num

private lemma smoothStep_bounds (x : ℝ) : 0 ≤ smoothStep x ∧ smoothStep x ≤ 1 := by
  unfold smoothStep
  set u := clampUnit x
  have hu0 : 0 ≤ u := clampUnit_nonneg x
  have hu1 : u ≤ 1 := clampUnit_le_one x
  have h1 : 1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) =
      (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by ring
  have h2 : 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 =
      u ^ 3 * (1 + 3 * (1 - u) + 6 * (1 - u) ^ 2) := by ring
  have h3 : 0 ≤ 1 - u := by linarith
  constructor
  · rw [h1]; positivity
  · have : 0 ≤ 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by rw [h2]; positivity
    linarith

private lemma abs_smoothStep1_le (x : ℝ) : |smoothStep1 x| ≤ 1000 := by
  unfold smoothStep1
  set u := clampUnit x
  have hu0 : 0 ≤ u := clampUnit_nonneg x
  have hu1 : u ≤ 1 := clampUnit_le_one x
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ 1 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma abs_smoothStep2_le (x : ℝ) : |smoothStep2 x| ≤ 20000 := by
  unfold smoothStep2
  set u := clampUnit x
  have hu0 : 0 ≤ u := clampUnit_nonneg x
  have hu1 : u ≤ 1 := clampUnit_le_one x
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma abs_smoothStep2_sub_le (x y : ℝ) :
    |smoothStep2 y - smoothStep2 x| ≤ 240000 * |y - x| := by
  unfold smoothStep2
  set u := clampUnit x
  set v := clampUnit y
  have hu0 : 0 ≤ u := clampUnit_nonneg x
  have hu1 : u ≤ 1 := clampUnit_le_one x
  have hv0 : 0 ≤ v := clampUnit_nonneg y
  have hv1 : v ≤ 1 := clampUnit_le_one y
  have hfac : (20 / 3 : ℝ) ^ 2 * (-60 * v + 180 * v ^ 2 - 120 * v ^ 3) -
      (20 / 3 : ℝ) ^ 2 * (-60 * u + 180 * u ^ 2 - 120 * u ^ 3) =
      (20 / 3 : ℝ) ^ 2 * (-60 + 180 * (v + u) - 120 * (v ^ 2 + v * u + u ^ 2)) * (v - u) := by
    ring
  rw [hfac, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (20 / 3 : ℝ) ^ 2)]
  have hpoly : |-60 + 180 * (v + u) - 120 * (v ^ 2 + v * u + u ^ 2)| ≤ 780 := by
    have h1 : v ^ 2 + v * u + u ^ 2 ≤ 3 := by nlinarith
    have h2 : 0 ≤ v ^ 2 + v * u + u ^ 2 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith
  have huv : |v - u| ≤ (20 / 3 : ℝ) * |y - x| := abs_clampUnit_sub_le x y
  calc (20 / 3 : ℝ) ^ 2 * |-60 + 180 * (v + u) - 120 * (v ^ 2 + v * u + u ^ 2)| * |v - u|
      ≤ (20 / 3 : ℝ) ^ 2 * 780 * ((20 / 3 : ℝ) * |y - x|) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) huv (abs_nonneg _)
          (by positivity)
    _ ≤ 240000 * |y - x| := by
        have : (20 / 3 : ℝ) ^ 2 * 780 * (20 / 3 : ℝ) ≤ 240000 := by norm_num
        nlinarith [abs_nonneg (y - x)]

private lemma integral_eq_sub_of_piecewise_hasDerivAt {f f' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (h1 : ∀ x < c₁, HasDerivAt f (f' x) x)
    (h2 : ∀ x, c₁ < x → x < c₂ → HasDerivAt f (f' x) x)
    (h3 : ∀ x, c₂ < x → HasDerivAt f (f' x) x) (a b : ℝ) :
    ∫ t in a..b, f' t = f b - f a := by
  have hsub : ∀ p q : ℝ, p ≤ q → (q ≤ c₁ ∨ (c₁ ≤ p ∧ q ≤ c₂) ∨ c₂ ≤ p) →
      ∫ t in p..q, f' t = f q - f p := by
    intro p q hpq hcase
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hf.continuousOn (fun x hx ↦ ?_)
      (hf'.intervalIntegrable p q)
    rcases hcase with hq | ⟨hp1, hq2⟩ | hp2
    · exact h1 x (hx.2.trans_le hq)
    · exact h2 x (hp1.trans_lt hx.1) (hx.2.trans_le hq2)
    · exact h3 x (hp2.trans_lt hx.1)
  have hle : ∀ p q : ℝ, p ≤ q → ∫ t in p..q, f' t = f q - f p := by
    intro p q hpq
    set m₁ := max p (min q c₁)
    set m₂ := max p (min q c₂)
    have hpm1 : p ≤ m₁ := le_max_left _ _
    have hm1m2 : m₁ ≤ m₂ := max_le_max_left p (min_le_min_left q hc.le)
    have hm2q : m₂ ≤ q := max_le hpq (min_le_left _ _)
    have hI1 : ∫ t in p..m₁, f' t = f m₁ - f p := by
      by_cases hpc1 : p ≤ c₁
      · exact hsub p m₁ hpm1 (Or.inl (max_le hpc1 (min_le_right _ _)))
      · have : m₁ = p := max_eq_left ((min_le_right _ _).trans (le_of_not_ge hpc1))
        rw [this, intervalIntegral.integral_same, sub_self]
    have hI2 : ∫ t in m₁..m₂, f' t = f m₂ - f m₁ := by
      by_cases h12 : m₁ = m₂
      · rw [h12, intervalIntegral.integral_same, sub_self]
      · refine hsub m₁ m₂ hm1m2 (Or.inr (Or.inl ⟨?_, ?_⟩))
        · by_contra hlt
          push Not at hlt
          have hq1 : q ≤ c₁ := by
            have hle1 : min q c₁ < c₁ := (le_max_right p _).trans_lt hlt
            exact le_of_lt (by simpa [min_lt_iff] using hle1)
          have : m₁ = m₂ := by
            simp only [m₁, m₂, min_eq_left hq1, min_eq_left (hq1.trans hc.le)]
          exact h12 this
        · by_contra hgt
          push Not at hgt
          have hp2 : c₂ ≤ p := by
            have : c₂ < max p (min q c₂) := hgt
            cases max_choice p (min q c₂) with
            | inl heq => rw [heq] at this; exact this.le
            | inr heq => rw [heq] at this; linarith [min_le_right q c₂]
          have : m₁ = m₂ := by
            have hm1p : m₁ = p := max_eq_left ((min_le_right _ _).trans (hc.le.trans hp2))
            have hm2p : m₂ = p := max_eq_left ((min_le_right _ _).trans hp2)
            rw [hm1p, hm2p]
          exact h12 this
    have hI3 : ∫ t in m₂..q, f' t = f q - f m₂ := by
      by_cases hqc2 : c₂ ≤ q
      · exact hsub m₂ q hm2q (Or.inr (Or.inr (le_trans (le_min hqc2 le_rfl) (le_max_right _ _))))
      · have : m₂ = q := by
          have hmin : min q c₂ = q := min_eq_left (le_of_not_ge hqc2)
          simp [m₂, hmin, max_eq_right hpq]
        rw [this, intervalIntegral.integral_same, sub_self]
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hf'.intervalIntegrable (μ := volume) p m₁) (hf'.intervalIntegrable (μ := volume) m₁ m₂)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hf'.intervalIntegrable (μ := volume) p m₂) (hf'.intervalIntegrable (μ := volume) m₂ q)
    linarith
  cases le_total a b with
  | inl hab => exact hle a b hab
  | inr hba =>
    rw [intervalIntegral.integral_symm, hle b a hba]
    ring

private lemma integral_smoothStep1_eq (a b : ℝ) :
    ∫ t in a..b, smoothStep1 t = smoothStep b - smoothStep a := by
  refine integral_eq_sub_of_piecewise_hasDerivAt continuous_smoothStep continuous_smoothStep1
    (by norm_num : (1 / 10 : ℝ) < 1 / 4) (fun x hx ↦ ?_) (fun x hx1 hx2 ↦ ?_) (fun x hx ↦ ?_) a b
  · have hev : smoothStep =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact smoothStep_eq_one_of_le hy.le
    have h0 : smoothStep1 x = 0 := by
      simp [smoothStep1, clampUnit_eq_zero_of_le hx.le]
    rw [h0]
    exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
  · have hev : smoothStep =ᶠ[nhds x] fun y ↦
        1 - (10 * ((y - 1 / 10) / (3 / 20)) ^ 3 - 15 * ((y - 1 / 10) / (3 / 20)) ^ 4 +
          6 * ((y - 1 / 10) / (3 / 20)) ^ 5) := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
      simp [smoothStep, clampUnit_eq_of_Icc hy.1.le hy.2.le]
    have hu : HasDerivAt (fun y : ℝ ↦ (y - 1 / 10) / (3 / 20)) (20 / 3 : ℝ) x := by
      have h := ((hasDerivAt_id x).sub_const (1 / 10 : ℝ)).div_const (3 / 20 : ℝ)
      exact h.congr_deriv (by norm_num)
    set u := (x - 1 / 10) / (3 / 20)
    have h3 : HasDerivAt (fun y : ℝ ↦ 10 * ((y - 1 / 10) / (3 / 20)) ^ 3)
        (10 * (3 * u ^ 2 * (20 / 3))) x := (hu.pow 3).const_mul 10
    have h4 : HasDerivAt (fun y : ℝ ↦ 15 * ((y - 1 / 10) / (3 / 20)) ^ 4)
        (15 * (4 * u ^ 3 * (20 / 3))) x := (hu.pow 4).const_mul 15
    have h5 : HasDerivAt (fun y : ℝ ↦ 6 * ((y - 1 / 10) / (3 / 20)) ^ 5)
        (6 * (5 * u ^ 4 * (20 / 3))) x := (hu.pow 5).const_mul 6
    have hd := (hasDerivAt_const x (1 : ℝ)).sub ((h3.sub h4).add h5)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [smoothStep1, clampUnit_eq_of_Icc hx1.le hx2.le, u]
    ring
  · have hev : smoothStep =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact smoothStep_eq_zero_of_ge hy.le
    have h0 : smoothStep1 x = 0 := by
      simp [smoothStep1, clampUnit_eq_one_of_ge hx.le]
      norm_num
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma integral_smoothStep2_eq (a b : ℝ) :
    ∫ t in a..b, smoothStep2 t = smoothStep1 b - smoothStep1 a := by
  refine integral_eq_sub_of_piecewise_hasDerivAt continuous_smoothStep1 continuous_smoothStep2
    (by norm_num : (1 / 10 : ℝ) < 1 / 4) (fun x hx ↦ ?_) (fun x hx1 hx2 ↦ ?_) (fun x hx ↦ ?_) a b
  · have hev : smoothStep1 =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [smoothStep1, clampUnit_eq_zero_of_le hy.le]
    have h0 : smoothStep2 x = 0 := by
      simp [smoothStep2, clampUnit_eq_zero_of_le hx.le]
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hev : smoothStep1 =ᶠ[nhds x] fun y ↦
        (20 / 3 : ℝ) * (-30 * ((y - 1 / 10) / (3 / 20)) ^ 2 +
          60 * ((y - 1 / 10) / (3 / 20)) ^ 3 - 30 * ((y - 1 / 10) / (3 / 20)) ^ 4) := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
      simp [smoothStep1, clampUnit_eq_of_Icc hy.1.le hy.2.le]
    have hu : HasDerivAt (fun y : ℝ ↦ (y - 1 / 10) / (3 / 20)) (20 / 3 : ℝ) x := by
      have h := ((hasDerivAt_id x).sub_const (1 / 10 : ℝ)).div_const (3 / 20 : ℝ)
      exact h.congr_deriv (by norm_num)
    set u := (x - 1 / 10) / (3 / 20)
    have h2 : HasDerivAt (fun y : ℝ ↦ -30 * ((y - 1 / 10) / (3 / 20)) ^ 2)
        (-30 * (2 * u ^ 1 * (20 / 3))) x := (hu.pow 2).const_mul (-30)
    have h3 : HasDerivAt (fun y : ℝ ↦ 60 * ((y - 1 / 10) / (3 / 20)) ^ 3)
        (60 * (3 * u ^ 2 * (20 / 3))) x := (hu.pow 3).const_mul 60
    have h4 : HasDerivAt (fun y : ℝ ↦ 30 * ((y - 1 / 10) / (3 / 20)) ^ 4)
        (30 * (4 * u ^ 3 * (20 / 3))) x := (hu.pow 4).const_mul 30
    have hd := ((h2.add h3).sub h4).const_mul (20 / 3 : ℝ)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [smoothStep2, clampUnit_eq_of_Icc hx1.le hx2.le, u]
    ring
  · have hev : smoothStep1 =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [smoothStep1, clampUnit_eq_one_of_ge hy.le]
      norm_num
    have h0 : smoothStep2 x = 0 := by
      simp [smoothStep2, clampUnit_eq_one_of_ge hx.le]
      norm_num
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma abs_smoothStep_taylor_le (x h : ℝ) :
    |smoothStep (x + h) - smoothStep x - smoothStep1 x * h - (1 / 2) * smoothStep2 x * h ^ 2| ≤
      240000 * |h| ^ 3 := by
  have h1 : ∀ s : ℝ, |smoothStep1 (x + s) - smoothStep1 x - smoothStep2 x * s| ≤
      240000 * s ^ 2 := fun s ↦ by
    have heq : smoothStep1 (x + s) - smoothStep1 x - smoothStep2 x * s =
        ∫ r in x..(x + s), (smoothStep2 r - smoothStep2 x) := by
      rw [intervalIntegral.integral_sub (continuous_smoothStep2.intervalIntegrable _ _)
        intervalIntegrable_const, integral_smoothStep2_eq, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    rw [heq]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + s)
      (C := 240000 * |s|) (fun r hr ↦ by
        rw [Real.norm_eq_abs]
        have hrs : |r - x| ≤ |s| := by
          rcases le_total x (x + s) with hle | hle
          · rw [Set.uIoc_of_le hle] at hr
            rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith)]
            linarith [hr.2]
          · rw [Set.uIoc_of_ge hle] at hr
            rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith)]
            linarith [hr.1]
        exact (abs_smoothStep2_sub_le x r).trans
          (mul_le_mul_of_nonneg_left hrs (by norm_num)))
    rw [Real.norm_eq_abs, show x + s - x = s by ring] at hbd
    calc |∫ r in x..(x + s), (smoothStep2 r - smoothStep2 x)|
        ≤ 240000 * |s| * |s| := hbd
      _ = 240000 * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have h0_eq : smoothStep (x + h) - smoothStep x - smoothStep1 x * h -
      (1 / 2) * smoothStep2 x * h ^ 2 =
      ∫ s in (0 : ℝ)..h, (smoothStep1 (x + s) - smoothStep1 x - smoothStep2 x * s) := by
    have hcomp : ∫ s in (0 : ℝ)..h, smoothStep1 (x + s) = smoothStep (x + h) - smoothStep x := by
      have htr := intervalIntegral.integral_comp_add_left smoothStep1 x (a := (0 : ℝ)) (b := h)
      rw [add_zero] at htr
      rw [htr, integral_smoothStep1_eq]
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ smoothStep1 (x + s)) volume 0 h :=
      (continuous_smoothStep1.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ smoothStep2 x * s) volume 0 h :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 h
    rw [intervalIntegral.integral_sub (hint1.sub intervalIntegrable_const) hint2,
      intervalIntegral.integral_sub hint1 intervalIntegrable_const, hcomp,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  rw [h0_eq]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
    (C := 240000 * h ^ 2) (fun s hs ↦ by
      rw [Real.norm_eq_abs]
      have hs2 : s ^ 2 ≤ h ^ 2 := by
        have habs : |s| ≤ |h| := by
          rcases le_total (0 : ℝ) h with hle | hle
          · rw [Set.uIoc_of_le hle] at hs
            rw [abs_of_nonneg hs.1.le, abs_of_nonneg hle]; exact hs.2
          · rw [Set.uIoc_of_ge hle] at hs
            rw [abs_of_nonpos hs.2, abs_of_nonpos hle]; linarith [hs.1]
        have := pow_le_pow_left₀ (abs_nonneg s) habs 2
        rwa [sq_abs, sq_abs] at this
      exact (h1 s).trans (mul_le_mul_of_nonneg_left hs2 (by norm_num)))
  rw [Real.norm_eq_abs, sub_zero] at hbd
  calc |∫ s in (0 : ℝ)..h, (smoothStep1 (x + s) - smoothStep1 x - smoothStep2 x * s)|
      ≤ 240000 * h ^ 2 * |h| := hbd
    _ = 240000 * |h| ^ 3 := by rw [← sq_abs h]; ring

/-! ### 2. Gaussian Heat Semigroup and Quantitative 1D Lindeberg Bound -/

private def heatSmooth (v : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ u, smoothStep (x + u) ∂(gaussianReal 0 v)

private def heatSmooth1 (v : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ u, smoothStep1 (x + u) ∂(gaussianReal 0 v)

private def heatSmooth2 (v : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ u, smoothStep2 (x + u) ∂(gaussianReal 0 v)

private lemma heatSmooth_zero (x : ℝ) : heatSmooth 0 x = smoothStep x := by
  simp [heatSmooth, gaussianReal_zero_var]

private lemma heatSmooth_bounds (v : ℝ≥0) (x : ℝ) :
    0 ≤ heatSmooth v x ∧ heatSmooth v x ≤ 1 := by
  have hint : Integrable (fun u : ℝ ↦ smoothStep (x + u)) (gaussianReal 0 v) :=
    Integrable.of_bound (continuous_smoothStep.comp (continuous_const.add continuous_id)
      |>.aestronglyMeasurable) 1 (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (smoothStep_bounds _).1]
        exact (smoothStep_bounds _).2)
  constructor
  · exact integral_nonneg fun u ↦ (smoothStep_bounds _).1
  · calc heatSmooth v x ≤ ∫ _u, (1 : ℝ) ∂(gaussianReal 0 v) :=
          integral_mono hint (integrable_const 1) fun u ↦ (smoothStep_bounds _).2
      _ = 1 := by simp

private lemma abs_heatSmooth1_le (v : ℝ≥0) (x : ℝ) : |heatSmooth1 v x| ≤ 1000 := by
  calc |heatSmooth1 v x| ≤ ∫ u, |smoothStep1 (x + u)| ∂(gaussianReal 0 v) := by
        unfold heatSmooth1
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := gaussianReal 0 v) (fun u : ℝ ↦ smoothStep1 (x + u))
    _ ≤ ∫ _u, (1000 : ℝ) ∂(gaussianReal 0 v) := by
        refine integral_mono ?_ (integrable_const 1000) fun u ↦ abs_smoothStep1_le _
        exact Integrable.of_bound
          ((continuous_smoothStep1.comp (continuous_const.add continuous_id)).abs
            |>.aestronglyMeasurable) 1000 (Eventually.of_forall fun u ↦ by
              simpa [Real.norm_eq_abs] using abs_smoothStep1_le (x + u))
    _ = 1000 := by simp

private lemma abs_heatSmooth2_le (v : ℝ≥0) (x : ℝ) : |heatSmooth2 v x| ≤ 20000 := by
  calc |heatSmooth2 v x| ≤ ∫ u, |smoothStep2 (x + u)| ∂(gaussianReal 0 v) := by
        unfold heatSmooth2
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := gaussianReal 0 v) (fun u : ℝ ↦ smoothStep2 (x + u))
    _ ≤ ∫ _u, (20000 : ℝ) ∂(gaussianReal 0 v) := by
        refine integral_mono ?_ (integrable_const 20000) fun u ↦ abs_smoothStep2_le _
        exact Integrable.of_bound
          ((continuous_smoothStep2.comp (continuous_const.add continuous_id)).abs
            |>.aestronglyMeasurable) 20000 (Eventually.of_forall fun u ↦ by
              simpa [Real.norm_eq_abs] using abs_smoothStep2_le (x + u))
    _ = 20000 := by simp

private lemma measurable_heatSmooth (v : ℝ≥0) : Measurable (heatSmooth v) := by
  unfold heatSmooth
  have h1 : StronglyMeasurable (Function.uncurry fun (x u : ℝ) ↦ smoothStep (x + u)) :=
    (continuous_smoothStep.comp (continuous_fst.add continuous_snd)).stronglyMeasurable
  exact h1.integral_prod_right.measurable

private lemma measurable_heatSmooth1 (v : ℝ≥0) : Measurable (heatSmooth1 v) := by
  unfold heatSmooth1
  have h1 : StronglyMeasurable (Function.uncurry fun (x u : ℝ) ↦ smoothStep1 (x + u)) :=
    (continuous_smoothStep1.comp (continuous_fst.add continuous_snd)).stronglyMeasurable
  exact h1.integral_prod_right.measurable

private lemma measurable_heatSmooth2 (v : ℝ≥0) : Measurable (heatSmooth2 v) := by
  unfold heatSmooth2
  have h1 : StronglyMeasurable (Function.uncurry fun (x u : ℝ) ↦ smoothStep2 (x + u)) :=
    (continuous_smoothStep2.comp (continuous_fst.add continuous_snd)).stronglyMeasurable
  exact h1.integral_prod_right.measurable

private lemma heatSmooth_add (v₁ v₂ : ℝ≥0) (x : ℝ) :
    heatSmooth (v₁ + v₂) x = ∫ u, heatSmooth v₁ (x + u) ∂(gaussianReal 0 v₂) := by
  unfold heatSmooth
  have hconv : gaussianReal 0 (v₁ + v₂) = (gaussianReal 0 v₂) ∗ (gaussianReal 0 v₁) := by
    rw [gaussianReal_conv_gaussianReal, add_zero, add_comm]
  rw [hconv]
  have hint : Integrable (fun z : ℝ ↦ smoothStep (x + z))
      ((gaussianReal 0 v₂) ∗ (gaussianReal 0 v₁)) :=
    Integrable.of_bound (continuous_smoothStep.comp (continuous_const.add continuous_id)
      |>.aestronglyMeasurable) 1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (smoothStep_bounds _).1]
        exact (smoothStep_bounds _).2)
  rw [integral_conv hint]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [add_assoc]

private lemma abs_heatSmooth_taylor_le (v : ℝ≥0) (x h : ℝ) :
    |heatSmooth v (x + h) - heatSmooth v x - heatSmooth1 v x * h -
        (1 / 2) * heatSmooth2 v x * h ^ 2| ≤ 240000 * |h| ^ 3 := by
  have hint0 : Integrable (fun u : ℝ ↦ smoothStep (x + h + u)) (gaussianReal 0 v) :=
    Integrable.of_bound (continuous_smoothStep.comp (continuous_const.add continuous_id)
      |>.aestronglyMeasurable) 1 (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (smoothStep_bounds _).1]
        exact (smoothStep_bounds _).2)
  have hintx : Integrable (fun u : ℝ ↦ smoothStep (x + u)) (gaussianReal 0 v) :=
    Integrable.of_bound (continuous_smoothStep.comp (continuous_const.add continuous_id)
      |>.aestronglyMeasurable) 1 (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (smoothStep_bounds _).1]
        exact (smoothStep_bounds _).2)
  have hint1 : Integrable (fun u : ℝ ↦ smoothStep1 (x + u) * h) (gaussianReal 0 v) :=
    (Integrable.of_bound (continuous_smoothStep1.comp (continuous_const.add continuous_id)
      |>.aestronglyMeasurable) 1000 (Eventually.of_forall fun u ↦ by
        simpa [Real.norm_eq_abs] using abs_smoothStep1_le (x + u))).mul_const h
  have hint2 : Integrable (fun u : ℝ ↦ (1 / 2) * smoothStep2 (x + u) * h ^ 2)
      (gaussianReal 0 v) :=
    ((Integrable.of_bound (continuous_smoothStep2.comp (continuous_const.add continuous_id)
      |>.aestronglyMeasurable) 20000 (Eventually.of_forall fun u ↦ by
        simpa [Real.norm_eq_abs] using abs_smoothStep2_le (x + u))).const_mul (1 / 2)).mul_const _
  have heq : heatSmooth v (x + h) - heatSmooth v x - heatSmooth1 v x * h -
        (1 / 2) * heatSmooth2 v x * h ^ 2 =
      ∫ u, (smoothStep (x + u + h) - smoothStep (x + u) - smoothStep1 (x + u) * h -
        (1 / 2) * smoothStep2 (x + u) * h ^ 2) ∂(gaussianReal 0 v) := by
    have hcongr : (fun u : ℝ ↦ smoothStep (x + h + u)) = fun u : ℝ ↦ smoothStep (x + u + h) :=
      funext fun u ↦ by ring_nf
    have hint0' : Integrable (fun u : ℝ ↦ smoothStep (x + u + h)) (gaussianReal 0 v) :=
      hcongr ▸ hint0
    have hint0x : Integrable (fun u : ℝ ↦ smoothStep (x + u + h) - smoothStep (x + u))
        (gaussianReal 0 v) := hint0'.sub hintx
    have hint0x1 : Integrable (fun u : ℝ ↦
        smoothStep (x + u + h) - smoothStep (x + u) - smoothStep1 (x + u) * h)
        (gaussianReal 0 v) := hint0x.sub hint1
    unfold heatSmooth heatSmooth1 heatSmooth2
    symm
    rw [integral_sub hint0x1 hint2, integral_sub hint0x hint1, integral_sub hint0' hintx,
      hcongr, integral_mul_const, integral_mul_const, integral_const_mul]
  rw [heq]
  have hnorm : |∫ u, (smoothStep (x + u + h) - smoothStep (x + u) - smoothStep1 (x + u) * h -
      (1 / 2) * smoothStep2 (x + u) * h ^ 2) ∂(gaussianReal 0 v)| ≤
      ∫ u, |smoothStep (x + u + h) - smoothStep (x + u) - smoothStep1 (x + u) * h -
      (1 / 2) * smoothStep2 (x + u) * h ^ 2| ∂(gaussianReal 0 v) :=
    abs_integral_le_integral_abs _
  calc |∫ u, (smoothStep (x + u + h) - smoothStep (x + u) - smoothStep1 (x + u) * h -
        (1 / 2) * smoothStep2 (x + u) * h ^ 2) ∂(gaussianReal 0 v)|
      ≤ ∫ u, |smoothStep (x + u + h) - smoothStep (x + u) - smoothStep1 (x + u) * h -
        (1 / 2) * smoothStep2 (x + u) * h ^ 2| ∂(gaussianReal 0 v) := hnorm
    _ ≤ ∫ _u, (240000 * |h| ^ 3) ∂(gaussianReal 0 v) := by
        refine integral_mono ?_ (integrable_const _) fun u ↦ abs_smoothStep_taylor_le (x + u) h
        exact (((hint0.congr (Eventually.of_forall fun u ↦ by ring_nf)).sub hintx).sub hint1
          |>.sub hint2).abs
    _ = 240000 * |h| ^ 3 := by simp

private lemma integral_abs_cube_gaussianReal_le (v : ℝ≥0) :
    ∫ u, |u| ^ 3 ∂(gaussianReal 0 v) ≤ 24 * (v : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set s := Real.sqrt (v : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
  have hcube : ∀ u : ℝ, |u| ^ 3 ≤ 6 * s ^ 3 * (Real.exp (u / s) + Real.exp (-u / s)) := fun u ↦ by
    have h1 : ∀ y : ℝ, 0 ≤ y → y ^ 3 ≤ 6 * Real.exp y := fun y hy ↦ by
      have h := Real.sum_le_exp_of_nonneg hy 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h
      nlinarith [sq_nonneg y]
    have hy := h1 (|u| / s) (by positivity)
    have hexp : Real.exp (|u| / s) ≤ Real.exp (u / s) + Real.exp (-u / s) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u / s)]
      · rw [abs_of_nonpos hu]; linarith [Real.exp_pos (u / s)]
    rw [div_pow, div_le_iff₀ (pow_pos hs_pos 3)] at hy
    calc |u| ^ 3 ≤ 6 * Real.exp (|u| / s) * s ^ 3 := hy
      _ ≤ 6 * (Real.exp (u / s) + Real.exp (-u / s)) * s ^ 3 := by
          gcongr
      _ = 6 * s ^ 3 * (Real.exp (u / s) + Real.exp (-u / s)) := by ring
  have hint_pos : Integrable (fun u : ℝ ↦ Real.exp (s⁻¹ * u)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal (μ := 0) (v := v) s⁻¹
  have hint_neg : Integrable (fun u : ℝ ↦ Real.exp ((-s⁻¹) * u)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-s⁻¹)
  have hmgf_pos : ∫ u, Real.exp (u / s) ∂(gaussianReal 0 v) = Real.exp (1 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) s⁻¹
    simp only [mgf, id_eq, zero_mul, zero_add] at h
    have hcongr : (fun u : ℝ ↦ Real.exp (u / s)) = fun u : ℝ ↦ Real.exp (s⁻¹ * u) :=
      funext fun u ↦ by ring_nf
    rw [hcongr, h]
    congr 1
    have hs2 : s ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
    field_simp [hs_pos.ne']
    linarith
  have hmgf_neg : ∫ u, Real.exp (-u / s) ∂(gaussianReal 0 v) = Real.exp (1 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (-s⁻¹)
    simp only [mgf, id_eq, zero_mul, zero_add] at h
    have hcongr : (fun u : ℝ ↦ Real.exp (-u / s)) = fun u : ℝ ↦ Real.exp ((-s⁻¹) * u) :=
      funext fun u ↦ by ring_nf
    rw [hcongr, h]
    congr 1
    have hs2 : s ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
    field_simp [hs_pos.ne']
    linarith
  have hint_rhs : Integrable (fun u : ℝ ↦ 6 * s ^ 3 * (Real.exp (u / s) + Real.exp (-u / s)))
      (gaussianReal 0 v) := by
    have h1 : Integrable (fun u : ℝ ↦ Real.exp (u / s)) (gaussianReal 0 v) :=
      hint_pos.congr (Eventually.of_forall fun u ↦ by ring_nf)
    have h2 : Integrable (fun u : ℝ ↦ Real.exp (-u / s)) (gaussianReal 0 v) :=
      hint_neg.congr (Eventually.of_forall fun u ↦ by ring_nf)
    exact (h1.add h2).const_mul (6 * s ^ 3)
  have hint_lhs : Integrable (fun u : ℝ ↦ |u| ^ 3) (gaussianReal 0 v) :=
    hint_rhs.mono' (by fun_prop) (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hcube u)
  have hpow3 : s ^ 3 = (v : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show s = (v : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (v : ℝ),
      ← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le]
    norm_num
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.exp_one_lt_d9
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc ∫ u, |u| ^ 3 ∂(gaussianReal 0 v)
      ≤ ∫ u, 6 * s ^ 3 * (Real.exp (u / s) + Real.exp (-u / s)) ∂(gaussianReal 0 v) :=
        integral_mono hint_lhs hint_rhs hcube
    _ = 6 * s ^ 3 * ((∫ u, Real.exp (u / s) ∂(gaussianReal 0 v)) +
          ∫ u, Real.exp (-u / s) ∂(gaussianReal 0 v)) := by
        rw [integral_const_mul, integral_add
          (hint_pos.congr (Eventually.of_forall fun u ↦ by ring_nf))
          (hint_neg.congr (Eventually.of_forall fun u ↦ by ring_nf))]
    _ = 6 * s ^ 3 * (2 * Real.exp (1 / 2)) := by rw [hmgf_pos, hmgf_neg]; ring
    _ ≤ 24 * s ^ 3 := by nlinarith [pow_pos hs_pos 3]
    _ = 24 * (v : ℝ) ^ (3 / 2 : ℝ) := by rw [hpow3]

private lemma lindeberg_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hXY : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y)
    (hY3 : Integrable (fun ω ↦ |Y ω| ^ 3) μ)
    (hY_mean : ∫ ω, Y ω ∂μ = 0) (v vY : ℝ≥0)
    (hY_var : ∫ ω, (Y ω) ^ 2 ∂μ = (vY : ℝ)) :
    |∫ ω, heatSmooth v (X ω + Y ω) ∂μ - ∫ ω, heatSmooth (v + vY) (X ω) ∂μ| ≤
      240000 * ((∫ ω, |Y ω| ^ 3 ∂μ) + 24 * (vY : ℝ) ^ (3 / 2 : ℝ)) := by
  have hY1 : Integrable Y μ := by
    refine (hY3.add (integrable_const 1)).mono' hY.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have h0 : 0 ≤ |Y ω| := abs_nonneg _
    nlinarith [sq_nonneg (|Y ω| - 1)]
  have hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ := by
    refine (hY3.add (integrable_const 1)).mono' (hY.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    rw [← sq_abs (Y ω)]
    have h0 : 0 ≤ |Y ω| := abs_nonneg _
    nlinarith [sq_nonneg (|Y ω| - 1)]
  have hint_XY : Integrable (fun ω ↦ heatSmooth v (X ω + Y ω)) μ :=
    Integrable.of_bound ((measurable_heatSmooth v).comp (hX.add hY) |>.aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (heatSmooth_bounds v _).1]
        exact (heatSmooth_bounds v _).2)
  have hint_X : Integrable (fun ω ↦ heatSmooth v (X ω)) μ :=
    Integrable.of_bound ((measurable_heatSmooth v).comp hX |>.aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (heatSmooth_bounds v _).1]
        exact (heatSmooth_bounds v _).2)
  have hint_X1Y : Integrable (fun ω ↦ heatSmooth1 v (X ω) * Y ω) μ :=
    (hY1.abs.const_mul 1000).mono'
      (((measurable_heatSmooth1 v).comp hX).mul hY |>.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_heatSmooth1_le v _) (abs_nonneg _))
  have hint_X2Y2 : Integrable (fun ω ↦ (1 / 2) * heatSmooth2 v (X ω) * (Y ω) ^ 2) μ :=
    (hY2.const_mul 10000).mono'
      (((((measurable_heatSmooth2 v).comp hX).const_mul (1 / 2)).mul (hY.pow_const 2))
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg (Y ω))]
        have := abs_heatSmooth2_le v (X ω)
        nlinarith [sq_nonneg (Y ω)])
  have hmul1 : ∫ ω, heatSmooth1 v (X ω) * Y ω ∂μ = 0 := by
    have hind : IndepFun (fun ω ↦ heatSmooth1 v (X ω)) Y μ :=
      hXY.comp (measurable_heatSmooth1 v) measurable_id
    have hm := hind.integral_mul_eq_mul_integral
      (((measurable_heatSmooth1 v).comp hX).aestronglyMeasurable) hY.aestronglyMeasurable
    simp only [Pi.mul_apply] at hm
    rw [hm, hY_mean, mul_zero]
  have hmul2 : ∫ ω, (1 / 2) * heatSmooth2 v (X ω) * (Y ω) ^ 2 ∂μ =
      (1 / 2) * (∫ ω, heatSmooth2 v (X ω) ∂μ) * (vY : ℝ) := by
    have hind : IndepFun (fun ω ↦ heatSmooth2 v (X ω)) (fun ω ↦ (Y ω) ^ 2) μ :=
      hXY.comp (measurable_heatSmooth2 v) (measurable_id.pow_const 2)
    have heq : (fun ω ↦ (1 / 2) * heatSmooth2 v (X ω) * (Y ω) ^ 2) =
        fun ω ↦ (1 / 2) * (heatSmooth2 v (X ω) * (Y ω) ^ 2) := funext fun ω ↦ by ring
    have hm := hind.integral_mul_eq_mul_integral
      (((measurable_heatSmooth2 v).comp hX).aestronglyMeasurable)
      (hY.pow_const 2).aestronglyMeasurable
    simp only [Pi.mul_apply] at hm
    rw [heq, integral_const_mul, hm, hY_var, mul_assoc]
  have hpartY : |∫ ω, heatSmooth v (X ω + Y ω) ∂μ -
      ((∫ ω, heatSmooth v (X ω) ∂μ) + (1 / 2) * (∫ ω, heatSmooth2 v (X ω) ∂μ) * (vY : ℝ))| ≤
      240000 * ∫ ω, |Y ω| ^ 3 ∂μ := by
    have heq : ∫ ω, heatSmooth v (X ω + Y ω) ∂μ -
        ((∫ ω, heatSmooth v (X ω) ∂μ) + (1 / 2) * (∫ ω, heatSmooth2 v (X ω) ∂μ) * (vY : ℝ)) =
        ∫ ω, (heatSmooth v (X ω + Y ω) - heatSmooth v (X ω) - heatSmooth1 v (X ω) * Y ω -
          (1 / 2) * heatSmooth2 v (X ω) * (Y ω) ^ 2) ∂μ := by
      have h1 : Integrable (fun ω ↦ heatSmooth v (X ω + Y ω) - heatSmooth v (X ω)) μ :=
        hint_XY.sub hint_X
      have h2 : Integrable (fun ω ↦
          heatSmooth v (X ω + Y ω) - heatSmooth v (X ω) - heatSmooth1 v (X ω) * Y ω) μ :=
        h1.sub hint_X1Y
      symm
      rw [integral_sub h2 hint_X2Y2, integral_sub h1 hint_X1Y, integral_sub hint_XY hint_X,
        hmul1, hmul2]
      ring
    rw [heq]
    calc |∫ ω, (heatSmooth v (X ω + Y ω) - heatSmooth v (X ω) - heatSmooth1 v (X ω) * Y ω -
          (1 / 2) * heatSmooth2 v (X ω) * (Y ω) ^ 2) ∂μ|
        ≤ ∫ ω, |heatSmooth v (X ω + Y ω) - heatSmooth v (X ω) - heatSmooth1 v (X ω) * Y ω -
          (1 / 2) * heatSmooth2 v (X ω) * (Y ω) ^ 2| ∂μ :=
            abs_integral_le_integral_abs _
      _ ≤ ∫ ω, 240000 * |Y ω| ^ 3 ∂μ :=
          integral_mono ((((hint_XY.sub hint_X).sub hint_X1Y).sub hint_X2Y2).abs)
            (hY3.const_mul 240000) fun ω ↦ abs_heatSmooth_taylor_le v (X ω) (Y ω)
      _ = 240000 * ∫ ω, |Y ω| ^ 3 ∂μ := integral_const_mul _ _
  have hpartG : |∫ ω, heatSmooth (v + vY) (X ω) ∂μ -
      ((∫ ω, heatSmooth v (X ω) ∂μ) + (1 / 2) * (∫ ω, heatSmooth2 v (X ω) ∂μ) * (vY : ℝ))| ≤
      240000 * (24 * (vY : ℝ) ^ (3 / 2 : ℝ)) := by
    have hptG : ∀ x : ℝ, |heatSmooth (v + vY) x -
        (heatSmooth v x + (1 / 2) * heatSmooth2 v x * (vY : ℝ))| ≤
        240000 * (24 * (vY : ℝ) ^ (3 / 2 : ℝ)) := fun x ↦ by
      rw [heatSmooth_add v vY x]
      have hG1 : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 vY) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      have hG2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 vY) := by
        have h := (memLp_id_gaussianReal (μ := 0) (v := vY) 2).integrable_sq
        simpa using h
      have hG3 : Integrable (fun u : ℝ ↦ |u| ^ 3) (gaussianReal 0 vY) := by
        have h := (memLp_id_gaussianReal (μ := 0) (v := vY) 3).integrable_norm_pow (by norm_num)
        simpa [Real.norm_eq_abs] using h
      have hG_mean : ∫ u, u ∂(gaussianReal 0 vY) = 0 := integral_id_gaussianReal
      have hG_var : ∫ u, u ^ 2 ∂(gaussianReal 0 vY) = (vY : ℝ) := by
        have hv := variance_id_gaussianReal (μ := 0) (v := vY)
        rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
        simp only [id_eq, hG_mean, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero] at hv
        exact hv
      have hint_g0 : Integrable (fun u : ℝ ↦ heatSmooth v (x + u)) (gaussianReal 0 vY) :=
        Integrable.of_bound
          ((measurable_heatSmooth v).comp (measurable_const.add measurable_id)
            |>.aestronglyMeasurable) 1 (Eventually.of_forall fun u ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (heatSmooth_bounds v _).1]
              exact (heatSmooth_bounds v _).2)
      have heqG : (∫ u, heatSmooth v (x + u) ∂(gaussianReal 0 vY)) -
          (heatSmooth v x + (1 / 2) * heatSmooth2 v x * (vY : ℝ)) =
          ∫ u, (heatSmooth v (x + u) - heatSmooth v x - heatSmooth1 v x * u -
            (1 / 2) * heatSmooth2 v x * u ^ 2) ∂(gaussianReal 0 vY) := by
        have h1 : Integrable (fun u : ℝ ↦ heatSmooth v (x + u) - heatSmooth v x)
            (gaussianReal 0 vY) := hint_g0.sub (integrable_const _)
        have h2 : Integrable (fun u : ℝ ↦
            heatSmooth v (x + u) - heatSmooth v x - heatSmooth1 v x * u)
            (gaussianReal 0 vY) := h1.sub (hG1.const_mul _)
        have h3 : Integrable (fun u : ℝ ↦ (1 / 2) * heatSmooth2 v x * u ^ 2)
            (gaussianReal 0 vY) := hG2.const_mul _
        symm
        rw [integral_sub h2 h3, integral_sub h1 (hG1.const_mul _),
          integral_sub hint_g0 (integrable_const _), integral_const, integral_const_mul,
          integral_const_mul, hG_mean, hG_var]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_zero, sub_zero]
        ring
      rw [heqG]
      calc |∫ u, (heatSmooth v (x + u) - heatSmooth v x - heatSmooth1 v x * u -
            (1 / 2) * heatSmooth2 v x * u ^ 2) ∂(gaussianReal 0 vY)|
          ≤ ∫ u, |heatSmooth v (x + u) - heatSmooth v x - heatSmooth1 v x * u -
            (1 / 2) * heatSmooth2 v x * u ^ 2| ∂(gaussianReal 0 vY) :=
              abs_integral_le_integral_abs _
        _ ≤ ∫ u, 240000 * |u| ^ 3 ∂(gaussianReal 0 vY) :=
            integral_mono
              ((((hint_g0.sub (integrable_const _)).sub (hG1.const_mul _)).sub
                (hG2.const_mul _)).abs)
              (hG3.const_mul 240000) fun u ↦ abs_heatSmooth_taylor_le v x u
        _ = 240000 * ∫ u, |u| ^ 3 ∂(gaussianReal 0 vY) := integral_const_mul _ _
        _ ≤ 240000 * (24 * (vY : ℝ) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (integral_abs_cube_gaussianReal_le vY) (by norm_num)
    have hint_Xg : Integrable (fun ω ↦ heatSmooth (v + vY) (X ω)) μ :=
      Integrable.of_bound ((measurable_heatSmooth (v + vY)).comp hX |>.aestronglyMeasurable) 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (heatSmooth_bounds (v + vY) _).1]
          exact (heatSmooth_bounds (v + vY) _).2)
    have hint_X2 : Integrable (fun ω ↦ heatSmooth2 v (X ω)) μ :=
      Integrable.of_bound ((measurable_heatSmooth2 v).comp hX |>.aestronglyMeasurable) 20000
        (Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_heatSmooth2_le v (X ω))
    have heq : (∫ ω, heatSmooth (v + vY) (X ω) ∂μ) -
        ((∫ ω, heatSmooth v (X ω) ∂μ) + (1 / 2) * (∫ ω, heatSmooth2 v (X ω) ∂μ) * (vY : ℝ)) =
        ∫ ω, (heatSmooth (v + vY) (X ω) -
          (heatSmooth v (X ω) + (1 / 2) * heatSmooth2 v (X ω) * (vY : ℝ))) ∂μ := by
      have h2 : Integrable (fun ω ↦ (1 / 2) * heatSmooth2 v (X ω) * (vY : ℝ)) μ :=
        (hint_X2.const_mul (1 / 2)).mul_const (vY : ℝ)
      have h12 : Integrable (fun ω ↦
          heatSmooth v (X ω) + (1 / 2) * heatSmooth2 v (X ω) * (vY : ℝ)) μ :=
        hint_X.add h2
      symm
      rw [integral_sub hint_Xg h12, integral_add hint_X h2, integral_mul_const, integral_const_mul]
    rw [heq]
    calc |∫ ω, (heatSmooth (v + vY) (X ω) -
          (heatSmooth v (X ω) + (1 / 2) * heatSmooth2 v (X ω) * (vY : ℝ))) ∂μ|
        ≤ ∫ ω, |heatSmooth (v + vY) (X ω) -
          (heatSmooth v (X ω) + (1 / 2) * heatSmooth2 v (X ω) * (vY : ℝ))| ∂μ :=
            abs_integral_le_integral_abs _
      _ ≤ ∫ _ω, (240000 * (24 * (vY : ℝ) ^ (3 / 2 : ℝ))) ∂μ :=
          integral_mono ((hint_Xg.sub (hint_X.add ((hint_X2.const_mul _).mul_const _))).abs)
            (integrable_const _) fun ω ↦ hptG (X ω)
      _ = 240000 * (24 * (vY : ℝ) ^ (3 / 2 : ℝ)) := by simp
  have htri := abs_sub_le
    (∫ ω, heatSmooth v (X ω + Y ω) ∂μ)
    ((∫ ω, heatSmooth v (X ω) ∂μ) + (1 / 2) * (∫ ω, heatSmooth2 v (X ω) ∂μ) * (vY : ℝ))
    (∫ ω, heatSmooth (v + vY) (X ω) ∂μ)
  rw [abs_sub_comm ((∫ ω, heatSmooth v (X ω) ∂μ) + _)] at htri
  linarith

private lemma integral_gaussianReal_smoothStep_le :
    ∫ u, smoothStep u ∂(gaussianReal 0 1) ≤ 62 / 100 := by
  have hle_ind : ∀ u : ℝ, smoothStep u ≤ (Set.Iic (1 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) u := by
    intro u
    by_cases hu : u ≤ 1 / 4
    · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hu)]
      exact (smoothStep_bounds u).2
    · push Not at hu
      rw [Set.indicator_of_notMem (show u ∉ Set.Iic (1 / 4 : ℝ) by rw [Set.mem_Iic]; linarith)]
      rw [smoothStep_eq_zero_of_ge hu.le]
  have hint_s : Integrable smoothStep (gaussianReal 0 1) :=
    Integrable.of_bound continuous_smoothStep.aestronglyMeasurable 1
      (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothStep_bounds u).1]
      exact (smoothStep_bounds u).2)
  have hint_ind : Integrable ((Set.Iic (1 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)))
      (gaussianReal 0 1) := (integrable_const 1).indicator measurableSet_Iic
  have hstep1 : ∫ u, smoothStep u ∂(gaussianReal 0 1) ≤
      (gaussianReal 0 1).real (Set.Iic (1 / 4 : ℝ)) := by
    calc ∫ u, smoothStep u ∂(gaussianReal 0 1)
        ≤ ∫ u, (Set.Iic (1 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) u ∂(gaussianReal 0 1) :=
          integral_mono hint_s hint_ind hle_ind
      _ = (gaussianReal 0 1).real (Set.Iic (1 / 4 : ℝ)) := by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  have hsplit : Set.Iic (1 / 4 : ℝ) = Set.Iic 0 ∪ Set.Ioc 0 (1 / 4) := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]; constructor
    · intro h
      rcases le_or_gt x 0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, h⟩
    · rintro (h0 | ⟨_, h1⟩)
      · linarith
      · exact h1
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 (1 / 4)) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [Set.mem_Iic.mp hx1, (Set.mem_Ioc.mp hx2).1]
  have hadd : (gaussianReal 0 1).real (Set.Iic (1 / 4 : ℝ)) =
      (gaussianReal 0 1).real (Set.Iic 0) + (gaussianReal 0 1).real (Set.Ioc 0 (1 / 4)) := by
    rw [hsplit, measureReal_union hdisj measurableSet_Ioc]
  have hhalf : (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
    have hsym : (gaussianReal 0 1) (Set.Iic (0 : ℝ)) = (gaussianReal 0 1) (Set.Ici (0 : ℝ)) := by
      have hmap := gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at hmap
      have heq := congrArg (fun m : Measure ℝ ↦ m (Set.Iic (0 : ℝ))) hmap.symm
      rw [Measure.map_apply measurable_neg measurableSet_Iic] at heq
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
        ext x; simp [Set.mem_Ici]
      rwa [hpre] at heq
    have hzero : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := by
      have hns := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
      exact @measure_singleton _ _ _ hns 0
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := by
      ext x; simp
    have hinter : Set.Iic (0 : ℝ) ∩ Set.Ici (0 : ℝ) = {0} := by
      ext x; simp [le_antisymm_iff]
    have hsum := measure_union_add_inter (μ := gaussianReal 0 1) (Set.Iic (0 : ℝ))
      (t := Set.Ici (0 : ℝ)) measurableSet_Ici
    rw [hunion, hinter, hzero, add_zero, measure_univ, ← hsym] at hsum
    have hreal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
    simp only [Measure.real]
    linarith
  have hstrip : (gaussianReal 0 1).real (Set.Ioc 0 (1 / 4 : ℝ)) ≤ 12 / 100 := by
    rw [Measure.real, gaussianReal_apply_eq_integral (μ := 0) (v := 1) (by norm_num)]
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
    have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 9 / 20 := fun x ↦ by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
      have hsqrt : (20 / 9 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have hpi := Real.pi_gt_three
        nlinarith
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 9 / 20 :=
        calc (Real.sqrt (2 * Real.pi))⁻¹
            ≤ (20 / 9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt
          _ = 9 / 20 := by norm_num
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
        _ ≤ 9 / 20 := hinv
    have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioc 0 (1 / 4 : ℝ)) volume :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    calc ∫ x in Set.Ioc 0 (1 / 4 : ℝ), gaussianPDFReal 0 1 x ∂volume
        ≤ ∫ _x in Set.Ioc 0 (1 / 4 : ℝ), (9 / 20 : ℝ) ∂volume :=
          setIntegral_mono_on hint_pdf (integrableOn_const (by simp)) measurableSet_Ioc
            fun x _ ↦ hpdf_le x
      _ = (volume.real (Set.Ioc 0 (1 / 4 : ℝ))) * (9 / 20 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = (1 / 4 : ℝ) * (9 / 20 : ℝ) := by
          rw [Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
      _ ≤ 12 / 100 := by norm_num
  linarith

/-- **Quantitative 1D Lindeberg upper-tail bound:** given $0 < v_{\min} \le v_{\max}$ and
$M_3 > 0$, there exists $V_0 > 0$ such that for any probability measure $\mu$ and any finite
independent family $\xi_0, \dots, \xi_{k-1}$ of mean-zero random variables with variances in
$[v_{\min}, v_{\max}]$, third moments $\mathbb{E}[|\xi_j|^3] \le M_3$, and total variance
$V = \sum_j \mathrm{Var}(\xi_j) \ge V_0$,
$\mu(\{\sum_j \xi_j \le 0.10 \sqrt{V}\}) \le 0.65$. -/
theorem lindeberg_upper_tail_le {v_min v_max M₃ : ℝ} (hv_min : 0 < v_min) (hv_max : v_min ≤ v_max)
    (hM₃ : 0 < M₃) :
    ∃ V₀ : ℝ, 0 < V₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (k : ℕ) (ξ : Fin k → Ω → ℝ),
      iIndepFun ξ μ →
      (∀ j, Measurable (ξ j)) →
      (∀ j, Integrable (fun ω ↦ |ξ j ω| ^ 3) μ) →
      (∀ j, ∫ ω, ξ j ω ∂μ = 0) →
      (∀ j, v_min ≤ ∫ ω, (ξ j ω) ^ 2 ∂μ ∧ ∫ ω, (ξ j ω) ^ 2 ∂μ ≤ v_max) →
      (∀ j, ∫ ω, |ξ j ω| ^ 3 ∂μ ≤ M₃) →
      let V : ℝ := ∑ j : Fin k, ∫ ω, (ξ j ω) ^ 2 ∂μ
      V₀ ≤ V →
      μ.real {ω | ∑ j : Fin k, ξ j ω ≤ (1 / 10 : ℝ) * Real.sqrt V} ≤ 13 / 20 := by
  have hv_max_pos : 0 < v_max := hv_min.trans_le hv_max
  let B : ℝ := 240000 * (M₃ + 24 * v_max ^ (3 / 2 : ℝ)) / v_min
  have hB_pos : 0 < B := by positivity
  refine ⟨max 1 ((B / (3 / 100)) ^ 2), by positivity, fun {Ω} _ μ _ k ξ hind hmeas h3 hmean hvar
      hM3 hV ↦ ?_⟩
  set V : ℝ := ∑ j : Fin k, ∫ ω, (ξ j ω) ^ 2 ∂μ
  have hV_ge1 : 1 ≤ V := (le_max_left _ _).trans hV
  have hV_pos : 0 < V := by linarith
  have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  have hk_le : (k : ℝ) ≤ V / v_min := by
    rw [le_div_iff₀ hv_min]
    calc (k : ℝ) * v_min = ∑ _j : Fin k, v_min := by simp
      _ ≤ ∑ j : Fin k, ∫ ω, (ξ j ω) ^ 2 ∂μ := Finset.sum_le_sum fun j _ ↦ (hvar j).1
      _ = V := rfl
  let η : Fin k → Ω → ℝ := fun j ω ↦ ξ j ω / Real.sqrt V
  let σ₂ : Fin k → ℝ≥0 := fun j ↦ ⟨(∫ ω, (ξ j ω) ^ 2 ∂μ) / V, by
    have := (hvar j).1; positivity⟩
  have hσ₂_sum : ∑ j : Fin k, σ₂ j = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_one]
    change ∑ j : Fin k, (∫ ω, (ξ j ω) ^ 2 ∂μ) / V = 1
    rw [← Finset.sum_div]
    exact div_self hV_pos.ne'
  have htele : ∀ m : ℕ, m ≤ k →
      |∫ ω, heatSmooth (∑ j : Fin k with m ≤ j.val, σ₂ j)
            (∑ j : Fin k with j.val < m, η j ω) ∂μ -
          ∫ ω, heatSmooth (∑ j : Fin k, σ₂ j) 0 ∂μ| ≤
        ∑ j : Fin k with j.val < m,
          240000 * ((∫ ω, |η j ω| ^ 3 ∂μ) + 24 * ((σ₂ j : ℝ)) ^ (3 / 2 : ℝ)) := by
    intro m hm
    induction m with
    | zero =>
      simp
    | succ m ih =>
      have hm_lt : m < k := hm
      let j₀ : Fin k := ⟨m, hm_lt⟩
      have hX_split : (fun ω ↦ ∑ j : Fin k with j.val < m + 1, η j ω) =
          fun ω ↦ (∑ j : Fin k with j.val < m, η j ω) + η j₀ ω := by
        funext ω
        have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < m + 1) =
            insert j₀ (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]; omega
        have hnot : j₀ ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by
          simp [j₀]
        rw [hfilt, Finset.sum_insert hnot, add_comm]
      have hV_split : (∑ j : Fin k with m ≤ j.val, σ₂ j) =
          (∑ j : Fin k with m + 1 ≤ j.val, σ₂ j) + σ₂ j₀ := by
        have hfilt : (Finset.univ.filter fun j : Fin k ↦ m ≤ j.val) =
            insert j₀ (Finset.univ.filter fun j : Fin k ↦ m + 1 ≤ j.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]; omega
        have hnot : j₀ ∉ Finset.univ.filter (fun j : Fin k ↦ m + 1 ≤ j.val) := by
          simp [j₀]
        rw [hfilt, Finset.sum_insert hnot, add_comm]
      have hη_ind : iIndepFun η μ :=
        hind.comp (fun _ x ↦ x / Real.sqrt V) (fun _ ↦ measurable_id.div_const _)
      have hη_meas : ∀ j, Measurable (η j) := fun j ↦ (hmeas j).div_const _
      have hXY_ind : IndepFun (fun ω ↦ ∑ j : Fin k with j.val < m, η j ω) (η j₀) μ := by
        let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.val < m
        have hj₀_not : j₀ ∉ S := by simp [S, j₀]
        have h1 := hη_ind.indepFun_finset S {j₀} (Finset.disjoint_singleton_right.mpr hj₀_not)
          hη_meas
        have hcomp := h1.comp (φ := fun g : S → ℝ ↦ ∑ j : S, g j)
          (ψ := fun h : ({j₀} : Finset (Fin k)) → ℝ ↦ h ⟨j₀, Finset.mem_singleton_self j₀⟩)
          (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
          (measurable_pi_apply (X := fun _ : ({j₀} : Finset (Fin k)) ↦ ℝ)
            ⟨j₀, Finset.mem_singleton_self j₀⟩)
        refine hcomp.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
        dsimp only [Function.comp_apply]
        exact Finset.sum_coe_sort S fun j ↦ η j ω
      have hη3 : Integrable (fun ω ↦ |η j₀ ω| ^ 3) μ := by
        have heq : (fun ω ↦ |η j₀ ω| ^ 3) = fun ω ↦ (Real.sqrt V) ^ (-3 : ℤ) * |ξ j₀ ω| ^ 3 := by
          funext ω
          simp only [η, abs_div, abs_of_pos hsV_pos, div_pow, zpow_neg, zpow_ofNat]
          ring
        rw [heq]
        exact (h3 j₀).const_mul _
      have hη_mean : ∫ ω, η j₀ ω ∂μ = 0 := by
        simp only [η, integral_div, hmean j₀, zero_div]
      have hη_var : ∫ ω, (η j₀ ω) ^ 2 ∂μ = (σ₂ j₀ : ℝ) := by
        have heq : (fun ω ↦ (η j₀ ω) ^ 2) = fun ω ↦ (ξ j₀ ω) ^ 2 / V := by
          funext ω
          simp only [η, div_pow, Real.sq_sqrt hV_pos.le]
        rw [heq, integral_div]
        rfl
      have hstep := lindeberg_step hXY_ind
        (Finset.measurable_sum _ fun j _ ↦ hη_meas j) (hη_meas j₀) hη3 hη_mean
        (∑ j : Fin k with m + 1 ≤ j.val, σ₂ j) (σ₂ j₀) hη_var
      rw [← hV_split] at hstep
      have hstep' : |∫ ω, heatSmooth (∑ j : Fin k with m + 1 ≤ j.val, σ₂ j)
            (∑ j : Fin k with j.val < m + 1, η j ω) ∂μ -
          ∫ ω, heatSmooth (∑ j : Fin k with m ≤ j.val, σ₂ j)
            (∑ j : Fin k with j.val < m, η j ω) ∂μ| ≤
          240000 * ((∫ ω, |η j₀ ω| ^ 3 ∂μ) + 24 * ((σ₂ j₀ : ℝ)) ^ (3 / 2 : ℝ)) := by
        have hX_pt : ∀ ω, (∑ j : Fin k with j.val < m + 1, η j ω) =
            (∑ j : Fin k with j.val < m, η j ω) + η j₀ ω := congrFun hX_split
        simpa only [hX_pt] using hstep
      have hfilt_sum : (∑ j : Fin k with j.val < m + 1,
          240000 * ((∫ ω, |η j ω| ^ 3 ∂μ) + 24 * ((σ₂ j : ℝ)) ^ (3 / 2 : ℝ))) =
          (∑ j : Fin k with j.val < m,
            240000 * ((∫ ω, |η j ω| ^ 3 ∂μ) + 24 * ((σ₂ j : ℝ)) ^ (3 / 2 : ℝ))) +
          240000 * ((∫ ω, |η j₀ ω| ^ 3 ∂μ) + 24 * ((σ₂ j₀ : ℝ)) ^ (3 / 2 : ℝ)) := by
        have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < m + 1) =
            insert j₀ (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]; omega
        have hnot : j₀ ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by simp [j₀]
        rw [hfilt, Finset.sum_insert hnot, add_comm]
      rw [hfilt_sum]
      have htri := abs_sub_le
        (∫ ω, heatSmooth (∑ j : Fin k with m + 1 ≤ j.val, σ₂ j)
          (∑ j : Fin k with j.val < m + 1, η j ω) ∂μ)
        (∫ ω, heatSmooth (∑ j : Fin k with m ≤ j.val, σ₂ j)
          (∑ j : Fin k with j.val < m, η j ω) ∂μ)
        (∫ ω, heatSmooth (∑ j : Fin k, σ₂ j) 0 ∂μ)
      linarith [htri, hstep', ih (Nat.le_of_succ_le hm)]
  have htele_k := htele k le_rfl
  have hfilt_none : (Finset.univ.filter fun j : Fin k ↦ k ≤ j.val) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_le]; exact j.isLt
  have hfilt_all : (Finset.univ.filter fun j : Fin k ↦ j.val < k) = Finset.univ := by
    ext j; simp
  simp only [hfilt_none, Finset.sum_empty, hfilt_all, hσ₂_sum, heatSmooth_zero] at htele_k
  have hgauss_eq : ∫ _ω, heatSmooth 1 0 ∂μ = ∫ u, smoothStep u ∂(gaussianReal 0 1) := by
    simp [heatSmooth]
  rw [hgauss_eq] at htele_k
  have herr_sum : ∑ j : Fin k,
      240000 * ((∫ ω, |η j ω| ^ 3 ∂μ) + 24 * ((σ₂ j : ℝ)) ^ (3 / 2 : ℝ)) ≤ 3 / 100 := by
    have hpt : ∀ j : Fin k,
        240000 * ((∫ ω, |η j ω| ^ 3 ∂μ) + 24 * ((σ₂ j : ℝ)) ^ (3 / 2 : ℝ)) ≤
          240000 * (M₃ + 24 * v_max ^ (3 / 2 : ℝ)) / (V * Real.sqrt V) := fun j ↦ by
      have hV32 : V ^ (3 / 2 : ℝ) = V * Real.sqrt V := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hV_pos.le (by norm_num)]
        norm_num
      have h1 : ∫ ω, |η j ω| ^ 3 ∂μ ≤ M₃ / (V * Real.sqrt V) := by
        have heq : (fun ω ↦ |η j ω| ^ 3) = fun ω ↦ |ξ j ω| ^ 3 / (V * Real.sqrt V) := by
          funext ω
          simp only [η, abs_div, abs_of_pos hsV_pos, div_pow]
          have : (Real.sqrt V) ^ 3 = V * Real.sqrt V := by
            rw [pow_succ, Real.sq_sqrt hV_pos.le]
          rw [this]
        rw [heq, integral_div]
        exact div_le_div_of_nonneg_right (hM3 j) (by positivity)
      have h2 : ((σ₂ j : ℝ)) ^ (3 / 2 : ℝ) ≤ v_max ^ (3 / 2 : ℝ) / (V * Real.sqrt V) := by
        have hcoe : (σ₂ j : ℝ) = (∫ ω, (ξ j ω) ^ 2 ∂μ) / V := rfl
        rw [hcoe, Real.div_rpow (by linarith [(hvar j).1]) hV_pos.le, hV32]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by linarith [(hvar j).1]) (hvar j).2 (by norm_num)) (by positivity)
      calc 240000 * ((∫ ω, |η j ω| ^ 3 ∂μ) + 24 * ((σ₂ j : ℝ)) ^ (3 / 2 : ℝ))
          ≤ 240000 * (M₃ / (V * Real.sqrt V) + 24 * (v_max ^ (3 / 2 : ℝ) / (V * Real.sqrt V))) := by
            gcongr
        _ = 240000 * (M₃ + 24 * v_max ^ (3 / 2 : ℝ)) / (V * Real.sqrt V) := by ring
    have hsV_ge : B / (3 / 100) ≤ Real.sqrt V := by
      have hV2 : (B / (3 / 100)) ^ 2 ≤ V := (le_max_right _ _).trans hV
      exact (Real.le_sqrt (by positivity) hV_pos.le).mpr hV2
    calc ∑ j : Fin k, 240000 * ((∫ ω, |η j ω| ^ 3 ∂μ) + 24 * ((σ₂ j : ℝ)) ^ (3 / 2 : ℝ))
        ≤ ∑ _j : Fin k, 240000 * (M₃ + 24 * v_max ^ (3 / 2 : ℝ)) / (V * Real.sqrt V) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = (k : ℝ) * (240000 * (M₃ + 24 * v_max ^ (3 / 2 : ℝ)) / (V * Real.sqrt V)) := by simp
      _ ≤ (V / v_min) * (240000 * (M₃ + 24 * v_max ^ (3 / 2 : ℝ)) / (V * Real.sqrt V)) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = B / Real.sqrt V := by dsimp only [B]; field_simp [hV_pos.ne', hsV_pos.ne', hv_min.ne']
      _ ≤ 3 / 100 := by
          rw [div_le_iff₀ hsV_pos]
          have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 100)).mp hsV_ge
          linarith
  let E : Set Ω := {ω | ∑ j : Fin k, ξ j ω ≤ (1 / 10 : ℝ) * Real.sqrt V}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ hmeas j) measurable_const
  have hsum_eq : ∀ ω, (∑ j : Fin k, η j ω) = (∑ j : Fin k, ξ j ω) / Real.sqrt V := fun ω ↦ by
    simp only [η, ← Finset.sum_div]
  have hind_le : ∀ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ≤ smoothStep (∑ j : Fin k, η j ω) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, smoothStep_eq_one_of_le]
      rw [hsum_eq, div_le_iff₀ hsV_pos]
      exact hω
    · rw [Set.indicator_of_notMem hω]
      exact (smoothStep_bounds _).1
  have hint_sm : Integrable (fun ω ↦ smoothStep (∑ j : Fin k, η j ω)) μ :=
    Integrable.of_bound
      ((continuous_smoothStep.measurable.comp (Finset.measurable_sum _ fun j _ ↦
        (hmeas j).div_const _)).aestronglyMeasurable) 1 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (smoothStep_bounds _).1]
          exact (smoothStep_bounds _).2)
  have hprob_le : μ.real E ≤ ∫ ω, smoothStep (∑ j : Fin k, η j ω) ∂μ := by
    calc μ.real E = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ω, smoothStep (∑ j : Fin k, η j ω) ∂μ :=
          integral_mono ((integrable_const 1).indicator hE_meas) hint_sm hind_le
  have hgauss_bd := integral_gaussianReal_smoothStep_le
  have habs_le : ∫ ω, smoothStep (∑ j : Fin k, η j ω) ∂μ -
      ∫ u, smoothStep u ∂(gaussianReal 0 1) ≤ 3 / 100 :=
    (le_abs_self _).trans (htele_k.trans herr_sum)
  linarith


end PaperLib.RandomMultiplicative

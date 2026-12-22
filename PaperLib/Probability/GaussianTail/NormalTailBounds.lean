module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.GaussianTail.BallTail
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi

/-!
# Normal Tail Standardization, Two-Sided Mills–Feller Bounds, and Finite-Sum Convolution

This module connects the standard Gaussian upper tail function `ProbabilityTheory.gaussianQ` and
Mills' ratio `ProbabilityTheory.millsRatio` to general univariate Gaussian measures
`ProbabilityTheory.gaussianReal μ v`, establishes non-asymptotic cubic lower tail bounds (paired
with Gordon's upper tail bound from `PaperLib.Probability.GaussianTail.BallTail`) together with
boundary sharpness witnesses, and proves stability of `gaussianReal` under finite sums of
independent coordinates on general probability spaces and product spaces.

## Main declarations

- `ProbabilityTheory.inv_sub_inv_cube_lt_millsRatio`,
  `ProbabilityTheory.inv_sub_inv_cube_mul_gaussianPDFReal_lt_gaussianQ`: standard-scale
  Feller–Laplace cubic lower bounds $x^{-1} - x^{-3} < R(x)$ and $(x^{-1} - x^{-3})\,\phi(x) <
  Q(x)$ for $x > 0$.
- `ProbabilityTheory.gaussianReal_real_Ioi_eq_gaussianQ`,
  `ProbabilityTheory.gaussianReal_real_Ici_eq_gaussianQ`,
  `ProbabilityTheory.gaussianReal_real_Iio_eq_gaussianQ`,
  `ProbabilityTheory.gaussianReal_real_Iic_eq_gaussianQ`,
  `ProbabilityTheory.gaussianReal_two_sided_tail_eq_two_mul_gaussianQ`: affine standardization of
  open, closed, and symmetric two-sided tails of `gaussianReal μ v` (`0 < v`) in terms of
  `gaussianQ (c / √v)`.
- `ProbabilityTheory.gaussianReal_upper_tail_lt`,
  `ProbabilityTheory.gaussianReal_upper_tail_le`,
  `ProbabilityTheory.gaussianReal_upper_tail_gt`,
  `ProbabilityTheory.gaussianReal_upper_tail_ge`,
  `ProbabilityTheory.gaussianReal_lower_tail_lt`,
  `ProbabilityTheory.gaussianReal_lower_tail_le`,
  `ProbabilityTheory.gaussianReal_lower_tail_gt`,
  `ProbabilityTheory.gaussianReal_lower_tail_ge`,
  `ProbabilityTheory.gaussianReal_two_sided_tail_le`,
  `ProbabilityTheory.gaussianReal_upper_tail_le_half_exp`: explicit non-asymptotic exponential
  upper and lower tail bounds for `gaussianReal μ v` (`0 < v`, `0 < c`), plus the Chernoff bound
  valid down to `c = 0`.
- `ProbabilityTheory.not_gaussianReal_real_Ioi_eq_gaussianQ_zero_var`,
  `ProbabilityTheory.not_gaussianReal_upper_tail_le_of_neg`: sharpness witnesses showing that the
  hypotheses `0 < v` and `0 < c` are indispensable.
- `ProbabilityTheory.gaussianReal_sum_of_iIndepFun`,
  `ProbabilityTheory.hasLaw_sum_gaussianReal_of_iIndepFun`,
  `ProbabilityTheory.gaussianReal_conv_pi`,
  `ProbabilityTheory.gaussianReal_conv_pi_univ`,
  `ProbabilityTheory.gaussianReal_conv_infinitePi`: finite-sum Gaussian convolution under mutual
  independence, finite product measures `Measure.pi`, and arbitrary product measures
  `Measure.infinitePi`.

## References

* Luca Corinzia, Paolo Penna, Wojciech Szpankowski, Joachim M. Buhmann, *Statistical and
  computational thresholds for the planted $k$-densest sub-hypergraph problem*, arXiv:2011.11500
  (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Standard-scale Feller–Laplace cubic lower bounds -/

/-- **Feller–Laplace cubic lower bound for Mills' ratio**: for every $x > 0$,
$x^{-1} - (x^{-1})^3 < R(x)$. -/
theorem inv_sub_inv_cube_lt_millsRatio {x : ℝ} (hx : 0 < x) :
    x⁻¹ - x⁻¹ ^ 3 < millsRatio x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  have hx21 : 0 < x ^ 2 + 1 := by positivity
  have hrat : x⁻¹ - x⁻¹ ^ 3 < x / (x ^ 2 + 1) := by
    have hrewrite : x⁻¹ - x⁻¹ ^ 3 = (x ^ 2 - 1) / x ^ 3 := by
      field_simp [hx_ne]
    rw [hrewrite, div_lt_div_iff₀ hx3 hx21]
    linarith
  exact hrat.trans (div_add_one_lt_millsRatio x)

/-- **Feller–Laplace strict lower bound for the standard Gaussian tail**: for every $x > 0$,
$(x^{-1} - (x^{-1})^3)\,\phi(x) < Q(x)$. -/
theorem inv_sub_inv_cube_mul_gaussianPDFReal_lt_gaussianQ {x : ℝ} (hx : 0 < x) :
    (x⁻¹ - x⁻¹ ^ 3) * gaussianPDFReal 0 1 x < gaussianQ x := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  exact mul_lt_mul_of_pos_right (inv_sub_inv_cube_lt_millsRatio hx) hφ

/-! ### Standardization of general univariate Gaussian tail probabilities -/

/-- For a nondegenerate real Gaussian law `gaussianReal μ v` (`0 < v`) and any real shift `c`,
the upper tail probability of `(μ + c, ∞)` equals `gaussianQ (c / √v)`. -/
theorem gaussianReal_real_Ioi_eq_gaussianQ (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (c : ℝ) :
    (gaussianReal μ v).real (Set.Ioi (μ + c)) = gaussianQ (c / Real.sqrt v) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv.ne' (μ + c),
    gaussianQ_eq_cdf_neg]
  congr 1
  ring

/-- For a nondegenerate real Gaussian law `gaussianReal μ v` (`0 < v`) and any real shift `c`,
the closed upper tail probability of `[μ + c, ∞)` equals `gaussianQ (c / √v)`. -/
theorem gaussianReal_real_Ici_eq_gaussianQ (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (c : ℝ) :
    (gaussianReal μ v).real (Set.Ici (μ + c)) = gaussianQ (c / Real.sqrt v) := by
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv.ne'
  rw [← measureReal_congr Ioi_ae_eq_Ici, gaussianReal_real_Ioi_eq_gaussianQ μ hv c]

/-- For a nondegenerate real Gaussian law `gaussianReal μ v` (`0 < v`) and any real shift `c`,
the lower tail probability of `(-∞, μ - c)` equals `gaussianQ (c / √v)`. -/
theorem gaussianReal_real_Iio_eq_gaussianQ (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (c : ℝ) :
    (gaussianReal μ v).real (Set.Iio (μ - c)) = gaussianQ (c / Real.sqrt v) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (-μ + c) = Set.Iio (μ - c) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro hx <;> linarith
  rw [← gaussianReal_real_Ioi_eq_gaussianQ (-μ) hv c, ← gaussianReal_map_neg,
    Measure.real_def, Measure.real_def, Measure.map_apply measurable_neg measurableSet_Ioi, hpre]

/-- For a nondegenerate real Gaussian law `gaussianReal μ v` (`0 < v`) and any real shift `c`,
the closed lower tail probability of `(-∞, μ - c]` equals `gaussianQ (c / √v)`. -/
theorem gaussianReal_real_Iic_eq_gaussianQ (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (c : ℝ) :
    (gaussianReal μ v).real (Set.Iic (μ - c)) = gaussianQ (c / Real.sqrt v) := by
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv.ne'
  rw [← measureReal_congr Iio_ae_eq_Iic, gaussianReal_real_Iio_eq_gaussianQ μ hv c]

/-- For a nondegenerate real Gaussian law `gaussianReal μ v` (`0 < v`) and any nonnegative
threshold `c ≥ 0`, the symmetric two-sided tail `{x | c < |x - μ|}` has probability
`2 * gaussianQ (c / √v)`. -/
theorem gaussianReal_two_sided_tail_eq_two_mul_gaussianQ (μ : ℝ) {v : ℝ≥0} (hv : 0 < v)
    {c : ℝ} (hc : 0 ≤ c) :
    (gaussianReal μ v).real {x : ℝ | c < |x - μ|} = 2 * gaussianQ (c / Real.sqrt v) := by
  have hset : {x : ℝ | c < |x - μ|} = Set.Iio (μ - c) ∪ Set.Ioi (μ + c) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hdisj : Disjoint (Set.Iio (μ - c)) (Set.Ioi (μ + c)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iio, Set.mem_Ioi] at hx1 hx2
    linarith
  rw [hset, measureReal_union hdisj measurableSet_Ioi,
    gaussianReal_real_Iio_eq_gaussianQ μ hv c, gaussianReal_real_Ioi_eq_gaussianQ μ hv c]
  ring

/-! ### Non-asymptotic exponential upper and cubic lower tail bounds -/

private lemma gaussianPDFReal_zero_one_div_sqrt {v : ℝ≥0} (hv : 0 < v) (c : ℝ) :
    gaussianPDFReal 0 1 (c / Real.sqrt v) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  congr 2
  rw [div_pow, Real.sq_sqrt hv_pos.le]
  ring

/-- Strict Mills-ratio upper tail inequality for `gaussianReal μ v` (`0 < v`) at positive
deviation `c > 0`:
`(gaussianReal μ v).real (Set.Ioi (μ + c)) < (√v / c) * (2π)^{-1/2} * exp (-c^2 / (2v))`. -/
theorem gaussianReal_upper_tail_lt (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    (gaussianReal μ v).real (Set.Ioi (μ + c)) <
      (Real.sqrt v / c) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
  have hv_sqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hx : 0 < c / Real.sqrt v := div_pos hc hv_sqrt
  rw [gaussianReal_real_Ioi_eq_gaussianQ μ hv c]
  calc
    gaussianQ (c / Real.sqrt v)
        < (c / Real.sqrt v)⁻¹ * gaussianPDFReal 0 1 (c / Real.sqrt v) :=
      gaussianQ_lt_inv_mul_gaussianPDFReal hx
    _ = (Real.sqrt v / c) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
      rw [inv_div, gaussianPDFReal_zero_one_div_sqrt hv c, mul_assoc]

/-- Non-asymptotic Mills-ratio upper tail bound for `gaussianReal μ v` (`0 < v`) at positive
deviation `c > 0`:
`(gaussianReal μ v).real (Set.Ioi (μ + c)) ≤ (√v / c) * (2π)^{-1/2} * exp (-c^2 / (2v))`. -/
theorem gaussianReal_upper_tail_le (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    (gaussianReal μ v).real (Set.Ioi (μ + c)) ≤
      (Real.sqrt v / c) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) :=
  (gaussianReal_upper_tail_lt μ hv hc).le

/-- Strict Feller–Laplace cubic lower bound for the upper tail of `gaussianReal μ v` (`0 < v`)
at positive deviation `c > 0`. -/
theorem gaussianReal_upper_tail_gt (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    ((Real.sqrt v / c) - (Real.sqrt v / c) ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-c ^ 2 / (2 * (v : ℝ))) <
      (gaussianReal μ v).real (Set.Ioi (μ + c)) := by
  have hv_sqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hx : 0 < c / Real.sqrt v := div_pos hc hv_sqrt
  rw [gaussianReal_real_Ioi_eq_gaussianQ μ hv c]
  calc
    ((Real.sqrt v / c) - (Real.sqrt v / c) ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-c ^ 2 / (2 * (v : ℝ)))
        = ((c / Real.sqrt v)⁻¹ - (c / Real.sqrt v)⁻¹ ^ 3) *
            gaussianPDFReal 0 1 (c / Real.sqrt v) := by
      rw [inv_div, gaussianPDFReal_zero_one_div_sqrt hv c, mul_assoc]
    _ < gaussianQ (c / Real.sqrt v) :=
      inv_sub_inv_cube_mul_gaussianPDFReal_lt_gaussianQ hx

/-- Non-asymptotic Feller–Laplace cubic lower bound for the upper tail of `gaussianReal μ v`
(`0 < v`) at positive deviation `c > 0`:
`((√v / c) - (√v / c)^3) * (2π)^{-1/2} * exp (-c^2 / (2v)) ≤
(gaussianReal μ v).real (Set.Ioi (μ + c))`. -/
theorem gaussianReal_upper_tail_ge (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    ((Real.sqrt v / c) - (Real.sqrt v / c) ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-c ^ 2 / (2 * (v : ℝ))) ≤
      (gaussianReal μ v).real (Set.Ioi (μ + c)) :=
  (gaussianReal_upper_tail_gt μ hv hc).le

/-- Strict Mills-ratio lower tail inequality for `gaussianReal μ v` (`0 < v`) at positive
deviation `c > 0`. -/
theorem gaussianReal_lower_tail_lt (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    (gaussianReal μ v).real (Set.Iio (μ - c)) <
      (Real.sqrt v / c) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
  rw [gaussianReal_real_Iio_eq_gaussianQ μ hv c, ← gaussianReal_real_Ioi_eq_gaussianQ μ hv c]
  exact gaussianReal_upper_tail_lt μ hv hc

/-- Non-asymptotic Mills-ratio lower tail bound for `gaussianReal μ v` (`0 < v`) at positive
deviation `c > 0`:
`(gaussianReal μ v).real (Set.Iio (μ - c)) ≤ (√v / c) * (2π)^{-1/2} * exp (-c^2 / (2v))`. -/
theorem gaussianReal_lower_tail_le (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    (gaussianReal μ v).real (Set.Iio (μ - c)) ≤
      (Real.sqrt v / c) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) :=
  (gaussianReal_lower_tail_lt μ hv hc).le

/-- Strict Feller–Laplace cubic lower bound for the lower tail of `gaussianReal μ v` (`0 < v`)
at positive deviation `c > 0`. -/
theorem gaussianReal_lower_tail_gt (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    ((Real.sqrt v / c) - (Real.sqrt v / c) ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-c ^ 2 / (2 * (v : ℝ))) <
      (gaussianReal μ v).real (Set.Iio (μ - c)) := by
  rw [gaussianReal_real_Iio_eq_gaussianQ μ hv c, ← gaussianReal_real_Ioi_eq_gaussianQ μ hv c]
  exact gaussianReal_upper_tail_gt μ hv hc

/-- Non-asymptotic Feller–Laplace cubic lower bound for the lower tail of `gaussianReal μ v`
(`0 < v`) at positive deviation `c > 0`. -/
theorem gaussianReal_lower_tail_ge (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    ((Real.sqrt v / c) - (Real.sqrt v / c) ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-c ^ 2 / (2 * (v : ℝ))) ≤
      (gaussianReal μ v).real (Set.Iio (μ - c)) :=
  (gaussianReal_lower_tail_gt μ hv hc).le

/-- Non-asymptotic Mills-ratio bound for the symmetric two-sided tail of `gaussianReal μ v`
(`0 < v`) at positive deviation `c > 0`. -/
theorem gaussianReal_two_sided_tail_le (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    (gaussianReal μ v).real {x : ℝ | c < |x - μ|} ≤
      2 * (Real.sqrt v / c) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
  rw [gaussianReal_two_sided_tail_eq_two_mul_gaussianQ μ hv hc.le,
    ← gaussianReal_real_Ioi_eq_gaussianQ μ hv c]
  have h := mul_le_mul_of_nonneg_left (gaussianReal_upper_tail_le μ hv hc) zero_le_two
  linarith

/-- Sharp Chernoff upper tail bound `(gaussianReal μ v).real (Set.Ioi (μ + c)) ≤
(1 / 2) * exp (-c^2 / (2v))` for `0 < v` and `0 ≤ c`, valid down to `c = 0` with equality. -/
theorem gaussianReal_upper_tail_le_half_exp (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ}
    (hc : 0 ≤ c) :
    (gaussianReal μ v).real (Set.Ioi (μ + c)) ≤
      (1 / 2) * Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  have hx : 0 ≤ c / Real.sqrt v := div_nonneg hc (Real.sqrt_nonneg _)
  rw [gaussianReal_real_Ioi_eq_gaussianQ μ hv c]
  refine (gaussianQ_le_half_mul_exp_neg_sq_div_two hx).trans_eq ?_
  congr 2
  rw [div_pow, Real.sq_sqrt hv_pos.le]
  ring

/-! ### Sharpness of positivity hypotheses (`0 < v` and `0 < c`) -/

/-- Degenerate-variance counterexample showing that `0 < v` cannot be omitted in
`gaussianReal_real_Ioi_eq_gaussianQ`: at `v = 0` and any `c > 0`, the Dirac measure
`gaussianReal μ 0` assigns mass `0` to `(μ + c, ∞)`, whereas `gaussianQ (c / √0) = 1 / 2`. -/
theorem not_gaussianReal_real_Ioi_eq_gaussianQ_zero_var (μ : ℝ) {c : ℝ} (hc : 0 < c) :
    (gaussianReal μ 0).real (Set.Ioi (μ + c)) ≠ gaussianQ (c / Real.sqrt (0 : ℝ≥0)) := by
  have hnotmem : μ ∉ Set.Ioi (μ + c) := by
    simp only [Set.mem_Ioi, not_lt]
    linarith
  rw [gaussianReal_zero_var, Measure.real_def, Measure.dirac_apply' μ measurableSet_Ioi,
    Set.indicator_of_notMem hnotmem, ENNReal.toReal_zero, NNReal.coe_zero, Real.sqrt_zero,
    div_zero, gaussianQ_zero]
  norm_num

/-- Negative-deviation reversal showing that `0 < c` cannot be omitted in
`gaussianReal_upper_tail_le`: for `0 < v` and `c < 0`, the right-hand side is strictly negative
whereas the upper tail probability exceeds `1 / 2`. -/
theorem not_gaussianReal_upper_tail_le_of_neg (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ}
    (hc : c < 0) :
    ¬ (gaussianReal μ v).real (Set.Ioi (μ + c)) ≤
      (Real.sqrt v / c) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
  rw [not_le]
  have hv_sqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hratio_neg : Real.sqrt v / c < 0 := div_neg_of_pos_of_neg hv_sqrt hc
  have hfac_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
    positivity
  have hrhs_neg :
      (Real.sqrt v / c) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) < 0 := by
    rw [mul_assoc]
    exact mul_neg_of_neg_of_pos hratio_neg hfac_pos
  have hlhs_pos : 0 < (gaussianReal μ v).real (Set.Ioi (μ + c)) := by
    rw [gaussianReal_real_Ioi_eq_gaussianQ μ hv c]
    exact gaussianQ_pos _
  exact hrhs_neg.trans hlhs_pos

/-! ### Finite-sum convolution of independent real Gaussian laws -/

/-- Under mutual independence, the finite sum `∑ i ∈ s, X i` of real Gaussian random variables
`X i ~ gaussianReal (μ i) (v i)` has law `gaussianReal (∑ i ∈ s, μ i) (∑ i ∈ s, v i)`. -/
theorem gaussianReal_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (s : Finset ι)
    {μ : ι → ℝ} {v : ι → ℝ≥0} (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal (μ i) (v i)) P) :
    P.map (fun ω ↦ ∑ i ∈ s, X i ω) = gaussianReal (∑ i ∈ s, μ i) (∑ i ∈ s, v i) := by
  have hmX : ∀ i ∈ s, AEMeasurable (X i) P := fun i hi ↦ (hX i hi).aemeasurable
  refine Measure.ext_of_charFun ?_
  ext t
  rw [iIndepFun.charFun_map_fun_finsetSum_eq_prod hmX (h_indep.restrict s), Finset.prod_apply,
    charFun_gaussianReal]
  have hprod :
      ∏ i ∈ s, charFun (P.map (X i)) t =
        ∏ i ∈ s, Complex.exp (↑t * ↑(μ i) * Complex.I - ↑(v i) * ↑t ^ 2 / 2) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(hX i hi).map_eq, charFun_gaussianReal]
  rw [hprod, ← Complex.exp_sum]
  congr 1
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_div]

/-- `HasLaw` form of `gaussianReal_sum_of_iIndepFun` for a finite sum of mutually independent real
Gaussian random variables. -/
theorem hasLaw_sum_gaussianReal_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (s : Finset ι)
    {μ : ι → ℝ} {v : ι → ℝ≥0} (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal (μ i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, μ i) (∑ i ∈ s, v i)) P where
  aemeasurable := Finset.aemeasurable_fun_sum s fun i hi ↦ (hX i hi).aemeasurable
  map_eq := gaussianReal_sum_of_iIndepFun h_indep s hX

/-- Pushforward of the finite product Gaussian measure
`Measure.pi (fun i ↦ gaussianReal (μ i) (v i))` along coordinate summation over `s : Finset ι`
equals `gaussianReal (∑ i ∈ s, μ i) (∑ i ∈ s, v i)`. -/
theorem gaussianReal_conv_pi {ι : Type*} [Fintype ι] (s : Finset ι) (μ : ι → ℝ) (v : ι → ℝ≥0) :
    ((Measure.pi fun i : ι ↦ gaussianReal (μ i) (v i)).map fun ω ↦ ∑ i ∈ s, ω i) =
      gaussianReal (∑ i ∈ s, μ i) (∑ i ∈ s, v i) := by
  let P : Measure (ι → ℝ) := Measure.pi fun i : ι ↦ gaussianReal (μ i) (v i)
  have h_indep : iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hX : ∀ i ∈ s, HasLaw (fun ω : ι → ℝ ↦ ω i) (gaussianReal (μ i) (v i)) P := fun i _ ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := (measurePreserving_eval (fun j : ι ↦ gaussianReal (μ j) (v j)) i).map_eq }
  exact gaussianReal_sum_of_iIndepFun h_indep s hX

/-- Full-index specialization of `gaussianReal_conv_pi`: summing all coordinates under
`Measure.pi (fun i ↦ gaussianReal (μ i) (v i))` yields `gaussianReal (∑ i, μ i) (∑ i, v i)`. -/
theorem gaussianReal_conv_pi_univ {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) :
    ((Measure.pi fun i : ι ↦ gaussianReal (μ i) (v i)).map fun ω ↦ ∑ i, ω i) =
      gaussianReal (∑ i, μ i) (∑ i, v i) :=
  gaussianReal_conv_pi Finset.univ μ v

/-- Arbitrary-index product version of `gaussianReal_conv_pi`: pushforward of
`Measure.infinitePi (fun i ↦ gaussianReal (μ i) (v i))` along coordinate summation over
`s : Finset ι` equals `gaussianReal (∑ i ∈ s, μ i) (∑ i ∈ s, v i)` without any finiteness
assumption on `ι`. -/
theorem gaussianReal_conv_infinitePi {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (v : ι → ℝ≥0) :
    ((Measure.infinitePi fun i : ι ↦ gaussianReal (μ i) (v i)).map fun ω ↦ ∑ i ∈ s, ω i) =
      gaussianReal (∑ i ∈ s, μ i) (∑ i ∈ s, v i) := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun i : ι ↦ gaussianReal (μ i) (v i)
  have h_indep : iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) P :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hX : ∀ i ∈ s, HasLaw (fun ω : ι → ℝ ↦ ω i) (gaussianReal (μ i) (v i)) P := fun i _ ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := Measure.infinitePi_map_eval (μ := fun j : ι ↦ gaussianReal (μ j) (v j)) i }
  exact gaussianReal_sum_of_iIndepFun h_indep s hX

end ProbabilityTheory

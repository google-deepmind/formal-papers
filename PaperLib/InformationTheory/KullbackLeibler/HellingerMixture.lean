module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Density Squared Hellinger Integral, Weighted Mixtures, and Operator Error Bridges

This module develops the density-level squared Hellinger integral
`InformationTheory.sqHellingerIntegral` for nonnegative real densities against a reference
measure, connects it to the measure-level squared Hellinger distance `InformationTheory.hellingerSq`
and Kullback–Leibler divergence `InformationTheory.klDiv`, establishes van de Geer's weighted
mixture Hellinger comparison inequalities together with an explicit sharpness witness on Lebesgue
measure, and proves $L_1$ and $L_2$ conditional-density operator error bridges as well as
bounded-density KL-to-$L_2$ and log-likelihood second-moment inequalities.

## Main declarations

* `InformationTheory.sqHellingerIntegral`, `InformationTheory.sqHellingerIntegral_def`,
  `InformationTheory.sqHellingerIntegral_self`, `InformationTheory.sqHellingerIntegral_comm`,
  `InformationTheory.sqHellingerIntegral_nonneg`: density-level squared Hellinger integral
  $\int (\sqrt{p} - \sqrt{q})^2 \, d\mu$ and its basic symmetry and nonnegativity API.
* `InformationTheory.integrable_sq_sqrt_sub`,
  `InformationTheory.isFiniteMeasure_withDensity_ofReal`,
  `InformationTheory.isProbabilityMeasure_withDensity_ofReal`,
  `InformationTheory.sqHellingerIntegral_eq_hellingerSq`,
  `InformationTheory.sqHellingerIntegral_le_klDiv`,
  `InformationTheory.sqHellingerIntegral_le_toReal_klDiv`,
  `InformationTheory.sqHellingerIntegral_le_two_mul_klDiv`,
  `InformationTheory.sqHellingerIntegral_le_two_mul_toReal_klDiv`: exact identification with
  `hellingerSq` on `withDensity` measures and relative-entropy upper bounds.
* `InformationTheory.sq_sqrt_sub_mixture_le`,
  `InformationTheory.sq_sqrt_sub_mixture_le_four_mul`,
  `InformationTheory.sq_sqrt_sub_le_four_div_sq_mul_mixture`,
  `InformationTheory.sqHellingerIntegral_mixture_le`,
  `InformationTheory.sqHellingerIntegral_mixture_le_four_mul`,
  `InformationTheory.sqHellingerIntegral_le_four_div_sq_mul_mixture`,
  `InformationTheory.exists_sqHellingerIntegral_gt_one_div_sq_mixture`: pointwise and integrated
  weighted-mixture Hellinger bounds (van de Geer's Lemma 4.1) and a two-step probability density
  counterexample on `ℝ` showing the factor `4` cannot be replaced by `1`.
* `InformationTheory.abs_integral_sub_mul_le_sqrt_mul_sqrt_sqHellingerIntegral`,
  `InformationTheory.integral_abs_integral_sub_mul_le`,
  `InformationTheory.integral_abs_integral_sub_mul_le_of_integral_eq_one`,
  `InformationTheory.integral_abs_integral_sub_mul_le_of_integrable_prod`: $L_1$ conditional
  expectation operator error bridge under two-sided density bounds.
* `InformationTheory.sq_integral_sub_mul_le_four_mul_support_mul_integral_sq`,
  `InformationTheory.integral_sq_integral_sub_mul_le`,
  `InformationTheory.integral_sq_integral_sub_mul_le_of_le`: $L_2$ conditional expectation
  operator error bridge without a positive lower density bound, controlled by support measure.
* `InformationTheory.integral_sq_sub_le_four_mul_sqHellingerIntegral`,
  `InformationTheory.integral_sq_sub_le_of_klDiv`,
  `InformationTheory.klDiv_withDensity_ne_top_of_bounds`,
  `InformationTheory.integral_mul_sq_log_div_le_sqHellingerIntegral`,
  `InformationTheory.integral_sq_log_div_le_of_klDiv`,
  `InformationTheory.exists_bounded_density_klDiv_witness`: bounded-density $L_2$ and
  log-likelihood-ratio second-moment bounds controlled by `sqHellingerIntegral` and `klDiv`,
  together with a non-trivial witness on `Bool`.

## References

* Zihao Li, Hui Lan, Vasilis Syrgkanis, Mengdi Wang, Masatoshi Uehara, *Regularized DeepIV with
  Model Selection*, arXiv:2403.04236 (2024) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Squared Hellinger integral for nonnegative densities -/

section SqHellingerIntegral

variable {α : Type*} [MeasurableSpace α]

/-- The **density-level squared Hellinger integral** between real-valued functions `p, q : α → ℝ`
with respect to a reference measure `μ`, defined as `∫ x, (√(p x) - √(q x)) ^ 2 ∂μ`. Note that
this uses the unnormalized convention matching `InformationTheory.hellingerSq` (without a `1 / 2`
prefactor) and is distinct from the order-`α` measure Hellinger integral
`InformationTheory.hellingerIntegral`. -/
noncomputable def sqHellingerIntegral (μ : Measure α) (p q : α → ℝ) : ℝ :=
  ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ

/-- Definitional integral formula for `sqHellingerIntegral`. -/
theorem sqHellingerIntegral_def (μ : Measure α) (p q : α → ℝ) :
    sqHellingerIntegral μ p q = ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ := by rfl

/-- The squared Hellinger integral of a density with itself is zero. -/
@[simp, grind =]
theorem sqHellingerIntegral_self (μ : Measure α) (p : α → ℝ) :
    sqHellingerIntegral μ p p = 0 := by
  simp [sqHellingerIntegral_def]

/-- Symmetry of `sqHellingerIntegral` in the two densities. -/
theorem sqHellingerIntegral_comm (μ : Measure α) (p q : α → ℝ) :
    sqHellingerIntegral μ p q = sqHellingerIntegral μ q p := by
  rw [sqHellingerIntegral_def, sqHellingerIntegral_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Nonnegativity of `sqHellingerIntegral`. -/
theorem sqHellingerIntegral_nonneg (μ : Measure α) (p q : α → ℝ) :
    0 ≤ sqHellingerIntegral μ p q :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- For nonnegative integrable functions `p, q : α → ℝ`, `(√(p x) - √(q x)) ^ 2` is integrable
with respect to `μ`. -/
theorem integrable_sq_sqrt_sub {μ : Measure α} {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) :
    Integrable (fun x ↦ (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) μ := by
  refine (hp_int.add hq_int).mono'
    (((hp_int.aemeasurable.sqrt.sub hq_int.aemeasurable.sqrt).pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, sub_sq,
    Real.sq_sqrt (hp0 x), Real.sq_sqrt (hq0 x)]
  linarith [mul_nonneg (Real.sqrt_nonneg (p x)) (Real.sqrt_nonneg (q x))]

/-- If `p : α → ℝ` is nonnegative and `μ`-integrable, then `μ.withDensity (ENNReal.ofReal ∘ p)`
is a finite measure. -/
theorem isFiniteMeasure_withDensity_ofReal {μ : Measure α} {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp_int : Integrable p μ) :
    IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  refine isFiniteMeasure_withDensity ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp0)]
  exact ENNReal.ofReal_ne_top

/-- If `p : α → ℝ` is nonnegative with `∫ x, p x ∂μ = 1`, then
`μ.withDensity (ENNReal.ofReal ∘ p)` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_ofReal {μ : Measure α} {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∫ x, p x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hp1) (ae_of_all _ hp0),
    hp1, ENNReal.ofReal_one]

/-- Exact equality between the density-level squared Hellinger integral `sqHellingerIntegral μ p q`
and the measure-level squared Hellinger distance `hellingerSq (p μ) (q μ)` for measurable
nonnegative integrable densities `p, q` with respect to a `σ`-finite measure `μ`. -/
theorem sqHellingerIntegral_eq_hellingerSq {μ : Measure α} [SigmaFinite μ] {p q : α → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) :
    sqHellingerIntegral μ p q =
      hellingerSq (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) := by
  have hP_fin : IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x))) :=
    isFiniteMeasure_withDensity_ofReal hp0 hp_int
  have hQ_fin : IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
    isFiniteMeasure_withDensity_ofReal hq0 hq_int
  rw [hellingerSq_eq_integral_of_ac (withDensity_absolutelyContinuous _ _)
    (withDensity_absolutelyContinuous _ _), sqHellingerIntegral_def]
  symm
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity μ hp.ennreal_ofReal,
    Measure.rnDeriv_withDensity μ hq.ennreal_ofReal] with x hxp hxq
  rw [hxp, hxq, ENNReal.toReal_ofReal (hp0 x), ENNReal.toReal_ofReal (hq0 x)]

/-- Sharp relative-entropy upper bound on `sqHellingerIntegral`: for measurable nonnegative
probability densities `p, q` (`∫ p dμ = 1`, `∫ q dμ = 1`),
`ENNReal.ofReal (sqHellingerIntegral μ p q) ≤ klDiv (p μ) (q μ)`. -/
theorem sqHellingerIntegral_le_klDiv {μ : Measure α} [SigmaFinite μ] {p q : α → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1) :
    ENNReal.ofReal (sqHellingerIntegral μ p q) ≤
      klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) := by
  have hP_fin : IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x))) :=
    isFiniteMeasure_withDensity_ofReal hp0 (integrable_of_integral_eq_one hp1)
  have hQ_fin : IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
    isFiniteMeasure_withDensity_ofReal hq0 (integrable_of_integral_eq_one hq1)
  rw [sqHellingerIntegral_eq_hellingerSq hp hq hp0 hq0
    (integrable_of_integral_eq_one hp1) (integrable_of_integral_eq_one hq1)]
  exact ofReal_hellingerSq_le_klDiv _ _

/-- Real-valued relative-entropy upper bound on `sqHellingerIntegral` when `klDiv (p μ) (q μ)` is
finite. -/
theorem sqHellingerIntegral_le_toReal_klDiv {μ : Measure α} [SigmaFinite μ] {p q : α → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (hfin : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) ≠ ∞) :
    sqHellingerIntegral μ p q ≤
      (klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (sqHellingerIntegral_le_klDiv hp hq hp0 hq0 hp1 hq1)

/-- Two-times relative-entropy upper bound on `sqHellingerIntegral` in `ℝ≥0∞`, matching the
standard half-normalized Hellinger convention `2 * h²(p, q) ≤ 2 * D_KL(p ‖ q)`. -/
theorem sqHellingerIntegral_le_two_mul_klDiv {μ : Measure α} [SigmaFinite μ] {p q : α → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1) :
    ENNReal.ofReal (sqHellingerIntegral μ p q) ≤
      2 * klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
  (sqHellingerIntegral_le_klDiv hp hq hp0 hq0 hp1 hq1).trans
    (le_mul_of_one_le_left' (by norm_num))

/-- Real-valued two-times relative-entropy upper bound on `sqHellingerIntegral` when
`klDiv (p μ) (q μ) ≠ ∞`. -/
theorem sqHellingerIntegral_le_two_mul_toReal_klDiv {μ : Measure α} [SigmaFinite μ] {p q : α → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (hfin : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) ≠ ∞) :
    sqHellingerIntegral μ p q ≤
      2 * (klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal := by
  linarith [sqHellingerIntegral_le_toReal_klDiv hp hq hp0 hq0 hp1 hq1 hfin,
    ENNReal.toReal_nonneg (a := klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))))]

end SqHellingerIntegral

/-! ### Weighted mixture Hellinger inequalities (van de Geer's Lemma 4.1) and sharpness -/

section WeightedMixture

/-- **Pointwise upper mixture Hellinger inequality**: for `0 ≤ a, b` and `0 ≤ u ≤ 1`,
`(√a - √(u * a + (1 - u) * b)) ^ 2 ≤ (1 - u) * (√a - √b) ^ 2`. -/
theorem sq_sqrt_sub_mixture_le {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (Real.sqrt a - Real.sqrt (u * a + (1 - u) * b)) ^ 2 ≤
      (1 - u) * (Real.sqrt a - Real.sqrt b) ^ 2 := by
  set x := Real.sqrt a; set y := Real.sqrt b; set m := Real.sqrt (u * a + (1 - u) * b)
  have hx : 0 ≤ x := Real.sqrt_nonneg a; have hy : 0 ≤ y := Real.sqrt_nonneg b
  have hm : 0 ≤ m := Real.sqrt_nonneg _; have hu1_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hm_sq : m ^ 2 = u * x ^ 2 + (1 - u) * y ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt ha, Real.sq_sqrt hb]
  rcases le_total x y with hxy | hyx
  · set s := Real.sqrt (1 - u)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _; have hs_sq : s ^ 2 = 1 - u := Real.sq_sqrt hu1_nn
    have hs1 : s ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    set r := (1 - s) * x + s * y
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1; have hyx' : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hr0 : 0 ≤ r := by positivity
    have hmr_sq : m ^ 2 ≤ r ^ 2 := by
      have hdiff : r ^ 2 - m ^ 2 = 2 * s * (1 - s) * x * (y - x) := by
        rw [hm_sq, show u = 1 - s ^ 2 by linarith [hs_sq]]; dsimp [r]; ring
      linarith [show 0 ≤ 2 * s * (1 - s) * x * (y - x) by positivity]
    have hxm_sq : x ^ 2 ≤ m ^ 2 := by
      rw [hm_sq]
      linarith [show u * x ^ 2 + (1 - u) * y ^ 2 - x ^ 2 = (1 - u) * (y - x) * (y + x) by ring,
        show 0 ≤ (1 - u) * (y - x) * (y + x) by positivity]
    have hmr : m ≤ r := le_of_sq_le_sq hmr_sq hr0
    have hxm : x ≤ m := le_of_sq_le_sq hxm_sq hm
    have hsub : m - x ≤ s * (y - x) := by linarith [show r - x = s * (y - x) by dsimp [r]; ring]
    calc (x - m) ^ 2 = (m - x) ^ 2 := by ring
      _ ≤ (s * (y - x)) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hxm) hsub 2
      _ = s ^ 2 * (x - y) ^ 2 := by ring
      _ = (1 - u) * (x - y) ^ 2 := by rw [hs_sq]
  · have hconv_sq : (u * x + (1 - u) * y) ^ 2 ≤ m ^ 2 := by
      rw [hm_sq]
      linarith [show u * x ^ 2 + (1 - u) * y ^ 2 - (u * x + (1 - u) * y) ^ 2 =
        u * (1 - u) * (x - y) ^ 2 by ring, show 0 ≤ u * (1 - u) * (x - y) ^ 2 by positivity]
    have hmx_sq : m ^ 2 ≤ x ^ 2 := by
      rw [hm_sq]; have hxy' : 0 ≤ x - y := sub_nonneg.mpr hyx
      linarith [show x ^ 2 - (u * x ^ 2 + (1 - u) * y ^ 2) = (1 - u) * (x - y) * (x + y) by ring,
        show 0 ≤ (1 - u) * (x - y) * (x + y) by positivity]
    have hconv_le : u * x + (1 - u) * y ≤ m := le_of_sq_le_sq hconv_sq hm
    have hmx : m ≤ x := le_of_sq_le_sq hmx_sq hx
    have hsub : x - m ≤ (1 - u) * (x - y) := by linarith
    have hsq_le : (1 - u) ^ 2 ≤ 1 - u := by nlinarith
    calc (x - m) ^ 2 ≤ ((1 - u) * (x - y)) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hmx) hsub 2
      _ = (1 - u) ^ 2 * (x - y) ^ 2 := by ring
      _ ≤ (1 - u) * (x - y) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)

/-- Corollary with factor `4 * (1 - u)` matching the standard two-sided van de Geer statement. -/
theorem sq_sqrt_sub_mixture_le_four_mul {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (Real.sqrt a - Real.sqrt (u * a + (1 - u) * b)) ^ 2 ≤
      4 * (1 - u) * (Real.sqrt a - Real.sqrt b) ^ 2 := by
  have h1 := sq_sqrt_sub_mixture_le ha hb hu0 hu1
  have hnn : 0 ≤ (1 - u) * (Real.sqrt a - Real.sqrt b) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hu1) (sq_nonneg _)
  linarith

/-- **Pointwise lower mixture Hellinger inequality (van de Geer's Lemma 4.1)**: for `0 ≤ a, b`
and `0 ≤ u < 1`,
`(√a - √b) ^ 2 ≤ (4 / (1 - u) ^ 2) * (√a - √(u * a + (1 - u) * b)) ^ 2`. -/
theorem sq_sqrt_sub_le_four_div_sq_mul_mixture {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤
      (4 / (1 - u) ^ 2) * (Real.sqrt a - Real.sqrt (u * a + (1 - u) * b)) ^ 2 := by
  set x := Real.sqrt a; set y := Real.sqrt b; set m := Real.sqrt (u * a + (1 - u) * b)
  have hx : 0 ≤ x := Real.sqrt_nonneg a; have hy : 0 ≤ y := Real.sqrt_nonneg b
  have hm : 0 ≤ m := Real.sqrt_nonneg _; have hu1_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hm_sq : m ^ 2 = u * x ^ 2 + (1 - u) * y ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hm_le_add : m ≤ x + y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hm_sq]
    linarith [show (x + y) ^ 2 - (u * x ^ 2 + (1 - u) * y ^ 2) =
      (1 - u) * x ^ 2 + u * y ^ 2 + 2 * x * y by ring,
      show 0 ≤ (1 - u) * x ^ 2 + u * y ^ 2 + 2 * x * y by positivity]
  have hid : (m - x) * (m + x) = (1 - u) * (y - x) * (y + x) := by
    rw [show (m - x) * (m + x) = m ^ 2 - x ^ 2 by ring, hm_sq]; ring
  have habs : |m - x| * (m + x) = (1 - u) * |y - x| * (y + x) := by
    have h1 := congrArg abs hid
    rwa [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m + x),
      abs_of_pos hu1_pos, abs_of_nonneg (by positivity : 0 ≤ y + x)] at h1
  have hlin : (1 - u) * |y - x| ≤ 2 * |m - x| := by
    rcases (by positivity : 0 ≤ y + x).eq_or_lt with hxy0 | hxy_pos
    · simp [show x = 0 by linarith, show y = 0 by linarith]
    · have hmul : (1 - u) * |y - x| * (y + x) ≤ (2 * |m - x|) * (y + x) := by
        rw [← habs]
        calc |m - x| * (m + x) ≤ |m - x| * (2 * (x + y)) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ = (2 * |m - x|) * (y + x) := by ring
      exact le_of_mul_le_mul_right hmul hxy_pos
  have hsq : (1 - u) ^ 2 * (x - y) ^ 2 ≤ 4 * (x - m) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hlin 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at h1
    calc (1 - u) ^ 2 * (x - y) ^ 2 = (1 - u) ^ 2 * (y - x) ^ 2 := by ring
      _ ≤ 4 * (m - x) ^ 2 := by linarith
      _ = 4 * (x - m) ^ 2 := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hu1_pos)]
  exact hsq

/-- Integrated upper mixture Hellinger inequality for nonnegative integrable functions `p, q`. -/
theorem sqHellingerIntegral_mixture_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} {u : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    sqHellingerIntegral μ p (fun x ↦ u * p x + (1 - u) * q x) ≤
      (1 - u) * sqHellingerIntegral μ p q := by
  have hu1_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hmix0 : ∀ x, 0 ≤ u * p x + (1 - u) * q x := fun x ↦ by
    have := hp0 x; have := hq0 x; positivity
  have hmix_int : Integrable (fun x ↦ u * p x + (1 - u) * q x) μ :=
    (hp_int.const_mul u).add (hq_int.const_mul (1 - u))
  rw [sqHellingerIntegral_def, sqHellingerIntegral_def, ← integral_const_mul]
  exact integral_mono (integrable_sq_sqrt_sub hp0 hmix0 hp_int hmix_int)
    ((integrable_sq_sqrt_sub hp0 hq0 hp_int hq_int).const_mul (1 - u))
    fun x ↦ sq_sqrt_sub_mixture_le (hp0 x) (hq0 x) hu0 hu1

/-- Integrated upper mixture Hellinger inequality with constant `4 * (1 - u)`. -/
theorem sqHellingerIntegral_mixture_le_four_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} {u : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    sqHellingerIntegral μ p (fun x ↦ u * p x + (1 - u) * q x) ≤
      4 * (1 - u) * sqHellingerIntegral μ p q := by
  have h1 := sqHellingerIntegral_mixture_le hp0 hq0 hp_int hq_int hu0 hu1
  have hnn : 0 ≤ (1 - u) * sqHellingerIntegral μ p q :=
    mul_nonneg (sub_nonneg.mpr hu1) (sqHellingerIntegral_nonneg μ p q)
  linarith

/-- **Integrated lower mixture Hellinger inequality (van de Geer's Lemma 4.1)**: for nonnegative
integrable functions `p, q` and `0 ≤ u < 1`,
`sqHellingerIntegral μ p q ≤ (4 / (1 - u) ^ 2) * sqHellingerIntegral μ p (u * p + (1 - u) * q)`. -/
theorem sqHellingerIntegral_le_four_div_sq_mul_mixture {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} {u : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    sqHellingerIntegral μ p q ≤
      (4 / (1 - u) ^ 2) * sqHellingerIntegral μ p (fun x ↦ u * p x + (1 - u) * q x) := by
  have hu1_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1.le
  have hmix0 : ∀ x, 0 ≤ u * p x + (1 - u) * q x := fun x ↦ by
    have := hp0 x; have := hq0 x; positivity
  have hmix_int : Integrable (fun x ↦ u * p x + (1 - u) * q x) μ :=
    (hp_int.const_mul u).add (hq_int.const_mul (1 - u))
  rw [sqHellingerIntegral_def, sqHellingerIntegral_def, ← integral_const_mul]
  exact integral_mono (integrable_sq_sqrt_sub hp0 hq0 hp_int hq_int)
    ((integrable_sq_sqrt_sub hp0 hmix0 hp_int hmix_int).const_mul (4 / (1 - u) ^ 2))
    fun x ↦ sq_sqrt_sub_le_four_div_sq_mul_mixture (hp0 x) (hq0 x) hu0 hu1

/-- **Sharpness counterexample for the mixture Hellinger constant**: on `ℝ` with Lebesgue measure
`volume` and weight `u = 1 / 2`, the two-step probability densities
`p = (1 / 4) 1_{[0, 1]} + (3 / 4) 1_{(1, 2]}` and `q = 1_{[0, 1]}` satisfy `∫ p = 1`, `∫ q = 1`,
`sqHellingerIntegral volume p q = 1`, and
`(1 / (1 - 1 / 2) ^ 2) * sqHellingerIntegral volume p ((1 / 2) * p + (1 / 2) * q) < 1`,
demonstrating that the prefactor `4 / (1 - u) ^ 2` cannot be improved to `1 / (1 - u) ^ 2`. -/
theorem exists_sqHellingerIntegral_gt_one_div_sq_mixture :
    ∃ p q : ℝ → ℝ, Measurable p ∧ Measurable q ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
      (∫ x, p x ∂volume = 1) ∧ (∫ x, q x ∂volume = 1) ∧
      sqHellingerIntegral volume p q = 1 ∧
      (1 / (1 - (1 / 2 : ℝ)) ^ 2) *
        sqHellingerIntegral volume p (fun x ↦ (1 / 2) * p x + (1 / 2) * q x) <
        sqHellingerIntegral volume p q := by
  let s₁ : Set ℝ := Icc 0 1
  let s₂ : Set ℝ := Ioc 1 2
  let p : ℝ → ℝ := s₁.indicator (fun _ ↦ (1 / 4 : ℝ)) + s₂.indicator (fun _ ↦ (3 / 4 : ℝ))
  let q : ℝ → ℝ := s₁.indicator (fun _ ↦ (1 : ℝ))
  have hs₁ : MeasurableSet s₁ := measurableSet_Icc
  have hs₂ : MeasurableSet s₂ := measurableSet_Ioc
  have hdecomp (F : ℝ → ℝ → ℝ) (hF0 : F 0 0 = 0) :
      (fun x ↦ F (p x) (q x)) =
        fun x ↦ s₁.indicator (fun _ ↦ F (1 / 4) 1) x + s₂.indicator (fun _ ↦ F (3 / 4) 0) x := by
    ext x
    by_cases hx1 : x ∈ s₁
    · have hx2 : x ∉ s₂ := by
        simp only [s₁, s₂, mem_Icc, mem_Ioc, not_and] at hx1 ⊢
        intro _; linarith [hx1.2]
      simp [p, q, hx1, hx2]
    · by_cases hx2 : x ∈ s₂
      · simp [p, q, hx1, hx2]
      · simp [p, q, hx1, hx2, hF0]
  have hint_F (F : ℝ → ℝ → ℝ) (hF0 : F 0 0 = 0) :
      ∫ x, F (p x) (q x) ∂volume = F (1 / 4) 1 + F (3 / 4) 0 := by
    have hs₁_fin : volume s₁ ≠ ∞ := by simp [s₁, Real.volume_Icc]
    have hs₂_fin : volume s₂ ≠ ∞ := by simp [s₂, Real.volume_Ioc]
    rw [hdecomp F hF0,
      integral_add ((integrableOn_const (C := F (1 / 4) 1) hs₁_fin).integrable_indicator hs₁)
        ((integrableOn_const (C := F (3 / 4) 0) hs₂_fin).integrable_indicator hs₂),
      integral_indicator hs₁, integral_indicator hs₂]
    simp [s₁, s₂, Measure.real, Real.volume_Icc, Real.volume_Ioc]
    ring
  have hp1 : ∫ x, p x ∂volume = 1 := by
    rw [hint_F (fun a _ ↦ a) rfl]; norm_num
  have hq1 : ∫ x, q x ∂volume = 1 := by
    rw [hint_F (fun _ b ↦ b) rfl]; norm_num
  have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hH_pq : sqHellingerIntegral volume p q = 1 := by
    rw [sqHellingerIntegral_def,
      hint_F (fun a b ↦ (Real.sqrt a - Real.sqrt b) ^ 2) (by simp),
      h14, Real.sqrt_one, Real.sqrt_zero, sub_zero, Real.sq_sqrt (by norm_num)]
    norm_num
  have hH_mix :
      (1 / (1 - (1 / 2 : ℝ)) ^ 2) *
        sqHellingerIntegral volume p (fun x ↦ (1 / 2) * p x + (1 / 2) * q x) < 1 := by
    rw [sqHellingerIntegral_def,
      hint_F (fun a b ↦ (Real.sqrt a - Real.sqrt ((1 / 2) * a + (1 / 2) * b)) ^ 2) (by simp)]
    have h_eq : (1 / (1 - (1 / 2 : ℝ)) ^ 2) *
        ((Real.sqrt (1 / 4) - Real.sqrt ((1 / 2) * (1 / 4) + (1 / 2) * 1)) ^ 2 +
          (Real.sqrt (3 / 4) - Real.sqrt ((1 / 2) * (3 / 4) + (1 / 2) * 0)) ^ 2) =
        8 - Real.sqrt 10 - Real.sqrt 18 := by
      rw [h14]
      have hterm1 : (1 / 2 - Real.sqrt ((1 / 2) * (1 / 4) + (1 / 2) * 1)) ^ 2 =
          7 / 8 - Real.sqrt (5 / 8) := by
        rw [show (1 / 2 : ℝ) * (1 / 4) + (1 / 2) * 1 = 5 / 8 by norm_num, sub_sq,
          Real.sq_sqrt (by norm_num)]
        ring
      have hterm2 : (Real.sqrt (3 / 4) - Real.sqrt ((1 / 2) * (3 / 4) + (1 / 2) * 0)) ^ 2 =
          9 / 8 - 2 * Real.sqrt (9 / 32) := by
        rw [show (1 / 2 : ℝ) * (3 / 4) + (1 / 2) * 0 = 3 / 8 by norm_num, sub_sq,
          Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_assoc,
          ← Real.sqrt_mul (by norm_num)]
        linarith
      have hsqrt10 : 4 * Real.sqrt (5 / 8) = Real.sqrt 10 := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (by norm_num)]
        norm_num
      have hsqrt18 : 8 * Real.sqrt (9 / 32) = Real.sqrt 18 := by
        rw [show (8 : ℝ) = Real.sqrt 64 by
            rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (by norm_num)]
        norm_num
      rw [hterm1, hterm2]
      linarith [hsqrt10, hsqrt18]
    rw [h_eq]
    have h10 : (316 / 100 : ℝ) < Real.sqrt 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 316 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h18 : (424 / 100 : ℝ) < Real.sqrt 18 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 424 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨p, q, (measurable_const.indicator hs₁).add (measurable_const.indicator hs₂),
    measurable_const.indicator hs₁,
    fun x ↦ add_nonneg (indicator_nonneg (fun _ _ ↦ by norm_num) x)
      (indicator_nonneg (fun _ _ ↦ by norm_num) x),
    fun x ↦ indicator_nonneg (fun _ _ ↦ by norm_num) x,
    hp1, hq1, hH_pq, hH_pq.symm ▸ hH_mix⟩

end WeightedMixture

/-! ### Conditional density operator error bridges and bounded-density KL inequalities -/

section OperatorBridges

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hnn : 0 ≤ ∫ x, u x * v x ∂μ) :
    ∫ x, u x * v x ∂μ ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq hnn,
    ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu hv)

private lemma sq_sub_le_two_mul_cg_mul_add {a b C_G : ℝ}
    (ha0 : 0 ≤ a) (haC : a ≤ C_G) (hb0 : 0 ≤ b) (hbC : b ≤ C_G) :
    (a - b) ^ 2 ≤ 2 * C_G * (a + b) := by
  nlinarith [sq_nonneg (a + b)]

private lemma nonneg_of_bounds_of_integral_eq_one {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μX : Measure 𝒳} {p : 𝒳 → ℝ} {C_G : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hpC : ∀ x, p x ≤ C_G) (hp1 : ∫ x, p x ∂μX = 1) : 0 ≤ C_G := by
  by_contra hlt
  push Not at hlt
  have hempty : IsEmpty 𝒳 :=
    ⟨fun x ↦ by linarith [hp0 x, hpC x]⟩
  have h0 := hp1
  rw [integral_of_isEmpty] at h0
  norm_num at h0

/-- **Fiberwise $L_1$ Hellinger operator error bridge**: for measurable densities `p, q : 𝒳 → ℝ`
with `0 ≤ p x ≤ C_G` and `0 < C₀ ≤ q x`, and measurable `h : 𝒳 → ℝ` with `h ^ 2 * q` integrable,
`|∫ x, (p x - q x) * h x ∂μX| ≤
(√(C_G / C₀) + 1) * √(∫ x, h x ^ 2 * q x ∂μX) * √(sqHellingerIntegral μX p q)`. -/
theorem abs_integral_sub_mul_le_sqrt_mul_sqrt_sqHellingerIntegral
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    {p q h : 𝒳 → ℝ} {C₀ C_G : ℝ}
    (hp : Measurable p) (hq : Measurable q) (hh : Measurable h)
    (hC₀ : 0 < C₀) (hCG : 0 < C_G)
    (hq_lb : ∀ x, C₀ ≤ q x) (hp_bnd : ∀ x, 0 ≤ p x ∧ p x ≤ C_G)
    (hp_int : Integrable p μX) (hq_int : Integrable q μX)
    (hh_int : Integrable (fun x ↦ h x ^ 2 * q x) μX) :
    Integrable (fun x ↦ (p x - q x) * h x) μX ∧
      |∫ x, (p x - q x) * h x ∂μX| ≤
        (Real.sqrt (C_G / C₀) + 1) *
          Real.sqrt (∫ x, h x ^ 2 * q x ∂μX) *
          Real.sqrt (sqHellingerIntegral μX p q) := by
  let u : 𝒳 → ℝ := fun x ↦ |h x| * Real.sqrt (q x)
  let v : 𝒳 → ℝ := fun x ↦ |Real.sqrt (p x) - Real.sqrt (q x)|
  have hu_sq : (fun x ↦ u x ^ 2) = fun x ↦ h x ^ 2 * q x := by
    ext x; dsimp [u]; rw [mul_pow, sq_abs, Real.sq_sqrt (hC₀.le.trans (hq_lb x))]
  have hv_sq : (fun x ↦ v x ^ 2) = fun x ↦ (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 :=
    funext fun _ ↦ sq_abs _
  have hu_mem : MemLp u 2 μX :=
    (memLp_two_iff_integrable_sq ((continuous_abs.measurable.comp hh).mul
      hq.sqrt).aestronglyMeasurable).mpr (hu_sq ▸ hh_int)
  have hv_mem : MemLp v 2 μX :=
    (memLp_two_iff_integrable_sq (continuous_abs.measurable.comp
      (hp.sqrt.sub hq.sqrt)).aestronglyMeasurable).mpr
      (hv_sq ▸ integrable_sq_sqrt_sub (fun x ↦ (hp_bnd x).1) (fun x ↦ hC₀.le.trans (hq_lb x))
        hp_int hq_int)
  have huv_int : Integrable (fun x ↦ u x * v x) μX := hu_mem.integrable_mul hv_mem
  have hpt : ∀ x, |(p x - q x) * h x| ≤ (Real.sqrt (C_G / C₀) + 1) * (u x * v x) := by
    intro x
    have hp0 : 0 ≤ p x := (hp_bnd x).1; have hq0 : 0 < q x := hC₀.trans_le (hq_lb x)
    have hsub : p x - q x =
        (Real.sqrt (p x) - Real.sqrt (q x)) * (Real.sqrt (p x) + Real.sqrt (q x)) := by
      conv_lhs => rw [← Real.sq_sqrt hp0, ← Real.sq_sqrt hq0.le]
      ring
    have hp_le : p x ≤ (C_G / C₀) * q x := by
      calc p x ≤ C_G := (hp_bnd x).2
        _ = (C_G / C₀) * C₀ := by field_simp
        _ ≤ (C_G / C₀) * q x := mul_le_mul_of_nonneg_left (hq_lb x) (by positivity)
    have hsqrt_le : Real.sqrt (p x) ≤ Real.sqrt (C_G / C₀) * Real.sqrt (q x) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hp_le
    have hsum_le : Real.sqrt (p x) + Real.sqrt (q x) ≤
        (Real.sqrt (C_G / C₀) + 1) * Real.sqrt (q x) := by linarith
    calc |(p x - q x) * h x|
        = |Real.sqrt (p x) - Real.sqrt (q x)| * |h x| * (Real.sqrt (p x) + Real.sqrt (q x)) := by
            rw [abs_mul, hsub, abs_mul,
              abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; ring
      _ ≤ |Real.sqrt (p x) - Real.sqrt (q x)| * |h x| *
            ((Real.sqrt (C_G / C₀) + 1) * Real.sqrt (q x)) := by gcongr
      _ = (Real.sqrt (C_G / C₀) + 1) * (u x * v x) := by dsimp [u, v]; ring
  have hdiff_int : Integrable (fun x ↦ (p x - q x) * h x) μX := by
    refine (huv_int.const_mul (Real.sqrt (C_G / C₀) + 1)).mono'
      (((hp.sub hq).mul hh).aestronglyMeasurable) ?_
    filter_upwards with x; rw [Real.norm_eq_abs]; exact hpt x
  refine ⟨hdiff_int, ?_⟩
  have hcs : ∫ x, u x * v x ∂μX ≤
      Real.sqrt (∫ x, h x ^ 2 * q x ∂μX) * Real.sqrt (sqHellingerIntegral μX p q) := by
    have h1 := integral_mul_le_sqrt_mul_sqrt hu_mem hv_mem
      (integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (abs_nonneg _))
    simpa only [hu_sq, hv_sq, ← sqHellingerIntegral_def] using h1
  calc |∫ x, (p x - q x) * h x ∂μX|
      ≤ ∫ x, |(p x - q x) * h x| ∂μX := abs_integral_le_integral_abs
    _ ≤ ∫ x, (Real.sqrt (C_G / C₀) + 1) * (u x * v x) ∂μX :=
          integral_mono hdiff_int.abs (huv_int.const_mul _) hpt
    _ = (Real.sqrt (C_G / C₀) + 1) * ∫ x, u x * v x ∂μX := integral_const_mul _ _
    _ ≤ (Real.sqrt (C_G / C₀) + 1) *
          (Real.sqrt (∫ x, h x ^ 2 * q x ∂μX) * Real.sqrt (sqHellingerIntegral μX p q)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Real.sqrt (C_G / C₀) + 1) *
          Real.sqrt (∫ x, h x ^ 2 * q x ∂μX) * Real.sqrt (sqHellingerIntegral μX p q) := by ring

/-- **$L_1$ Hellinger conditional-density operator error bridge**: for jointly measurable
conditional densities `g, g₀ : 𝒳 → 𝒵 → ℝ` satisfying `0 < C₀ ≤ g₀ x z` and `0 ≤ g x z ≤ C_G`,
and measurable `h : 𝒳 → ℝ` with finite weighted second moment,
`∫ z, |∫ x, (g x z - g₀ x z) * h x ∂μX| ∂μZ` is bounded by
`(√(C_G / C₀) + 1) * √(∫ z, ∫ x, h x ^ 2 * g₀ x z ∂μX ∂μZ) *`
`√(∫ z, sqHellingerIntegral μX (g · z) (g₀ · z) ∂μZ)`. -/
theorem integral_abs_integral_sub_mul_le
    {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {μX : Measure 𝒳} [SigmaFinite μX] {μZ : Measure 𝒵}
    {g g₀ : 𝒳 → 𝒵 → ℝ} {h : 𝒳 → ℝ} {C₀ C_G : ℝ}
    (hg : Measurable (Function.uncurry g)) (hg₀ : Measurable (Function.uncurry g₀))
    (hh : Measurable h) (hC₀ : 0 < C₀) (hCG : 0 < C_G)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg_bnd : ∀ x z, 0 ≤ g x z ∧ g x z ≤ C_G)
    (hg_int : ∀ z, Integrable (fun x ↦ g x z) μX)
    (hg₀_int : ∀ z, Integrable (fun x ↦ g₀ x z) μX)
    (hg_z : Integrable (fun z ↦ ∫ x, g x z ∂μX) μZ)
    (hg₀_z : Integrable (fun z ↦ ∫ x, g₀ x z ∂μX) μZ)
    (hh_x : ∀ᵐ z ∂μZ, Integrable (fun x ↦ h x ^ 2 * g₀ x z) μX)
    (hh_z : Integrable (fun z ↦ ∫ x, h x ^ 2 * g₀ x z ∂μX) μZ) :
    ∫ z, |∫ x, (g x z - g₀ x z) * h x ∂μX| ∂μZ ≤
      (Real.sqrt (C_G / C₀) + 1) *
        Real.sqrt (∫ z, ∫ x, h x ^ 2 * g₀ x z ∂μX ∂μZ) *
        Real.sqrt (∫ z, sqHellingerIntegral μX (fun x ↦ g x z) (fun x ↦ g₀ x z) ∂μZ) := by
  let A : 𝒵 → ℝ := fun z ↦ ∫ x, h x ^ 2 * g₀ x z ∂μX
  let B : 𝒵 → ℝ := fun z ↦ sqHellingerIntegral μX (fun x ↦ g x z) (fun x ↦ g₀ x z)
  let φ : 𝒵 → ℝ := fun z ↦ |∫ x, (g x z - g₀ x z) * h x ∂μX|
  have hA_meas : Measurable A := by
    let F : 𝒳 → 𝒵 → ℝ := fun x z ↦ h x ^ 2 * g₀ x z
    have hF : StronglyMeasurable (Function.uncurry F) :=
      ((hh.comp measurable_fst).pow_const 2 |>.mul hg₀).stronglyMeasurable
    exact hF.integral_prod_left.measurable
  have hB_meas : Measurable B := by
    let F : 𝒳 → 𝒵 → ℝ := fun x z ↦ (Real.sqrt (g x z) - Real.sqrt (g₀ x z)) ^ 2
    have hF : StronglyMeasurable (Function.uncurry F) :=
      ((hg.sqrt.sub hg₀.sqrt).pow_const 2).stronglyMeasurable
    exact hF.integral_prod_left.measurable
  have hφ_meas : Measurable φ := by
    let F : 𝒳 → 𝒵 → ℝ := fun x z ↦ (g x z - g₀ x z) * h x
    have hF : StronglyMeasurable (Function.uncurry F) :=
      ((hg.sub hg₀).mul (hh.comp measurable_fst)).stronglyMeasurable
    exact continuous_abs.measurable.comp hF.integral_prod_left.measurable
  have hA_nn : ∀ z, 0 ≤ A z :=
    fun z ↦ integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hC₀.le.trans (hg₀_lb x z))
  have hB_nn : ∀ z, 0 ≤ B z := fun z ↦ sqHellingerIntegral_nonneg μX _ _
  have hB_int : Integrable B μZ := by
    refine (hg_z.add hg₀_z).mono' hB_meas.aestronglyMeasurable ?_
    filter_upwards with z
    have hB_eq : B z = ∫ x, (Real.sqrt (g x z) - Real.sqrt (g₀ x z)) ^ 2 ∂μX := rfl
    rw [Real.norm_of_nonneg (hB_nn z), Pi.add_apply, hB_eq,
      ← integral_add (hg_int z) (hg₀_int z)]
    refine integral_mono
      (integrable_sq_sqrt_sub (fun x ↦ (hg_bnd x z).1) (fun x ↦ hC₀.le.trans (hg₀_lb x z))
        (hg_int z) (hg₀_int z))
      ((hg_int z).add (hg₀_int z)) fun x ↦ ?_
    rw [sub_sq, Real.sq_sqrt (hg_bnd x z).1, Real.sq_sqrt (hC₀.le.trans (hg₀_lb x z))]
    linarith [mul_nonneg (Real.sqrt_nonneg (g x z)) (Real.sqrt_nonneg (g₀ x z))]
  have hsqrtA_mem : MemLp (fun z ↦ Real.sqrt (A z)) 2 μZ :=
    (memLp_two_iff_integrable_sq hA_meas.sqrt.aestronglyMeasurable).mpr
      (by simpa only [Real.sq_sqrt (hA_nn _)] using hh_z)
  have hsqrtB_mem : MemLp (fun z ↦ Real.sqrt (B z)) 2 μZ :=
    (memLp_two_iff_integrable_sq hB_meas.sqrt.aestronglyMeasurable).mpr
      (by simpa only [Real.sq_sqrt (hB_nn _)] using hB_int)
  have hprod_int : Integrable (fun z ↦ Real.sqrt (A z) * Real.sqrt (B z)) μZ :=
    hsqrtA_mem.integrable_mul hsqrtB_mem
  have hae_le :
      ∀ᵐ z ∂μZ, φ z ≤ (Real.sqrt (C_G / C₀) + 1) * (Real.sqrt (A z) * Real.sqrt (B z)) := by
    filter_upwards [hh_x] with z hhz
    have hfib := (abs_integral_sub_mul_le_sqrt_mul_sqrt_sqHellingerIntegral
      (hg.comp measurable_prodMk_right) (hg₀.comp measurable_prodMk_right) hh hC₀ hCG
      (fun x ↦ hg₀_lb x z) (fun x ↦ hg_bnd x z) (hg_int z) (hg₀_int z) hhz).2
    simpa only [φ, A, B, Function.comp_def, Function.uncurry_apply_pair, mul_assoc] using hfib
  have hφ_int : Integrable φ μZ := by
    refine (hprod_int.const_mul (Real.sqrt (C_G / C₀) + 1)).mono'
      hφ_meas.aestronglyMeasurable ?_
    filter_upwards [hae_le] with z hz
    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hz
  have hcs : ∫ z, Real.sqrt (A z) * Real.sqrt (B z) ∂μZ ≤
      Real.sqrt (∫ z, A z ∂μZ) * Real.sqrt (∫ z, B z ∂μZ) := by
    have h1 := integral_mul_le_sqrt_mul_sqrt hsqrtA_mem hsqrtB_mem
      (integral_nonneg fun z ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hA_sq : (fun z ↦ Real.sqrt (A z) ^ 2) = A := funext fun z ↦ Real.sq_sqrt (hA_nn z)
    have hB_sq : (fun z ↦ Real.sqrt (B z) ^ 2) = B := funext fun z ↦ Real.sq_sqrt (hB_nn z)
    rwa [hA_sq, hB_sq] at h1
  calc ∫ z, φ z ∂μZ
      ≤ ∫ z, (Real.sqrt (C_G / C₀) + 1) * (Real.sqrt (A z) * Real.sqrt (B z)) ∂μZ :=
        integral_mono_ae hφ_int (hprod_int.const_mul _) hae_le
    _ = (Real.sqrt (C_G / C₀) + 1) * ∫ z, Real.sqrt (A z) * Real.sqrt (B z) ∂μZ :=
        integral_const_mul _ _
    _ ≤ (Real.sqrt (C_G / C₀) + 1) *
          (Real.sqrt (∫ z, A z ∂μZ) * Real.sqrt (∫ z, B z ∂μZ)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Real.sqrt (C_G / C₀) + 1) *
          Real.sqrt (∫ z, A z ∂μZ) * Real.sqrt (∫ z, B z ∂μZ) := by ring

/-- **$L_1$ Hellinger conditional probability-density bridge**: specialization of
`integral_abs_integral_sub_mul_le` when `μZ` is a probability measure and `g(·, z)`, `g₀(·, z)`
integrate to `1` for every `z`. -/
theorem integral_abs_integral_sub_mul_le_of_integral_eq_one
    {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {μX : Measure 𝒳} [SigmaFinite μX] {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    {g g₀ : 𝒳 → 𝒵 → ℝ} {h : 𝒳 → ℝ} {C₀ C_G : ℝ}
    (hg : Measurable (Function.uncurry g)) (hg₀ : Measurable (Function.uncurry g₀))
    (hh : Measurable h) (hC₀ : 0 < C₀) (hCG : 0 < C_G)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg_bnd : ∀ x z, 0 ≤ g x z ∧ g x z ≤ C_G)
    (hg1 : ∀ z, ∫ x, g x z ∂μX = 1) (hg₀1 : ∀ z, ∫ x, g₀ x z ∂μX = 1)
    (hh_x : ∀ᵐ z ∂μZ, Integrable (fun x ↦ h x ^ 2 * g₀ x z) μX)
    (hh_z : Integrable (fun z ↦ ∫ x, h x ^ 2 * g₀ x z ∂μX) μZ) :
    ∫ z, |∫ x, (g x z - g₀ x z) * h x ∂μX| ∂μZ ≤
      (Real.sqrt (C_G / C₀) + 1) *
        Real.sqrt (∫ z, ∫ x, h x ^ 2 * g₀ x z ∂μX ∂μZ) *
        Real.sqrt (∫ z, sqHellingerIntegral μX (fun x ↦ g x z) (fun x ↦ g₀ x z) ∂μZ) :=
  integral_abs_integral_sub_mul_le hg hg₀ hh hC₀ hCG hg₀_lb hg_bnd
    (fun z ↦ integrable_of_integral_eq_one (hg1 z))
    (fun z ↦ integrable_of_integral_eq_one (hg₀1 z))
    (by simp_rw [hg1]; exact integrable_const 1)
    (by simp_rw [hg₀1]; exact integrable_const 1)
    hh_x hh_z

/-- **$L_1$ Hellinger conditional probability-density bridge from product-space integrability**:
specialization of `integral_abs_integral_sub_mul_le_of_integral_eq_one` when
`(x, z) ↦ h x ^ 2 * g₀ x z` is `μX.prod μZ`-integrable. -/
theorem integral_abs_integral_sub_mul_le_of_integrable_prod
    {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {μX : Measure 𝒳} [SigmaFinite μX] {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    {g g₀ : 𝒳 → 𝒵 → ℝ} {h : 𝒳 → ℝ} {C₀ C_G : ℝ}
    (hg : Measurable (Function.uncurry g)) (hg₀ : Measurable (Function.uncurry g₀))
    (hh : Measurable h) (hC₀ : 0 < C₀) (hCG : 0 < C_G)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg_bnd : ∀ x z, 0 ≤ g x z ∧ g x z ≤ C_G)
    (hg1 : ∀ z, ∫ x, g x z ∂μX = 1) (hg₀1 : ∀ z, ∫ x, g₀ x z ∂μX = 1)
    (hh_prod : Integrable (Function.uncurry fun x z ↦ h x ^ 2 * g₀ x z) (μX.prod μZ)) :
    ∫ z, |∫ x, (g x z - g₀ x z) * h x ∂μX| ∂μZ ≤
      (Real.sqrt (C_G / C₀) + 1) *
        Real.sqrt (∫ z, ∫ x, h x ^ 2 * g₀ x z ∂μX ∂μZ) *
        Real.sqrt (∫ z, sqHellingerIntegral μX (fun x ↦ g x z) (fun x ↦ g₀ x z) ∂μZ) := by
  have hh_z : Integrable (fun z ↦ ∫ x, h x ^ 2 * g₀ x z ∂μX) μZ := by
    refine hh_prod.integral_norm_prod_right.congr ?_
    filter_upwards with z
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hC₀.le.trans (hg₀_lb x z)))
  exact integral_abs_integral_sub_mul_le_of_integral_eq_one hg hg₀ hh hC₀ hCG hg₀_lb hg_bnd
    hg1 hg₀1 hh_prod.prod_left_ae hh_z

/-- **$L_2$ density-difference bridge without lower density bound**: for measurable nonnegative
probability densities `p, q : 𝒳 → ℝ` (`∫ p = 1`, `∫ q = 1`) with `(p - q) ^ 2` integrable,
`μX {x | 0 < q x} ≠ ∞`, `(μX {x | 0 < q x}).toReal ≤ V₀` (`0 ≤ V₀`), and measurable `h : 𝒳 → ℝ`
bounded by `|h x| ≤ M`,
`(∫ x, (p x - q x) * h x ∂μX) ^ 2 ≤ 4 * V₀ * M ^ 2 * ∫ x, (p x - q x) ^ 2 ∂μX`. -/
theorem sq_integral_sub_mul_le_four_mul_support_mul_integral_sq
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    {p q h : 𝒳 → ℝ} {V₀ M : ℝ}
    (hp : Measurable p) (hq : Measurable q)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∫ x, p x ∂μX = 1) (hq1 : ∫ x, q x ∂μX = 1)
    (hV₀ : 0 ≤ V₀) (hS_fin : μX {x | 0 < q x} ≠ ∞) (hS_le : (μX {x | 0 < q x}).toReal ≤ V₀)
    (hh : Measurable h) (hhM : ∀ x, |h x| ≤ M)
    (hpq_sq : Integrable (fun x ↦ (p x - q x) ^ 2) μX) :
    (∫ x, (p x - q x) * h x ∂μX) ^ 2 ≤
      4 * V₀ * M ^ 2 * ∫ x, (p x - q x) ^ 2 ∂μX := by
  let S : Set 𝒳 := {x | 0 < q x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hq
  have hp_int : Integrable p μX := integrable_of_integral_eq_one hp1
  have hq_int : Integrable q μX := integrable_of_integral_eq_one hq1
  have hdiff_int : Integrable (fun x ↦ p x - q x) μX := hp_int.sub hq_int
  have hsplit : (∫ x in S, (p x - q x) ∂μX) + (∫ x in Sᶜ, (p x - q x) ∂μX) = 0 := by
    rw [integral_add_compl hS hdiff_int, integral_sub hp_int hq_int, hp1, hq1, sub_self]
  have hSc_eq : ∫ x in Sᶜ, |p x - q x| ∂μX = ∫ x in Sᶜ, (p x - q x) ∂μX := by
    refine setIntegral_congr_fun hS.compl fun x hx ↦ ?_
    have hqx : q x = 0 := le_antisymm (not_lt.mp hx) (hq0 x)
    simp [hqx, abs_of_nonneg (hp0 x)]
  have hSc_neg : ∫ x in Sᶜ, (p x - q x) ∂μX = ∫ x in S, (q x - p x) ∂μX := by
    have hneg : ∫ x in S, (q x - p x) ∂μX = -(∫ x in S, (p x - q x) ∂μX) := by
      rw [← integral_neg]; congr 1; ext x; ring
    linarith [hsplit, hneg]
  have hSc_le : ∫ x in Sᶜ, |p x - q x| ∂μX ≤ ∫ x in S, |p x - q x| ∂μX := by
    rw [hSc_eq, hSc_neg]
    refine setIntegral_mono_on (hq_int.sub hp_int).integrableOn hdiff_int.abs.integrableOn hS
      fun x _ ↦ ?_
    rw [abs_sub_comm]; exact le_abs_self _
  have hl1_le : ∫ x, |p x - q x| ∂μX ≤ 2 * ∫ x in S, |p x - q x| ∂μX := by
    rw [← integral_add_compl hS hdiff_int.abs]; linarith
  have hS_fin_meas : IsFiniteMeasure (μX.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin.lt_top⟩
  have h1_mem : MemLp (fun _ : 𝒳 ↦ (1 : ℝ)) 2 (μX.restrict S) := memLp_const (1 : ℝ)
  have habs_mem : MemLp (fun x ↦ |p x - q x|) 2 (μX.restrict S) := by
    have h1 : Integrable (fun x ↦ (p x - q x) ^ 2) (μX.restrict S) := hpq_sq.integrableOn
    have hsq : Integrable (fun x ↦ |p x - q x| ^ 2) (μX.restrict S) := by
      simpa only [sq_abs] using h1
    exact (memLp_two_iff_integrable_sq
      (continuous_abs.measurable.comp (hp.sub hq)).aestronglyMeasurable).mpr hsq
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1_mem habs_mem
  have h1_int : ∫ x in S, (1 : ℝ) ^ 2 ∂μX ≤ V₀ := by simpa [Measure.real] using hS_le
  have hsq_set_le : ∫ x in S, |p x - q x| ^ 2 ∂μX ≤ ∫ x, (p x - q x) ^ 2 ∂μX := by
    simp_rw [sq_abs]; exact setIntegral_le_integral hpq_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hS_l1_sq : (∫ x in S, |p x - q x| ∂μX) ^ 2 ≤ V₀ * ∫ x, (p x - q x) ^ 2 ∂μX := by
    have hprod_le := mul_le_mul h1_int hsq_set_le
      (integral_nonneg fun _ ↦ sq_nonneg _) hV₀
    simpa only [one_mul] using hcs.trans hprod_le
  have hl1_sq : (∫ x, |p x - q x| ∂μX) ^ 2 ≤ 4 * V₀ * ∫ x, (p x - q x) ^ 2 ∂μX := by
    calc (∫ x, |p x - q x| ∂μX) ^ 2
        ≤ (2 * ∫ x in S, |p x - q x| ∂μX) ^ 2 :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hl1_le 2
      _ = 4 * (∫ x in S, |p x - q x| ∂μX) ^ 2 := by ring
      _ ≤ 4 * (V₀ * ∫ x, (p x - q x) ^ 2 ∂μX) := mul_le_mul_of_nonneg_left hS_l1_sq (by norm_num)
      _ = 4 * V₀ * ∫ x, (p x - q x) ^ 2 ∂μX := by ring
  have hprod_int : Integrable (fun x ↦ (p x - q x) * h x) μX := by
    refine (hdiff_int.abs.const_mul M).mono' (((hp.sub hq).mul hh).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hhM x) (abs_nonneg _)
  have habs_int_le : |∫ x, (p x - q x) * h x ∂μX| ≤ M * ∫ x, |p x - q x| ∂μX := by
    calc |∫ x, (p x - q x) * h x ∂μX|
        ≤ ∫ x, |(p x - q x) * h x| ∂μX := abs_integral_le_integral_abs
      _ ≤ ∫ x, M * |p x - q x| ∂μX :=
          integral_mono hprod_int.abs (hdiff_int.abs.const_mul M) fun x ↦ by
            rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hhM x) (abs_nonneg _)
      _ = M * ∫ x, |p x - q x| ∂μX := integral_const_mul _ _
  calc (∫ x, (p x - q x) * h x ∂μX) ^ 2
      = |∫ x, (p x - q x) * h x ∂μX| ^ 2 := (sq_abs _).symm
    _ ≤ (M * ∫ x, |p x - q x| ∂μX) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_int_le 2
    _ = M ^ 2 * (∫ x, |p x - q x| ∂μX) ^ 2 := by ring
    _ ≤ M ^ 2 * (4 * V₀ * ∫ x, (p x - q x) ^ 2 ∂μX) :=
        mul_le_mul_of_nonneg_left hl1_sq (sq_nonneg _)
    _ = 4 * V₀ * M ^ 2 * ∫ x, (p x - q x) ^ 2 ∂μX := by ring

/-- **Conditional expectation $L_2$ density-difference bridge without lower density bound**:
integrating `sq_integral_sub_mul_le_four_mul_support_mul_integral_sq` over `z` with respect to
`μZ`. -/
theorem integral_sq_integral_sub_mul_le
    {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {μX : Measure 𝒳} [SigmaFinite μX] {μZ : Measure 𝒵}
    {g g₀ : 𝒳 → 𝒵 → ℝ} {h : 𝒳 → ℝ} {V₀ M : ℝ}
    (hg : Measurable (Function.uncurry g)) (hg₀ : Measurable (Function.uncurry g₀))
    (hh : Measurable h) (hV₀ : 0 ≤ V₀) (hhM : ∀ x, |h x| ≤ M)
    (hg0 : ∀ x z, 0 ≤ g x z) (hg₀0 : ∀ x z, 0 ≤ g₀ x z)
    (hg1 : ∀ z, ∫ x, g x z ∂μX = 1) (hg₀1 : ∀ z, ∫ x, g₀ x z ∂μX = 1)
    (hS_fin : ∀ z, μX {x | 0 < g₀ x z} ≠ ∞)
    (hS_le : ∀ z, (μX {x | 0 < g₀ x z}).toReal ≤ V₀)
    (hsq_x : ∀ z, Integrable (fun x ↦ (g x z - g₀ x z) ^ 2) μX)
    (hsq_z : Integrable (fun z ↦ ∫ x, (g x z - g₀ x z) ^ 2 ∂μX) μZ) :
    ∫ z, (∫ x, (g x z - g₀ x z) * h x ∂μX) ^ 2 ∂μZ ≤
      4 * V₀ * M ^ 2 * ∫ z, ∫ x, (g x z - g₀ x z) ^ 2 ∂μX ∂μZ := by
  let lhsFn : 𝒵 → ℝ := fun z ↦ (∫ x, (g x z - g₀ x z) * h x ∂μX) ^ 2
  let rhsFn : 𝒵 → ℝ := fun z ↦ ∫ x, (g x z - g₀ x z) ^ 2 ∂μX
  have hlhs_meas : Measurable lhsFn := by
    let F : 𝒳 → 𝒵 → ℝ := fun x z ↦ (g x z - g₀ x z) * h x
    have hF : StronglyMeasurable (Function.uncurry F) :=
      ((hg.sub hg₀).mul (hh.comp measurable_fst)).stronglyMeasurable
    exact hF.integral_prod_left.measurable.pow_const 2
  have hpt : ∀ z, lhsFn z ≤ 4 * V₀ * M ^ 2 * rhsFn z := fun z ↦
    sq_integral_sub_mul_le_four_mul_support_mul_integral_sq
      (hg.comp measurable_prodMk_right) (hg₀.comp measurable_prodMk_right)
      (fun x ↦ hg0 x z) (fun x ↦ hg₀0 x z) (hg1 z) (hg₀1 z)
      hV₀ (hS_fin z) (hS_le z) hh hhM (hsq_x z)
  have hlhs_int : Integrable lhsFn μZ := by
    refine (hsq_z.const_mul (4 * V₀ * M ^ 2)).mono' hlhs_meas.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z
  rw [← integral_const_mul]
  exact integral_mono hlhs_int (hsq_z.const_mul _) hpt

/-- **Bounded-density conditional expectation $L_2$ bridge**: specialization of
`integral_sq_integral_sub_mul_le` when `μZ` is a probability measure and `g, g₀ ≤ C_G`,
automatically discharging square-integrability of `g - g₀`. -/
theorem integral_sq_integral_sub_mul_le_of_le
    {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {μX : Measure 𝒳} [SigmaFinite μX] {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    {g g₀ : 𝒳 → 𝒵 → ℝ} {h : 𝒳 → ℝ} {V₀ M C_G : ℝ}
    (hg : Measurable (Function.uncurry g)) (hg₀ : Measurable (Function.uncurry g₀))
    (hh : Measurable h) (hV₀ : 0 ≤ V₀) (hhM : ∀ x, |h x| ≤ M)
    (hg_bnd : ∀ x z, 0 ≤ g x z ∧ g x z ≤ C_G)
    (hg₀_bnd : ∀ x z, 0 ≤ g₀ x z ∧ g₀ x z ≤ C_G)
    (hg1 : ∀ z, ∫ x, g x z ∂μX = 1) (hg₀1 : ∀ z, ∫ x, g₀ x z ∂μX = 1)
    (hS_fin : ∀ z, μX {x | 0 < g₀ x z} ≠ ∞)
    (hS_le : ∀ z, (μX {x | 0 < g₀ x z}).toReal ≤ V₀) :
    ∫ z, (∫ x, (g x z - g₀ x z) * h x ∂μX) ^ 2 ∂μZ ≤
      4 * V₀ * M ^ 2 * ∫ z, ∫ x, (g x z - g₀ x z) ^ 2 ∂μX ∂μZ := by
  by_cases hne : Nonempty 𝒵
  · obtain ⟨z₀⟩ := hne
    have hCG : 0 ≤ C_G := nonneg_of_bounds_of_integral_eq_one
      (fun x ↦ (hg_bnd x z₀).1) (fun x ↦ (hg_bnd x z₀).2) (hg1 z₀)
    have hsq_x : ∀ z, Integrable (fun x ↦ (g x z - g₀ x z) ^ 2) μX := by
      intro z
      have hgx := integrable_of_integral_eq_one (hg1 z)
      have hg₀x := integrable_of_integral_eq_one (hg₀1 z)
      refine ((hgx.add hg₀x).const_mul (2 * C_G)).mono'
        ((((hg.comp measurable_prodMk_right).sub (hg₀.comp measurable_prodMk_right)).pow_const 2)
          |>.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_sub_le_two_mul_cg_mul_add (hg_bnd x z).1 (hg_bnd x z).2
        (hg₀_bnd x z).1 (hg₀_bnd x z).2
    have hsq_z : Integrable (fun z ↦ ∫ x, (g x z - g₀ x z) ^ 2 ∂μX) μZ := by
      have hsm : StronglyMeasurable (Function.uncurry fun x z ↦ (g x z - g₀ x z) ^ 2) :=
        ((hg.sub hg₀).pow_const 2).stronglyMeasurable
      refine (integrable_const (4 * C_G)).mono' hsm.integral_prod_left.aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hgx := integrable_of_integral_eq_one (hg1 z)
      have hg₀x := integrable_of_integral_eq_one (hg₀1 z)
      calc ∫ x, (g x z - g₀ x z) ^ 2 ∂μX
          ≤ ∫ x, 2 * C_G * (g x z + g₀ x z) ∂μX :=
            integral_mono (hsq_x z) ((hgx.add hg₀x).const_mul _) fun x ↦
              sq_sub_le_two_mul_cg_mul_add (hg_bnd x z).1 (hg_bnd x z).2
                (hg₀_bnd x z).1 (hg₀_bnd x z).2
        _ = 2 * C_G * (∫ x, g x z ∂μX + ∫ x, g₀ x z ∂μX) := by
            rw [integral_const_mul, integral_add hgx hg₀x]
        _ = 4 * C_G := by rw [hg1 z, hg₀1 z]; ring
    exact integral_sq_integral_sub_mul_le hg hg₀ hh hV₀ hhM
      (fun x z ↦ (hg_bnd x z).1) (fun x z ↦ (hg₀_bnd x z).1) hg1 hg₀1 hS_fin hS_le hsq_x hsq_z
  · rw [not_nonempty_iff] at hne; simp [integral_of_isEmpty]

/-- **Bounded-density $L_2$-to-Hellinger inequality**: if `0 ≤ p x ≤ C_G` and `0 ≤ q x ≤ C_G`
(`0 ≤ C_G`) are integrable, then
`∫ x, (p x - q x) ^ 2 ∂μX ≤ 4 * C_G * sqHellingerIntegral μX p q`. -/
theorem integral_sq_sub_le_four_mul_sqHellingerIntegral
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    {p q : 𝒳 → ℝ} {C_G : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpC : ∀ x, p x ≤ C_G) (hqC : ∀ x, q x ≤ C_G) (hCG : 0 ≤ C_G)
    (hp_int : Integrable p μX) (hq_int : Integrable q μX) :
    ∫ x, (p x - q x) ^ 2 ∂μX ≤ 4 * C_G * sqHellingerIntegral μX p q := by
  have hsq_int : Integrable (fun x ↦ (p x - q x) ^ 2) μX := by
    refine ((hp_int.add hq_int).const_mul (2 * C_G)).mono'
      (((hp_int.aemeasurable.sub hq_int.aemeasurable).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_sub_le_two_mul_cg_mul_add (hp0 x) (hpC x) (hq0 x) (hqC x)
  rw [sqHellingerIntegral_def, ← integral_const_mul]
  refine integral_mono hsq_int ((integrable_sq_sqrt_sub hp0 hq0 hp_int hq_int).const_mul _)
    fun x ↦ ?_
  have hsub : p x - q x =
      (Real.sqrt (p x) - Real.sqrt (q x)) * (Real.sqrt (p x) + Real.sqrt (q x)) := by
    conv_lhs => rw [← Real.sq_sqrt (hp0 x), ← Real.sq_sqrt (hq0 x)]
    ring
  have hsum_le : Real.sqrt (p x) + Real.sqrt (q x) ≤ 2 * Real.sqrt C_G := by
    linarith [Real.sqrt_le_sqrt (hpC x), Real.sqrt_le_sqrt (hqC x)]
  have hsum_sq : (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ≤ 4 * C_G := by
    calc (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2
        ≤ (2 * Real.sqrt C_G) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum_le 2
      _ = 4 * Real.sqrt C_G ^ 2 := by ring
      _ = 4 * C_G := by rw [Real.sq_sqrt hCG]
  calc (p x - q x) ^ 2
      = (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := by
          rw [hsub]; ring
    _ ≤ 4 * C_G * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)

/-- **Bounded-density KL-to-$L_2$ inequality**: if `0 ≤ p x, q x ≤ C_G` (`0 ≤ C_G`) are measurable
probability densities with finite relative entropy `klDiv (p μX) (q μX) ≠ ∞`, then
`∫ x, (p x - q x) ^ 2 ∂μX ≤ 4 * C_G * (klDiv (p μX) (q μX)).toReal`. -/
theorem integral_sq_sub_le_of_klDiv
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μX : Measure 𝒳} [SigmaFinite μX]
    {p q : 𝒳 → ℝ} {C_G : ℝ}
    (hp : Measurable p) (hq : Measurable q)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpC : ∀ x, p x ≤ C_G) (hqC : ∀ x, q x ≤ C_G) (hCG : 0 ≤ C_G)
    (hp1 : ∫ x, p x ∂μX = 1) (hq1 : ∫ x, q x ∂μX = 1)
    (hfin : klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (p x)))
      (μX.withDensity (fun x ↦ ENNReal.ofReal (q x))) ≠ ∞) :
    ∫ x, (p x - q x) ^ 2 ∂μX ≤
      4 * C_G * (klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μX.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal := by
  calc ∫ x, (p x - q x) ^ 2 ∂μX
      ≤ 4 * C_G * sqHellingerIntegral μX p q :=
        integral_sq_sub_le_four_mul_sqHellingerIntegral hp0 hq0 hpC hqC hCG
          (integrable_of_integral_eq_one hp1) (integrable_of_integral_eq_one hq1)
    _ ≤ 4 * C_G * (klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (p x)))
          (μX.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal :=
        mul_le_mul_of_nonneg_left
          (sqHellingerIntegral_le_toReal_klDiv hp hq hp0 hq0 hp1 hq1 hfin) (by positivity)

/-- Finiteness of `klDiv (p μX) (q μX)` for measurable densities `p, q` pinched between `0 < C₀`
and `C_G` with `∫ x, p x ∂μX = 1`. -/
theorem klDiv_withDensity_ne_top_of_bounds
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μX : Measure 𝒳} [SigmaFinite μX]
    {p q : 𝒳 → ℝ} {C₀ C_G : ℝ}
    (hp : Measurable p) (hq : Measurable q)
    (hC₀ : 0 < C₀) (hp_bnd : ∀ x, C₀ ≤ p x ∧ p x ≤ C_G)
    (hq_bnd : ∀ x, C₀ ≤ q x ∧ q x ≤ C_G)
    (hp1 : ∫ x, p x ∂μX = 1) :
    klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (p x)))
      (μX.withDensity (fun x ↦ ENNReal.ofReal (q x))) ≠ ∞ := by
  let P := μX.withDensity (fun x ↦ ENNReal.ofReal (p x))
  let Q := μX.withDensity (fun x ↦ ENNReal.ofReal (q x))
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_withDensity_ofReal (fun x ↦ hC₀.le.trans (hp_bnd x).1) hp1
  have hdiv : Measurable (fun x ↦ p x / q x) := hp.div hq
  have hP_eq : P = Q.withDensity (fun x ↦ ENNReal.ofReal (p x / q x)) := by
    have hmul : (fun x ↦ ENNReal.ofReal (p x)) =
        (fun x ↦ ENNReal.ofReal (q x)) * (fun x ↦ ENNReal.ofReal (p x / q x)) := by
      ext x; dsimp only [Pi.mul_apply]
      have hqx : 0 < q x := hC₀.trans_le (hq_bnd x).1
      rw [← ENNReal.ofReal_mul hqx.le, mul_div_cancel₀ _ hqx.ne']
    dsimp [P, Q]
    rw [hmul, withDensity_mul μX hq.ennreal_ofReal hdiv.ennreal_ofReal]
  have hac : P ≪ Q := by rw [hP_eq]; exact withDensity_absolutelyContinuous _ _
  have hllr_ae : llr P Q =ᵐ[P] fun x ↦ Real.log (p x / q x) := by
    have hrn : P.rnDeriv Q =ᵐ[Q] fun x ↦ ENNReal.ofReal (p x / q x) := by
      rw [hP_eq]; exact Measure.rnDeriv_withDensity Q hdiv.ennreal_ofReal
    filter_upwards [hac.ae_le hrn] with x hx
    rw [llr_def]; dsimp only
    rw [hx, ENNReal.toReal_ofReal (div_nonneg (hC₀.le.trans (hp_bnd x).1)
      (hC₀.le.trans (hq_bnd x).1))]
  have hCG_pos : 0 < C_G := by
    by_contra hle; push Not at hle
    have hempty : IsEmpty 𝒳 := ⟨fun x ↦ by linarith [(hp_bnd x).1, (hp_bnd x).2]⟩
    have h0 := hp1; rw [integral_of_isEmpty] at h0; norm_num at h0
  have hllr_int : Integrable (llr P Q) P := by
    refine (integrable_congr hllr_ae).mpr ?_
    refine (integrable_const (Real.log (C_G / C₀))).mono' hdiv.log.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_le]
    have hp0 : 0 < p x := hC₀.trans_le (hp_bnd x).1
    have hq0 : 0 < q x := hC₀.trans_le (hq_bnd x).1
    have hupper : p x / q x ≤ C_G / C₀ :=
      div_le_div₀ hCG_pos.le (hp_bnd x).2 hC₀ (hq_bnd x).1
    have hlower : (C_G / C₀)⁻¹ ≤ p x / q x := by
      rw [inv_div]; exact div_le_div₀ hp0.le (hp_bnd x).1 hq0 (hq_bnd x).2
    refine ⟨?_, Real.log_le_log (div_pos hp0 hq0) hupper⟩
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr (div_pos hCG_pos hC₀)) hlower
  exact klDiv_ne_top hac hllr_int

/-- **Bounded-density log-likelihood second-moment to Hellinger inequality**: if
`0 < C₀ ≤ p x, q x ≤ C_G` with `p, q` integrable, then
`∫ x, p x * (Real.log (p x / q x)) ^ 2 ∂μX ≤ (4 * C_G / C₀) * sqHellingerIntegral μX p q`. -/
theorem integral_mul_sq_log_div_le_sqHellingerIntegral
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    {p q : 𝒳 → ℝ} {C₀ C_G : ℝ}
    (hC₀ : 0 < C₀) (hp_bnd : ∀ x, C₀ ≤ p x ∧ p x ≤ C_G)
    (hq_bnd : ∀ x, C₀ ≤ q x ∧ q x ≤ C_G)
    (hp_int : Integrable p μX) (hq_int : Integrable q μX) :
    ∫ x, p x * (Real.log (p x / q x)) ^ 2 ∂μX ≤
      (4 * C_G / C₀) * sqHellingerIntegral μX p q := by
  by_cases hne : Nonempty 𝒳
  · obtain ⟨x₀⟩ := hne
    have hCG_nn : 0 ≤ C_G := hC₀.le.trans ((hp_bnd x₀).1.trans (hp_bnd x₀).2)
    have hpt : ∀ x, p x * (Real.log (p x / q x)) ^ 2 ≤
        (4 * C_G / C₀) * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := by
      intro x
      have hp0 : 0 < p x := hC₀.trans_le (hp_bnd x).1
      have hq0 : 0 < q x := hC₀.trans_le (hq_bnd x).1
      have hCG_pos : 0 < C_G := hp0.trans_le (hp_bnd x).2
      set u := p x / q x
      have hu_pos : 0 < u := div_pos hp0 hq0
      set t := Real.sqrt u
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hu_pos
      have hlog_u : Real.log u = 2 * Real.log t := by
        conv_lhs => rw [← Real.sq_sqrt hu_pos.le, Real.log_pow, Nat.cast_ofNat]
      have hq_factor : (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 = q x * (t - 1) ^ 2 := by
        have hsqrt_div : Real.sqrt (p x) = t * Real.sqrt (q x) := by
          dsimp [t, u]; rw [Real.sqrt_div hp0.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hq0).ne']
        calc (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2
            = ((t - 1) * Real.sqrt (q x)) ^ 2 := by rw [hsqrt_div]; ring
          _ = q x * (t - 1) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq0.le, mul_comm]
      have hu_mul_le : u * (Real.log u) ^ 2 ≤ (4 * C_G / C₀) * (t - 1) ^ 2 := by
        rcases le_or_gt 1 t with ht1 | ht1
        · have hlog_sq : (Real.log t) ^ 2 ≤ (t - 1) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg ht1) (Real.log_le_sub_one_of_pos ht_pos) 2
          have hu_le : u ≤ C_G / C₀ := div_le_div₀ hCG_pos.le (hp_bnd x).2 hC₀ (hq_bnd x).1
          calc u * (Real.log u) ^ 2
              = 4 * u * (Real.log t) ^ 2 := by rw [hlog_u]; ring
            _ ≤ 4 * (C_G / C₀) * (t - 1) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hu_le (by norm_num)) hlog_sq (sq_nonneg _)
                  (by positivity)
            _ = (4 * C_G / C₀) * (t - 1) ^ 2 := by ring
        · set t₀ := Real.sqrt (C₀ / C_G)
          have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (div_pos hC₀ hCG_pos)
          have ht₀_le : t₀ ≤ t :=
            Real.sqrt_le_sqrt (div_le_div₀ hp0.le (hp_bnd x).1 hq0 (hq_bnd x).2)
          have hlog_inv : 0 ≤ -Real.log t ∧ -Real.log t ≤ (1 - t) / t₀ := by
            refine ⟨neg_nonneg.mpr (Real.log_nonpos ht_pos.le ht1.le), ?_⟩
            rw [← Real.log_inv]
            calc Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
              _ = (1 - t) / t := by field_simp
              _ ≤ (1 - t) / t₀ :=
                  div_le_div_of_nonneg_left (sub_nonneg.mpr ht1.le) ht₀_pos ht₀_le
          have hlog_sq : (Real.log t) ^ 2 ≤ ((1 - t) / t₀) ^ 2 := by
            rw [← neg_sq (Real.log t)]; exact pow_le_pow_left₀ hlog_inv.1 hlog_inv.2 2
          have ht₀_sq : t₀ ^ 2 = C₀ / C_G := Real.sq_sqrt (div_nonneg hC₀.le hCG_pos.le)
          have hu_lt_one : u ≤ 1 := by
            have ht_sq : t ^ 2 = u := Real.sq_sqrt hu_pos.le
            have : t ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ht1 ht_pos.le (by norm_num)
            linarith
          calc u * (Real.log u) ^ 2
              = 4 * u * (Real.log t) ^ 2 := by rw [hlog_u]; ring
            _ ≤ 4 * 1 * ((1 - t) / t₀) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hu_lt_one (by norm_num)) hlog_sq
                  (sq_nonneg _) (by positivity)
            _ = (4 / t₀ ^ 2) * (t - 1) ^ 2 := by ring
            _ = (4 * C_G / C₀) * (t - 1) ^ 2 := by rw [ht₀_sq]; field_simp
      calc p x * (Real.log (p x / q x)) ^ 2
          = q x * (u * (Real.log u) ^ 2) := by dsimp [u]; field_simp
        _ ≤ q x * ((4 * C_G / C₀) * (t - 1) ^ 2) := mul_le_mul_of_nonneg_left hu_mul_le hq0.le
        _ = (4 * C_G / C₀) * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := by rw [hq_factor]; ring
    have h_hell_int := integrable_sq_sqrt_sub
      (fun x ↦ hC₀.le.trans (hp_bnd x).1) (fun x ↦ hC₀.le.trans (hq_bnd x).1) hp_int hq_int
    have hlhs_int : Integrable (fun x ↦ p x * (Real.log (p x / q x)) ^ 2) μX := by
      refine (h_hell_int.const_mul (4 * C_G / C₀)).mono'
        ((hp_int.aemeasurable.mul
          ((hp_int.aemeasurable.div hq_int.aemeasurable).log.pow_const 2)).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (hC₀.le.trans (hp_bnd x).1) (sq_nonneg _))]
      exact hpt x
    rw [sqHellingerIntegral_def, ← integral_const_mul]
    exact integral_mono hlhs_int (h_hell_int.const_mul _) hpt
  · rw [not_nonempty_iff] at hne; simp [sqHellingerIntegral_def, integral_of_isEmpty]

/-- **Bounded-density log-likelihood second-moment KL inequality**: for measurable probability
densities `p, q : 𝒳 → ℝ` pinched between `0 < C₀` and `C_G`,
`∫ x, p x * (Real.log (p x / q x)) ^ 2 ∂μX ≤ (4 * C_G / C₀) * (klDiv (p μX) (q μX)).toReal`. -/
theorem integral_sq_log_div_le_of_klDiv
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μX : Measure 𝒳} [SigmaFinite μX]
    {p q : 𝒳 → ℝ} {C₀ C_G : ℝ}
    (hp : Measurable p) (hq : Measurable q)
    (hC₀ : 0 < C₀) (hp_bnd : ∀ x, C₀ ≤ p x ∧ p x ≤ C_G)
    (hq_bnd : ∀ x, C₀ ≤ q x ∧ q x ≤ C_G)
    (hp1 : ∫ x, p x ∂μX = 1) (hq1 : ∫ x, q x ∂μX = 1) :
    ∫ x, p x * (Real.log (p x / q x)) ^ 2 ∂μX ≤
      (4 * C_G / C₀) * (klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μX.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal := by
  have hfin := klDiv_withDensity_ne_top_of_bounds hp hq hC₀ hp_bnd hq_bnd hp1
  have hp0 : ∀ x, 0 ≤ p x := fun x ↦ hC₀.le.trans (hp_bnd x).1
  have hq0 : ∀ x, 0 ≤ q x := fun x ↦ hC₀.le.trans (hq_bnd x).1
  have hCG_nn : 0 ≤ C_G := nonneg_of_bounds_of_integral_eq_one hp0 (fun x ↦ (hp_bnd x).2) hp1
  calc ∫ x, p x * (Real.log (p x / q x)) ^ 2 ∂μX
      ≤ (4 * C_G / C₀) * sqHellingerIntegral μX p q :=
        integral_mul_sq_log_div_le_sqHellingerIntegral hC₀ hp_bnd hq_bnd
          (integrable_of_integral_eq_one hp1) (integrable_of_integral_eq_one hq1)
    _ ≤ (4 * C_G / C₀) * (klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (p x)))
          (μX.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal :=
        mul_le_mul_of_nonneg_left
          (sqHellingerIntegral_le_toReal_klDiv hp hq hp0 hq0 hp1 hq1 hfin) (by positivity)

/-- Non-trivial witness on `Bool` for the bounded-density KL-to-$L_2$ and log-likelihood
second-moment inequalities, exhibiting strictly positive `klDiv`, `∫ (p - q) ^ 2`, and
`∫ p * (log (p / q)) ^ 2` with finite `klDiv`. -/
theorem exists_bounded_density_klDiv_witness :
    ∃ (μ : Measure Bool) (p q : Bool → ℝ),
      IsProbabilityMeasure μ ∧ Measurable p ∧ Measurable q ∧
      (∀ x, (1 / 2 : ℝ) ≤ p x ∧ p x ≤ 3 / 2) ∧
      (∀ x, (1 / 2 : ℝ) ≤ q x ∧ q x ≤ 3 / 2) ∧
      (∫ x, p x ∂μ = 1) ∧ (∫ x, q x ∂μ = 1) ∧
      0 < (klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal ∧
      klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) ≠ ∞ ∧
      0 < ∫ x, (p x - q x) ^ 2 ∂μ ∧
      0 < ∫ x, p x * (Real.log (p x / q x)) ^ 2 ∂μ := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  let p : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  let q : Bool → ℝ := fun b ↦ if b then 1 / 2 else 3 / 2
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have huniv : (univ : Set Bool) = {true} ∪ {false} := by ext (_ | _) <;> simp
    have hdisj : Disjoint ({true} : Set Bool) {false} := Set.disjoint_singleton.mpr (by decide)
    have hmeas : MeasurableSet ({false} : Set Bool) := trivial
    rw [smul_apply, huniv, measure_union hdisj hmeas,
      Measure.count_singleton, Measure.count_singleton]
    dsimp [μ]; norm_num
    exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num)
  have hp_meas : Measurable p := fun _ _ ↦ trivial
  have hq_meas : Measurable q := fun _ _ ↦ trivial
  have hp_bnd : ∀ x, (1 / 2 : ℝ) ≤ p x ∧ p x ≤ 3 / 2 := by
    rintro (_ | _) <;> simp [p] <;> norm_num
  have hq_bnd : ∀ x, (1 / 2 : ℝ) ≤ q x ∧ q x ≤ 3 / 2 := by
    rintro (_ | _) <;> simp [q] <;> norm_num
  have hp1 : ∫ x, p x ∂μ = 1 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [μ, p, Measure.real]; norm_num
  have hq1 : ∫ x, q x ∂μ = 1 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [μ, q, Measure.real]; norm_num
  have hfin := klDiv_withDensity_ne_top_of_bounds hp_meas hq_meas (by norm_num) hp_bnd hq_bnd hp1
  have hsq_pos : 0 < ∫ x, (p x - q x) ^ 2 ∂μ := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [μ, p, q, Measure.real]; norm_num
  have hkl_pos : 0 < (klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal := by
    have h4 := integral_sq_sub_le_of_klDiv hp_meas hq_meas
      (fun x ↦ by linarith [(hp_bnd x).1]) (fun x ↦ by linarith [(hq_bnd x).1])
      (fun x ↦ (hp_bnd x).2) (fun x ↦ (hq_bnd x).2) (by norm_num) hp1 hq1 hfin
    nlinarith
  have hlog_pos : 0 < ∫ x, p x * (Real.log (p x / q x)) ^ 2 ∂μ := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hμ_true : μ.real {true} = 1 / 2 := by
      rw [Measure.real, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hμ_false : μ.real {false} = 1 / 2 := by
      rw [Measure.real, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [hμ_true, hμ_false]
    have hlog_pos' : 0 < Real.log (p true / q true) := by
      dsimp [p, q]; norm_num; exact Real.log_pos (by norm_num)
    have hlog_ne : Real.log (p true / q true) ≠ 0 := hlog_pos'.ne'
    have hp_true : (0 : ℝ) < p true := by dsimp [p]; norm_num
    have htrue : 0 < (1 / 2 : ℝ) * (p true * (Real.log (p true / q true)) ^ 2) := by positivity
    have hfalse : 0 ≤ (1 / 2 : ℝ) * (p false * (Real.log (p false / q false)) ^ 2) := by
      dsimp [p]; positivity
    simp only [smul_eq_mul]
    linarith
  exact ⟨μ, p, q, hμ_prob, hp_meas, hq_meas, hp_bnd, hq_bnd, hp1, hq1,
    hkl_pos, hfin, hsq_pos, hlog_pos⟩

end OperatorBridges

end InformationTheory

module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Scaled Hellinger Metric and Three-Measure Relative-Entropy Decomposition

This module defines the `2⁻¹`-scaled Hellinger metric `InformationTheory.hellingerMetric` on
measurable spaces—calibrated so that `2 * hellingerMetric μ ν ^ 2 = hellingerSq μ ν ≤ klDiv μ ν`—
establishes its metric structure and relative-entropy comparison bounds on finite and probability
measures, and proves the exact three-measure Kullback–Leibler reference-triangle decomposition
relating `klDiv ρ₀ ρ₂` to `klDiv ρ₀ ρ₁ + klDiv ρ₁ ρ₂` plus a Radon–Nikodym expectation discrepancy
term.

## Main declarations

* `InformationTheory.hellingerMetric`, `InformationTheory.hellingerMetric_def`,
  `InformationTheory.hellingerMetric_self`, `InformationTheory.hellingerMetric_comm`,
  `InformationTheory.hellingerMetric_nonneg`, `InformationTheory.two_mul_sq_hellingerMetric`:
  scaled Hellinger distance $d_{\mathrm{H}}(\mu, \nu) = \sqrt{\frac{1}{2} H^2(\mu, \nu)}$ and its
  basic algebraic identities.
* `InformationTheory.hellingerMetric_eq_integral_of_ac`,
  `InformationTheory.two_mul_sq_hellingerMetric_eq_integral_of_ac`,
  `InformationTheory.hellingerMetric_eq_zero_iff`, `InformationTheory.hellingerMetric_triangle`,
  `InformationTheory.ofReal_two_mul_sq_hellingerMetric_le_klDiv`,
  `InformationTheory.two_mul_sq_hellingerMetric_le_toReal_klDiv`,
  `InformationTheory.hellingerMetric_le_half_of_klDiv_le`,
  `InformationTheory.hellingerMetric_le_one`: dominating-measure invariance, definiteness, triangle
  inequality, unit probability bound, and Kullback–Leibler upper bounds.
* `InformationTheory.klDiv_ne_top_of_three_measure`,
  `InformationTheory.toReal_klDiv_eq_add_integral_llr_sub`,
  `InformationTheory.toReal_klDiv_le_add_of_integral_llr_sub_le`,
  `InformationTheory.klDiv_le_ofReal_add_of_integral_llr_sub_le`,
  `InformationTheory.toReal_klDiv_withDensity_eq_add_integral`: three-measure relative-entropy
  reference-triangle identity, remainder upper bounds, and density specialization over a
  `σ`-finite reference measure.
* `InformationTheory.exists_finThree_klDiv_triangle_remainder_ne_zero`: concrete witness on `Fin 3`
  with `Measure.count` demonstrating both a nonzero three-measure relative-entropy remainder and
  strict slack in the scaled Hellinger triangle inequality.

## References

* Terrence Alsup, Luca Venturi, Benjamin Peherstorfer, *Multilevel Stein variational gradient
  descent with applications to Bayesian inverse problems*, arXiv:2104.01945 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Private L² Minkowski helper -/

section PrivateHelpers

private lemma sqrt_integral_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    √(∫ x, (f x + g x) ^ 2 ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ) := by
  have hfm : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf).mpr hf2
  have hgm : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg).mpr hg2
  have hfg : Integrable (fun x ↦ f x * g x) μ := hfm.integrable_mul hgm
  have hf2g2 : Integrable (fun x ↦ f x ^ 2 + g x ^ 2) μ := hf2.add hg2
  have hcs : |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
    have h := Real.sqrt_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hfm hgm)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h
  have h_le : ∫ x, (f x + g x) ^ 2 ∂μ ≤ (√(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ)) ^ 2 := by
    rw [show (fun x ↦ (f x + g x) ^ 2) = fun x ↦ (f x ^ 2 + g x ^ 2) + 2 * (f x * g x) from
        funext fun _ ↦ by ring,
      integral_add hf2g2 (hfg.const_mul 2), integral_add hf2 hg2, integral_const_mul, add_sq,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    linarith [le_abs_self (∫ x, f x * g x ∂μ)]
  exact (Real.sqrt_le_sqrt h_le).trans
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le

end PrivateHelpers

/-! ### Scaled Hellinger distance and metric properties -/

section HellingerMetricBasic

variable {α : Type*} [MeasurableSpace α]

/-- The scaled Hellinger distance between measures `μ` and `ν`, defined by
`√(2⁻¹ * hellingerSq μ ν)` so that `2 * hellingerMetric μ ν ^ 2 = hellingerSq μ ν`. -/
noncomputable def hellingerMetric (μ ν : Measure α) : ℝ := √(2⁻¹ * hellingerSq μ ν)

/-- Definitional formula for `InformationTheory.hellingerMetric`. -/
theorem hellingerMetric_def (μ ν : Measure α) :
    hellingerMetric μ ν = √(2⁻¹ * hellingerSq μ ν) := by rfl

/-- The scaled Hellinger distance from any measure to itself is zero. -/
@[simp, grind =]
theorem hellingerMetric_self (μ : Measure α) : hellingerMetric μ μ = 0 := by
  simp [hellingerMetric_def]

/-- Symmetry of the scaled Hellinger distance. -/
theorem hellingerMetric_comm (μ ν : Measure α) :
    hellingerMetric μ ν = hellingerMetric ν μ := by
  rw [hellingerMetric_def, hellingerMetric_def, hellingerSq_comm]

/-- The scaled Hellinger distance is always nonnegative. -/
theorem hellingerMetric_nonneg (μ ν : Measure α) : 0 ≤ hellingerMetric μ ν :=
  Real.sqrt_nonneg _

/-- Identity `2 * hellingerMetric μ ν ^ 2 = hellingerSq μ ν` relating the scaled Hellinger metric
to squared Hellinger distance. -/
@[simp, grind =]
theorem two_mul_sq_hellingerMetric (μ ν : Measure α) :
    2 * hellingerMetric μ ν ^ 2 = hellingerSq μ ν := by
  rw [hellingerMetric_def, Real.sq_sqrt (mul_nonneg (by norm_num) (hellingerSq_nonneg μ ν))]
  ring

/-- **Triangle inequality for the scaled Hellinger metric** on finite measures. -/
theorem hellingerMetric_triangle (μ ν ρ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    hellingerMetric μ ρ ≤ hellingerMetric μ ν + hellingerMetric ν ρ := by
  set ξ := μ + ν + ρ
  have hμξ : μ ≪ ξ := (Measure.AbsolutelyContinuous.rfl.add_right ν).add_right ρ
  have hνξ : ν ≪ ξ := (Measure.AbsolutelyContinuous.rfl.add_right' μ).add_right ρ
  have hρξ : ρ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' (μ + ν)
  set u : α → ℝ := fun x ↦ √((μ.rnDeriv ξ x).toReal)
  set v : α → ℝ := fun x ↦ √((ν.rnDeriv ξ x).toReal)
  set w : α → ℝ := fun x ↦ √((ρ.rnDeriv ξ x).toReal)
  have hu : AEStronglyMeasurable u ξ := Measurable.aestronglyMeasurable (by fun_prop)
  have hv : AEStronglyMeasurable v ξ := Measurable.aestronglyMeasurable (by fun_prop)
  have hw : AEStronglyMeasurable w ξ := Measurable.aestronglyMeasurable (by fun_prop)
  have hsub : ∀ {a b : Measure α} [IsFiniteMeasure a] [IsFiniteMeasure b],
      Integrable (fun x ↦ (√((a.rnDeriv ξ x).toReal) - √((b.rnDeriv ξ x).toReal)) ^ 2) ξ := by
    intro a b _ _
    refine ((Measure.integrable_toReal_rnDeriv (μ := a)).add
      (Measure.integrable_toReal_rnDeriv (μ := b))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _), sub_sq,
      Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
    linarith [mul_nonneg (Real.sqrt_nonneg (a.rnDeriv ξ x).toReal)
      (Real.sqrt_nonneg (b.rnDeriv ξ x).toReal)]
  have htri := sqrt_integral_add_sq_le (hu.sub hv) (hv.sub hw) hsub hsub
  have hhalf : 0 ≤ √(2⁻¹ : ℝ) := Real.sqrt_nonneg _
  rw [hellingerMetric_def, hellingerMetric_def, hellingerMetric_def,
    hellingerSq_eq_integral_of_ac hμξ hρξ, hellingerSq_eq_integral_of_ac hμξ hνξ,
    hellingerSq_eq_integral_of_ac hνξ hρξ,
    show (fun x ↦ (u x - w x) ^ 2) = fun x ↦ ((u x - v x) + (v x - w x)) ^ 2 from
      funext fun _ ↦ by ring]
  calc √(2⁻¹ * ∫ x, ((u x - v x) + (v x - w x)) ^ 2 ∂ξ)
      = √(2⁻¹ : ℝ) * √(∫ x, ((u x - v x) + (v x - w x)) ^ 2 ∂ξ) :=
        Real.sqrt_mul (by norm_num) _
    _ ≤ √(2⁻¹ : ℝ) * (√(∫ x, (u x - v x) ^ 2 ∂ξ) + √(∫ x, (v x - w x) ^ 2 ∂ξ)) :=
        mul_le_mul_of_nonneg_left htri hhalf
    _ = √(2⁻¹ * ∫ x, (u x - v x) ^ 2 ∂ξ) + √(2⁻¹ * ∫ x, (v x - w x) ^ 2 ∂ξ) := by
        rw [mul_add, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]

end HellingerMetricBasic

section HellingerMetricFinite

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- **Dominating-measure invariance of the scaled Hellinger metric**: for any `σ`-finite measure
`ξ` dominating both finite measures `μ` and `ν`, `hellingerMetric μ ν` equals
`√(2⁻¹ * ∫ x, (√((μ.rnDeriv ξ x).toReal) - √((ν.rnDeriv ξ x).toReal)) ^ 2 ∂ξ)`. -/
theorem hellingerMetric_eq_integral_of_ac {ξ : Measure α} [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    hellingerMetric μ ν =
      √(2⁻¹ * ∫ x, (√((μ.rnDeriv ξ x).toReal) - √((ν.rnDeriv ξ x).toReal)) ^ 2 ∂ξ) := by
  rw [hellingerMetric_def, hellingerSq_eq_integral_of_ac hμ hν]

/-- Dominating-measure integral formula for `2 * hellingerMetric μ ν ^ 2` on finite measures. -/
theorem two_mul_sq_hellingerMetric_eq_integral_of_ac {ξ : Measure α} [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    2 * hellingerMetric μ ν ^ 2 =
      ∫ x, (√((μ.rnDeriv ξ x).toReal) - √((ν.rnDeriv ξ x).toReal)) ^ 2 ∂ξ := by
  rw [two_mul_sq_hellingerMetric, hellingerSq_eq_integral_of_ac hμ hν]

/-- For finite measures `μ` and `ν`, `hellingerMetric μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =]
theorem hellingerMetric_eq_zero_iff : hellingerMetric μ ν = 0 ↔ μ = ν := by
  rw [hellingerMetric_def,
    Real.sqrt_eq_zero (mul_nonneg (by norm_num) (hellingerSq_nonneg μ ν)),
    mul_eq_zero, or_iff_right (by norm_num), hellingerSq_eq_zero_iff]

variable (μ ν) in
/-- For all finite measures `μ` and `ν`,
`ENNReal.ofReal (2 * hellingerMetric μ ν ^ 2) ≤ klDiv μ ν`. -/
theorem ofReal_two_mul_sq_hellingerMetric_le_klDiv :
    ENNReal.ofReal (2 * hellingerMetric μ ν ^ 2) ≤ klDiv μ ν := by
  rw [two_mul_sq_hellingerMetric]; exact ofReal_hellingerSq_le_klDiv μ ν

/-- When `klDiv μ ν ≠ ⊤` for finite measures `μ` and `ν`,
`2 * hellingerMetric μ ν ^ 2 ≤ (klDiv μ ν).toReal`. -/
theorem two_mul_sq_hellingerMetric_le_toReal_klDiv (hfin : klDiv μ ν ≠ ⊤) :
    2 * hellingerMetric μ ν ^ 2 ≤ (klDiv μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_two_mul_sq_hellingerMetric_le_klDiv μ ν)

/-- If `klDiv μ ν ≤ ENNReal.ofReal (ε ^ 2 / 2)` for `0 ≤ ε`, then
`hellingerMetric μ ν ≤ ε / 2`. -/
theorem hellingerMetric_le_half_of_klDiv_le {ε : ℝ} (hε : 0 ≤ ε)
    (hkl : klDiv μ ν ≤ ENNReal.ofReal (ε ^ 2 / 2)) :
    hellingerMetric μ ν ≤ ε / 2 := by
  have hsq2 : 2 * hellingerMetric μ ν ^ 2 ≤ ε ^ 2 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((ofReal_two_mul_sq_hellingerMetric_le_klDiv μ ν).trans hkl)
  have hsq : hellingerMetric μ ν ^ 2 ≤ (ε / 2) ^ 2 := by linarith
  exact le_of_sq_le_sq hsq (by linarith)

end HellingerMetricFinite

section HellingerMetricProbability

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

variable (μ ν) in
/-- For probability measures `μ` and `ν`, `hellingerMetric μ ν ≤ 1`. -/
theorem hellingerMetric_le_one : hellingerMetric μ ν ≤ 1 := by
  calc hellingerMetric μ ν
      = √(2⁻¹ * hellingerSq μ ν) := hellingerMetric_def μ ν
    _ ≤ √1 := Real.sqrt_le_sqrt (by linarith [hellingerSq_le_two μ ν])
    _ = 1 := Real.sqrt_one

end HellingerMetricProbability

/-! ### Three-measure Kullback–Leibler reference-triangle decomposition -/

section ThreeMeasureTriangle

variable {α : Type*} [MeasurableSpace α]

/-- Finiteness of `klDiv ρ₀ ρ₂` along a chain `ρ₀ ≪ ρ₁ ≪ ρ₂` when `llr ρ₀ ρ₁` and `llr ρ₁ ρ₂`
are `ρ₀`-integrable. -/
theorem klDiv_ne_top_of_three_measure {ρ₀ ρ₁ ρ₂ : Measure α}
    [IsFiniteMeasure ρ₀] [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h01 : ρ₀ ≪ ρ₁) (h12 : ρ₁ ≪ ρ₂)
    (hint01 : Integrable (llr ρ₀ ρ₁) ρ₀) (hint012 : Integrable (llr ρ₁ ρ₂) ρ₀) :
    klDiv ρ₀ ρ₂ ≠ ⊤ := by
  have h02 : ρ₀ ≪ ρ₂ := h01.trans h12
  have hchain : llr ρ₀ ρ₁ + llr ρ₁ ρ₂ =ᵐ[ρ₀] llr ρ₀ ρ₂ := TauCeti.llr_add_llr h01 h02
  have hint02 : Integrable (llr ρ₀ ρ₂) ρ₀ := (integrable_congr hchain).1 (hint01.add hint012)
  exact klDiv_ne_top h02 hint02

/-- **Three-measure Kullback–Leibler decomposition**: for finite measures `ρ₀ ≪ ρ₁ ≪ ρ₂` with
`ρ₀ univ = ρ₁ univ`,
`(klDiv ρ₀ ρ₂).toReal = (klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal +
  (∫ x, llr ρ₁ ρ₂ x ∂ρ₀ - ∫ x, llr ρ₁ ρ₂ x ∂ρ₁)`. -/
theorem toReal_klDiv_eq_add_integral_llr_sub {ρ₀ ρ₁ ρ₂ : Measure α}
    [IsFiniteMeasure ρ₀] [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h01 : ρ₀ ≪ ρ₁) (h12 : ρ₁ ≪ ρ₂) (hmass : ρ₀ univ = ρ₁ univ)
    (hint01 : Integrable (llr ρ₀ ρ₁) ρ₀) (hint12 : Integrable (llr ρ₁ ρ₂) ρ₁)
    (hint012 : Integrable (llr ρ₁ ρ₂) ρ₀) :
    (klDiv ρ₀ ρ₂).toReal =
      (klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal +
        (∫ x, llr ρ₁ ρ₂ x ∂ρ₀ - ∫ x, llr ρ₁ ρ₂ x ∂ρ₁) := by
  have h02 : ρ₀ ≪ ρ₂ := h01.trans h12
  have hchain : llr ρ₀ ρ₁ + llr ρ₁ ρ₂ =ᵐ[ρ₀] llr ρ₀ ρ₂ := TauCeti.llr_add_llr h01 h02
  have hint02 : Integrable (llr ρ₀ ρ₂) ρ₀ := (integrable_congr hchain).1 (hint01.add hint012)
  have hmass_real : ρ₀.real univ = ρ₁.real univ := by simp [Measure.real, hmass]
  rw [toReal_klDiv h02 hint02, toReal_klDiv_of_measure_eq h01 hmass, toReal_klDiv h12 hint12,
    ← integral_congr_ae hchain, Pi.add_def, integral_add hint01 hint012, hmass_real]
  ring

/-- Upper bound on `(klDiv ρ₀ ρ₂).toReal` when the three-measure log-likelihood discrepancy
`∫ x, llr ρ₁ ρ₂ x ∂ρ₀ - ∫ x, llr ρ₁ ρ₂ x ∂ρ₁` is at most `R`. -/
theorem toReal_klDiv_le_add_of_integral_llr_sub_le {ρ₀ ρ₁ ρ₂ : Measure α}
    [IsFiniteMeasure ρ₀] [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h01 : ρ₀ ≪ ρ₁) (h12 : ρ₁ ≪ ρ₂) (hmass : ρ₀ univ = ρ₁ univ)
    (hint01 : Integrable (llr ρ₀ ρ₁) ρ₀) (hint12 : Integrable (llr ρ₁ ρ₂) ρ₁)
    (hint012 : Integrable (llr ρ₁ ρ₂) ρ₀) {R : ℝ}
    (hR : ∫ x, llr ρ₁ ρ₂ x ∂ρ₀ - ∫ x, llr ρ₁ ρ₂ x ∂ρ₁ ≤ R) :
    (klDiv ρ₀ ρ₂).toReal ≤ (klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal + R := by
  linarith [toReal_klDiv_eq_add_integral_llr_sub h01 h12 hmass hint01 hint12 hint012]

/-- Extended-nonnegative upper bound on `klDiv ρ₀ ρ₂` when the three-measure log-likelihood
discrepancy `∫ x, llr ρ₁ ρ₂ x ∂ρ₀ - ∫ x, llr ρ₁ ρ₂ x ∂ρ₁` is at most `R`. -/
theorem klDiv_le_ofReal_add_of_integral_llr_sub_le {ρ₀ ρ₁ ρ₂ : Measure α}
    [IsFiniteMeasure ρ₀] [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h01 : ρ₀ ≪ ρ₁) (h12 : ρ₁ ≪ ρ₂) (hmass : ρ₀ univ = ρ₁ univ)
    (hint01 : Integrable (llr ρ₀ ρ₁) ρ₀) (hint12 : Integrable (llr ρ₁ ρ₂) ρ₁)
    (hint012 : Integrable (llr ρ₁ ρ₂) ρ₀) {R : ℝ}
    (hR : ∫ x, llr ρ₁ ρ₂ x ∂ρ₀ - ∫ x, llr ρ₁ ρ₂ x ∂ρ₁ ≤ R) :
    klDiv ρ₀ ρ₂ ≤ ENNReal.ofReal ((klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal + R) := by
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top_of_three_measure h01 h12 hint01 hint012)]
  exact ENNReal.ofReal_le_ofReal
    (toReal_klDiv_le_add_of_integral_llr_sub_le h01 h12 hmass hint01 hint12 hint012 hR)

private lemma ac_withDensity_ofReal_of_ae_pos {ξ : Measure α} {q : α → ℝ}
    (hq : Measurable q) (hq_pos : ∀ᵐ x ∂ξ, 0 < q x) :
    ξ ≪ ξ.withDensity (fun x ↦ ENNReal.ofReal (q x)) :=
  withDensity_absolutelyContinuous' hq.ennreal_ofReal.aemeasurable
    (hq_pos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')

/-- **Density specialization of the three-measure Kullback–Leibler decomposition**: for
probability measures `ρ₀, ρ₁, ρ₂` presented by measurable densities `p₀ ≥ 0`, `p₁ > 0`, `p₂ > 0`
(`ξ`-almost everywhere) with respect to a `σ`-finite measure `ξ`,
`(klDiv ρ₀ ρ₂).toReal = (klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal +
  ∫ x, (p₀ x - p₁ x) * Real.log (p₁ x / p₂ x) ∂ξ`. -/
theorem toReal_klDiv_withDensity_eq_add_integral {ξ : Measure α} [SigmaFinite ξ]
    {ρ₀ ρ₁ ρ₂ : Measure α} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ₁]
    [IsProbabilityMeasure ρ₂] {p₀ p₁ p₂ : α → ℝ}
    (hρ₀ : ρ₀ = ξ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hρ₁ : ρ₁ = ξ.withDensity (fun x ↦ ENNReal.ofReal (p₁ x)))
    (hρ₂ : ρ₂ = ξ.withDensity (fun x ↦ ENNReal.ofReal (p₂ x)))
    (hp₀ : Measurable p₀) (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hp₀_nn : 0 ≤ᵐ[ξ] p₀) (hp₁_pos : ∀ᵐ x ∂ξ, 0 < p₁ x) (hp₂_pos : ∀ᵐ x ∂ξ, 0 < p₂ x)
    (hint01 : Integrable (llr ρ₀ ρ₁) ρ₀) (hint12 : Integrable (llr ρ₁ ρ₂) ρ₁)
    (hint012 : Integrable (fun x ↦ p₀ x * Real.log (p₁ x / p₂ x)) ξ) :
    (klDiv ρ₀ ρ₂).toReal =
      (klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal +
        ∫ x, (p₀ x - p₁ x) * Real.log (p₁ x / p₂ x) ∂ξ := by
  have hξρ₁ : ξ ≪ ρ₁ := hρ₁ ▸ ac_withDensity_ofReal_of_ae_pos hp₁ hp₁_pos
  have hξρ₂ : ξ ≪ ρ₂ := hρ₂ ▸ ac_withDensity_ofReal_of_ae_pos hp₂ hp₂_pos
  have hρ₀ξ : ρ₀ ≪ ξ := hρ₀ ▸ withDensity_absolutelyContinuous ξ _
  have hρ₁ξ : ρ₁ ≪ ξ := hρ₁ ▸ withDensity_absolutelyContinuous ξ _
  have h01 : ρ₀ ≪ ρ₁ := hρ₀ξ.trans hξρ₁
  have h12 : ρ₁ ≪ ρ₂ := hρ₁ξ.trans hξρ₂
  have h_right :
      ρ₁.rnDeriv (ξ.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) =ᵐ[ξ]
        fun x ↦ (ENNReal.ofReal (p₂ x))⁻¹ * ρ₁.rnDeriv ξ x :=
    Measure.rnDeriv_withDensity_right_of_absolutelyContinuous hρ₁ξ
      hp₂.ennreal_ofReal.aemeasurable (hp₂_pos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h_left : ρ₁.rnDeriv ξ =ᵐ[ξ] fun x ↦ ENNReal.ofReal (p₁ x) := by
    rw [hρ₁]; exact Measure.rnDeriv_withDensity ξ hp₁.ennreal_ofReal
  have hllr_ξ : llr ρ₁ ρ₂ =ᵐ[ξ] fun x ↦ Real.log (p₁ x / p₂ x) := by
    filter_upwards [h_right, h_left, hp₁_pos, hp₂_pos] with x hxr hxl hp1 hp2
    rw [llr_def, hρ₂]
    dsimp only
    rw [hxr, hxl, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp2.le, ENNReal.toReal_ofReal hp1.le, inv_mul_eq_div]
  have hllr_ρ₀ : llr ρ₁ ρ₂ =ᵐ[ρ₀] fun x ↦ Real.log (p₁ x / p₂ x) := hρ₀ξ.ae_le hllr_ξ
  have hllr_ρ₁ : llr ρ₁ ρ₂ =ᵐ[ρ₁] fun x ↦ Real.log (p₁ x / p₂ x) := hρ₁ξ.ae_le hllr_ξ
  have hint012_ρ₀ : Integrable (llr ρ₁ ρ₂) ρ₀ := by
    rw [integrable_congr hllr_ρ₀, hρ₀,
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp₀.aemeasurable hp₀_nn]
    simpa only [smul_eq_mul] using hint012
  have hint12_ξ : Integrable (fun x ↦ p₁ x * Real.log (p₁ x / p₂ x)) ξ := by
    have h1 : Integrable (fun x ↦ Real.log (p₁ x / p₂ x)) ρ₁ :=
      (integrable_congr hllr_ρ₁).1 hint12
    rw [hρ₁, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp₁.aemeasurable
      (hp₁_pos.mono fun _ h ↦ h.le)] at h1
    simpa only [smul_eq_mul] using h1
  have hint_eq₀ : ∫ x, llr ρ₁ ρ₂ x ∂ρ₀ = ∫ x, p₀ x * Real.log (p₁ x / p₂ x) ∂ξ := by
    rw [integral_congr_ae hllr_ρ₀, hρ₀,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hp₀.aemeasurable hp₀_nn]
    simp only [smul_eq_mul]
  have hint_eq₁ : ∫ x, llr ρ₁ ρ₂ x ∂ρ₁ = ∫ x, p₁ x * Real.log (p₁ x / p₂ x) ∂ξ := by
    rw [integral_congr_ae hllr_ρ₁, hρ₁,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hp₁.aemeasurable
        (hp₁_pos.mono fun _ h ↦ h.le)]
    simp only [smul_eq_mul]
  have hmass : ρ₀ univ = ρ₁ univ := by simp
  rw [toReal_klDiv_eq_add_integral_llr_sub h01 h12 hmass hint01 hint12 hint012_ρ₀,
    hint_eq₀, hint_eq₁, ← integral_sub hint012 hint12_ξ]
  congr 2; ext x; ring

end ThreeMeasureTriangle

/-! ### Concrete witness on `Fin 3` -/

section Witnesses

private lemma sqrt_rat_sq {x y : ℝ} (hy : 0 ≤ y) (hxy : x = y ^ 2) : √x = y :=
  hxy ▸ Real.sqrt_sq hy

private lemma isProbabilityMeasure_count_withDensity_finThree {p : Fin 3 → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hsum : p 0 + p 1 + p 2 = 1) :
    IsProbabilityMeasure
      ((Measure.count : Measure (Fin 3)).withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    tsum_fintype, Fin.sum_univ_three, ← ENNReal.ofReal_add (hp0 0) (hp0 1),
    ← ENNReal.ofReal_add (add_nonneg (hp0 0) (hp0 1)) (hp0 2), hsum, ENNReal.ofReal_one]

private lemma hellingerMetric_count_withDensity_finThree {p q : Fin 3 → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    [IsFiniteMeasure
      ((Measure.count : Measure (Fin 3)).withDensity (fun x ↦ ENNReal.ofReal (p x)))]
    [IsFiniteMeasure
      ((Measure.count : Measure (Fin 3)).withDensity (fun x ↦ ENNReal.ofReal (q x)))] :
    hellingerMetric
        ((Measure.count : Measure (Fin 3)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
        ((Measure.count : Measure (Fin 3)).withDensity (fun x ↦ ENNReal.ofReal (q x))) =
      √(2⁻¹ * ((√(p 0) - √(q 0)) ^ 2 + (√(p 1) - √(q 1)) ^ 2 + (√(p 2) - √(q 2)) ^ 2)) := by
  rw [hellingerMetric_eq_integral_of_ac (withDensity_absolutelyContinuous _ _)
    (withDensity_absolutelyContinuous _ _)]
  have hp_rn := Measure.rnDeriv_withDensity (Measure.count : Measure (Fin 3))
    Measurable.of_discrete.ennreal_ofReal (f := fun x ↦ ENNReal.ofReal (p x))
  have hq_rn := Measure.rnDeriv_withDensity (Measure.count : Measure (Fin 3))
    Measurable.of_discrete.ennreal_ofReal (f := fun x ↦ ENNReal.ofReal (q x))
  have hae : (fun x : Fin 3 ↦ (√((((Measure.count : Measure (Fin 3)).withDensity
      (fun y ↦ ENNReal.ofReal (p y))).rnDeriv Measure.count x).toReal) -
      √((((Measure.count : Measure (Fin 3)).withDensity
      (fun y ↦ ENNReal.ofReal (q y))).rnDeriv Measure.count x).toReal)) ^ 2) =ᵐ[Measure.count]
      fun x ↦ (√(p x) - √(q x)) ^ 2 := by
    filter_upwards [hp_rn, hq_rn] with x hpx hqx
    rw [hpx, hqx, ENNReal.toReal_ofReal (hp x), ENNReal.toReal_ofReal (hq x)]
  rw [integral_congr_ae hae, integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp [Measure.real]

/-- Concrete witness on `Fin 3` with counting measure `Measure.count` exhibiting probability
densities `p₀, p₁, p₂` presenting probability measures `ρ₀, ρ₁, ρ₂` such that the three-measure
Kullback–Leibler decomposition remainder
`∫ x, (p₀ x - p₁ x) * Real.log (p₁ x / p₂ x) ∂Measure.count` is nonzero (so
`(klDiv ρ₀ ρ₂).toReal ≠ (klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal`) and the scaled Hellinger
metric triangle inequality holds with strict slack
`hellingerMetric ρ₀ ρ₂ < hellingerMetric ρ₀ ρ₁ + hellingerMetric ρ₁ ρ₂`. -/
theorem exists_finThree_klDiv_triangle_remainder_ne_zero :
    ∃ (p₀ p₁ p₂ : Fin 3 → ℝ) (ρ₀ ρ₁ ρ₂ : Measure (Fin 3)),
      ρ₀ = (Measure.count : Measure (Fin 3)).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) ∧
      ρ₁ = (Measure.count : Measure (Fin 3)).withDensity (fun x ↦ ENNReal.ofReal (p₁ x)) ∧
      ρ₂ = (Measure.count : Measure (Fin 3)).withDensity (fun x ↦ ENNReal.ofReal (p₂ x)) ∧
      Measurable p₀ ∧ Measurable p₁ ∧ Measurable p₂ ∧
      (∀ x, 0 ≤ p₀ x) ∧ (∀ x, 0 < p₁ x) ∧ (∀ x, 0 < p₂ x) ∧
      IsProbabilityMeasure ρ₀ ∧ IsProbabilityMeasure ρ₁ ∧ IsProbabilityMeasure ρ₂ ∧
      Integrable (llr ρ₀ ρ₁) ρ₀ ∧ Integrable (llr ρ₁ ρ₂) ρ₁ ∧
      Integrable (fun x ↦ p₀ x * Real.log (p₁ x / p₂ x)) Measure.count ∧
      (∫ x, (p₀ x - p₁ x) * Real.log (p₁ x / p₂ x) ∂Measure.count ≠ 0) ∧
      ((klDiv ρ₀ ρ₂).toReal ≠ (klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal) ∧
      hellingerMetric ρ₀ ρ₂ < hellingerMetric ρ₀ ρ₁ + hellingerMetric ρ₁ ρ₂ := by
  let p₀ : Fin 3 → ℝ := ![400 / 625, 144 / 625, 81 / 625]
  let p₁ : Fin 3 → ℝ := ![49 / 81, 16 / 81, 16 / 81]
  let p₂ : Fin 3 → ℝ := ![16 / 81, 49 / 81, 16 / 81]
  let ξ : Measure (Fin 3) := Measure.count
  let ρ₀ : Measure (Fin 3) := ξ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))
  let ρ₁ : Measure (Fin 3) := ξ.withDensity (fun x ↦ ENNReal.ofReal (p₁ x))
  let ρ₂ : Measure (Fin 3) := ξ.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))
  have hp₀_meas : Measurable p₀ := Measurable.of_discrete
  have hp₁_meas : Measurable p₁ := Measurable.of_discrete
  have hp₂_meas : Measurable p₂ := Measurable.of_discrete
  have hp₀_nn : ∀ x, 0 ≤ p₀ x := fun x ↦ by fin_cases x <;> norm_num [p₀]
  have hp₁_pos : ∀ x, 0 < p₁ x := fun x ↦ by fin_cases x <;> norm_num [p₁]
  have hp₂_pos : ∀ x, 0 < p₂ x := fun x ↦ by fin_cases x <;> norm_num [p₂]
  have hprob₀ : IsProbabilityMeasure ρ₀ :=
    isProbabilityMeasure_count_withDensity_finThree hp₀_nn (by norm_num [p₀])
  have hprob₁ : IsProbabilityMeasure ρ₁ :=
    isProbabilityMeasure_count_withDensity_finThree (fun x ↦ (hp₁_pos x).le) (by norm_num [p₁])
  have hprob₂ : IsProbabilityMeasure ρ₂ :=
    isProbabilityMeasure_count_withDensity_finThree (fun x ↦ (hp₂_pos x).le) (by norm_num [p₂])
  have hint01 : Integrable (llr ρ₀ ρ₁) ρ₀ := Integrable.of_finite
  have hint12 : Integrable (llr ρ₁ ρ₂) ρ₁ := Integrable.of_finite
  have hint012 : Integrable (fun x ↦ p₀ x * Real.log (p₁ x / p₂ x)) ξ := Integrable.of_finite
  have hrem_eq :
      ∫ x, (p₀ x - p₁ x) * Real.log (p₁ x / p₂ x) ∂ξ =
        (37 / 16875 : ℝ) * Real.log (49 / 16) := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    simp only [Measure.real, ξ, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    have hlog2 : Real.log (p₁ 2 / p₂ 2) = 0 := by
      rw [show p₁ 2 / p₂ 2 = 1 by norm_num [p₁, p₂], Real.log_one]
    have hlog1 : Real.log (p₁ 1 / p₂ 1) = -Real.log (p₁ 0 / p₂ 0) := by
      rw [show p₁ 1 / p₂ 1 = (p₁ 0 / p₂ 0)⁻¹ by norm_num [p₁, p₂], Real.log_inv]
    rw [hlog2, hlog1, show p₁ 0 / p₂ 0 = (49 / 16 : ℝ) by norm_num [p₁, p₂]]
    norm_num [p₀, p₁]; ring
  have hrem_ne : ∫ x, (p₀ x - p₁ x) * Real.log (p₁ x / p₂ x) ∂ξ ≠ 0 := by
    rw [hrem_eq]
    exact (mul_pos (by norm_num) (Real.log_pos (by norm_num))).ne'
  have hkl_eq := toReal_klDiv_withDensity_eq_add_integral (ξ := ξ) rfl rfl rfl
    hp₀_meas hp₁_meas hp₂_meas (ae_of_all _ hp₀_nn) (ae_of_all _ hp₁_pos)
    (ae_of_all _ hp₂_pos) hint01 hint12 hint012
  have hkl_ne : (klDiv ρ₀ ρ₂).toReal ≠ (klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal := by
    intro heq
    exact hrem_ne (by linarith)
  have hp₀_sqrt : ∀ x : Fin 3, √(p₀ x) = ![20 / 25, 12 / 25, 9 / 25] x := by
    intro x; fin_cases x <;> exact sqrt_rat_sq (by norm_num) (by norm_num [p₀])
  have hp₁_sqrt : ∀ x : Fin 3, √(p₁ x) = ![7 / 9, 4 / 9, 4 / 9] x := by
    intro x; fin_cases x <;> exact sqrt_rat_sq (by norm_num) (by norm_num [p₁])
  have hp₂_sqrt : ∀ x : Fin 3, √(p₂ x) = ![4 / 9, 7 / 9, 4 / 9] x := by
    intro x; fin_cases x <;> exact sqrt_rat_sq (by norm_num) (by norm_num [p₂])
  have hd01 : hellingerMetric ρ₀ ρ₁ = 1 / 15 := by
    rw [hellingerMetric_count_withDensity_finThree hp₀_nn (fun x ↦ (hp₁_pos x).le),
      hp₀_sqrt 0, hp₀_sqrt 1, hp₀_sqrt 2, hp₁_sqrt 0, hp₁_sqrt 1, hp₁_sqrt 2]
    exact sqrt_rat_sq (by norm_num) (by norm_num)
  have hd12 : hellingerMetric ρ₁ ρ₂ = 1 / 3 := by
    rw [hellingerMetric_count_withDensity_finThree (fun x ↦ (hp₁_pos x).le)
        (fun x ↦ (hp₂_pos x).le),
      hp₁_sqrt 0, hp₁_sqrt 1, hp₁_sqrt 2, hp₂_sqrt 0, hp₂_sqrt 1, hp₂_sqrt 2]
    exact sqrt_rat_sq (by norm_num) (by norm_num)
  have hd02 : hellingerMetric ρ₀ ρ₂ = 1 / 3 := by
    rw [hellingerMetric_count_withDensity_finThree hp₀_nn (fun x ↦ (hp₂_pos x).le),
      hp₀_sqrt 0, hp₀_sqrt 1, hp₀_sqrt 2, hp₂_sqrt 0, hp₂_sqrt 1, hp₂_sqrt 2]
    exact sqrt_rat_sq (by norm_num) (by norm_num)
  have htri_strict : hellingerMetric ρ₀ ρ₂ < hellingerMetric ρ₀ ρ₁ + hellingerMetric ρ₁ ρ₂ := by
    rw [hd02, hd01, hd12]; norm_num
  exact ⟨p₀, p₁, p₂, ρ₀, ρ₁, ρ₂, rfl, rfl, rfl, hp₀_meas, hp₁_meas, hp₂_meas,
    hp₀_nn, hp₁_pos, hp₂_pos, hprob₀, hprob₁, hprob₂, hint01, hint12, hint012,
    hrem_ne, hkl_ne, htri_strict⟩

end Witnesses

end InformationTheory

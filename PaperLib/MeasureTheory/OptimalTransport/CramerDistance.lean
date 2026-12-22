module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Cdf

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Dirac

/-!
# Cramér Distance and Uniform Categorical Grid Projection

This file develops the one-dimensional Cramér distance ($L^2$ distance between cumulative
distribution functions) on `ℝ` and the uniform categorical grid projection operator
$\Pi_{\mathcal{C}}$:

1. **Cramér distance and metric properties**: `MeasureTheory.cramerDistSq`,
   `MeasureTheory.cramerDist`, and `MeasureTheory.cramerEDist`, with `eLpNorm` bridge, measure
   separation (`cramerEDist_eq_zero_iff`, `cramerDist_eq_zero_iff`), triangle inequalities,
   compact-support reductions (`cdf_eq_zero_of_lt_of_compl_Icc_eq_zero`,
   `cdf_eq_one_of_le_of_compl_Icc_eq_zero`, `cramerDistSq_eq_setIntegral_Icc`,
   `cramerDistSq_eq_intervalIntegral`), convex mixture bounds (`cramerEDist_finset_sum_sq_le`,
   `cramerDistSq_finset_sum_le`), affine pushforward scaling (`cramerDist_map_affine`), and
   Cauchy–Schwarz $L^1$-vs-$L^2$ / $W_1$ comparisons (`setIntegral_abs_cdf_sub_le`,
   `lintegral_norm_cdf_sub_le`, `wassersteinEDist_one_le_cramerDist`).
2. **Uniform categorical grid and projection $\Pi_{\mathcal{C}}$**: `MeasureTheory.gridSpacing`,
   `MeasureTheory.gridNode`, `MeasureTheory.gridProjPointWeight`, `MeasureTheory.gridProjWeights`,
   and `MeasureTheory.gridProjMeasure` (built on `MeasureTheory.finiteProbMeasure`), with exact
   piecewise-linear hat evaluation, probability-measure preservation, exact interval-average CDF
   representation (`cdf_gridProjMeasure_eq_intervalIntegral`), the Cramér Pythagorean theorem
   (`cramerDistSq_gridProjMeasure_add_eq`), best-approximation optimality, $1$-Lipschitzness
   (`cramerEDist_gridProjMeasure_le`, `cramerDist_gridProjMeasure_le`), the sharp $h / 4$ bound
   (`cramerDistSq_gridProjMeasure_le`), and idempotency (`gridProjMeasure_eq_self`,
   `gridProjMeasure_idem`).
3. **Non-vacuity and sharpness witnesses on `ℝ`**: `cramerDist_dirac_zero_one`,
   `cramerDistSq_dirac_half_gridProjMeasure`, and `cramerDistSq_dirac_two_gridProjMeasure`.

## References

* Xian Yu, Minheng Xiao, Lei Ying, *On the Approximation and Convergence of Distributional
  Policy Gradient Algorithms for Risk-Sensitive Reinforcement Learning*, arXiv:2405.14749 (2024)
  (source licensed under CC BY 4.0).
-/

namespace MeasureTheory

public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Cramér distance and metric properties -/

section CramerMetric

/-- Squared Cramér ($L^2$-CDF) distance between two measures on `ℝ`. -/
def cramerDistSq (μ ν : Measure ℝ) : ℝ := ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2

/-- Definitional equation for `MeasureTheory.cramerDistSq`. -/
theorem cramerDistSq_def (μ ν : Measure ℝ) :
    cramerDistSq μ ν = ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2 := by rfl

/-- Real-valued Cramér ($L^2$-CDF) distance between two measures on `ℝ`. -/
def cramerDist (μ ν : Measure ℝ) : ℝ := Real.sqrt (cramerDistSq μ ν)

/-- Definitional equation for `MeasureTheory.cramerDist`. -/
theorem cramerDist_def (μ ν : Measure ℝ) : cramerDist μ ν = Real.sqrt (cramerDistSq μ ν) := by rfl

/-- Extended Cramér ($L^2$-CDF) distance between two measures on `ℝ`, valued in `ℝ≥0∞`. -/
def cramerEDist (μ ν : Measure ℝ) : ℝ≥0∞ :=
  (∫⁻ x : ℝ, ENNReal.ofReal ((cdf μ x - cdf ν x) ^ 2)) ^ (1 / 2 : ℝ)

/-- Definitional equation for `MeasureTheory.cramerEDist`. -/
theorem cramerEDist_def (μ ν : Measure ℝ) :
    cramerEDist μ ν = (∫⁻ x : ℝ, ENNReal.ofReal ((cdf μ x - cdf ν x) ^ 2)) ^ (1 / 2 : ℝ) := by
  rfl

private lemma measurable_cdf_sub (μ ν : Measure ℝ) :
    Measurable (fun x : ℝ ↦ cdf μ x - cdf ν x) :=
  (monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable

private lemma enorm_sq_eq_ofReal_sq (r : ℝ) : ‖r‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg r) 2, sq_abs]

/-- Nonnegativity of `MeasureTheory.cramerDistSq`. -/
theorem cramerDistSq_nonneg (μ ν : Measure ℝ) : 0 ≤ cramerDistSq μ ν :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `MeasureTheory.cramerDist`. -/
theorem cramerDist_nonneg (μ ν : Measure ℝ) : 0 ≤ cramerDist μ ν := Real.sqrt_nonneg _

/-- Zero self-distance for `MeasureTheory.cramerDistSq`. -/
@[simp] theorem cramerDistSq_self (μ : Measure ℝ) : cramerDistSq μ μ = 0 := by
  simp [cramerDistSq_def]

/-- Zero self-distance for `MeasureTheory.cramerDist`. -/
@[simp] theorem cramerDist_self (μ : Measure ℝ) : cramerDist μ μ = 0 := by simp [cramerDist_def]

/-- Zero self-distance for `MeasureTheory.cramerEDist`. -/
@[simp] theorem cramerEDist_self (μ : Measure ℝ) : cramerEDist μ μ = 0 := by
  simp [cramerEDist_def]

/-- Symmetry of `MeasureTheory.cramerDistSq`. -/
theorem cramerDistSq_comm (μ ν : Measure ℝ) : cramerDistSq μ ν = cramerDistSq ν μ := by
  simp only [cramerDistSq_def]; congr 1 with x; ring

/-- Symmetry of `MeasureTheory.cramerDist`. -/
theorem cramerDist_comm (μ ν : Measure ℝ) : cramerDist μ ν = cramerDist ν μ := by
  rw [cramerDist_def, cramerDist_def, cramerDistSq_comm]

/-- Symmetry of `MeasureTheory.cramerEDist`. -/
theorem cramerEDist_comm (μ ν : Measure ℝ) : cramerEDist μ ν = cramerEDist ν μ := by
  simp only [cramerEDist_def]; congr 2 with x; ring_nf

/-- Identifies `MeasureTheory.cramerEDist μ ν` with the `L²` seminorm of `cdf μ - cdf ν`. -/
theorem cramerEDist_eq_eLpNorm (μ ν : Measure ℝ) :
    cramerEDist μ ν = eLpNorm (fun x : ℝ ↦ cdf μ x - cdf ν x) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ cdf μ x - cdf ν x) volume :=
    (measurable_cdf_sub μ ν).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, enorm_sq_eq_ofReal_sq, cramerEDist_def]

/-- Finiteness of `MeasureTheory.cramerEDist μ ν` is equivalent to Lebesgue integrability of
`(cdf μ - cdf ν) ^ 2`. -/
theorem cramerEDist_ne_top_iff_integrable (μ ν : Measure ℝ) :
    cramerEDist μ ν ≠ ⊤ ↔ Integrable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2) := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ cdf μ x - cdf ν x) volume :=
    (measurable_cdf_sub μ ν).aestronglyMeasurable
  rw [cramerEDist_eq_eLpNorm, ← memLp_two_iff_integrable_sq hm, memLp_iff,
    inhmgELpNorm_eq_eLpNorm (by norm_num), lt_top_iff_ne_top]

/-- Bridge from `MeasureTheory.cramerDist` to `MeasureTheory.cramerEDist` under integrability. -/
theorem cramerEDist_eq_ofReal_cramerDist {μ ν : Measure ℝ}
    (hint : Integrable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2)) :
    cramerEDist μ ν = ENNReal.ofReal (cramerDist μ ν) := by
  rw [cramerEDist_def, cramerDist_def, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (cramerDistSq_nonneg μ ν) (by positivity), cramerDistSq_def,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]

/-- Real-valued Cramér distance as `.toReal` of `cramerEDist` under integrability. -/
theorem cramerDist_eq_toReal_cramerEDist {μ ν : Measure ℝ}
    (hint : Integrable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2)) :
    cramerDist μ ν = (cramerEDist μ ν).toReal := by
  rw [cramerEDist_eq_ofReal_cramerDist hint, ENNReal.toReal_ofReal (cramerDist_nonneg μ ν)]

/-- Separation of probability measures by `MeasureTheory.cramerEDist` via right-continuity of
`ProbabilityTheory.cdf`. -/
theorem cramerEDist_eq_zero_iff (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : cramerEDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ cramerEDist_self μ⟩
  have hint0 : ∫⁻ x : ℝ, ENNReal.ofReal ((cdf μ x - cdf ν x) ^ 2) = 0 :=
    (ENNReal.rpow_eq_zero_iff.1 (cramerEDist_def μ ν ▸ h0)).elim (fun h ↦ h.1) fun h ↦
      absurd h.2 (by norm_num)
  have hae : ∀ᵐ x ∂volume, cdf μ x = cdf ν x :=
    ((lintegral_eq_zero_iff' ((measurable_cdf_sub μ ν).pow_const 2).ennreal_ofReal.aemeasurable).1
      hint0).mono fun x hx ↦ sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by simpa using hx)
        (sq_nonneg _)))
  refine Measure.eq_of_cdf μ ν (StieltjesFunction.ext fun x₀ ↦ by_contra fun hne ↦ ?_)
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ cdf μ x - cdf ν x) (Ici x₀) x₀ :=
    ((cdf μ).right_continuous x₀).sub ((cdf ν).right_continuous x₀)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (hcont.eventually_ne (sub_ne_zero.2 hne))
  have hsub : Ico x₀ (x₀ + ε) ⊆ {x : ℝ | cdf μ x - cdf ν x ≠ 0} := fun x hx ↦
    hball ⟨Metric.mem_ball.2 (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]; linarith [hx.2]), hx.1⟩
  have hnull : volume (Ico x₀ (x₀ + ε)) = 0 :=
    measure_mono_null hsub (ae_iff.1 (hae.mono fun _ h ↦ sub_eq_zero.2 h))
  rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hnull
  exact hε.not_ge hnull

/-- Separation of probability measures by `MeasureTheory.cramerDist` under $L^2$ integrability. -/
theorem cramerDist_eq_zero_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hint : Integrable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2)) :
    cramerDist μ ν = 0 ↔ μ = ν := by
  rw [cramerDist_eq_toReal_cramerEDist hint, ENNReal.toReal_eq_zero_iff,
    or_iff_left ((cramerEDist_ne_top_iff_integrable μ ν).2 hint), cramerEDist_eq_zero_iff]

/-- Triangle inequality for `MeasureTheory.cramerEDist`. -/
theorem cramerEDist_triangle (μ ν ρ : Measure ℝ) :
    cramerEDist μ ρ ≤ cramerEDist μ ν + cramerEDist ν ρ := by
  rw [cramerEDist_eq_eLpNorm, cramerEDist_eq_eLpNorm, cramerEDist_eq_eLpNorm]
  have hsum : (fun x : ℝ ↦ cdf μ x - cdf ρ x) =
      (fun x ↦ cdf μ x - cdf ν x) + (fun x ↦ cdf ν x - cdf ρ x) := by ext x; simp
  rw [hsum]; exact eLpNorm_add_le (by norm_num)

/-- Triangle inequality for `MeasureTheory.cramerDist` under $L^2$ integrability. -/
theorem cramerDist_triangle {μ ν ρ : Measure ℝ}
    (hμν : Integrable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2))
    (hνρ : Integrable (fun x : ℝ ↦ (cdf ν x - cdf ρ x) ^ 2)) :
    cramerDist μ ρ ≤ cramerDist μ ν + cramerDist ν ρ := by
  have h1 := (cramerEDist_ne_top_iff_integrable μ ν).2 hμν
  have h2 := (cramerEDist_ne_top_iff_integrable ν ρ).2 hνρ
  have htri := cramerEDist_triangle μ ν ρ
  have hμρ := (cramerEDist_ne_top_iff_integrable μ ρ).1
    (htri.trans_lt (ENNReal.add_lt_top.2 ⟨h1.lt_top, h2.lt_top⟩)).ne
  rw [cramerEDist_eq_ofReal_cramerDist hμρ, cramerEDist_eq_ofReal_cramerDist hμν,
    cramerEDist_eq_ofReal_cramerDist hνρ,
    ← ENNReal.ofReal_add (cramerDist_nonneg μ ν) (cramerDist_nonneg ν ρ)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (cramerDist_nonneg μ ν) (cramerDist_nonneg ν ρ))).1 htri

end CramerMetric

/-! ### 2. Compact support, convex combinations, affine scaling, and Wasserstein-1 comparison -/

section SupportAndBounds

/-- A probability measure assigning zero mass to `(Icc a b)ᶜ` forces `a ≤ b`. -/
theorem le_of_measure_compl_Icc_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) : a ≤ b :=
  by_contra fun hab ↦ by simp [Icc_eq_empty hab] at hμ

/-- A probability measure supported on `Icc a b` has zero `cdf` strictly below `a`. -/
theorem cdf_eq_zero_of_lt_of_compl_Icc_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b x : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hx : x < a) : cdf μ x = 0 :=
  Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ
    (measure_mono_null (t := (Icc a b)ᶜ) (fun _ hy hyc ↦ (not_le_of_gt hy) hyc.1) hμ) hx

/-- A probability measure supported on `Icc a b` has `cdf` equal to `1` from `b` onward. -/
theorem cdf_eq_one_of_le_of_compl_Icc_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b x : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) (hx : b ≤ x) : cdf μ x = 1 :=
  Measure.cdf_eq_one_of_ae_le μ ((ae_iff.2 hμ).mono fun _ hy ↦ hy.2.trans hx)

private lemma cdf_sub_eq_zero_of_notMem_Icc {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b x : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0)
    (hx : x ∉ Icc a b) : cdf μ x - cdf ν x = 0 := by
  rcases not_and_or.1 hx with hxa | hbx
  · rw [cdf_eq_zero_of_lt_of_compl_Icc_eq_zero hμ (not_le.1 hxa),
      cdf_eq_zero_of_lt_of_compl_Icc_eq_zero hν (not_le.1 hxa), sub_self]
  · rw [cdf_eq_one_of_le_of_compl_Icc_eq_zero hμ (not_le.1 hbx).le,
      cdf_eq_one_of_le_of_compl_Icc_eq_zero hν (not_le.1 hbx).le, sub_self]

private lemma abs_cdf_sub_le_one (μ ν : Measure ℝ) (x : ℝ) : |cdf μ x - cdf ν x| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [cdf_nonneg μ x, cdf_le_one μ x, cdf_nonneg ν x, cdf_le_one ν x]

private lemma integrableOn_cdf_sub_sq_Icc (μ ν : Measure ℝ) (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2) (Icc a b) volume :=
  (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
    ((measurable_cdf_sub μ ν).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [abs_cdf_sub_le_one μ ν x, abs_nonneg (cdf μ x - cdf ν x),
        sq_abs (cdf μ x - cdf ν x)])

/-- Integrability of `(cdf μ - cdf ν) ^ 2` when both probability measures are supported on
`Icc a b`. -/
theorem integrable_cdf_sub_sq_of_compl_Icc_eq_zero {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    Integrable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2) := by
  have hind : (Icc a b).indicator (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2) =
      fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2 := by
    ext x; by_cases hx : x ∈ Icc a b <;> simp [hx, cdf_sub_eq_zero_of_notMem_Icc hμ hν]
  rw [← hind]
  exact (integrableOn_cdf_sub_sq_Icc μ ν a b).integrable_indicator measurableSet_Icc

/-- Reduction of `MeasureTheory.cramerDistSq` to a set integral over `Icc a b` for measures
supported on `Icc a b`. -/
theorem cramerDistSq_eq_setIntegral_Icc {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    cramerDistSq μ ν = ∫ x in Icc a b, (cdf μ x - cdf ν x) ^ 2 :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [cdf_sub_eq_zero_of_notMem_Icc hμ hν hx, zero_pow two_ne_zero]).symm

/-- Reduction of `MeasureTheory.cramerDistSq` to an interval integral over `a..b` for measures
supported on `Icc a b`. -/
theorem cramerDistSq_eq_intervalIntegral {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    cramerDistSq μ ν = ∫ x in a..b, (cdf μ x - cdf ν x) ^ 2 := by
  rw [cramerDistSq_eq_setIntegral_Icc hμ hν, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_measure_compl_Icc_eq_zero hμ)]

/-- Separation of probability measures supported on `Icc a b` by `MeasureTheory.cramerDist`. -/
theorem cramerDist_eq_zero_iff_of_compl_Icc_eq_zero {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    cramerDist μ ν = 0 ↔ μ = ν :=
  cramerDist_eq_zero_iff (integrable_cdf_sub_sq_of_compl_Icc_eq_zero hμ hν)

/-- Triangle inequality for `MeasureTheory.cramerDist` for measures supported on `Icc a b`. -/
theorem cramerDist_triangle_of_compl_Icc_eq_zero {μ ν ρ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) (hρ : ρ (Icc a b)ᶜ = 0) :
    cramerDist μ ρ ≤ cramerDist μ ν + cramerDist ν ρ :=
  cramerDist_triangle (integrable_cdf_sub_sq_of_compl_Icc_eq_zero hμ hν)
    (integrable_cdf_sub_sq_of_compl_Icc_eq_zero hν hρ)

/-- A finite convex combination `∑ i, ENNReal.ofReal (w i) • μ i` of probability measures with a
weight vector `IsWeightVec w` is a probability measure. -/
theorem isProbabilityMeasure_finset_sum_smul {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : IsWeightVec w) (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (∑ i, ENNReal.ofReal (w i) • μ i) :=
  ⟨by simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i), hw.sum_eq_one, ENNReal.ofReal_one]⟩

/-- Linearity of `ProbabilityTheory.cdf` on finite convex combinations of probability measures. -/
theorem cdf_finset_sum_smul {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsWeightVec w)
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (x : ℝ) :
    cdf (∑ i, ENNReal.ofReal (w i) • μ i) x = ∑ i, w i * cdf (μ i) x := by
  have := isProbabilityMeasure_finset_sum_smul hw μ
  rw [cdf_eq_real, measureReal_def, sum_apply, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw.nonneg i),
        ← measureReal_def, ← cdf_eq_real]
  · intro i _; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- Joint convexity of `cramerEDist ^ 2` on finite convex combinations of probability measures. -/
theorem cramerEDist_finset_sum_sq_le {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsWeightVec w)
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    cramerEDist (∑ i, ENNReal.ofReal (w i) • μ i) (∑ i, ENNReal.ofReal (w i) • ν i) ^ (2 : ℝ) ≤
      ∑ i, ENNReal.ofReal (w i) * cramerEDist (μ i) (ν i) ^ (2 : ℝ) := by
  have hsq : ∀ x : ℝ,
      (cdf (∑ i, ENNReal.ofReal (w i) • μ i) x -
        cdf (∑ i, ENNReal.ofReal (w i) • ν i) x) ^ 2 ≤
        ∑ i, w i * (cdf (μ i) x - cdf (ν i) x) ^ 2 := fun x ↦ by
    rw [cdf_finset_sum_smul hw μ x, cdf_finset_sum_smul hw ν x, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * (cdf (μ i) x - cdf (ν i) x))
    have h1 : ∑ i, Real.sqrt (w i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw.nonneg _)]; exact hw.sum_eq_one
    have h2 : ∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * (cdf (μ i) x - cdf (ν i) x)) =
        ∑ i, w i * (cdf (μ i) x - cdf (ν i) x) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw.nonneg i)]
    have h3 : ∑ i, (Real.sqrt (w i) * (cdf (μ i) x - cdf (ν i) x)) ^ 2 =
        ∑ i, w i * (cdf (μ i) x - cdf (ν i) x) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hw.nonneg i)]
    rwa [h2, h1, one_mul, h3] at hcs
  have hrpow : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
  simp only [cramerEDist_def, hrpow]
  calc
    ∫⁻ x : ℝ, ENNReal.ofReal ((cdf (∑ i, ENNReal.ofReal (w i) • μ i) x -
          cdf (∑ i, ENNReal.ofReal (w i) • ν i) x) ^ 2)
      ≤ ∫⁻ x : ℝ, ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal ((cdf (μ i) x - cdf (ν i) x) ^ 2) :=
        lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (hsq x)).trans_eq <| by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hw.nonneg i) (sq_nonneg _))]
          exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hw.nonneg i)
    _ = ∑ i, ENNReal.ofReal (w i) *
          ∫⁻ x : ℝ, ENNReal.ofReal ((cdf (μ i) x - cdf (ν i) x) ^ 2) := by
        rw [lintegral_finsetSum Finset.univ fun i _ ↦
          ((measurable_cdf_sub (μ i) (ν i)).pow_const 2).ennreal_ofReal.const_mul _]
        exact Finset.sum_congr rfl fun i _ ↦
          lintegral_const_mul _ ((measurable_cdf_sub (μ i) (ν i)).pow_const 2).ennreal_ofReal

/-- Joint convexity of `MeasureTheory.cramerDistSq` on finite convex combinations of probability
measures. -/
theorem cramerDistSq_finset_sum_le {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsWeightVec w)
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun x : ℝ ↦ (cdf (μ i) x - cdf (ν i) x) ^ 2)) :
    cramerDistSq (∑ i, ENNReal.ofReal (w i) • μ i) (∑ i, ENNReal.ofReal (w i) • ν i) ≤
      ∑ i, w i * cramerDistSq (μ i) (ν i) := by
  have he := cramerEDist_finset_sum_sq_le hw μ ν
  have hterm : ∀ i, ENNReal.ofReal (w i) * cramerEDist (μ i) (ν i) ^ (2 : ℝ) ≠ ⊤ := fun i ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      ((cramerEDist_ne_top_iff_integrable (μ i) (ν i)).2 (hint i))).ne
  have hne : ∑ i, ENNReal.ofReal (w i) * cramerEDist (μ i) (ν i) ^ (2 : ℝ) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ ↦ (hterm i).lt_top).ne
  have hlhs_int : Integrable (fun x : ℝ ↦
      (cdf (∑ i, ENNReal.ofReal (w i) • μ i) x -
        cdf (∑ i, ENNReal.ofReal (w i) • ν i) x) ^ 2) :=
    (cramerEDist_ne_top_iff_integrable _ _).1 fun htop ↦
      (he.trans_lt hne.lt_top).ne (by rw [htop, ENNReal.top_rpow_of_pos (by positivity)])
  have hsq_eq : ∀ (α β : Measure ℝ), Integrable (fun x : ℝ ↦ (cdf α x - cdf β x) ^ 2) →
      (cramerEDist α β ^ (2 : ℝ)).toReal = cramerDistSq α β := fun α β h ↦ by
    rw [cramerEDist_eq_ofReal_cramerDist h, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (cramerDist_nonneg α β) 2, ENNReal.toReal_ofReal (sq_nonneg _),
      cramerDist_def, Real.sq_sqrt (cramerDistSq_nonneg α β)]
  have htoReal := ENNReal.toReal_mono hne he
  rw [hsq_eq _ _ hlhs_int, ENNReal.toReal_sum fun i _ ↦ hterm i] at htoReal
  exact htoReal.trans_eq <| Finset.sum_congr rfl fun i _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw.nonneg i), hsq_eq (μ i) (ν i) (hint i)]

/-- CDF of a strictly positively scaled affine pushforward `z ↦ c + γ * z`. -/
theorem cdf_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x : ℝ) : cdf (μ.map fun z : ℝ ↦ c + γ * z) x = cdf μ ((x - c) / γ) := by
  rw [Measure.cdf_map μ _ (by fun_prop : Continuous _).aemeasurable x]
  have hpre : (fun z : ℝ ↦ c + γ * z) ⁻¹' Iic x = Iic ((x - c) / γ) := by
    ext z; simp only [mem_preimage, mem_Iic, le_div_iff₀ hγ]; constructor <;> intro h <;> linarith
  rw [hpre, ← cdf_eq_real]

/-- Affine scaling identity for `MeasureTheory.cramerDistSq` under `z ↦ c + γ * z` (`0 ≤ γ`). -/
theorem cramerDistSq_map_affine (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    cramerDistSq (μ.map fun z : ℝ ↦ c + γ * z) (ν.map fun z : ℝ ↦ c + γ * z) =
      γ * cramerDistSq μ ν := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp [Measure.map_const]
  · simp only [cramerDistSq_def, cdf_map_affine _ c hγ_pos]
    let g : ℝ → ℝ := fun u ↦ (cdf μ u - cdf ν u) ^ 2
    change ∫ x : ℝ, g ((x - c) / γ) = γ * ∫ u : ℝ, g u
    rw [integral_sub_right_eq_self (fun y ↦ g (y / γ)) c, Measure.integral_comp_div g γ,
      smul_eq_mul, abs_of_pos hγ_pos]

/-- Affine scaling identity for `MeasureTheory.cramerDist` under `z ↦ c + γ * z` (`0 ≤ γ`). -/
theorem cramerDist_map_affine (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    cramerDist (μ.map fun z : ℝ ↦ c + γ * z) (ν.map fun z : ℝ ↦ c + γ * z) =
      Real.sqrt γ * cramerDist μ ν := by
  rw [cramerDist_def, cramerDistSq_map_affine μ ν c hγ, Real.sqrt_mul hγ, cramerDist_def]

/-- Affine scaling identity for `MeasureTheory.cramerEDist` under `z ↦ c + γ * z` (`0 ≤ γ`). -/
theorem cramerEDist_map_affine (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    cramerEDist (μ.map fun z : ℝ ↦ c + γ * z) (ν.map fun z : ℝ ↦ c + γ * z) =
      ENNReal.ofReal (Real.sqrt γ) * cramerEDist μ ν := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp [Measure.map_const]
  · simp only [cramerEDist_def, cdf_map_affine _ c hγ_pos]
    let e₂ : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ γ⁻¹ (inv_ne_zero hγ_pos.ne')).toMeasurableEquiv
    have hmap₂ : (volume : Measure ℝ).map e₂ = ENNReal.ofReal γ • (volume : Measure ℝ) := by
      have h := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hγ_pos.ne')
      have heq : (e₂ : ℝ → ℝ) = fun x : ℝ ↦ γ⁻¹ • x := funext fun x ↦ by simp [e₂]
      rw [heq]; simpa only [Module.finrank_self, pow_one, inv_inv, abs_of_pos hγ_pos] using h
    let f : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((cdf μ u - cdf ν u) ^ 2)
    have hlin : ∫⁻ x : ℝ, f ((x - c) / γ) = ENNReal.ofReal γ * ∫⁻ u : ℝ, f u := calc
      ∫⁻ x : ℝ, f ((x - c) / γ)
          = ∫⁻ y : ℝ, f (y / γ) := by
            simpa [sub_eq_add_neg] using lintegral_add_right_eq_self (fun y ↦ f (y / γ)) (-c)
      _ = ∫⁻ y : ℝ, f (e₂ y) := lintegral_congr fun y ↦ by simp [e₂, div_eq_inv_mul]
      _ = ∫⁻ u : ℝ, f u ∂((volume : Measure ℝ).map e₂) := (lintegral_map_equiv f e₂).symm
      _ = ENNReal.ofReal γ * ∫⁻ u : ℝ, f u := by rw [hmap₂, lintegral_smul_measure, smul_eq_mul]
    rw [hlin, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hγ_pos.le (by positivity)]

/-- Cauchy–Schwarz $L^1$-vs-$L^2$ CDF bound on `Icc a b` for probability measures supported on
`Icc a b`. -/
theorem setIntegral_abs_cdf_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    ∫ x in Icc a b, |cdf μ x - cdf ν x| ≤ Real.sqrt (b - a) * cramerDist μ ν := by
  have hab := le_of_measure_compl_Icc_eq_zero hμ
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hsq : IntervalIntegrable (fun x : ℝ ↦ |cdf μ x - cdf ν x| ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    simpa only [sq_abs] using (integrableOn_cdf_sub_sq_Icc μ ν a b).mono_set Ioc_subset_Icc_self
  simpa only [sq_abs, ← cramerDistSq_eq_intervalIntegral hμ hν, ← cramerDist_def] using
    TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab hsq

/-- Extended $L^1$-vs-$L^2$ CDF bound on `ℝ` for probability measures supported on `Icc a b`. -/
theorem lintegral_norm_cdf_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    ∫⁻ x : ℝ, ‖cdf μ x - cdf ν x‖ₑ ≤ ENNReal.ofReal (Real.sqrt (b - a) * cramerDist μ ν) := by
  have hind : (Icc a b).indicator (fun x : ℝ ↦ cdf μ x - cdf ν x) =
      fun x : ℝ ↦ cdf μ x - cdf ν x := by
    ext x; by_cases hx : x ∈ Icc a b <;> simp [hx, cdf_sub_eq_zero_of_notMem_Icc hμ hν]
  have hintOn : IntegrableOn (fun x : ℝ ↦ cdf μ x - cdf ν x) (Icc a b) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (measurable_cdf_sub μ ν).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_cdf_sub_le_one μ ν x)
  have hint : Integrable (fun x : ℝ ↦ cdf μ x - cdf ν x) := by
    rw [← hind]; exact hintOn.integrable_indicator measurableSet_Icc
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
  refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (setIntegral_abs_cdf_sub_le hμ hν))
  simp only [Real.norm_eq_abs]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [cdf_sub_eq_zero_of_notMem_Icc hμ hν hx, abs_zero]).symm

/-- Upper bound on $1$-Wasserstein distance `TauCeti.wassersteinEDist 1 μ ν` by
`MeasureTheory.cramerDist μ ν` for probability measures supported on `Icc a b`. -/
theorem wassersteinEDist_one_le_cramerDist {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (Real.sqrt (b - a) * cramerDist μ ν) := by
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν]
  exact lintegral_norm_cdf_sub_le hμ hν

end SupportAndBounds

/-! ### 3. Uniform categorical grid and Cramér projection -/

section GridDefinitions

/-- Spacing `h = (zMax - zMin) / (N - 1)` between consecutive nodes of an `N`-atom uniform
categorical grid over `[zMin, zMax]`. -/
def gridSpacing (zMin zMax : ℝ) (N : ℕ) : ℝ := (zMax - zMin) / (N - 1 : ℝ)

/-- Definitional equation for `MeasureTheory.gridSpacing`. -/
theorem gridSpacing_def (zMin zMax : ℝ) (N : ℕ) :
    gridSpacing zMin zMax N = (zMax - zMin) / (N - 1 : ℝ) := by rfl

/-- Positivity of `MeasureTheory.gridSpacing` for `2 ≤ N` and `zMin < zMax`. -/
theorem gridSpacing_pos {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax) :
    0 < gridSpacing zMin zMax N := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos (sub_pos.2 hz) (by linarith)

/-- The `i`-th node `zMin + i * gridSpacing zMin zMax N` of an `N`-atom uniform grid on
`[zMin, zMax]`. -/
def gridNode (zMin zMax : ℝ) (N : ℕ) (i : Fin N) : ℝ := zMin + (i : ℝ) * gridSpacing zMin zMax N

/-- Definitional equation for `MeasureTheory.gridNode`. -/
theorem gridNode_def (zMin zMax : ℝ) (N : ℕ) :
    gridNode zMin zMax N = fun i : Fin N ↦ zMin + (i : ℝ) * gridSpacing zMin zMax N := by rfl

/-- Pointwise evaluation of `MeasureTheory.gridNode`. -/
@[simp, grind =] theorem gridNode_apply (zMin zMax : ℝ) (N : ℕ) (i : Fin N) :
    gridNode zMin zMax N i = zMin + (i : ℝ) * gridSpacing zMin zMax N := by rfl

/-- First node of a nonempty uniform grid equals `zMin`. -/
theorem gridNode_zero (zMin zMax : ℝ) {N : ℕ} (hN : 0 < N) :
    gridNode zMin zMax N ⟨0, hN⟩ = zMin := by simp

/-- Last node of a uniform grid with `2 ≤ N` equals `zMax`. -/
theorem gridNode_last (zMin zMax : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    gridNode zMin zMax N ⟨N - 1, by omega⟩ = zMax := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [gridNode_apply, gridSpacing_def, Fin.val_mk, Nat.cast_sub (by omega), Nat.cast_one,
    mul_div_cancel₀ _ (by linarith)]
  ring

/-- Successive node step `gridNode ... (k + 1) = gridNode ... k + gridSpacing ...`. -/
theorem gridNode_succ (zMin zMax : ℝ) {N k : ℕ} (hk : k + 1 < N) :
    gridNode zMin zMax N ⟨k + 1, hk⟩ =
      gridNode zMin zMax N ⟨k, by omega⟩ + gridSpacing zMin zMax N := by
  simp only [gridNode_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Strict monotonicity of `MeasureTheory.gridNode` for `2 ≤ N` and `zMin < zMax`. -/
theorem strictMono_gridNode {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax) :
    StrictMono (gridNode zMin zMax N) := fun i j hij ↦ by
  simpa [gridNode_apply] using
    mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij : (i.val : ℝ) < (j.val : ℝ)) (gridSpacing_pos hN hz)

/-- Every node of a uniform grid with `2 ≤ N` and `zMin ≤ zMax` lies in `Icc zMin zMax`. -/
theorem gridNode_mem_Icc {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin ≤ zMax) (i : Fin N) :
    gridNode zMin zMax N i ∈ Icc zMin zMax := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsp : 0 ≤ gridSpacing zMin zMax N := div_nonneg (sub_nonneg.2 hz) (by linarith)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hsp), ?_⟩
  calc
    gridNode zMin zMax N i = zMin + (i.val : ℝ) * gridSpacing zMin zMax N := gridNode_apply ..
    _ ≤ zMin + ((N - 1 : ℕ) : ℝ) * gridSpacing zMin zMax N := by
          gcongr; exact Nat.le_sub_one_of_lt i.isLt
    _ = zMax := gridNode_last zMin zMax hN

/-- Piecewise-linear hat weight assigning to a sample `y : ℝ` its barycentric weight at grid
node `i : Fin N`, clamped to `1` at `i = 0` for `y ≤ zMin` and at `i = N - 1` for `zMax ≤ y`. -/
def gridProjPointWeight (zMin zMax : ℝ) (N : ℕ) (y : ℝ) (i : Fin N) : ℝ :=
  if N ≤ 1 then 1
  else
    let h := gridSpacing zMin zMax N; let z := gridNode zMin zMax N i
    if i.val = 0 then min 1 (max (1 - (y - z) / h) 0)
    else if i.val + 1 = N then min 1 (max (1 - (z - y) / h) 0)
    else max (1 - |y - z| / h) 0

/-- Definitional equation for `MeasureTheory.gridProjPointWeight`. -/
theorem gridProjPointWeight_def (zMin zMax : ℝ) (N : ℕ) (y : ℝ) :
    gridProjPointWeight zMin zMax N y = fun i : Fin N ↦
      if N ≤ 1 then 1
      else
        let h := gridSpacing zMin zMax N; let z := gridNode zMin zMax N i
        if i.val = 0 then min 1 (max (1 - (y - z) / h) 0)
        else if i.val + 1 = N then min 1 (max (1 - (z - y) / h) 0)
        else max (1 - |y - z| / h) 0 := by rfl

/-- Pointwise evaluation of `MeasureTheory.gridProjPointWeight`. -/
@[simp, grind =] theorem gridProjPointWeight_apply (zMin zMax : ℝ) (N : ℕ) (y : ℝ) (i : Fin N) :
    gridProjPointWeight zMin zMax N y i =
      if N ≤ 1 then 1
      else
        let h := gridSpacing zMin zMax N; let z := gridNode zMin zMax N i
        if i.val = 0 then min 1 (max (1 - (y - z) / h) 0)
        else if i.val + 1 = N then min 1 (max (1 - (z - y) / h) 0)
        else max (1 - |y - z| / h) 0 := by rfl

end GridDefinitions

section GridPointWeights

private lemma gridNode_sub_gridNode (zMin zMax : ℝ) (N : ℕ) (i j : Fin N) :
    gridNode zMin zMax N j - gridNode zMin zMax N i =
      ((j.val : ℝ) - (i.val : ℝ)) * gridSpacing zMin zMax N := by
  simp only [gridNode_apply]; ring

/-- Continuity of `y ↦ gridProjPointWeight zMin zMax N y i` for all parameters. -/
@[fun_prop] theorem continuous_gridProjPointWeight (zMin zMax : ℝ) (N : ℕ) (i : Fin N) :
    Continuous (fun y : ℝ ↦ gridProjPointWeight zMin zMax N y i) := by
  simp only [gridProjPointWeight_apply]; split_ifs <;> fun_prop

/-- Measurability of `y ↦ gridProjPointWeight zMin zMax N y i` for all parameters. -/
@[fun_prop] theorem measurable_gridProjPointWeight (zMin zMax : ℝ) (N : ℕ) (i : Fin N) :
    Measurable (fun y : ℝ ↦ gridProjPointWeight zMin zMax N y i) :=
  (continuous_gridProjPointWeight zMin zMax N i).measurable

/-- Nonnegativity of `MeasureTheory.gridProjPointWeight`. -/
theorem gridProjPointWeight_nonneg (zMin zMax : ℝ) (N : ℕ) (y : ℝ) (i : Fin N) :
    0 ≤ gridProjPointWeight zMin zMax N y i := by
  simp only [gridProjPointWeight_apply]; split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (le_max_right _ _)
  · exact le_min zero_le_one (le_max_right _ _)
  · exact le_max_right _ _

/-- Upper bound `≤ 1` for `MeasureTheory.gridProjPointWeight`. -/
theorem gridProjPointWeight_le_one {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (y : ℝ) (i : Fin N) : gridProjPointWeight zMin zMax N y i ≤ 1 := by
  have hsp := gridSpacing_pos hN hz
  simp only [gridProjPointWeight_apply]; split_ifs
  · exact le_rfl
  · exact min_le_left _ _
  · exact min_le_left _ _
  · exact max_le (by linarith [div_nonneg (abs_nonneg (y - gridNode zMin zMax N i)) hsp.le])
      zero_le_one

private lemma gridProjPointWeight_eq_zero_of_add_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {y : ℝ} {i : Fin N} (hi1 : i.val + 1 ≠ N)
    (hy : gridNode zMin zMax N i + gridSpacing zMin zMax N ≤ y) :
    gridProjPointWeight zMin zMax N y i = 0 := by
  have hsp := gridSpacing_pos hN hz
  have hdiv : 1 ≤ (y - gridNode zMin zMax N i) / gridSpacing zMin zMax N :=
    (one_le_div hsp).2 (by linarith)
  rw [gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1)]
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left hi0, max_eq_right (by linarith), min_eq_right zero_le_one]
  · rw [ite_eq_right hi0, ite_eq_right hi1, abs_of_nonneg (by linarith),
      max_eq_right (by linarith)]

private lemma gridProjPointWeight_eq_zero_of_le_sub {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {y : ℝ} {i : Fin N} (hi0 : i.val ≠ 0)
    (hy : y ≤ gridNode zMin zMax N i - gridSpacing zMin zMax N) :
    gridProjPointWeight zMin zMax N y i = 0 := by
  have hsp := gridSpacing_pos hN hz
  have hdiv : 1 ≤ (gridNode zMin zMax N i - y) / gridSpacing zMin zMax N :=
    (one_le_div hsp).2 (by linarith)
  rw [gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1), ite_eq_right hi0]
  by_cases hi1 : i.val + 1 = N
  · rw [ite_eq_left hi1, max_eq_right (by linarith), min_eq_right zero_le_one]
  · rw [ite_eq_right hi1, abs_sub_comm, abs_of_nonneg (by linarith), max_eq_right (by linarith)]

private lemma gridProjPointWeight_of_le_zero {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {y : ℝ} (hy : y ≤ zMin) (i : Fin N) :
    gridProjPointWeight zMin zMax N y i = if i = ⟨0, by omega⟩ then 1 else 0 := by
  have hsp := gridSpacing_pos hN hz
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [ite_eq_left hi_eq, gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1),
      ite_eq_left hi0, hi_eq, gridNode_zero zMin zMax (by omega)]
    exact min_eq_left (le_max_of_le_left
      (by linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) hsp.le]))
  · rw [ite_eq_right (fun h ↦ hi0 (congrArg Fin.val h))]
    refine gridProjPointWeight_eq_zero_of_le_sub hN hz hi0 ?_
    have hge1 : (1 : ℝ) ≤ (i.val : ℝ) := Nat.one_le_cast.2 (by omega)
    have hsub := gridNode_sub_gridNode zMin zMax N ⟨0, by omega⟩ i
    rw [gridNode_zero zMin zMax (by omega), Fin.val_mk, Nat.cast_zero, sub_zero] at hsub
    nlinarith

private lemma gridProjPointWeight_of_last_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {y : ℝ} (hy : zMax ≤ y) (i : Fin N) :
    gridProjPointWeight zMin zMax N y i = if i = ⟨N - 1, by omega⟩ then 1 else 0 := by
  have hsp := gridSpacing_pos hN hz
  by_cases hi1 : i.val + 1 = N
  · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [ite_eq_left hi_eq, gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1),
      ite_eq_right (by omega : i.val ≠ 0), ite_eq_left hi1, hi_eq, gridNode_last zMin zMax hN]
    exact min_eq_left (le_max_of_le_left
      (by linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) hsp.le]))
  · rw [ite_eq_right (fun h ↦ hi1 (by rw [h]; simp; omega))]
    refine gridProjPointWeight_eq_zero_of_add_le hN hz hi1 ?_
    have hle : (i.val : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i.val + 1 ≤ N - 1)
    have hsub := gridNode_sub_gridNode zMin zMax N i ⟨N - 1, by omega⟩
    rw [gridNode_last zMin zMax hN, Fin.val_mk] at hsub
    nlinarith

private lemma gridProjPointWeight_of_mem_Icc {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {k : Fin N} (hk : k.val + 1 < N) {y : ℝ}
    (hlo : gridNode zMin zMax N k ≤ y) (hhi : y ≤ gridNode zMin zMax N ⟨k.val + 1, hk⟩)
    (i : Fin N) :
    gridProjPointWeight zMin zMax N y i =
      if i = k then (gridNode zMin zMax N ⟨k.val + 1, hk⟩ - y) / gridSpacing zMin zMax N
      else if i = ⟨k.val + 1, hk⟩ then (y - gridNode zMin zMax N k) / gridSpacing zMin zMax N
      else 0 := by
  have hsp := gridSpacing_pos hN hz
  have hstep : gridNode zMin zMax N ⟨k.val + 1, hk⟩ - gridNode zMin zMax N k =
      gridSpacing zMin zMax N := by
    have : gridNode zMin zMax N ⟨k.val + 1, hk⟩ =
        gridNode zMin zMax N k + gridSpacing zMin zMax N := gridNode_succ zMin zMax hk
    linarith
  by_cases hik : i = k
  · subst hik
    have heq : 1 - (y - gridNode zMin zMax N i) / gridSpacing zMin zMax N =
        (gridNode zMin zMax N ⟨i.val + 1, hk⟩ - y) / gridSpacing zMin zMax N := by
      field_simp [hsp.ne']; linarith
    have hnn := div_nonneg (sub_nonneg.2 hhi) hsp.le
    rw [ite_eq_left rfl, gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1)]
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left hi0, heq, max_eq_left hnn, min_eq_right ((div_le_one hsp).2 (by linarith))]
    · rw [ite_eq_right hi0, ite_eq_right (by omega), abs_of_nonneg (sub_nonneg.2 hlo), heq,
        max_eq_left hnn]
  · rw [ite_eq_right hik]
    by_cases hik1 : i = ⟨k.val + 1, hk⟩
    · subst hik1
      have heq : 1 - (gridNode zMin zMax N ⟨k.val + 1, hk⟩ - y) / gridSpacing zMin zMax N =
          (y - gridNode zMin zMax N k) / gridSpacing zMin zMax N := by
        field_simp [hsp.ne']; linarith
      have hnn := div_nonneg (sub_nonneg.2 hlo) hsp.le
      rw [ite_eq_left rfl, gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1),
        ite_eq_right (by simp : (⟨k.val + 1, hk⟩ : Fin N).val ≠ 0)]
      by_cases hiN : k.val + 1 + 1 = N
      · rw [ite_eq_left (by simp [hiN]), heq, max_eq_left hnn,
          min_eq_right ((div_le_one hsp).2 (by linarith))]
      · rw [ite_eq_right (by simp [hiN]), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hhi), heq,
          max_eq_left hnn]
    · rw [ite_eq_right hik1]
      rcases lt_or_gt_of_ne (fun h : i.val = k.val ↦ hik (Fin.ext h)) with hlt | hgt
      · refine gridProjPointWeight_eq_zero_of_add_le hN hz (by omega) ?_
        have hle : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ k.val)
        have := gridNode_sub_gridNode zMin zMax N i k; nlinarith
      · refine gridProjPointWeight_eq_zero_of_le_sub hN hz (by omega) ?_
        have hne2 : i.val ≠ k.val + 1 := fun h ↦ hik1 (Fin.ext h)
        have hle : ((k.val + 1 : ℕ) : ℝ) + 1 ≤ (i.val : ℝ) := by
          exact_mod_cast (by omega : k.val + 1 + 1 ≤ i.val)
        have := gridNode_sub_gridNode zMin zMax N ⟨k.val + 1, hk⟩ i; nlinarith

private lemma exists_gridNode_interval {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {y : ℝ} (hlo : zMin ≤ y) (hhi : y ≤ zMax) :
    ∃ (k : Fin N) (hk : k.val + 1 < N),
      gridNode zMin zMax N k ≤ y ∧ y ≤ gridNode zMin zMax N ⟨k.val + 1, hk⟩ := by
  suffices h : ∀ m : ℕ, 1 ≤ m → (hmN : m < N) → y ≤ gridNode zMin zMax N ⟨m, hmN⟩ →
      ∃ (k : Fin N) (hk : k.val + 1 < N),
        gridNode zMin zMax N k ≤ y ∧ y ≤ gridNode zMin zMax N ⟨k.val + 1, hk⟩ from
    h (N - 1) (by omega) (by omega) (by rwa [gridNode_last zMin zMax hN])
  intro m hm1 hmN hym
  induction m with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le hm1 with h1 | h1
      · obtain rfl : m = 0 := by omega
        exact ⟨⟨0, by omega⟩, hmN, by rwa [gridNode_zero zMin zMax (by omega)], hym⟩
      · by_cases hym' : y ≤ gridNode zMin zMax N ⟨m, by omega⟩
        · exact ih (by omega) (by omega) hym'
        · exact ⟨⟨m, by omega⟩, hmN, (not_le.1 hym').le, hym⟩

/-- Total weight sum `∑ i, gridProjPointWeight zMin zMax N y i = 1` for `2 ≤ N` and
`zMin < zMax`. -/
theorem sum_gridProjPointWeight_eq_one {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (y : ℝ) : ∑ i : Fin N, gridProjPointWeight zMin zMax N y i = 1 := by
  by_cases hy0 : y ≤ zMin
  · simp_rw [gridProjPointWeight_of_le_zero hN hz hy0]; simp
  · by_cases hy1 : zMax ≤ y
    · simp_rw [gridProjPointWeight_of_last_le hN hz hy1]; simp
    · obtain ⟨k, hk, hlo, hhi⟩ :=
        exists_gridNode_interval hN (not_le.1 hy0).le (not_le.1 hy1).le
      have hne : k ≠ (⟨k.val + 1, hk⟩ : Fin N) := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hsum : ∑ i : Fin N, gridProjPointWeight zMin zMax N y i =
          (∑ i : Fin N, if i = k then
            (gridNode zMin zMax N ⟨k.val + 1, hk⟩ - y) / gridSpacing zMin zMax N else 0) +
          ∑ i : Fin N, if i = ⟨k.val + 1, hk⟩ then
            (y - gridNode zMin zMax N k) / gridSpacing zMin zMax N else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [gridProjPointWeight_of_mem_Icc hN hz hk hlo hhi]
        by_cases h1 : i = k
        · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, add_zero]
        · by_cases h2 : i = ⟨k.val + 1, hk⟩
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, zero_add]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, add_zero]
      rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ k), ite_eq_left (Finset.mem_univ (⟨k.val + 1, hk⟩ : Fin N))]
      have hsp := (gridSpacing_pos hN hz).ne'
      have hs : gridNode zMin zMax N ⟨k.val + 1, hk⟩ =
          gridNode zMin zMax N k + gridSpacing zMin zMax N := gridNode_succ zMin zMax hk
      field_simp [hsp]; linarith

/-- Pointwise weights `gridProjPointWeight zMin zMax N y` form a valid `MeasureTheory.IsWeightVec`
for `2 ≤ N` and `zMin < zMax`. -/
theorem isWeightVec_gridProjPointWeight {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (y : ℝ) : IsWeightVec (gridProjPointWeight zMin zMax N y) :=
  ⟨gridProjPointWeight_nonneg zMin zMax N y, sum_gridProjPointWeight_eq_one hN hz y⟩

/-- Kronecker-delta evaluation of `MeasureTheory.gridProjPointWeight` at grid nodes. -/
theorem gridProjPointWeight_gridNode {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (j i : Fin N) :
    gridProjPointWeight zMin zMax N (gridNode zMin zMax N j) i = if i = j then 1 else 0 := by
  by_cases hj : j.val + 1 < N
  · have hs : gridNode zMin zMax N ⟨j.val + 1, hj⟩ =
        gridNode zMin zMax N j + gridSpacing zMin zMax N := gridNode_succ zMin zMax hj
    have hsp := gridSpacing_pos hN hz
    rw [gridProjPointWeight_of_mem_Icc hN hz hj le_rfl (by linarith)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, hs, add_sub_cancel_left, div_self hsp.ne']
    · simp only [ite_eq_right hij]; split_ifs <;> simp
  · have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hj_eq]
    exact gridProjPointWeight_of_last_le hN hz (by rw [gridNode_last zMin zMax hN]) i

private lemma intervalIntegral_ite_le (a b y : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, (if y ≤ t then (1 : ℝ) else 0) =
      if y ≤ a then b - a else if b < y then 0 else b - y := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ ↦ if y ≤ t then (1 : ℝ) else 0)
      volume u v := fun u v ↦
    IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
      (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        measurable_const).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        change ‖if y ≤ t then (1 : ℝ) else 0‖ ≤ ‖(1 : ℝ)‖; split_ifs <;> norm_num)
  by_cases hya : y ≤ a
  · rw [ite_eq_left hya]
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one])
    rw [uIcc_of_le hab] at ht; exact ite_eq_left (hya.trans ht.1)
  · rw [ite_eq_right hya]
    by_cases hby : b < y
    · rw [ite_eq_left hby]
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hab] at ht; exact ite_eq_right (not_le.2 (ht.2.trans_lt hby))
    · rw [ite_eq_right hby,
        ← intervalIntegral.integral_add_adjacent_intervals (hint a y) (hint y b)]
      have hleft : ∫ t in a..y, (if y ≤ t then (1 : ℝ) else 0) = 0 := by
        rw [intervalIntegral.integral_of_le (not_le.1 hya).le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦ ite_eq_right (not_le.2 ht.2)
      have hright : ∫ t in y..b, (if y ≤ t then (1 : ℝ) else 0) = b - y := by
        refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
          (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one])
        rw [uIcc_of_le (not_lt.1 hby)] at ht; exact ite_eq_left ht.1
      rw [hleft, hright, zero_add]

/-- Cumulative-weight identity expressing `∑ i ≤ k, gridProjPointWeight zMin zMax N y i` as the
interval average of `t ↦ 1_{y ≤ t}` on `[z_k, z_{k+1}]`. -/
theorem sum_le_gridProjPointWeight_eq {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {k : Fin N} (hk : k.val + 1 < N) (y : ℝ) :
    (∑ i : Fin N, if i ≤ k then gridProjPointWeight zMin zMax N y i else 0) =
      (gridSpacing zMin zMax N)⁻¹ *
        ∫ t in gridNode zMin zMax N k..gridNode zMin zMax N ⟨k.val + 1, hk⟩,
          (if y ≤ t then (1 : ℝ) else 0) := by
  have hsp := gridSpacing_pos hN hz
  have hs : gridNode zMin zMax N ⟨k.val + 1, hk⟩ =
      gridNode zMin zMax N k + gridSpacing zMin zMax N := gridNode_succ zMin zMax hk
  rw [intervalIntegral_ite_le _ _ y (by linarith), hs, add_sub_cancel_left]
  by_cases hyk : y ≤ gridNode zMin zMax N k
  · rw [ite_eq_left hyk, inv_mul_cancel₀ hsp.ne', ← sum_gridProjPointWeight_eq_one hN hz y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i ≤ k
    · exact ite_eq_left hik
    · rw [ite_eq_right hik]
      have hgt : k.val < i.val := not_le.1 hik
      have hle_i : ((k.val + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by
          exact_mod_cast (by omega : k.val + 1 ≤ i.val)
      have := gridNode_sub_gridNode zMin zMax N k i
      exact (gridProjPointWeight_eq_zero_of_le_sub hN hz (by omega)
        (by push_cast at hle_i; nlinarith)).symm
  · rw [ite_eq_right hyk]
    by_cases hyk1 : gridNode zMin zMax N k + gridSpacing zMin zMax N < y
    · rw [ite_eq_left hyk1, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hik : i ≤ k
      · rw [ite_eq_left hik]
        have hle_i : (i.val : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.2 hik
        have := gridNode_sub_gridNode zMin zMax N i k
        exact gridProjPointWeight_eq_zero_of_add_le hN hz (by omega) (by nlinarith)
      · exact ite_eq_right hik
    · rw [ite_eq_right hyk1]
      have hne : ¬ (⟨k.val + 1, hk⟩ : Fin N) ≤ k := by simp only [Fin.le_def, not_le]; omega
      have hsum_k : (∑ i : Fin N, if i ≤ k then gridProjPointWeight zMin zMax N y i else 0) =
          ∑ i : Fin N, if i = k then
            (gridNode zMin zMax N ⟨k.val + 1, hk⟩ - y) / gridSpacing zMin zMax N else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [gridProjPointWeight_of_mem_Icc hN hz hk (not_le.1 hyk).le (hs ▸ not_lt.1 hyk1)]
          by_cases h1 : i = k
          · subst h1; simp
          · by_cases h2 : i ≤ k
            · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right h1]
              exact ite_eq_right fun h : i = ⟨k.val + 1, hk⟩ ↦ hne (h ▸ h2)
            · rw [ite_eq_right h2, ite_eq_right h1]
      rw [hsum_k, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k), hs, div_eq_inv_mul]

end GridPointWeights

section GridProjection

/-- Integrated projection weights `w_i(μ) = ∫ y, gridProjPointWeight zMin zMax N y i ∂μ` for
projecting a measure `μ` on `ℝ` onto the `N`-atom uniform grid `[zMin, zMax]`. -/
def gridProjWeights (zMin zMax : ℝ) (N : ℕ) (μ : Measure ℝ) (i : Fin N) : ℝ :=
  ∫ y : ℝ, gridProjPointWeight zMin zMax N y i ∂μ

/-- Definitional equation for `MeasureTheory.gridProjWeights`. -/
theorem gridProjWeights_def (zMin zMax : ℝ) (N : ℕ) (μ : Measure ℝ) :
    gridProjWeights zMin zMax N μ = fun i : Fin N ↦
      ∫ y : ℝ, gridProjPointWeight zMin zMax N y i ∂μ := by rfl

/-- Pointwise evaluation of `MeasureTheory.gridProjWeights`. -/
@[simp, grind =] theorem gridProjWeights_apply (zMin zMax : ℝ) (N : ℕ) (μ : Measure ℝ)
    (i : Fin N) :
    gridProjWeights zMin zMax N μ i = ∫ y : ℝ, gridProjPointWeight zMin zMax N y i ∂μ := by rfl

/-- Integrability of `y ↦ gridProjPointWeight zMin zMax N y i` against any finite measure `μ`. -/
theorem integrable_gridProjPointWeight {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (i : Fin N) :
    Integrable (fun y : ℝ ↦ gridProjPointWeight zMin zMax N y i) μ :=
  Integrable.of_bound (measurable_gridProjPointWeight zMin zMax N i).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (gridProjPointWeight_nonneg zMin zMax N y i)]
      exact gridProjPointWeight_le_one hN hz y i)

/-- Point-mass evaluation `gridProjWeights zMin zMax N (Measure.dirac y) i`. -/
theorem gridProjWeights_dirac (zMin zMax : ℝ) (N : ℕ) (y : ℝ) (i : Fin N) :
    gridProjWeights zMin zMax N (Measure.dirac y) i = gridProjPointWeight zMin zMax N y i := by
  rw [gridProjWeights_apply, integral_dirac]

/-- Projection weights of a probability measure form a valid `MeasureTheory.IsWeightVec`. -/
theorem isWeightVec_gridProjWeights {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsWeightVec (gridProjWeights zMin zMax N μ) := by
  refine ⟨fun i ↦ integral_nonneg fun y ↦ gridProjPointWeight_nonneg zMin zMax N y i, ?_⟩
  simp_rw [gridProjWeights_apply]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_gridProjPointWeight hN hz μ i]
  simp_rw [sum_gridProjPointWeight_eq_one hN hz]; simp

/-- The Cramér categorical grid projection `Π_C(μ)` onto the `N`-atom uniform grid on
`[zMin, zMax]`, built on `MeasureTheory.finiteProbMeasure`. -/
def gridProjMeasure (zMin zMax : ℝ) (N : ℕ) (μ : Measure ℝ) : Measure ℝ :=
  finiteProbMeasure (gridNode zMin zMax N) (gridProjWeights zMin zMax N μ)

/-- Definitional equation for `MeasureTheory.gridProjMeasure`. -/
theorem gridProjMeasure_def (zMin zMax : ℝ) (N : ℕ) (μ : Measure ℝ) :
    gridProjMeasure zMin zMax N μ =
      finiteProbMeasure (gridNode zMin zMax N) (gridProjWeights zMin zMax N μ) := by rfl

/-- `MeasureTheory.gridProjMeasure` preserves probability measures for `2 ≤ N` and `zMin < zMax`.
-/
theorem isProbabilityMeasure_gridProjMeasure {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (gridProjMeasure zMin zMax N μ) :=
  isProbabilityMeasure_finiteProbMeasure _ (isWeightVec_gridProjWeights hN hz μ)

/-- `MeasureTheory.gridProjMeasure` is supported on `Set.range (gridNode zMin zMax N)`. -/
theorem gridProjMeasure_compl_range_eq_zero (zMin zMax : ℝ) (N : ℕ) (μ : Measure ℝ) :
    gridProjMeasure zMin zMax N μ (Set.range (gridNode zMin zMax N))ᶜ = 0 := by
  rw [gridProjMeasure_def, finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : gridNode zMin zMax N i ∉ (Set.range (gridNode zMin zMax N))ᶜ := fun h ↦ h ⟨i, rfl⟩
  rw [indicator_of_notMem hnot, mul_zero]

private lemma measure_compl_Icc_of_compl_range {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin ≤ zMax) {μ : Measure ℝ} (hμ : μ (Set.range (gridNode zMin zMax N))ᶜ = 0) :
    μ (Icc zMin zMax)ᶜ = 0 :=
  measure_mono_null (t := (Set.range (gridNode zMin zMax N))ᶜ)
    (fun _ hx ⟨i, hi⟩ ↦ hx (hi ▸ gridNode_mem_Icc hN hz i)) hμ

/-- `MeasureTheory.gridProjMeasure` is supported on `Icc zMin zMax` for `2 ≤ N` and `zMin ≤ zMax`.
-/
theorem gridProjMeasure_compl_Icc_eq_zero {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin ≤ zMax)
    (μ : Measure ℝ) : gridProjMeasure zMin zMax N μ (Icc zMin zMax)ᶜ = 0 :=
  measure_compl_Icc_of_compl_range hN hz (gridProjMeasure_compl_range_eq_zero zMin zMax N μ)

/-- Cumulative sum evaluation of `cdf (gridProjMeasure zMin zMax N μ) x`. -/
theorem cdf_gridProjMeasure_eq_sum {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf (gridProjMeasure zMin zMax N μ) x =
      ∑ i : Fin N, if gridNode zMin zMax N i ≤ x then gridProjWeights zMin zMax N μ i else 0 := by
  have := isProbabilityMeasure_gridProjMeasure hN hz μ
  have hw := isWeightVec_gridProjWeights hN hz μ
  rw [cdf_eq_real, measureReal_def, gridProjMeasure_def,
    finiteProbMeasure_apply _ _ measurableSet_Iic, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hix : gridNode zMin zMax N i ≤ x
    · rw [ite_eq_left hix, indicator_of_mem hix, Pi.one_apply, mul_one,
        ENNReal.toReal_ofReal (hw.nonneg i)]
    · rw [ite_eq_right hix, indicator_of_notMem hix, mul_zero, ENNReal.toReal_zero]
  · intro i _; by_cases hix : gridNode zMin zMax N i ≤ x
    · rw [indicator_of_mem hix, Pi.one_apply, mul_one]; exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hix, mul_zero]; exact ENNReal.zero_ne_top

/-- `cdf (gridProjMeasure zMin zMax N μ)` vanishes strictly below `zMin`. -/
theorem cdf_gridProjMeasure_eq_zero_of_lt {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {x : ℝ} (hx : x < zMin) :
    cdf (gridProjMeasure zMin zMax N μ) x = 0 := by
  have := isProbabilityMeasure_gridProjMeasure hN hz μ
  exact cdf_eq_zero_of_lt_of_compl_Icc_eq_zero (gridProjMeasure_compl_Icc_eq_zero hN hz.le μ) hx

/-- `cdf (gridProjMeasure zMin zMax N μ)` equals `1` at and above `zMax`. -/
theorem cdf_gridProjMeasure_eq_one_of_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {x : ℝ} (hx : zMax ≤ x) :
    cdf (gridProjMeasure zMin zMax N μ) x = 1 := by
  have := isProbabilityMeasure_gridProjMeasure hN hz μ
  exact cdf_eq_one_of_le_of_compl_Icc_eq_zero (gridProjMeasure_compl_Icc_eq_zero hN hz.le μ) hx

private lemma integral_intervalIntegral_ite_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) :
    ∫ y : ℝ, (∫ t in a..b, if y ≤ t then (1 : ℝ) else 0) ∂μ = ∫ t in a..b, cdf μ t := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let F : ℝ → ℝ → ℝ := fun y t ↦ if y ≤ t then 1 else 0
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) :=
    Integrable.of_bound
      (Measurable.ite (isClosed_le continuous_fst continuous_snd).measurableSet
        measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by dsimp [F, Function.uncurry]; split_ifs <;> norm_num)
  simp_rw [intervalIntegral.integral_of_le hab]
  have hswap := integral_integral_swap hF_int
  change ∫ y, ∫ t, F y t ∂ν ∂μ = ∫ t, cdf μ t ∂ν
  rw [hswap]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  have hmem : ∀ y : ℝ, F y t = (Iic t).indicator (1 : ℝ → ℝ) y := fun y ↦ by
    by_cases hyt : y ≤ t
    · rw [indicator_of_mem hyt]; exact ite_eq_left hyt
    · rw [indicator_of_notMem hyt]; exact ite_eq_right hyt
  simp_rw [hmem]; rw [integral_indicator_one measurableSet_Iic, cdf_eq_real]

/-- **Exact CDF averaging identity.** On every half-open grid interval `[z_k, z_{k+1})`,
`cdf (gridProjMeasure zMin zMax N μ) x` equals the uniform interval average
`h⁻¹ * ∫ t in z_k..z_{k+1}, cdf μ t`. -/
theorem cdf_gridProjMeasure_eq_intervalIntegral {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : Fin N} (hk : k.val + 1 < N)
    {x : ℝ} (hx : x ∈ Ico (gridNode zMin zMax N k) (gridNode zMin zMax N ⟨k.val + 1, hk⟩)) :
    cdf (gridProjMeasure zMin zMax N μ) x =
      (gridSpacing zMin zMax N)⁻¹ *
        ∫ t in gridNode zMin zMax N k..gridNode zMin zMax N ⟨k.val + 1, hk⟩, cdf μ t := by
  have hmono := strictMono_gridNode hN hz
  have hind : ∀ i : Fin N, (gridNode zMin zMax N i ≤ x ↔ i ≤ k) := fun i ↦
    ⟨fun hix ↦ by_contra fun hik ↦ hx.2.not_ge ((hmono.monotone (not_le.1 hik)).trans hix),
      fun hik ↦ (hmono.monotone hik).trans hx.1⟩
  rw [cdf_gridProjMeasure_eq_sum hN hz μ x]
  simp_rw [hind]
  have hsum : (∑ i : Fin N, if i ≤ k then gridProjWeights zMin zMax N μ i else 0) =
      ∫ y : ℝ, (∑ i : Fin N, if i ≤ k then gridProjPointWeight zMin zMax N y i else 0) ∂μ := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hik : i ≤ k
      · simp_rw [ite_eq_left hik]; rfl
      · simp_rw [ite_eq_right hik]; rw [integral_zero]
    · intro i _; by_cases hik : i ≤ k
      · simpa only [ite_eq_left hik] using integrable_gridProjPointWeight hN hz μ i
      · simp_rw [ite_eq_right hik]; exact integrable_zero ℝ ℝ μ
  rw [hsum]
  simp_rw [sum_le_gridProjPointWeight_eq hN hz hk]
  rw [integral_const_mul,
    integral_intervalIntegral_ite_le μ (hmono.monotone (Fin.le_def.2 (Nat.le_succ k.val)))]

end GridProjection

/-! ### 4. Pythagorean orthogonality, non-expansiveness, $h / 4$ bound, and idempotency -/

section GridCramerProperties

private lemma intervalIntegrable_of_bound_one {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ t, |f t| ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b :=
  IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ))) hm.aestronglyMeasurable
    (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using hb t)

private lemma intervalIntegrable_cdf (μ : Measure ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ cdf μ t) volume a b :=
  intervalIntegrable_of_bound_one (monotone_cdf μ).measurable
    (fun t ↦ by rw [abs_of_nonneg (cdf_nonneg μ t)]; exact cdf_le_one μ t) a b

private lemma intervalIntegrable_cdf_sub_sq (μ ν : Measure ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (cdf μ t - cdf ν t) ^ 2) volume a b :=
  intervalIntegrable_of_bound_one ((measurable_cdf_sub μ ν).pow_const 2) (fun t ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_cdf_sub_le_one μ ν t, abs_nonneg (cdf μ t - cdf ν t),
      sq_abs (cdf μ t - cdf ν t)]) a b

private lemma intervalIntegrable_cdf_sq (μ : Measure ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ cdf μ t ^ 2) volume a b :=
  intervalIntegrable_of_bound_one ((monotone_cdf μ).measurable.pow_const 2)
    (fun t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [cdf_nonneg μ t, cdf_le_one μ t]) a b

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Ioo a b, f t = g t) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma cdf_eq_const_on_Ico_of_compl_range_eq_zero {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.range (gridNode zMin zMax N))ᶜ = 0) {k : Fin N} (hk : k.val + 1 < N) {t : ℝ}
    (ht : t ∈ Ico (gridNode zMin zMax N k) (gridNode zMin zMax N ⟨k.val + 1, hk⟩)) :
    cdf ν t = cdf ν (gridNode zMin zMax N k) := by
  have hsub := (Measure.measureReal_Ioc_eq_cdf_sub ν ht.1).symm
  have hnull : ν (Ioc (gridNode zMin zMax N k) t) = 0 :=
    measure_mono_null (t := (Set.range (gridNode zMin zMax N))ᶜ) (fun _ hy ⟨j, hj⟩ ↦ by
      subst hj
      have hmono := strictMono_gridNode hN hz
      have h1 : k.val < j.val := hmono.lt_iff_lt.1 hy.1
      have h2 : j.val < k.val + 1 := hmono.lt_iff_lt.1 (hy.2.trans_lt ht.2)
      omega) hν
  rw [Measure.real, hnull, ENNReal.toReal_zero] at hsub; linarith

private lemma intervalIntegral_grid_partition {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (f : ℝ → ℝ)
    (hf : ∀ k : ℕ, (hk : k + 1 < N) →
      IntervalIntegrable f volume (gridNode zMin zMax N ⟨k, by omega⟩)
        (gridNode zMin zMax N ⟨k + 1, hk⟩)) :
    ∫ x in zMin..zMax, f x =
      ∑ k ∈ Finset.range (N - 1),
        ∫ x in (zMin + (k : ℝ) * gridSpacing zMin zMax N)..
          (zMin + ((k + 1 : ℕ) : ℝ) * gridSpacing zMin zMax N), f x := by
  let a : ℕ → ℝ := fun k ↦ zMin + (k : ℝ) * gridSpacing zMin zMax N
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N - 1) (f := f)
    (μ := volume) fun k hk ↦ hf k (by omega)
  have ha0 : a 0 = zMin := by simp [a]
  have haN : a (N - 1) = zMax := by simpa [a, gridNode_apply] using gridNode_last zMin zMax hN
  rw [ha0, haN] at hsum; exact hsum.symm

private lemma intervalIntegral_sq_sub_const_eq {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hc : c * (b - a) = ∫ x in a..b, f x) :
    (∫ _ in a..b, (c - d) ^ 2) + ∫ x in a..b, (f x - c) ^ 2 = ∫ x in a..b, (f x - d) ^ 2 := by
  have hcross : ∫ x in a..b, (f x - c) = 0 := by
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← hc]; ring
  have h1 : IntervalIntegrable (fun x ↦ (f x - c) ^ 2) volume a b := by
    have : (fun x ↦ (f x - c) ^ 2) = fun x ↦ f x ^ 2 - (2 * c) * f x + c ^ 2 := by ext x; ring
    rw [this]; exact (hf2.sub (hf.const_mul _)).add intervalIntegrable_const
  symm
  simp_rw [show ∀ x : ℝ, (f x - d) ^ 2 = (c - d) ^ 2 + (f x - c) ^ 2 + 2 * (c - d) * (f x - c)
    from fun _ ↦ by ring]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add h1)
      ((hf.sub intervalIntegrable_const).const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const h1,
    intervalIntegral.integral_const_mul, hcross, mul_zero, add_zero]

private lemma grid_step_bounds {zMin zMax : ℝ} {N k : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (hk : k + 1 < N) :
    let zk := gridNode zMin zMax N ⟨k, by omega⟩
    let zk1 := gridNode zMin zMax N ⟨k + 1, hk⟩
    0 < gridSpacing zMin zMax N ∧ zk1 - zk = gridSpacing zMin zMax N ∧ zk ≤ zk1 := by
  have hsp := gridSpacing_pos hN hz
  have hs := gridNode_succ zMin zMax hk
  exact ⟨hsp, by linarith, by linarith⟩

private lemma grid_subinterval_pythagoras {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν (Set.range (gridNode zMin zMax N))ᶜ = 0) {k : ℕ} (hk : k + 1 < N) :
    (∫ x in (zMin + (k : ℝ) * gridSpacing zMin zMax N)..
        (zMin + ((k + 1 : ℕ) : ℝ) * gridSpacing zMin zMax N),
        (cdf (gridProjMeasure zMin zMax N μ) x - cdf ν x) ^ 2) +
      (∫ x in (zMin + (k : ℝ) * gridSpacing zMin zMax N)..
        (zMin + ((k + 1 : ℕ) : ℝ) * gridSpacing zMin zMax N),
        (cdf μ x - cdf (gridProjMeasure zMin zMax N μ) x) ^ 2) =
      ∫ x in (zMin + (k : ℝ) * gridSpacing zMin zMax N)..
        (zMin + ((k + 1 : ℕ) : ℝ) * gridSpacing zMin zMax N), (cdf μ x - cdf ν x) ^ 2 := by
  obtain ⟨hsp, hstep, hle⟩ := grid_step_bounds hN hz hk
  let k0 : Fin N := ⟨k, by omega⟩; let zk := gridNode zMin zMax N k0
  let zk1 := gridNode zMin zMax N ⟨k + 1, hk⟩
  let c : ℝ := (gridSpacing zMin zMax N)⁻¹ * ∫ t in zk..zk1, cdf μ t
  have hπ : ∀ t ∈ Ioo zk zk1, cdf (gridProjMeasure zMin zMax N μ) t = c := fun t ht ↦
    cdf_gridProjMeasure_eq_intervalIntegral hN hz μ (k := k0) hk ⟨ht.1.le, ht.2⟩
  have hν_c : ∀ t ∈ Ioo zk zk1, cdf ν t = cdf ν zk := fun t ht ↦
    cdf_eq_const_on_Ico_of_compl_range_eq_zero hN hz hν (k := k0) hk ⟨ht.1.le, ht.2⟩
  have hI1 : (∫ x in zk..zk1, (cdf (gridProjMeasure zMin zMax N μ) x - cdf ν x) ^ 2) =
      ∫ _ in zk..zk1, (c - cdf ν zk) ^ 2 :=
    intervalIntegral_congr_Ioo hle fun t ht ↦ by rw [hπ t ht, hν_c t ht]
  have hI2 : (∫ x in zk..zk1, (cdf μ x - cdf (gridProjMeasure zMin zMax N μ) x) ^ 2) =
      ∫ x in zk..zk1, (cdf μ x - c) ^ 2 :=
    intervalIntegral_congr_Ioo hle fun t ht ↦ by rw [hπ t ht]
  have hI3 : (∫ x in zk..zk1, (cdf μ x - cdf ν x) ^ 2) =
      ∫ x in zk..zk1, (cdf μ x - cdf ν zk) ^ 2 :=
    intervalIntegral_congr_Ioo hle fun t ht ↦ by rw [hν_c t ht]
  change (∫ x in zk..zk1, (cdf (gridProjMeasure zMin zMax N μ) x - cdf ν x) ^ 2) +
      (∫ x in zk..zk1, (cdf μ x - cdf (gridProjMeasure zMin zMax N μ) x) ^ 2) =
      ∫ x in zk..zk1, (cdf μ x - cdf ν x) ^ 2
  rw [hI1, hI2, hI3]
  exact intervalIntegral_sq_sub_const_eq (intervalIntegrable_cdf μ zk zk1)
    (intervalIntegrable_cdf_sq μ zk zk1)
    (by rw [hstep, mul_comm, ← mul_assoc, mul_inv_cancel₀ hsp.ne', one_mul])

/-- **Pythagorean theorem for uniform categorical grid projection.** For probability measures
`μ` supported on `[zMin, zMax]` and `ν` supported on `Set.range (gridNode zMin zMax N)`,
`l_2^2(Π_C(μ), ν) + l_2^2(μ, Π_C(μ)) = l_2^2(μ, ν)`. -/
theorem cramerDistSq_gridProjMeasure_add_eq {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Icc zMin zMax)ᶜ = 0) (hν : ν (Set.range (gridNode zMin zMax N))ᶜ = 0) :
    cramerDistSq (gridProjMeasure zMin zMax N μ) ν +
      cramerDistSq μ (gridProjMeasure zMin zMax N μ) = cramerDistSq μ ν := by
  have := isProbabilityMeasure_gridProjMeasure hN hz μ
  have hπ := gridProjMeasure_compl_Icc_eq_zero hN hz.le μ
  have hν_s := measure_compl_Icc_of_compl_range hN hz.le hν
  rw [cramerDistSq_eq_intervalIntegral hπ hν_s, cramerDistSq_eq_intervalIntegral hμ hπ,
    cramerDistSq_eq_intervalIntegral hμ hν_s,
    intervalIntegral_grid_partition hN _ (fun _ _ ↦ intervalIntegrable_cdf_sub_sq _ _ _ _),
    intervalIntegral_grid_partition hN _ (fun _ _ ↦ intervalIntegrable_cdf_sub_sq _ _ _ _),
    intervalIntegral_grid_partition hN _ (fun _ _ ↦ intervalIntegrable_cdf_sub_sq _ _ _ _),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k hk_mem ↦
    grid_subinterval_pythagoras hN hz hν (by have := Finset.mem_range.1 hk_mem; omega)

/-- Best-approximation optimality: `Π_C(μ)` minimizes `cramerDistSq μ ν` over grid-supported `ν`.
-/
theorem cramerDistSq_gridProjMeasure_le_of_compl_range_eq_zero {zMin zMax : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ (Icc zMin zMax)ᶜ = 0)
    (hν : ν (Set.range (gridNode zMin zMax N))ᶜ = 0) :
    cramerDistSq μ (gridProjMeasure zMin zMax N μ) ≤ cramerDistSq μ ν := by
  linarith [cramerDistSq_gridProjMeasure_add_eq hN hz hμ hν,
    cramerDistSq_nonneg (gridProjMeasure zMin zMax N μ) ν]

private lemma grid_subinterval_contraction {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {k : ℕ} (hk : k + 1 < N) :
    (∫ x in (zMin + (k : ℝ) * gridSpacing zMin zMax N)..
        (zMin + ((k + 1 : ℕ) : ℝ) * gridSpacing zMin zMax N),
        (cdf (gridProjMeasure zMin zMax N μ) x - cdf (gridProjMeasure zMin zMax N ν) x) ^ 2) ≤
      ∫ x in (zMin + (k : ℝ) * gridSpacing zMin zMax N)..
        (zMin + ((k + 1 : ℕ) : ℝ) * gridSpacing zMin zMax N), (cdf μ x - cdf ν x) ^ 2 := by
  obtain ⟨hsp, hstep, hle⟩ := grid_step_bounds hN hz hk
  let k0 : Fin N := ⟨k, by omega⟩; let zk := gridNode zMin zMax N k0
  let zk1 := gridNode zMin zMax N ⟨k + 1, hk⟩
  change (∫ x in zk..zk1,
      (cdf (gridProjMeasure zMin zMax N μ) x - cdf (gridProjMeasure zMin zMax N ν) x) ^ 2) ≤
      ∫ x in zk..zk1, (cdf μ x - cdf ν x) ^ 2
  rw [intervalIntegral_congr_Ioo hle fun t ht ↦ by
      rw [cdf_gridProjMeasure_eq_intervalIntegral hN hz μ (k := k0) hk ⟨ht.1.le, ht.2⟩,
        cdf_gridProjMeasure_eq_intervalIntegral hN hz ν (k := k0) hk ⟨ht.1.le, ht.2⟩],
    intervalIntegral.integral_const, smul_eq_mul, hstep, ← mul_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_cdf μ zk zk1)
      (intervalIntegrable_cdf ν zk zk1), mul_pow]
  have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hle
    (by simpa only [sq_abs] using intervalIntegrable_cdf_sub_sq μ ν zk zk1 :
      IntervalIntegrable (fun t : ℝ ↦ |cdf μ t - cdf ν t| ^ 2) volume zk zk1)
  have habs := (intervalIntegral.abs_integral_le_integral_abs hle).trans
    (by simpa only [sq_abs] using hcs)
  have hsq_int : (∫ t in zk..zk1, (cdf μ t - cdf ν t)) ^ 2 ≤
      gridSpacing zMin zMax N * ∫ t in zk..zk1, (cdf μ t - cdf ν t) ^ 2 := by
    have hnn : 0 ≤ ∫ t in zk..zk1, (cdf μ t - cdf ν t) ^ 2 :=
      intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _
    calc
      (∫ t in zk..zk1, (cdf μ t - cdf ν t)) ^ 2 = |∫ t in zk..zk1, (cdf μ t - cdf ν t)| ^ 2 :=
        (sq_abs _).symm
      _ ≤ (Real.sqrt (zk1 - zk) * Real.sqrt (∫ t in zk..zk1, (cdf μ t - cdf ν t) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = gridSpacing zMin zMax N * ∫ t in zk..zk1, (cdf μ t - cdf ν t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hnn, hstep]
  have hmul := mul_le_mul_of_nonneg_left hsq_int (inv_nonneg.2 hsp.le)
  rw [← mul_assoc, inv_mul_cancel₀ hsp.ne', one_mul] at hmul
  exact (le_of_eq (by field_simp [hsp.ne'])).trans hmul

/-- **Non-expansiveness ($1$-Lipschitzness) of `gridProjMeasure` in `cramerEDist`** for arbitrary
probability measures `μ, ν` on `ℝ` (without any support restriction). -/
theorem cramerEDist_gridProjMeasure_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cramerEDist (gridProjMeasure zMin zMax N μ) (gridProjMeasure zMin zMax N ν) ≤
      cramerEDist μ ν := by
  have := isProbabilityMeasure_gridProjMeasure hN hz μ
  have := isProbabilityMeasure_gridProjMeasure hN hz ν
  have hπμ := gridProjMeasure_compl_Icc_eq_zero hN hz.le μ
  have hπν := gridProjMeasure_compl_Icc_eq_zero hN hz.le ν
  have hsq_le : cramerDistSq (gridProjMeasure zMin zMax N μ) (gridProjMeasure zMin zMax N ν) ≤
      ∫ x in zMin..zMax, (cdf μ x - cdf ν x) ^ 2 := by
    rw [cramerDistSq_eq_intervalIntegral hπμ hπν,
      intervalIntegral_grid_partition hN _ (fun _ _ ↦ intervalIntegrable_cdf_sub_sq _ _ _ _),
      intervalIntegral_grid_partition hN _ (fun _ _ ↦ intervalIntegrable_cdf_sub_sq _ _ _ _)]
    exact Finset.sum_le_sum fun k hk_mem ↦
      grid_subinterval_contraction hN hz μ ν (by have := Finset.mem_range.1 hk_mem; omega)
  rw [cramerEDist_eq_ofReal_cramerDist (integrable_cdf_sub_sq_of_compl_Icc_eq_zero hπμ hπν),
    cramerDist_def, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (cramerDistSq_nonneg _ _) (by positivity), cramerEDist_def]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hIoc := (integrableOn_cdf_sub_sq_Icc μ ν zMin zMax).mono_set Ioc_subset_Icc_self
  calc
    ENNReal.ofReal (cramerDistSq (gridProjMeasure zMin zMax N μ) (gridProjMeasure zMin zMax N ν))
      ≤ ENNReal.ofReal (∫ x in zMin..zMax, (cdf μ x - cdf ν x) ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq_le
    _ = ∫⁻ x in Ioc zMin zMax, ENNReal.ofReal ((cdf μ x - cdf ν x) ^ 2) := by
        rw [intervalIntegral.integral_of_le hz.le,
          ofReal_integral_eq_lintegral_ofReal hIoc (ae_of_all _ fun _ ↦ sq_nonneg _)]
    _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((cdf μ x - cdf ν x) ^ 2) := setLIntegral_le_lintegral _ _

/-- **Non-expansiveness ($1$-Lipschitzness) of `gridProjMeasure` in `cramerDist`** under
integrability of `(cdf μ - cdf ν) ^ 2`. -/
theorem cramerDist_gridProjMeasure_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hint : Integrable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2)) :
    cramerDist (gridProjMeasure zMin zMax N μ) (gridProjMeasure zMin zMax N ν) ≤
      cramerDist μ ν := by
  have := isProbabilityMeasure_gridProjMeasure hN hz μ
  have := isProbabilityMeasure_gridProjMeasure hN hz ν
  have hint_π := integrable_cdf_sub_sq_of_compl_Icc_eq_zero
    (gridProjMeasure_compl_Icc_eq_zero hN hz.le μ) (gridProjMeasure_compl_Icc_eq_zero hN hz.le ν)
  have he := cramerEDist_gridProjMeasure_le hN hz μ ν
  rw [cramerEDist_eq_ofReal_cramerDist hint_π, cramerEDist_eq_ofReal_cramerDist hint] at he
  exact (ENNReal.ofReal_le_ofReal_iff (cramerDist_nonneg μ ν)).1 he

private lemma grid_subinterval_quarter_bound {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ} (hk : k + 1 < N) :
    (∫ x in (zMin + (k : ℝ) * gridSpacing zMin zMax N)..
        (zMin + ((k + 1 : ℕ) : ℝ) * gridSpacing zMin zMax N),
        (cdf μ x - cdf (gridProjMeasure zMin zMax N μ) x) ^ 2) ≤
      gridSpacing zMin zMax N / 4 *
        (cdf μ (zMin + ((k + 1 : ℕ) : ℝ) * gridSpacing zMin zMax N) -
          cdf μ (zMin + (k : ℝ) * gridSpacing zMin zMax N)) := by
  obtain ⟨hsp, hstep, hle⟩ := grid_step_bounds hN hz hk
  let k0 : Fin N := ⟨k, by omega⟩; let zk := gridNode zMin zMax N k0
  let zk1 := gridNode zMin zMax N ⟨k + 1, hk⟩
  let m := cdf μ zk; let M := cdf μ zk1
  let c : ℝ := (gridSpacing zMin zMax N)⁻¹ * ∫ t in zk..zk1, cdf μ t
  have hmM : m ≤ M := monotone_cdf μ hle
  have hM1 : M - m ≤ 1 := by linarith [cdf_nonneg μ zk, cdf_le_one μ zk1]
  have hmid : (∫ x in zk..zk1, (cdf μ x - c) ^ 2) ≤
      ∫ x in zk..zk1, (cdf μ x - (m + M) / 2) ^ 2 := by
    have hpyth := intervalIntegral_sq_sub_const_eq (d := (m + M) / 2)
      (intervalIntegrable_cdf μ zk zk1) (intervalIntegrable_cdf_sq μ zk zk1)
      (by rw [hstep, mul_comm, ← mul_assoc, mul_inv_cancel₀ hsp.ne', one_mul])
    have hnn : 0 ≤ ∫ _ in zk..zk1, (c - (m + M) / 2) ^ 2 :=
      intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _
    linarith
  have hint_mid : IntervalIntegrable (fun x : ℝ ↦ (cdf μ x - (m + M) / 2) ^ 2) volume zk zk1 := by
    have hm_mid : Measurable (fun x : ℝ ↦ (cdf μ x - (m + M) / 2) ^ 2) :=
      ((monotone_cdf μ).measurable.sub measurable_const).pow_const 2
    exact intervalIntegrable_of_bound_one hm_mid (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [cdf_nonneg μ zk, cdf_nonneg μ zk1, cdf_le_one μ zk, cdf_le_one μ zk1,
        cdf_nonneg μ t, cdf_le_one μ t]) zk zk1
  have hbound : ∫ x in zk..zk1, (cdf μ x - (m + M) / 2) ^ 2 ≤
      gridSpacing zMin zMax N * ((M - m) / 2) ^ 2 :=
    (intervalIntegral.integral_mono_on hle hint_mid
      (intervalIntegrable_const (c := ((M - m) / 2) ^ 2)) fun x hx ↦ by
        nlinarith [monotone_cdf μ hx.1, monotone_cdf μ hx.2]).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, hstep])
  change (∫ x in zk..zk1, (cdf μ x - cdf (gridProjMeasure zMin zMax N μ) x) ^ 2) ≤
    gridSpacing zMin zMax N / 4 * (M - m)
  rw [intervalIntegral_congr_Ioo hle fun t ht ↦ by
    rw [cdf_gridProjMeasure_eq_intervalIntegral hN hz μ (k := k0) hk ⟨ht.1.le, ht.2⟩]]
  calc
    ∫ x in zk..zk1, (cdf μ x - c) ^ 2 ≤ gridSpacing zMin zMax N * ((M - m) / 2) ^ 2 :=
      hmid.trans hbound
    _ ≤ gridSpacing zMin zMax N * ((M - m) / 4) := mul_le_mul_of_nonneg_left (by nlinarith) hsp.le
    _ = gridSpacing zMin zMax N / 4 * (M - m) := by ring

/-- **Sharp $h / 4$ projection approximation bound.** For any probability measure `μ` supported on
`[zMin, zMax]`, `cramerDistSq μ (gridProjMeasure zMin zMax N μ) ≤ gridSpacing zMin zMax N / 4`.
-/
theorem cramerDistSq_gridProjMeasure_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Icc zMin zMax)ᶜ = 0) :
    cramerDistSq μ (gridProjMeasure zMin zMax N μ) ≤ gridSpacing zMin zMax N / 4 := by
  have := isProbabilityMeasure_gridProjMeasure hN hz μ
  have hsp := gridSpacing_pos hN hz
  rw [cramerDistSq_eq_intervalIntegral hμ (gridProjMeasure_compl_Icc_eq_zero hN hz.le μ),
    intervalIntegral_grid_partition hN _ (fun _ _ ↦ intervalIntegrable_cdf_sub_sq _ _ _ _)]
  let f : ℕ → ℝ := fun k ↦ cdf μ (zMin + (k : ℝ) * gridSpacing zMin zMax N)
  calc
    ∑ k ∈ Finset.range (N - 1),
        ∫ x in (zMin + (k : ℝ) * gridSpacing zMin zMax N)..
          (zMin + ((k + 1 : ℕ) : ℝ) * gridSpacing zMin zMax N),
            (cdf μ x - cdf (gridProjMeasure zMin zMax N μ) x) ^ 2
      ≤ ∑ k ∈ Finset.range (N - 1), gridSpacing zMin zMax N / 4 * (f (k + 1) - f k) :=
        Finset.sum_le_sum fun k hk_mem ↦
          grid_subinterval_quarter_bound hN hz μ (by have := Finset.mem_range.1 hk_mem; omega)
    _ = gridSpacing zMin zMax N / 4 * (f (N - 1) - f 0) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ gridSpacing zMin zMax N / 4 * 1 := by
        gcongr
        have hfN : f (N - 1) = 1 := by
          have hlast : zMin + ((N - 1 : ℕ) : ℝ) * gridSpacing zMin zMax N = zMax :=
            gridNode_last zMin zMax hN
          dsimp [f]; rw [hlast]; exact cdf_eq_one_of_le_of_compl_Icc_eq_zero hμ le_rfl
        linarith [cdf_nonneg μ (zMin + (0 : ℕ) * gridSpacing zMin zMax N)]
    _ = gridSpacing zMin zMax N / 4 := mul_one _

/-- **Idempotency of `gridProjMeasure` on grid-supported probability measures.** Any probability
measure supported on `Set.range (gridNode zMin zMax N)` is fixed by `gridProjMeasure`. -/
theorem gridProjMeasure_eq_self {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.range (gridNode zMin zMax N))ᶜ = 0) :
    gridProjMeasure zMin zMax N μ = μ := by
  have := isProbabilityMeasure_gridProjMeasure hN hz μ
  have hμ_Icc := measure_compl_Icc_of_compl_range hN hz.le hμ
  have hpyth := cramerDistSq_gridProjMeasure_add_eq hN hz hμ_Icc hμ
  rw [cramerDistSq_self] at hpyth
  have hsq0 : cramerDistSq μ (gridProjMeasure zMin zMax N μ) = 0 := by
    linarith [cramerDistSq_nonneg (gridProjMeasure zMin zMax N μ) μ,
      cramerDistSq_nonneg μ (gridProjMeasure zMin zMax N μ)]
  have h0 : cramerDist μ (gridProjMeasure zMin zMax N μ) = 0 := by
    rw [cramerDist_def, hsq0, Real.sqrt_zero]
  exact ((cramerDist_eq_zero_iff_of_compl_Icc_eq_zero hμ_Icc
    (gridProjMeasure_compl_Icc_eq_zero hN hz.le μ)).1 h0).symm

/-- Explicit idempotency `Π_C (Π_C μ) = Π_C μ` for every probability measure `μ` on `ℝ`. -/
theorem gridProjMeasure_idem {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gridProjMeasure zMin zMax N (gridProjMeasure zMin zMax N μ) =
      gridProjMeasure zMin zMax N μ := by
  have := isProbabilityMeasure_gridProjMeasure hN hz μ
  exact gridProjMeasure_eq_self hN hz (gridProjMeasure_compl_range_eq_zero zMin zMax N μ)

end GridCramerProperties

/-! ### 5. Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Non-degenerate separation witness: `cramerDist (Measure.dirac 0) (Measure.dirac 1) = 1`. -/
theorem cramerDist_dirac_zero_one :
    cramerDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
  have h0 : (Measure.dirac (0 : ℝ)) (Icc (0 : ℝ) 1)ᶜ = 0 := by simp
  have h1 : (Measure.dirac (1 : ℝ)) (Icc (0 : ℝ) 1)ᶜ = 0 := by simp
  have hsq : cramerDistSq (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
    rw [cramerDistSq_eq_intervalIntegral h0 h1,
      intervalIntegral_congr_Ioo zero_le_one (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
        rw [TauCeti.Probability.cdf_dirac, TauCeti.Probability.cdf_dirac,
          ite_eq_left hx.1.le, ite_eq_right (not_le.2 hx.2)]; norm_num,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [cramerDist_def, hsq, Real.sqrt_one]

/-- Sharpness witness for the $h / 4$ bound: on `[0, 1]` with `N = 2` (`h = 1`), the midpoint
Dirac `δ_{1/2}` attains `cramerDistSq (Measure.dirac (1 / 2)) (gridProjMeasure 0 1 2 _) = 1 / 4`.
-/
theorem cramerDistSq_dirac_half_gridProjMeasure :
    cramerDistSq (Measure.dirac (1 / 2 : ℝ))
      (gridProjMeasure 0 1 2 (Measure.dirac (1 / 2 : ℝ))) = 1 / 4 := by
  have hN : (2 : ℕ) ≤ 2 := le_rfl; have hz : (0 : ℝ) < 1 := zero_lt_one
  have := isProbabilityMeasure_gridProjMeasure hN hz (Measure.dirac (1 / 2 : ℝ))
  have hμ : (Measure.dirac (1 / 2 : ℝ)) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
      indicator_of_notMem (by simp only [mem_compl_iff, mem_Icc, not_not]; norm_num)]
  rw [cramerDistSq_eq_intervalIntegral hμ
    (gridProjMeasure_compl_Icc_eq_zero hN hz.le (Measure.dirac (1 / 2 : ℝ)))]
  have havg : (gridSpacing 0 1 2)⁻¹ *
      ∫ t in gridNode 0 1 2 ⟨0, by decide⟩..gridNode 0 1 2 ⟨1, by decide⟩,
        cdf (Measure.dirac (1 / 2 : ℝ)) t = 1 / 2 := by
    have hsp : gridSpacing 0 1 2 = 1 := by norm_num [gridSpacing_def]
    rw [hsp, inv_one, one_mul, gridNode_zero 0 1 (by decide), gridNode_last 0 1 hN]
    simp_rw [TauCeti.Probability.cdf_dirac]
    rw [intervalIntegral_ite_le 0 1 (1 / 2 : ℝ) zero_le_one]; norm_num
  have hπ : ∀ x ∈ Ioo (0 : ℝ) 1,
      cdf (gridProjMeasure 0 1 2 (Measure.dirac (1 / 2 : ℝ))) x = 1 / 2 := fun x hx ↦ by
    have hx' : x ∈ Ico (gridNode 0 1 2 ⟨0, by decide⟩) (gridNode 0 1 2 ⟨1, by decide⟩) := by
      rw [gridNode_zero 0 1 (by decide), gridNode_last 0 1 hN]; exact ⟨hx.1.le, hx.2⟩
    exact (cdf_gridProjMeasure_eq_intervalIntegral hN hz (Measure.dirac (1 / 2 : ℝ))
      (k := ⟨0, by decide⟩) (by decide) hx').trans havg
  rw [intervalIntegral_congr_Ioo zero_le_one (g := fun _ ↦ (1 / 4 : ℝ)) fun x hx ↦ by
      rw [hπ x hx, TauCeti.Probability.cdf_dirac]; split_ifs <;> norm_num,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Sharpness witness showing `μ (Icc zMin zMax)ᶜ = 0` is essential in
`cramerDistSq_gridProjMeasure_le`: for `μ = Measure.dirac 2` on `[0, 1]` with `N = 2`
(`h / 4 = 1 / 4`), `gridProjMeasure 0 1 2 (Measure.dirac 2) = Measure.dirac 1` and
`cramerDistSq = 1 > 1 / 4`. -/
theorem cramerDistSq_dirac_two_gridProjMeasure :
    cramerDistSq (Measure.dirac (2 : ℝ))
      (gridProjMeasure 0 1 2 (Measure.dirac (2 : ℝ))) = 1 := by
  have hN : (2 : ℕ) ≤ 2 := le_rfl; have hz : (0 : ℝ) < 1 := zero_lt_one
  have hπ_eq : gridProjMeasure 0 1 2 (Measure.dirac (2 : ℝ)) = Measure.dirac 1 := by
    rw [gridProjMeasure_def, finiteProbMeasure_def, Fin.sum_univ_two]
    have hw0 : gridProjWeights 0 1 2 (Measure.dirac (2 : ℝ)) 0 = 0 := by
      rw [gridProjWeights_dirac, gridProjPointWeight_of_last_le hN hz (by norm_num : (1 : ℝ) ≤ 2)]
      simp
    have hw1 : gridProjWeights 0 1 2 (Measure.dirac (2 : ℝ)) 1 = 1 := by
      rw [gridProjWeights_dirac, gridProjPointWeight_of_last_le hN hz (by norm_num : (1 : ℝ) ≤ 2)]
      simp
    have hz1 : gridNode 0 1 2 1 = 1 := gridNode_last 0 1 hN
    rw [hw0, hw1, hz1, ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one, one_smul]
  rw [hπ_eq]
  have h1 : (Measure.dirac (1 : ℝ)) (Icc (1 : ℝ) 2)ᶜ = 0 := by simp
  have h2 : (Measure.dirac (2 : ℝ)) (Icc (1 : ℝ) 2)ᶜ = 0 := by simp
  rw [cramerDistSq_eq_intervalIntegral h2 h1,
    intervalIntegral_congr_Ioo (by norm_num : (1 : ℝ) ≤ 2) (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
      rw [TauCeti.Probability.cdf_dirac, TauCeti.Probability.cdf_dirac,
        ite_eq_right (not_le.2 hx.2), ite_eq_left hx.1.le]; norm_num,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

end Witnesses

end

end

end MeasureTheory

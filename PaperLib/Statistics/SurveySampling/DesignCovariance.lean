module

public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Mathlib.Probability.Moments.Covariance

/-!
# Finite-Population Design Covariance, Variance Estimation, and Hájek Ratio Means

This module extends `PaperLib.Statistics.SurveySampling.HorvitzThompson` with general
finite-population design covariance and variance theory for arbitrary without-replacement
sampling designs:

1. **Second-order inclusion probabilities** (`ProbabilityTheory.secondOrderInclusionProb`):
   pairwise inclusion probabilities $\pi_{ij} = \mu(\{\omega : i \in S(\omega) \wedge j \in
   S(\omega)\})$ and their basic bounds, symmetry, and diagonal reduction $\pi_{ii} = \pi_i$.
2. **Hájek ratio-normalized mean estimator** (`ProbabilityTheory.hajekMeanEst`):
   self-normalized weighted sample mean with constant preservation, linearity, and bridge to
   `ProbabilityTheory.horvitzThompsonEst` when the inverse inclusion weights sum to $|U|$.
3. **Exact finite-population design covariance and variance**
   (`ProbabilityTheory.covariance_horvitzThompsonEst_eq_sum`,
   `ProbabilityTheory.variance_horvitzThompsonEst_eq_sum`):
   closed-form Horvitz--Thompson covariance and variance decompositions in terms of
   $\pi_{ij} - \pi_i \pi_j$.
4. **Design-unbiased Horvitz--Thompson covariance and variance estimators**
   (`ProbabilityTheory.horvitzThompsonCovEst`, `ProbabilityTheory.horvitzThompsonVarEst`,
   `ProbabilityTheory.integral_horvitzThompsonCovEst`,
   `ProbabilityTheory.integral_horvitzThompsonVarEst`):
   Särndal--Swensson--Wretman design-unbiased sample estimators whenever $\pi_{ij} > 0$ for all
   pairs $(i, j)$.
5. **Uniform subset sampling and concrete non-vacuity witness**
   (`ProbabilityTheory.secondOrderInclusionProb_uniformSubsetMeasure_eq`,
   `ProbabilityTheory.secondOrderInclusionProb_uniformSubsetMeasure_ne`,
   `ProbabilityTheory.secondOrderInclusionProb_uniformSubsetMeasure_pos`,
   `ProbabilityTheory.hajekMeanEst_uniformSubsetMeasure_eq`,
   `ProbabilityTheory.exists_uniformSubsetMeasure_fin3_cov_witness`):
   closed-form pairwise inclusion probabilities under `ProbabilityTheory.uniformSubsetMeasure` and
   a concrete `Fin 3`, $q = 2$ witness verifying strictly positive $\pi_{ij}$, self-weight
   normalization of `hajekMeanEst`, and unbiased covariance and variance estimation.

## Main declarations

* `ProbabilityTheory.secondOrderInclusionProb`, `ProbabilityTheory.secondOrderInclusionProb_def`,
  `ProbabilityTheory.secondOrderInclusionProb_apply`,
  `ProbabilityTheory.secondOrderInclusionProb_self`,
  `ProbabilityTheory.secondOrderInclusionProb_symm`,
  `ProbabilityTheory.secondOrderInclusionProb_nonneg`,
  `ProbabilityTheory.secondOrderInclusionProb_le_one`,
  `ProbabilityTheory.secondOrderInclusionProb_le_left`,
  `ProbabilityTheory.secondOrderInclusionProb_le_right`.
* `ProbabilityTheory.hajekMeanEst`, `ProbabilityTheory.hajekMeanEst_def`,
  `ProbabilityTheory.hajekMeanEst_apply`, `ProbabilityTheory.hajekMeanEst_const`,
  `ProbabilityTheory.hajekMeanEst_zero`, `ProbabilityTheory.hajekMeanEst_add`,
  `ProbabilityTheory.hajekMeanEst_smul`,
  `ProbabilityTheory.hajekMeanEst_eq_horvitzThompsonEst_div`.
* `ProbabilityTheory.covariance_horvitzThompsonEst_eq_sum`,
  `ProbabilityTheory.variance_horvitzThompsonEst_eq_sum`.
* `ProbabilityTheory.horvitzThompsonCovEst`, `ProbabilityTheory.horvitzThompsonCovEst_def`,
  `ProbabilityTheory.horvitzThompsonCovEst_apply`, `ProbabilityTheory.horvitzThompsonCovEst_symm`,
  `ProbabilityTheory.horvitzThompsonCovEst_zero_left`,
  `ProbabilityTheory.horvitzThompsonCovEst_zero_right`,
  `ProbabilityTheory.measurable_horvitzThompsonCovEst`,
  `ProbabilityTheory.integrable_horvitzThompsonCovEst`,
  `ProbabilityTheory.horvitzThompsonVarEst`, `ProbabilityTheory.horvitzThompsonVarEst_def`,
  `ProbabilityTheory.horvitzThompsonVarEst_apply`,
  `ProbabilityTheory.horvitzThompsonVarEst_zero`,
  `ProbabilityTheory.measurable_horvitzThompsonVarEst`,
  `ProbabilityTheory.integrable_horvitzThompsonVarEst`,
  `ProbabilityTheory.integral_horvitzThompsonCovEst`,
  `ProbabilityTheory.integral_horvitzThompsonVarEst`.
* `ProbabilityTheory.secondOrderInclusionProb_uniformSubsetMeasure_eq`,
  `ProbabilityTheory.secondOrderInclusionProb_uniformSubsetMeasure_ne`,
  `ProbabilityTheory.secondOrderInclusionProb_uniformSubsetMeasure_pos`,
  `ProbabilityTheory.hajekMeanEst_uniformSubsetMeasure_eq`,
  `ProbabilityTheory.exists_uniformSubsetMeasure_fin3_cov_witness`.

## References

* William Acero, Isabel Molina, J. Miguel Marín, *Small Area Estimation of General Indicators in
  Off-Census Years*, arXiv:2510.10812 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Second-order inclusion probabilities -/

section SecondOrderInclusion

/-- Second-order inclusion probability `π_{ij} = μ {ω | i ∈ S ω ∧ j ∈ S ω}` of a pair of
elements `i, j : U` under sampling design `S : Ω → Finset U` and measure `μ`. -/
noncomputable def secondOrderInclusionProb {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (i j : U) : ℝ :=
  μ.real {ω | i ∈ S ω ∧ j ∈ S ω}

/-- Definitional unfolding of `ProbabilityTheory.secondOrderInclusionProb`. -/
theorem secondOrderInclusionProb_def {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) :
    secondOrderInclusionProb μ S = fun i j ↦ μ.real {ω | i ∈ S ω ∧ j ∈ S ω} := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.secondOrderInclusionProb`. -/
@[simp, grind =]
theorem secondOrderInclusionProb_apply {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (i j : U) :
    secondOrderInclusionProb μ S i j = μ.real {ω | i ∈ S ω ∧ j ∈ S ω} := by rfl

/-- On the diagonal `i = j`, the second-order inclusion probability reduces to the first-order
inclusion probability `inclusionProb μ S i`. -/
theorem secondOrderInclusionProb_self {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (i : U) :
    secondOrderInclusionProb μ S i i = inclusionProb μ S i := by
  rw [secondOrderInclusionProb_apply, inclusionProb_def]
  congr 1; ext ω; simp

/-- Second-order inclusion probabilities are symmetric in `(i, j)`. -/
theorem secondOrderInclusionProb_symm {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (i j : U) :
    secondOrderInclusionProb μ S i j = secondOrderInclusionProb μ S j i := by
  rw [secondOrderInclusionProb_apply, secondOrderInclusionProb_apply]
  congr 1; ext ω; exact and_comm

/-- Second-order inclusion probabilities are nonnegative. -/
theorem secondOrderInclusionProb_nonneg {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (i j : U) :
    0 ≤ secondOrderInclusionProb μ S i j :=
  measureReal_nonneg

/-- On a probability space, every second-order inclusion probability is at most `1`. -/
theorem secondOrderInclusionProb_le_one {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Finset U) (i j : U) :
    secondOrderInclusionProb μ S i j ≤ 1 :=
  measureReal_le_one

/-- On a finite measure space, `π_{ij} ≤ π_i`. -/
theorem secondOrderInclusionProb_le_left {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Ω → Finset U) (i j : U) :
    secondOrderInclusionProb μ S i j ≤ inclusionProb μ S i := by
  rw [secondOrderInclusionProb_apply, inclusionProb_def]
  exact measureReal_mono fun _ h ↦ h.1

/-- On a finite measure space, `π_{ij} ≤ π_j`. -/
theorem secondOrderInclusionProb_le_right {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Ω → Finset U) (i j : U) :
    secondOrderInclusionProb μ S i j ≤ inclusionProb μ S j := by
  rw [secondOrderInclusionProb_apply, inclusionProb_def]
  exact measureReal_mono fun _ h ↦ h.2

end SecondOrderInclusion

/-! ### 2. Hájek self-normalized mean estimator -/

section HajekMean

/-- Hájek self-normalized weighted sample mean estimator
`(∑ i ∈ S ω, w ω i)⁻¹ * ∑ i ∈ S ω, w ω i * f i`. -/
noncomputable def hajekMeanEst {Ω U : Type*}
    (w : Ω → U → ℝ) (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ S ω, w ω i)⁻¹ * ∑ i ∈ S ω, w ω i * f i

/-- Definitional unfolding of `ProbabilityTheory.hajekMeanEst`. -/
theorem hajekMeanEst_def {Ω U : Type*}
    (w : Ω → U → ℝ) (S : Ω → Finset U) (f : U → ℝ) :
    hajekMeanEst w S f = fun ω ↦ (∑ i ∈ S ω, w ω i)⁻¹ * ∑ i ∈ S ω, w ω i * f i := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.hajekMeanEst`. -/
@[simp, grind =]
theorem hajekMeanEst_apply {Ω U : Type*}
    (w : Ω → U → ℝ) (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) :
    hajekMeanEst w S f ω = (∑ i ∈ S ω, w ω i)⁻¹ * ∑ i ∈ S ω, w ω i * f i := by rfl

/-- On any sample with nonzero total weight `∑ i ∈ S ω, w ω i ≠ 0`, `ProbabilityTheory.hajekMeanEst`
preserves constant target functions. -/
theorem hajekMeanEst_const {Ω U : Type*} {w : Ω → U → ℝ} {S : Ω → Finset U} {ω : Ω}
    (hw : ∑ i ∈ S ω, w ω i ≠ 0) (c : ℝ) :
    hajekMeanEst w S (fun _ ↦ c) ω = c := by
  rw [hajekMeanEst_apply, ← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- `ProbabilityTheory.hajekMeanEst` vanishes on the zero function. -/
theorem hajekMeanEst_zero {Ω U : Type*}
    (w : Ω → U → ℝ) (S : Ω → Finset U) (ω : Ω) :
    hajekMeanEst w S 0 ω = 0 := by
  simp [hajekMeanEst_apply]

/-- Additivity of `ProbabilityTheory.hajekMeanEst` in the target function. -/
theorem hajekMeanEst_add {Ω U : Type*}
    (w : Ω → U → ℝ) (S : Ω → Finset U) (f g : U → ℝ) (ω : Ω) :
    hajekMeanEst w S (f + g) ω = hajekMeanEst w S f ω + hajekMeanEst w S g ω := by
  simp only [hajekMeanEst_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `ProbabilityTheory.hajekMeanEst` in the target function. -/
theorem hajekMeanEst_smul {Ω U : Type*}
    (w : Ω → U → ℝ) (S : Ω → Finset U) (c : ℝ) (f : U → ℝ) (ω : Ω) :
    hajekMeanEst w S (c • f) ω = c * hajekMeanEst w S f ω := by
  simp only [hajekMeanEst_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ (by ring : w ω i * (c * f i) = c * (w ω i * f i)),
    ← Finset.mul_sum]
  ring

/-- **Self-weight normalization bridge**: when inverse inclusion weights sum to `Fintype.card U` on
the sample `S ω`, the Hájek mean estimator equals `(Fintype.card U : ℝ)⁻¹` times the
Horvitz--Thompson total estimator. -/
theorem hajekMeanEst_eq_horvitzThompsonEst_div {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) {ω : Ω}
    (hsum : ∑ i ∈ S ω, (inclusionProb μ S i)⁻¹ = (Fintype.card U : ℝ)) :
    hajekMeanEst (fun _ i ↦ (inclusionProb μ S i)⁻¹) S f ω =
      (Fintype.card U : ℝ)⁻¹ * horvitzThompsonEst μ S f ω := by
  rw [hajekMeanEst_apply, hsum, horvitzThompsonEst_def]

end HajekMean

/-! ### 3. Exact finite-population design covariance and variance formulas -/

section DesignCovarianceFormula

private noncomputable def htSummand {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) (i : U) (ω : Ω) : ℝ :=
  {ω' | i ∈ S ω'}.indicator (fun _ ↦ (inclusionProb μ S i)⁻¹ * f i) ω

private lemma horvitzThompsonEst_eq_sum_htSummand {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) :
    horvitzThompsonEst μ S f = fun ω ↦ ∑ i : U, htSummand μ S f i ω := by
  classical
  ext ω
  rw [horvitzThompsonEst_def]
  have hsub : S ω = Finset.univ.filter (fun i : U ↦ i ∈ S ω) := by ext i; simp
  conv_lhs => rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S ω <;> simp [htSummand, hi]

private lemma memLp_htSummand {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → Finset U} (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (f : U → ℝ) (i : U) :
    MemLp (htSummand μ S f i) 2 μ := by
  have hmeas : Measurable (htSummand μ S f i) := measurable_const.indicator (hS i)
  refine MemLp.of_bound hmeas.aestronglyMeasurable |(inclusionProb μ S i)⁻¹ * f i|
    (ae_of_all _ fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs, htSummand] using
    norm_indicator_le_norm_self (fun _ ↦ (inclusionProb μ S i)⁻¹ * f i) ω

private lemma integral_htSummand {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → Finset U} (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    {f : U → ℝ} (hf : ∀ ℓ, f ℓ ≠ 0 → 0 < inclusionProb μ S ℓ) (i : U) :
    ∫ ω, htSummand μ S f i ω ∂μ = f i := by
  rw [show htSummand μ S f i =
      {ω' | i ∈ S ω'}.indicator (fun _ ↦ (inclusionProb μ S i)⁻¹ * f i) from rfl,
    integral_indicator (hS i), setIntegral_const, smul_eq_mul, ← inclusionProb_def]
  by_cases hfi : f i = 0
  · simp [hfi]
  · rw [← mul_assoc, mul_inv_cancel₀ (hf i hfi).ne', one_mul]

private lemma integral_htSummand_mul {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → Finset U} (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (f g : U → ℝ) (i j : U) :
    ∫ ω, (htSummand μ S f i * htSummand μ S g j) ω ∂μ =
      secondOrderInclusionProb μ S i j *
        (((inclusionProb μ S i)⁻¹ * f i) * ((inclusionProb μ S j)⁻¹ * g j)) := by
  have hmeas : MeasurableSet {ω | i ∈ S ω ∧ j ∈ S ω} := (hS i).inter (hS j)
  have heq : htSummand μ S f i * htSummand μ S g j =
      {ω' | i ∈ S ω' ∧ j ∈ S ω'}.indicator
        (fun _ ↦ ((inclusionProb μ S i)⁻¹ * f i) * ((inclusionProb μ S j)⁻¹ * g j)) := by
    ext ω
    simp only [Pi.mul_apply, htSummand]
    by_cases hi : i ∈ S ω <;> by_cases hj : j ∈ S ω <;> simp [hi, hj]
  rw [heq, integral_indicator hmeas, setIntegral_const, smul_eq_mul,
    ← secondOrderInclusionProb_apply]

/-- **Exact finite-population design covariance formula for the Horvitz--Thompson estimator**:
for any sampling design `S` over a finite universe `U` with measurable inclusion events and
positive inclusion probabilities on the supports of `f` and `g`,
`cov[HT f, HT g; μ] = ∑ i, ∑ j, ((π_{ij} - π_i * π_j) / (π_i * π_j)) * (f i * g j)`. -/
theorem covariance_horvitzThompsonEst_eq_sum {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    {f g : U → ℝ} (hf : ∀ ℓ, f ℓ ≠ 0 → 0 < inclusionProb μ S ℓ)
    (hg : ∀ ℓ, g ℓ ≠ 0 → 0 < inclusionProb μ S ℓ) :
    cov[horvitzThompsonEst μ S f, horvitzThompsonEst μ S g; μ] =
      ∑ i : U, ∑ j : U,
        ((secondOrderInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j) /
          (inclusionProb μ S i * inclusionProb μ S j)) * (f i * g j) := by
  rw [horvitzThompsonEst_eq_sum_htSummand μ S f, horvitzThompsonEst_eq_sum_htSummand μ S g,
    covariance_fun_sum_fun_sum (memLp_htSummand hS f) (memLp_htSummand hS g)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_eq_sub (memLp_htSummand hS f i) (memLp_htSummand hS g j),
    integral_htSummand_mul hS f g i j, integral_htSummand hS hf i, integral_htSummand hS hg j]
  by_cases hfi : f i = 0
  · simp [hfi]
  · by_cases hgj : g j = 0
    · simp [hgj]
    · have hπi : inclusionProb μ S i ≠ 0 := (hf i hfi).ne'
      have hπj : inclusionProb μ S j ≠ 0 := (hg j hgj).ne'
      field_simp [hπi, hπj]

/-- **Exact finite-population design variance formula for the Horvitz--Thompson estimator**:
specializing `ProbabilityTheory.covariance_horvitzThompsonEst_eq_sum` to `g = f`. -/
theorem variance_horvitzThompsonEst_eq_sum {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    {f : U → ℝ} (hπ : ∀ ℓ, f ℓ ≠ 0 → 0 < inclusionProb μ S ℓ) :
    Var[horvitzThompsonEst μ S f; μ] =
      ∑ i : U, ∑ j : U,
        ((secondOrderInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j) /
          (inclusionProb μ S i * inclusionProb μ S j)) * (f i * f j) := by
  rw [← covariance_self (measurable_horvitzThompsonEst hS f).aemeasurable]
  exact covariance_horvitzThompsonEst_eq_sum hS hπ hπ

end DesignCovarianceFormula

/-! ### 4. Horvitz--Thompson design-based covariance and variance estimators -/

section DesignCovarianceEstimators

/-- Design-based Horvitz--Thompson covariance estimator (Särndal--Swensson--Wretman 1992):
`∑ i ∈ S ω, ∑ j ∈ S ω, ((π_{ij} - π_i * π_j) / π_{ij}) * ((f i / π_i) * (g j / π_j))`. -/
noncomputable def horvitzThompsonCovEst {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f g : U → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ S ω, ∑ j ∈ S ω,
    ((secondOrderInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j) /
      secondOrderInclusionProb μ S i j) *
      ((f i / inclusionProb μ S i) * (g j / inclusionProb μ S j))

/-- Definitional unfolding of `ProbabilityTheory.horvitzThompsonCovEst`. -/
theorem horvitzThompsonCovEst_def {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f g : U → ℝ) :
    horvitzThompsonCovEst μ S f g = fun ω ↦
      ∑ i ∈ S ω, ∑ j ∈ S ω,
        ((secondOrderInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j) /
          secondOrderInclusionProb μ S i j) *
          ((f i / inclusionProb μ S i) * (g j / inclusionProb μ S j)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.horvitzThompsonCovEst`. -/
@[simp, grind =]
theorem horvitzThompsonCovEst_apply {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f g : U → ℝ) (ω : Ω) :
    horvitzThompsonCovEst μ S f g ω =
      ∑ i ∈ S ω, ∑ j ∈ S ω,
        ((secondOrderInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j) /
          secondOrderInclusionProb μ S i j) *
          ((f i / inclusionProb μ S i) * (g j / inclusionProb μ S j)) := by rfl

/-- Symmetry of `ProbabilityTheory.horvitzThompsonCovEst` in `(f, g)`. -/
theorem horvitzThompsonCovEst_symm {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f g : U → ℝ) :
    horvitzThompsonCovEst μ S f g = horvitzThompsonCovEst μ S g f := by
  ext ω
  simp only [horvitzThompsonCovEst_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [secondOrderInclusionProb_symm]
  ring

/-- `ProbabilityTheory.horvitzThompsonCovEst` vanishes when its left target function is `0`. -/
theorem horvitzThompsonCovEst_zero_left {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (g : U → ℝ) (ω : Ω) :
    horvitzThompsonCovEst μ S 0 g ω = 0 := by
  simp [horvitzThompsonCovEst_apply]

/-- `ProbabilityTheory.horvitzThompsonCovEst` vanishes when its right target function is `0`. -/
theorem horvitzThompsonCovEst_zero_right {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) :
    horvitzThompsonCovEst μ S f 0 ω = 0 := by
  simp [horvitzThompsonCovEst_apply]

private lemma horvitzThompsonCovEst_eq_fun_sum_univ_indicator {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] (μ : Measure Ω) (S : Ω → Finset U) (f g : U → ℝ) :
    horvitzThompsonCovEst μ S f g = fun ω ↦ ∑ i : U, ∑ j : U,
      {ω' | i ∈ S ω' ∧ j ∈ S ω'}.indicator
        (fun _ ↦ ((secondOrderInclusionProb μ S i j -
          inclusionProb μ S i * inclusionProb μ S j) / secondOrderInclusionProb μ S i j) *
          ((f i / inclusionProb μ S i) * (g j / inclusionProb μ S j))) ω := by
  classical
  ext ω
  rw [horvitzThompsonCovEst_apply]
  have hsub : S ω = Finset.univ.filter (fun ℓ : U ↦ ℓ ∈ S ω) := by ext ℓ; simp
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S ω
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S ω <;> simp [hi, hj]
  · simp [hi]

/-- Measurability of `ProbabilityTheory.horvitzThompsonCovEst` over a finite universe when each
element-inclusion event is measurable. -/
theorem measurable_horvitzThompsonCovEst {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} {S : Ω → Finset U} (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (f g : U → ℝ) :
    Measurable (horvitzThompsonCovEst μ S f g) := by
  let _ := Fintype.ofFinite U
  rw [horvitzThompsonCovEst_eq_fun_sum_univ_indicator]
  refine Finset.measurable_fun_sum Finset.univ fun i _ ↦
    Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
  exact measurable_const.indicator ((hS i).inter (hS j))

/-- Integrability of `ProbabilityTheory.horvitzThompsonCovEst` on any finite measure space over a
finite universe when each element-inclusion event is measurable. -/
theorem integrable_horvitzThompsonCovEst {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f g : U → ℝ) :
    Integrable (horvitzThompsonCovEst μ S f g) μ := by
  let _ := Fintype.ofFinite U
  rw [horvitzThompsonCovEst_eq_fun_sum_univ_indicator]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  exact (integrable_const _).indicator ((hS i).inter (hS j))

/-- Design-based Horvitz--Thompson variance estimator, defined as the diagonal specialization
`horvitzThompsonCovEst μ S f f`. -/
noncomputable def horvitzThompsonVarEst {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) : ℝ :=
  horvitzThompsonCovEst μ S f f ω

/-- Definitional unfolding of `ProbabilityTheory.horvitzThompsonVarEst`. -/
theorem horvitzThompsonVarEst_def {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) :
    horvitzThompsonVarEst μ S f = horvitzThompsonCovEst μ S f f := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.horvitzThompsonVarEst`. -/
@[simp, grind =]
theorem horvitzThompsonVarEst_apply {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) :
    horvitzThompsonVarEst μ S f ω = horvitzThompsonCovEst μ S f f ω := by rfl

/-- `ProbabilityTheory.horvitzThompsonVarEst` vanishes on the zero function. -/
theorem horvitzThompsonVarEst_zero {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (ω : Ω) :
    horvitzThompsonVarEst μ S 0 ω = 0 :=
  horvitzThompsonCovEst_zero_left μ S 0 ω

/-- Measurability of `ProbabilityTheory.horvitzThompsonVarEst` over a finite universe. -/
theorem measurable_horvitzThompsonVarEst {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} {S : Ω → Finset U} (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (f : U → ℝ) :
    Measurable (horvitzThompsonVarEst μ S f) :=
  measurable_horvitzThompsonCovEst hS f f

/-- Integrability of `ProbabilityTheory.horvitzThompsonVarEst` on a finite measure space. -/
theorem integrable_horvitzThompsonVarEst {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) :
    Integrable (horvitzThompsonVarEst μ S f) μ :=
  integrable_horvitzThompsonCovEst hS f f

/-- **Design-unbiasedness of the Horvitz--Thompson covariance estimator**: whenever every first- and
second-order inclusion probability is strictly positive,
`∫ ω, horvitzThompsonCovEst μ S f g ω ∂μ` equals
`cov[horvitzThompsonEst μ S f, horvitzThompsonEst μ S g; μ]`. -/
theorem integral_horvitzThompsonCovEst {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (hπ : ∀ ℓ, 0 < inclusionProb μ S ℓ)
    (hπ₂ : ∀ i j, 0 < secondOrderInclusionProb μ S i j) (f g : U → ℝ) :
    ∫ ω, horvitzThompsonCovEst μ S f g ω ∂μ =
      cov[horvitzThompsonEst μ S f, horvitzThompsonEst μ S g; μ] := by
  let _ := Fintype.ofFinite U
  have hS₂ : ∀ i j : U, MeasurableSet {ω' | i ∈ S ω' ∧ j ∈ S ω'} := fun i j ↦
    (hS i).inter (hS j)
  rw [horvitzThompsonCovEst_eq_fun_sum_univ_indicator]
  dsimp only
  rw [covariance_horvitzThompsonEst_eq_sum hS (fun ℓ _ ↦ hπ ℓ) (fun ℓ _ ↦ hπ ℓ),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_const _).indicator (hS₂ i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hS₂ i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator (hS₂ i j), setIntegral_const, smul_eq_mul,
    ← secondOrderInclusionProb_apply]
  have hπi : inclusionProb μ S i ≠ 0 := (hπ i).ne'
  have hπj : inclusionProb μ S j ≠ 0 := (hπ j).ne'
  have hπij : secondOrderInclusionProb μ S i j ≠ 0 := (hπ₂ i j).ne'
  field_simp [hπi, hπj, hπij]

/-- **Design-unbiasedness of the Horvitz--Thompson variance estimator**: whenever every first- and
second-order inclusion probability is strictly positive,
`∫ ω, horvitzThompsonVarEst μ S f ω ∂μ = Var[horvitzThompsonEst μ S f; μ]`. -/
theorem integral_horvitzThompsonVarEst {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (hπ : ∀ ℓ, 0 < inclusionProb μ S ℓ)
    (hπ₂ : ∀ i j, 0 < secondOrderInclusionProb μ S i j) (f : U → ℝ) :
    ∫ ω, horvitzThompsonVarEst μ S f ω ∂μ = Var[horvitzThompsonEst μ S f; μ] := by
  rw [horvitzThompsonVarEst_def, integral_horvitzThompsonCovEst hS hπ hπ₂ f f,
    covariance_self (measurable_horvitzThompsonEst hS f).aemeasurable]

end DesignCovarianceEstimators

/-! ### 5. Uniform subset sampling pairwise inclusion probabilities and witness -/

section UniformSubsetPairwise

/-- Under uniform `q`-subset sampling on `U` (`1 ≤ q ≤ Fintype.card U`), the diagonal
second-order inclusion probability equals `q / Fintype.card U`. -/
theorem secondOrderInclusionProb_uniformSubsetMeasure_eq {U : Type*} [Fintype U] {q : ℕ}
    (hq1 : 1 ≤ q) (hqN : q ≤ Fintype.card U) (i : U) :
    secondOrderInclusionProb (uniformSubsetMeasure U q) id i i =
      (q : ℝ) / (Fintype.card U : ℝ) := by
  rw [secondOrderInclusionProb_self, inclusionProb_uniformSubsetMeasure hq1 hqN i]

/-- Under uniform `q`-subset sampling on `U` (`2 ≤ q ≤ Fintype.card U`), distinct elements `i ≠ j`
have second-order inclusion probability `(q * (q - 1)) / (N * (N - 1))`. -/
theorem secondOrderInclusionProb_uniformSubsetMeasure_ne {U : Type*} [Fintype U] {q : ℕ}
    (hq2 : 2 ≤ q) (hqN : q ≤ Fintype.card U) {i j : U} (hij : i ≠ j) :
    secondOrderInclusionProb (uniformSubsetMeasure U q) id i j =
      ((q : ℝ) * ((q : ℝ) - 1)) /
        ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  classical
  have hN2 : 2 ≤ Fintype.card U := hq2.trans hqN
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hN2
    linarith
  have hch_ne : (Nat.choose (Fintype.card U) q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hqN).ne'
  have hchooseN1 :
      Fintype.card U * Nat.choose (Fintype.card U - 1) (q - 1) =
        q * Nat.choose (Fintype.card U) q := by
    have h := Nat.add_one_mul_choose_eq (Fintype.card U - 1) (q - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
    linarith
  have hchooseN2 :
      (Fintype.card U - 1) * Nat.choose (Fintype.card U - 2) (q - 2) =
        (q - 1) * Nat.choose (Fintype.card U - 1) (q - 1) := by
    have h := Nat.add_one_mul_choose_eq (Fintype.card U - 2) (q - 2)
    rw [show Fintype.card U - 2 + 1 = Fintype.card U - 1 by omega,
      show q - 2 + 1 = q - 1 by omega] at h
    linarith
  have hchooseNat :
      Fintype.card U * (Fintype.card U - 1) * Nat.choose (Fintype.card U - 2) (q - 2) =
        q * (q - 1) * Nat.choose (Fintype.card U) q := by
    calc Fintype.card U * (Fintype.card U - 1) * Nat.choose (Fintype.card U - 2) (q - 2)
        = Fintype.card U * ((Fintype.card U - 1) * Nat.choose (Fintype.card U - 2) (q - 2)) :=
          Nat.mul_assoc _ _ _
      _ = Fintype.card U * ((q - 1) * Nat.choose (Fintype.card U - 1) (q - 1)) := by
          rw [hchooseN2]
      _ = (q - 1) * (Fintype.card U * Nat.choose (Fintype.card U - 1) (q - 1)) := by ring
      _ = (q - 1) * (q * Nat.choose (Fintype.card U) q) := by rw [hchooseN1]
      _ = q * (q - 1) * Nat.choose (Fintype.card U) q := by ring
  have hchooseR :
      (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) *
          (Nat.choose (Fintype.card U - 2) (q - 2) : ℝ) =
        (q : ℝ) * ((q : ℝ) - 1) * (Nat.choose (Fintype.card U) q : ℝ) := by
    have h1 : ((Fintype.card U - 1 : ℕ) : ℝ) = (Fintype.card U : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h1, ← h2]
    exact_mod_cast hchooseNat
  have hset : {S : Finset U | i ∈ S ∧ j ∈ S} =
      ((Finset.univ.filter (fun S : Finset U ↦ i ∈ S ∧ j ∈ S) : Finset (Finset U)) :
        Set (Finset U)) := by
    ext S; simp
  have hinter : ((Finset.univ : Finset U).powersetCard q) ∩
      Finset.univ.filter (fun S : Finset U ↦ i ∈ S ∧ j ∈ S) =
      ((Finset.univ : Finset U).powersetCard q).filter ({i, j} ⊆ ·) := by
    ext S; simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hcard_num : #(((Finset.univ : Finset U).powersetCard q).filter ({i, j} ⊆ ·)) =
      Nat.choose (Fintype.card U - 2) (q - 2) := by
    rw [Finset.card_filter_powersetCard_subset {i, j} Finset.univ q (Finset.subset_univ _)
      (by rw [Finset.card_pair hij]; exact hq2), Finset.card_pair hij, Finset.card_univ]
  rw [secondOrderInclusionProb_apply]
  change (uniformSubsetMeasure U q).real {S : Finset U | i ∈ S ∧ j ∈ S} = _
  rw [uniformSubsetMeasure_def, Measure.real, hset, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter, hcard_num, Finset.card_powersetCard,
    Finset.card_univ]
  field_simp [hN_ne, hN1_ne, hch_ne]
  linarith

/-- For `2 ≤ q ≤ Fintype.card U`, all second-order inclusion probabilities under
`uniformSubsetMeasure U q` are strictly positive. -/
theorem secondOrderInclusionProb_uniformSubsetMeasure_pos {U : Type*} [Fintype U] {q : ℕ}
    (hq2 : 2 ≤ q) (hqN : q ≤ Fintype.card U) (i j : U) :
    0 < secondOrderInclusionProb (uniformSubsetMeasure U q) id i j := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast (hq2.trans hqN)
    linarith
  by_cases hij : i = j
  · subst hij
    rw [secondOrderInclusionProb_uniformSubsetMeasure_eq (by omega) hqN i]
    positivity
  · rw [secondOrderInclusionProb_uniformSubsetMeasure_ne hq2 hqN hij]
    positivity

/-- Under uniform `q`-subset sampling (`1 ≤ q ≤ Fintype.card U`), on every `q`-element subset
`S`, the Hájek mean estimator with inverse inclusion weights equals `(Fintype.card U : ℝ)⁻¹` times
the Horvitz--Thompson estimator. -/
theorem hajekMeanEst_uniformSubsetMeasure_eq {U : Type*} [Fintype U] {q : ℕ}
    (hq1 : 1 ≤ q) (hqN : q ≤ Fintype.card U) (f : U → ℝ)
    {S : Finset U} (hS : S ∈ (Finset.univ : Finset U).powersetCard q) :
    hajekMeanEst (fun _ i ↦ (inclusionProb (uniformSubsetMeasure U q) id i)⁻¹) id f S =
      (Fintype.card U : ℝ)⁻¹ *
        horvitzThompsonEst (uniformSubsetMeasure U q) id f S := by
  refine hajekMeanEst_eq_horvitzThompsonEst_div (uniformSubsetMeasure U q) id f ?_
  have hcard : #S = q := (Finset.mem_powersetCard.mp hS).2
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i ∈ S, (inclusionProb (uniformSubsetMeasure U q) id i)⁻¹ =
      (Fintype.card U : ℝ) / (q : ℝ) := fun i _ ↦ by
    rw [inclusionProb_uniformSubsetMeasure hq1 hqN i, inv_div]
  rw [show id S = S from rfl, Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul,
    mul_div_cancel₀ _ hq_ne]

/-- Concrete `Fin 3`, `q = 2` uniform subset sampling witness verifying strictly positive
second-order inclusion probabilities (`π_{ii} = 2 / 3`, `π_{ij} = 1 / 3` for `i ≠ j`), exact
Hájek-to-Horvitz--Thompson self-weight normalization, unbiased Horvitz--Thompson covariance
estimation with `cov[HT f, HT g] = -3 / 2`, and unbiased Horvitz--Thompson variance estimation with
`Var[HT f] = 3 / 2 > 0`. -/
theorem exists_uniformSubsetMeasure_fin3_cov_witness :
    ∃ (f g : Fin 3 → ℝ),
      (∀ i j : Fin 3, 0 < secondOrderInclusionProb (uniformSubsetMeasure (Fin 3) 2) id i j) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        hajekMeanEst (fun _ i ↦ (inclusionProb (uniformSubsetMeasure (Fin 3) 2) id i)⁻¹)
          id f S =
          (3 : ℝ)⁻¹ * horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f S) ∧
      (∫ S, horvitzThompsonCovEst (uniformSubsetMeasure (Fin 3) 2) id f g S ∂
          (uniformSubsetMeasure (Fin 3) 2) =
        cov[horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f,
          horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id g;
          uniformSubsetMeasure (Fin 3) 2]) ∧
      (cov[horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f,
          horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id g;
          uniformSubsetMeasure (Fin 3) 2] = -3 / 2) ∧
      (∫ S, horvitzThompsonVarEst (uniformSubsetMeasure (Fin 3) 2) id f S ∂
          (uniformSubsetMeasure (Fin 3) 2) =
        Var[horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f;
          uniformSubsetMeasure (Fin 3) 2]) ∧
      (Var[horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f;
          uniformSubsetMeasure (Fin 3) 2] = 3 / 2) := by
  let μ := uniformSubsetMeasure (Fin 3) 2
  let f : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
  let g : Fin 3 → ℝ := fun i ↦ 3 - (i : ℝ)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformSubsetMeasure (U := Fin 3) (q := 2) (by simp)
  have hS : ∀ ℓ : Fin 3, MeasurableSet {S : Finset (Fin 3) | ℓ ∈ id S} := fun ℓ ↦
    (Set.toFinite _).measurableSet
  have hπ : ∀ ℓ : Fin 3, 0 < inclusionProb μ id ℓ := fun ℓ ↦ by
    rw [inclusionProb_uniformSubsetMeasure (by norm_num) (by simp) ℓ]
    norm_num
  have hπ₂ : ∀ i j : Fin 3, 0 < secondOrderInclusionProb μ id i j :=
    secondOrderInclusionProb_uniformSubsetMeasure_pos (U := Fin 3) (q := 2) (by norm_num) (by simp)
  have hhajek : ∀ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
      hajekMeanEst (fun _ i ↦ (inclusionProb μ id i)⁻¹) id f S =
        (3 : ℝ)⁻¹ * horvitzThompsonEst μ id f S := by
    intro S hSmem
    simpa [Fintype.card_fin] using
      hajekMeanEst_uniformSubsetMeasure_eq (U := Fin 3) (q := 2) (by norm_num) (by simp) f hSmem
  have hcov_int := integral_horvitzThompsonCovEst hS hπ hπ₂ f g
  have hvar_int := integral_horvitzThompsonVarEst hS hπ hπ₂ f
  have hπ_val : ∀ ℓ : Fin 3, inclusionProb μ id ℓ = 2 / 3 := fun ℓ ↦ by
    rw [inclusionProb_uniformSubsetMeasure (by norm_num) (by simp) ℓ]
    simp [Fintype.card_fin]
  have hπ₂_eq : ∀ i : Fin 3, secondOrderInclusionProb μ id i i = 2 / 3 := fun i ↦ by
    rw [secondOrderInclusionProb_uniformSubsetMeasure_eq (by norm_num) (by simp) i]
    simp [Fintype.card_fin]
  have hπ₂_ne : ∀ i j : Fin 3, i ≠ j → secondOrderInclusionProb μ id i j = 1 / 3 :=
    fun i j hij ↦ by
      rw [secondOrderInclusionProb_uniformSubsetMeasure_ne (by norm_num) (by simp) hij]
      simp [Fintype.card_fin]
      norm_num
  have hcov_val : cov[horvitzThompsonEst μ id f, horvitzThompsonEst μ id g; μ] = -3 / 2 := by
    rw [covariance_horvitzThompsonEst_eq_sum hS (fun ℓ _ ↦ hπ ℓ) (fun ℓ _ ↦ hπ ℓ)]
    simp only [Fin.sum_univ_three, hπ_val, hπ₂_eq,
      hπ₂_ne 0 1 (by decide), hπ₂_ne 0 2 (by decide), hπ₂_ne 1 0 (by decide),
      hπ₂_ne 1 2 (by decide), hπ₂_ne 2 0 (by decide), hπ₂_ne 2 1 (by decide)]
    norm_num [f, g]
  have hvar_val : Var[horvitzThompsonEst μ id f; μ] = 3 / 2 := by
    rw [variance_horvitzThompsonEst_eq_sum hS (fun ℓ _ ↦ hπ ℓ)]
    simp only [Fin.sum_univ_three, hπ_val, hπ₂_eq,
      hπ₂_ne 0 1 (by decide), hπ₂_ne 0 2 (by decide), hπ₂_ne 1 0 (by decide),
      hπ₂_ne 1 2 (by decide), hπ₂_ne 2 0 (by decide), hπ₂_ne 2 1 (by decide)]
    norm_num [f]
  exact ⟨f, g, hπ₂, hhajek, hcov_int, hcov_val, hvar_int, hvar_val⟩

end UniformSubsetPairwise

end ProbabilityTheory

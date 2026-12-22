module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Statistics.SurveySampling.HorvitzThompson

import PaperLib.Combinatorics.BlockDesign.DifferenceSet

/-!
# Block-Design Survey Sampling, Higher-Order Inclusion Probabilities, and Moment Equivalence

Unweighted finite-population sample totals (`ProbabilityTheory.sampleTotal`), empirical subset
sample means (`ProbabilityTheory.subsetSampleMean`), higher-order joint and pairwise inclusion
probabilities (`ProbabilityTheory.jointInclusionProb`, `ProbabilityTheory.pairInclusionProb`), exact
first- and second-moment determination of sample totals and Horvitz–Thompson estimators by first-
and second-order inclusion probabilities, higher-order joint inclusion probabilities and exact
moments under simple random sampling without replacement (`ProbabilityTheory.uniformSubsetMeasure`),
uniform block-design sampling (`ProbabilityTheory.uniformBlockMeasure`), strength-`t`
combinatorial design inclusion equivalence with SRSWOR, and finite-design variance-separation
sharpness witnesses (`ProbabilityTheory.exists_fin4_oneDesign_not_bibd_variance_ne`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `ProbabilityTheory.sampleTotal`, `ProbabilityTheory.sampleTotal_def`,
  `ProbabilityTheory.sampleTotal_apply`, `ProbabilityTheory.sampleTotal_zero`,
  `ProbabilityTheory.sampleTotal_add`, `ProbabilityTheory.sampleTotal_smul`,
  `ProbabilityTheory.measurable_sampleTotal`, `ProbabilityTheory.measurable_sampleTotal_id`,
  `ProbabilityTheory.integrable_sampleTotal`.
* `ProbabilityTheory.subsetSampleMean`, `ProbabilityTheory.subsetSampleMean_def`,
  `ProbabilityTheory.subsetSampleMean_apply`,
  `ProbabilityTheory.sampleTotal_eq_card_mul_subsetSampleMean`,
  `ProbabilityTheory.jointInclusionProb`, `ProbabilityTheory.jointInclusionProb_def`,
  `ProbabilityTheory.jointInclusionProb_nonneg`, `ProbabilityTheory.jointInclusionProb_le_one`,
  `ProbabilityTheory.jointInclusionProb_empty`, `ProbabilityTheory.jointInclusionProb_singleton`,
  `ProbabilityTheory.pairInclusionProb`, `ProbabilityTheory.pairInclusionProb_def`,
  `ProbabilityTheory.pairInclusionProb_comm`, `ProbabilityTheory.pairInclusionProb_self`,
  `ProbabilityTheory.pairInclusionProb_eq_jointInclusionProb_pair`.
* `ProbabilityTheory.horvitzThompsonEst_eq_sampleTotal`,
  `ProbabilityTheory.horvitzThompsonEst_eq_inv_mul_sampleTotal`,
  `ProbabilityTheory.sampleTotal_eq_mul_horvitzThompsonEst`,
  `ProbabilityTheory.integral_sampleTotal`, `ProbabilityTheory.variance_sampleTotal`,
  `ProbabilityTheory.variance_horvitzThompsonEst`,
  `ProbabilityTheory.integral_sampleTotal_eq_of_inclusionProb_eq`,
  `ProbabilityTheory.variance_sampleTotal_eq_of_pairInclusionProb_eq`,
  `ProbabilityTheory.integral_horvitzThompsonEst_eq_of_inclusionProb_eq`,
  `ProbabilityTheory.variance_horvitzThompsonEst_eq_of_pairInclusionProb_eq`.
* `ProbabilityTheory.jointInclusionProb_uniformSubsetMeasure`,
  `ProbabilityTheory.jointInclusionProb_uniformSubsetMeasure_eq_descFactorial`,
  `ProbabilityTheory.pairInclusionProb_uniformSubsetMeasure_of_ne`,
  `ProbabilityTheory.integral_sampleTotal_uniformSubsetMeasure`,
  `ProbabilityTheory.variance_sampleTotal_uniformSubsetMeasure`,
  `ProbabilityTheory.variance_subsetSampleMean_uniformSubsetMeasure`.
* `ProbabilityTheory.uniformBlockMeasure`, `ProbabilityTheory.uniformBlockMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_uniformBlockMeasure`,
  `ProbabilityTheory.integral_uniformBlockMeasure`,
  `ProbabilityTheory.jointInclusionProb_uniformBlockMeasure_of_isTDesign`,
  `ProbabilityTheory.jointInclusionProb_uniformBlockMeasure_eq_descFactorial_of_isTDesign`,
  `ProbabilityTheory.jointInclusionProb_uniformBlockMeasure_eq_uniformSubsetMeasure_of_isTDesign`,
  `ProbabilityTheory.inclusionProb_uniformBlockMeasure_of_isBIBD`,
  `ProbabilityTheory.pairInclusionProb_uniformBlockMeasure_of_isBIBD_of_ne`,
  `ProbabilityTheory.integral_sampleTotal_uniformBlockMeasure_eq_uniformSubsetMeasure`,
  `ProbabilityTheory.variance_sampleTotal_uniformBlockMeasure_eq_uniformSubsetMeasure`,
  `ProbabilityTheory.integral_horvitzThompsonEst_uniformBlockMeasure_eq_uniformSubsetMeasure`,
  `ProbabilityTheory.variance_horvitzThompsonEst_uniformBlockMeasure_eq_uniformSubsetMeasure`.
* `ProbabilityTheory.exists_fin4_oneDesign_not_bibd_variance_ne`.

## References

* C.-E. Särndal, B. Swensson, and J. Wretman, *Model Assisted Survey Sampling*, Springer, 1992,
  DOI `10.1007/978-1-4612-4378-6`.
* H. P. Wynn, "Convex Sets of Finite Population Plans", *The Annals of Statistics*, 1977,
  DOI `10.1214/aos/1176343809`.
* J. N. K. Rao and A. K. Nigam, "Optimal Controlled Sampling Designs", *Biometrika*, 1990,
  DOI `10.1093/biomet/77.4.807`.
* W. de Launey and D. L. Flannery, *Algebraic Design Theory*, AMS Mathematical Surveys and
  Monographs 175, 2011, DOI `10.1090/surv/175`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Sample totals, subset sample means, and higher-order inclusion probabilities -/

section SampleTotalAndInclusionProb

/-- Unweighted finite-population sample total `∑ ℓ ∈ S ω, f ℓ` of a response `f : U → ℝ` over a
random sample subset `S : Ω → Finset U`. -/
@[expose] def sampleTotal {Ω U : Type*} (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) : ℝ :=
  ∑ ℓ ∈ S ω, f ℓ

/-- Function-level unfolding of `ProbabilityTheory.sampleTotal`. -/
theorem sampleTotal_def {Ω U : Type*} (S : Ω → Finset U) (f : U → ℝ) :
    sampleTotal S f = fun ω ↦ ∑ ℓ ∈ S ω, f ℓ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.sampleTotal`. -/
@[simp, grind =]
theorem sampleTotal_apply {Ω U : Type*} (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) :
    sampleTotal S f ω = ∑ ℓ ∈ S ω, f ℓ := rfl

/-- `ProbabilityTheory.sampleTotal` vanishes on the zero response `0`. -/
@[simp, grind =]
theorem sampleTotal_zero {Ω U : Type*} (S : Ω → Finset U) :
    sampleTotal S 0 = 0 := by
  ext ω; simp

/-- Additivity of `ProbabilityTheory.sampleTotal` in the response function. -/
@[simp, grind =]
theorem sampleTotal_add {Ω U : Type*} (S : Ω → Finset U) (f g : U → ℝ) :
    sampleTotal S (f + g) = sampleTotal S f + sampleTotal S g := by
  ext ω; simp [Finset.sum_add_distrib]

/-- Scalar homogeneity of `ProbabilityTheory.sampleTotal` in the response function. -/
@[simp, grind =]
theorem sampleTotal_smul {Ω U : Type*} (S : Ω → Finset U) (c : ℝ) (f : U → ℝ) :
    sampleTotal S (c • f) = c • sampleTotal S f := by
  ext ω; simp [Finset.mul_sum]

private lemma sampleTotal_eq_fun_sum_univ_indicator {Ω U : Type*} [Fintype U]
    (S : Ω → Finset U) (f : U → ℝ) :
    sampleTotal S f = fun ω ↦ ∑ ℓ : U, {ω' | ℓ ∈ S ω'}.indicator (fun _ ↦ f ℓ) ω := by
  classical
  ext ω
  rw [sampleTotal_apply]
  have hsub : S ω = Finset.univ.filter (fun ℓ : U ↦ ℓ ∈ S ω) := by ext ℓ; simp
  conv_lhs => rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : ℓ ∈ S ω <;> simp [hℓ]

/-- Measurability of `ProbabilityTheory.sampleTotal` over a finite universe when each
element-inclusion event `{ω | ℓ ∈ S ω}` is measurable. -/
theorem measurable_sampleTotal {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {S : Ω → Finset U} (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) :
    Measurable (sampleTotal S f) := by
  let _ := Fintype.ofFinite U
  rw [sampleTotal_eq_fun_sum_univ_indicator]
  exact Finset.measurable_fun_sum Finset.univ fun ℓ _ ↦ measurable_const.indicator (hS ℓ)

/-- Measurability of `ProbabilityTheory.sampleTotal id f` on `Finset U` for any finite universe
`U`. -/
@[fun_prop]
theorem measurable_sampleTotal_id {U : Type*} [Finite U] (f : U → ℝ) :
    Measurable (sampleTotal (id : Finset U → Finset U) f) :=
  measurable_sampleTotal (fun ℓ ↦ measurableSet_mem_finset ℓ) f

/-- Integrability of `ProbabilityTheory.sampleTotal` on any finite measure space over a finite
universe when each element-inclusion event `{ω | ℓ ∈ S ω}` is measurable. -/
theorem integrable_sampleTotal {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) :
    Integrable (sampleTotal S f) μ := by
  let _ := Fintype.ofFinite U
  rw [sampleTotal_eq_fun_sum_univ_indicator]
  exact integrable_finsetSum Finset.univ fun ℓ _ ↦
    (integrable_const (f ℓ)).indicator (hS ℓ)

/-- Empirical subset sample mean `(#(S ω) : ℝ)⁻¹ * ∑ ℓ ∈ S ω, f ℓ` of a response `f : U → ℝ` over a
random sample subset `S : Ω → Finset U` (evaluating to `0` when `S ω = ∅`). -/
@[expose] noncomputable def subsetSampleMean {Ω U : Type*} (S : Ω → Finset U) (f : U → ℝ)
    (ω : Ω) : ℝ :=
  (#(S ω) : ℝ)⁻¹ * ∑ ℓ ∈ S ω, f ℓ

/-- Function-level unfolding of `ProbabilityTheory.subsetSampleMean`. -/
theorem subsetSampleMean_def {Ω U : Type*} (S : Ω → Finset U) (f : U → ℝ) :
    subsetSampleMean S f = fun ω ↦ (#(S ω) : ℝ)⁻¹ * ∑ ℓ ∈ S ω, f ℓ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.subsetSampleMean`. -/
@[simp, grind =]
theorem subsetSampleMean_apply {Ω U : Type*} (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) :
    subsetSampleMean S f ω = (#(S ω) : ℝ)⁻¹ * ∑ ℓ ∈ S ω, f ℓ := rfl

/-- On any outcome `ω` whose sample `S ω` has positive cardinality `#(S ω) = n` (`1 ≤ n`), the
sample total equals `(n : ℝ) * subsetSampleMean S f ω`. -/
theorem sampleTotal_eq_card_mul_subsetSampleMean {Ω U : Type*} (S : Ω → Finset U) (f : U → ℝ)
    {ω : Ω} {n : ℕ} (hn : 1 ≤ n) (hcard : #(S ω) = n) :
    sampleTotal S f ω = (n : ℝ) * subsetSampleMean S f ω := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sampleTotal_apply, subsetSampleMean_apply, hcard, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]

/-- Higher-order joint inclusion probability `π_C = μ.real {ω | C ⊆ S ω}` that a finite subset
`C : Finset U` of population units is contained in the sample `S ω`. -/
@[expose] noncomputable def jointInclusionProb {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (C : Finset U) : ℝ :=
  μ.real {ω | C ⊆ S ω}

/-- Definitional unfolding of `ProbabilityTheory.jointInclusionProb`. -/
theorem jointInclusionProb_def {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (C : Finset U) :
    jointInclusionProb μ S C = μ.real {ω | C ⊆ S ω} := rfl

/-- Joint inclusion probabilities are nonnegative. -/
theorem jointInclusionProb_nonneg {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (C : Finset U) :
    0 ≤ jointInclusionProb μ S C :=
  measureReal_nonneg

/-- On a probability space, every joint inclusion probability is at most `1`. -/
theorem jointInclusionProb_le_one {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Finset U) (C : Finset U) :
    jointInclusionProb μ S C ≤ 1 :=
  measureReal_le_one

/-- On a probability space, the joint inclusion probability of the empty subset `∅` is `1`. -/
@[simp, grind =]
theorem jointInclusionProb_empty {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Finset U) :
    jointInclusionProb μ S ∅ = 1 := by
  rw [jointInclusionProb_def]
  simp

/-- The joint inclusion probability of a singleton `{ℓ}` coincides with the first-order inclusion
probability `inclusionProb μ S ℓ`. -/
@[simp, grind =]
theorem jointInclusionProb_singleton {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (ℓ : U) :
    jointInclusionProb μ S {ℓ} = inclusionProb μ S ℓ := by
  rw [jointInclusionProb_def, inclusionProb_def]
  simp

/-- Pairwise (second-order) inclusion probability `π_{ij} = μ.real {ω | i ∈ S ω ∧ j ∈ S ω}` of
population units `i, j : U` under `(μ, S)`. -/
@[expose] noncomputable def pairInclusionProb {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (i j : U) : ℝ :=
  μ.real {ω | i ∈ S ω ∧ j ∈ S ω}

/-- Definitional unfolding of `ProbabilityTheory.pairInclusionProb`. -/
theorem pairInclusionProb_def {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (i j : U) :
    pairInclusionProb μ S i j = μ.real {ω | i ∈ S ω ∧ j ∈ S ω} := rfl

/-- Symmetry of pairwise inclusion probabilities `π_{ij} = π_{ji}`. -/
theorem pairInclusionProb_comm {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (i j : U) :
    pairInclusionProb μ S i j = pairInclusionProb μ S j i := by
  rw [pairInclusionProb_def, pairInclusionProb_def]
  congr 1; ext ω; exact and_comm

/-- Diagonal pairwise inclusion probability `π_{ii}` equals the first-order inclusion probability
`π_i`. -/
@[simp, grind =]
theorem pairInclusionProb_self {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (i : U) :
    pairInclusionProb μ S i i = inclusionProb μ S i := by
  rw [pairInclusionProb_def, inclusionProb_def]
  simp

/-- Pairwise inclusion probability `pairInclusionProb μ S i j` equals the joint inclusion
probability of the unordered pair `{i, j}`. -/
theorem pairInclusionProb_eq_jointInclusionProb_pair {Ω U : Type*} [MeasurableSpace Ω]
    [DecidableEq U] (μ : Measure Ω) (S : Ω → Finset U) (i j : U) :
    pairInclusionProb μ S i j = jointInclusionProb μ S {i, j} := by
  rw [pairInclusionProb_def, jointInclusionProb_def]
  congr 1; ext ω
  simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]

end SampleTotalAndInclusionProb

/-! ### 2. First- and second-moment determination by first- and second-order inclusion -/

section MomentDetermination

/-- The Horvitz–Thompson estimator equals the unweighted sample total of the inverse-probability
weighted response `ℓ ↦ (inclusionProb μ S ℓ)⁻¹ * f ℓ`. -/
theorem horvitzThompsonEst_eq_sampleTotal {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) :
    horvitzThompsonEst μ S f = sampleTotal S (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹ * f ℓ) := by
  ext ω; rw [horvitzThompsonEst_def, sampleTotal_apply]

/-- When all first-order inclusion probabilities equal a constant `c`, the Horvitz–Thompson
estimator equals `c⁻¹` times the unweighted sample total. -/
theorem horvitzThompsonEst_eq_inv_mul_sampleTotal {Ω U : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → Finset U} {c : ℝ} (hπ : ∀ i : U, inclusionProb μ S i = c)
    (f : U → ℝ) (ω : Ω) :
    horvitzThompsonEst μ S f ω = c⁻¹ * sampleTotal S f ω := by
  rw [horvitzThompsonEst_def, sampleTotal_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hπ ℓ]

/-- When all first-order inclusion probabilities equal a positive constant `c > 0`, the unweighted
sample total equals `c` times the Horvitz–Thompson estimator. -/
theorem sampleTotal_eq_mul_horvitzThompsonEst {Ω U : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → Finset U} {c : ℝ} (hc : 0 < c)
    (hπ : ∀ i : U, inclusionProb μ S i = c) (f : U → ℝ) (ω : Ω) :
    sampleTotal S f ω = c * horvitzThompsonEst μ S f ω := by
  rw [horvitzThompsonEst_eq_inv_mul_sampleTotal hπ f ω, ← mul_assoc, mul_inv_cancel₀ hc.ne',
    one_mul]

/-- **First-moment formula for the sample total**: on a finite measure space over a finite universe
with measurable element-inclusion events,
`∫ ω, sampleTotal S f ω ∂μ = ∑ ℓ : U, inclusionProb μ S ℓ * f ℓ`. -/
theorem integral_sampleTotal {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) :
    ∫ ω, sampleTotal S f ω ∂μ = ∑ ℓ : U, inclusionProb μ S ℓ * f ℓ := by
  rw [sampleTotal_eq_fun_sum_univ_indicator,
    integral_finsetSum Finset.univ fun ℓ _ ↦ (integrable_const (f ℓ)).indicator (hS ℓ)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_indicator (hS ℓ), setIntegral_const, smul_eq_mul, ← inclusionProb_def]

private lemma indicator_mem_mul_indicator_mem {Ω U : Type*} (S : Ω → Finset U) (i j : U) (ω : Ω) :
    {ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
        {ω' | j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω =
      {ω' | i ∈ S ω' ∧ j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hi : i ∈ S ω <;> by_cases hj : j ∈ S ω <;> simp [hi, hj]

private lemma integrable_centered_indicator_prod {Ω U : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) (i j : U) :
    Integrable (fun ω ↦
      ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S i) *
        ({ω' | j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S j) *
        f i * f j) μ := by
  have h_eq : (fun ω ↦
      ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S i) *
        ({ω' | j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S j) *
        f i * f j) =
      fun ω ↦ (({ω' | i ∈ S ω' ∧ j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω -
          inclusionProb μ S j * {ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) -
          inclusionProb μ S i * {ω' | j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω +
          inclusionProb μ S i * inclusionProb μ S j) * (f i * f j) := by
    ext ω
    rw [← indicator_mem_mul_indicator_mem S i j ω]
    ring
  rw [h_eq]
  have hij : MeasurableSet {ω' | i ∈ S ω' ∧ j ∈ S ω'} := (hS i).inter (hS j)
  exact (((((integrable_const (1 : ℝ)).indicator hij).sub
    (((integrable_const (1 : ℝ)).indicator (hS i)).const_mul _)).sub
    (((integrable_const (1 : ℝ)).indicator (hS j)).const_mul _)).add
    (integrable_const _)).mul_const _

private lemma integral_centered_indicator_prod {Ω U : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) (i j : U) :
    ∫ ω, ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S i) *
        ({ω' | j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S j) *
        f i * f j ∂μ =
      (pairInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j) * f i * f j := by
  have hij : MeasurableSet {ω' | i ∈ S ω' ∧ j ∈ S ω'} := (hS i).inter (hS j)
  let g1 : Ω → ℝ := fun ω ↦ {ω' | i ∈ S ω' ∧ j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω
  let g2 : Ω → ℝ := fun ω ↦ inclusionProb μ S j * {ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω
  let g3 : Ω → ℝ := fun ω ↦ inclusionProb μ S i * {ω' | j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω
  let g4 : Ω → ℝ := fun _ ↦ inclusionProb μ S i * inclusionProb μ S j
  have h1 : Integrable g1 μ := (integrable_const (1 : ℝ)).indicator hij
  have h2 : Integrable g2 μ := ((integrable_const (1 : ℝ)).indicator (hS i)).const_mul _
  have h3 : Integrable g3 μ := ((integrable_const (1 : ℝ)).indicator (hS j)).const_mul _
  have h4 : Integrable g4 μ := integrable_const _
  have h_eq : (fun ω ↦
      ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S i) *
        ({ω' | j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S j) *
        f i * f j) =
      fun ω ↦ (((g1 - g2) - g3) + g4) ω * (f i * f j) := by
    ext ω
    simp only [g1, g2, g3, g4, Pi.add_apply, Pi.sub_apply]
    rw [← indicator_mem_mul_indicator_mem S i j ω]
    ring
  have hint_sum : ∫ ω, (((g1 - g2) - g3) + g4) ω ∂μ =
      pairInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j := by
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [integral_add (f := fun ω ↦ g1 ω - g2 ω - g3 ω) (g := g4) ((h1.sub h2).sub h3) h4,
      integral_sub (f := fun ω ↦ g1 ω - g2 ω) (g := g3) (h1.sub h2) h3,
      integral_sub h1 h2]
    simp only [g1, g2, g3, g4]
    rw [integral_const_mul, integral_const_mul, integral_indicator hij, integral_indicator (hS i),
      integral_indicator (hS j), setIntegral_const, setIntegral_const, setIntegral_const,
      integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, mul_one, one_mul, ← pairInclusionProb_def, ← inclusionProb_def, ← inclusionProb_def]
    ring
  rw [h_eq, integral_mul_const, hint_sum]
  ring

/-- **Exact design-variance formula for the sample total**: on a probability space over a finite
universe with measurable element-inclusion events, `Var[sampleTotal S f; μ]` is determined
explicitly by first- and second-order inclusion probabilities via
`∑ i, ∑ j, (pairInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j) * f i * f j`. -/
theorem variance_sampleTotal {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) :
    Var[sampleTotal S f; μ] =
      ∑ i : U, ∑ j : U,
        (pairInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j) * f i * f j := by
  rw [variance_eq_integral (measurable_sampleTotal hS f).aemeasurable, integral_sampleTotal hS f]
  have hsq : (fun ω ↦ (sampleTotal S f ω - ∑ ℓ : U, inclusionProb μ S ℓ * f ℓ) ^ 2) =
      fun ω ↦ ∑ i : U, ∑ j : U,
        ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S i) *
          ({ω' | j ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S j) *
          f i * f j := by
    ext ω
    have htot : sampleTotal S f ω =
        ∑ ℓ : U, {ω' | ℓ ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω * f ℓ := by
      have h := congr_fun (sampleTotal_eq_fun_sum_univ_indicator S f) ω
      rw [h]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      by_cases hℓ : ℓ ∈ S ω <;> simp [hℓ]
    rw [htot, ← Finset.sum_sub_distrib]
    have hdiff : ∑ x : U,
        ({ω' | x ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω * f x - inclusionProb μ S x * f x) =
        ∑ x : U, ({ω' | x ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ)) ω - inclusionProb μ S x) * f x :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hdiff, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_centered_indicator_prod hS f i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_centered_indicator_prod hS f i j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_centered_indicator_prod hS f i j

/-- **Exact Horvitz–Thompson design-variance formula**: on a probability space over a finite
universe with measurable element-inclusion events, `Var[horvitzThompsonEst μ S f; μ]` is determined
explicitly by first- and second-order inclusion probabilities. -/
theorem variance_horvitzThompsonEst {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) :
    Var[horvitzThompsonEst μ S f; μ] =
      ∑ i : U, ∑ j : U,
        (pairInclusionProb μ S i j - inclusionProb μ S i * inclusionProb μ S j) *
          ((inclusionProb μ S i)⁻¹ * f i) * ((inclusionProb μ S j)⁻¹ * f j) := by
  rw [horvitzThompsonEst_eq_sampleTotal, variance_sampleTotal hS]

/-- Two finite-measure sampling designs over a finite universe with identical first-order inclusion
probabilities assign identical expectations to `sampleTotal` for every response `f : U → ℝ`. -/
theorem integral_sampleTotal_eq_of_inclusionProb_eq {Ω₁ Ω₂ U : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite U]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {S₁ : Ω₁ → Finset U} {S₂ : Ω₂ → Finset U}
    (hS₁ : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S₁ ω}) (hS₂ : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S₂ ω})
    (hπ₁ : ∀ i : U, inclusionProb μ₁ S₁ i = inclusionProb μ₂ S₂ i) (f : U → ℝ) :
    ∫ ω, sampleTotal S₁ f ω ∂μ₁ = ∫ ω, sampleTotal S₂ f ω ∂μ₂ := by
  let _ := Fintype.ofFinite U
  rw [integral_sampleTotal hS₁ f, integral_sampleTotal hS₂ f]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hπ₁ i]

/-- Two probability sampling designs over a finite universe with identical first-order and
off-diagonal pairwise inclusion probabilities assign identical variances to `sampleTotal` for every
response `f : U → ℝ`. -/
theorem variance_sampleTotal_eq_of_pairInclusionProb_eq {Ω₁ Ω₂ U : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite U]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {S₁ : Ω₁ → Finset U} {S₂ : Ω₂ → Finset U}
    (hS₁ : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S₁ ω}) (hS₂ : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S₂ ω})
    (hπ₁ : ∀ i : U, inclusionProb μ₁ S₁ i = inclusionProb μ₂ S₂ i)
    (hπ₂ : ∀ i j : U, i ≠ j → pairInclusionProb μ₁ S₁ i j = pairInclusionProb μ₂ S₂ i j)
    (f : U → ℝ) :
    Var[sampleTotal S₁ f; μ₁] = Var[sampleTotal S₂ f; μ₂] := by
  let _ := Fintype.ofFinite U
  rw [variance_sampleTotal hS₁ f, variance_sampleTotal hS₂ f]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [hπ₁ i]
  · rw [hπ₂ i j hij, hπ₁ i, hπ₁ j]

/-- Two finite-measure sampling designs over a finite universe with identical first-order inclusion
probabilities assign identical expectations to `horvitzThompsonEst` for every response `f : U → ℝ`.
-/
theorem integral_horvitzThompsonEst_eq_of_inclusionProb_eq {Ω₁ Ω₂ U : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite U]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {S₁ : Ω₁ → Finset U} {S₂ : Ω₂ → Finset U}
    (hS₁ : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S₁ ω}) (hS₂ : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S₂ ω})
    (hπ₁ : ∀ i : U, inclusionProb μ₁ S₁ i = inclusionProb μ₂ S₂ i) (f : U → ℝ) :
    ∫ ω, horvitzThompsonEst μ₁ S₁ f ω ∂μ₁ = ∫ ω, horvitzThompsonEst μ₂ S₂ f ω ∂μ₂ := by
  have hfun : (fun ℓ ↦ (inclusionProb μ₁ S₁ ℓ)⁻¹ * f ℓ) =
      fun ℓ ↦ (inclusionProb μ₂ S₂ ℓ)⁻¹ * f ℓ := by
    ext ℓ; rw [hπ₁ ℓ]
  rw [horvitzThompsonEst_eq_sampleTotal, horvitzThompsonEst_eq_sampleTotal, hfun]
  exact integral_sampleTotal_eq_of_inclusionProb_eq hS₁ hS₂ hπ₁ _

/-- Two probability sampling designs over a finite universe with identical first-order and
off-diagonal pairwise inclusion probabilities assign identical variances to `horvitzThompsonEst` for
every response `f : U → ℝ`. -/
theorem variance_horvitzThompsonEst_eq_of_pairInclusionProb_eq {Ω₁ Ω₂ U : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite U]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {S₁ : Ω₁ → Finset U} {S₂ : Ω₂ → Finset U}
    (hS₁ : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S₁ ω}) (hS₂ : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S₂ ω})
    (hπ₁ : ∀ i : U, inclusionProb μ₁ S₁ i = inclusionProb μ₂ S₂ i)
    (hπ₂ : ∀ i j : U, i ≠ j → pairInclusionProb μ₁ S₁ i j = pairInclusionProb μ₂ S₂ i j)
    (f : U → ℝ) :
    Var[horvitzThompsonEst μ₁ S₁ f; μ₁] = Var[horvitzThompsonEst μ₂ S₂ f; μ₂] := by
  have hfun : (fun ℓ ↦ (inclusionProb μ₁ S₁ ℓ)⁻¹ * f ℓ) =
      fun ℓ ↦ (inclusionProb μ₂ S₂ ℓ)⁻¹ * f ℓ := by
    ext ℓ; rw [hπ₁ ℓ]
  rw [horvitzThompsonEst_eq_sampleTotal, horvitzThompsonEst_eq_sampleTotal, hfun]
  exact variance_sampleTotal_eq_of_pairInclusionProb_eq hS₁ hS₂ hπ₁ hπ₂ _

end MomentDetermination

/-! ### 3. Higher-order SRSWOR joint inclusion probabilities and sample moments -/

section UniformSubsetInclusionAndMoments

private lemma choose_div_choose_eq_descFactorial_div (a b s : ℕ) :
    (a.choose s : ℝ) / (b.choose s : ℝ) =
      (Nat.descFactorial a s : ℝ) / (Nat.descFactorial b s : ℝ) := by
  have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos s).ne'
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hsf]

private lemma cast_descFactorial_two (a : ℕ) :
    (Nat.descFactorial a 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
  rcases a with _ | m
  · simp
  · simp [Nat.descFactorial_succ]; ring

/-- **Higher-order SRSWOR joint inclusion probability**: for `n ≤ Fintype.card U` and any subset
`C : Finset U` of cardinality `#C = s`, the probability that a uniform `n`-subset contains `C`
equals `(n.choose s : ℝ) / ((Fintype.card U).choose s : ℝ)` (including `n < s`, where both sides
vanish). -/
theorem jointInclusionProb_uniformSubsetMeasure {U : Type*} [Fintype U] {n s : ℕ}
    (hn : n ≤ Fintype.card U) {C : Finset U} (hC : #C = s) :
    jointInclusionProb (uniformSubsetMeasure U n) id C =
      (n.choose s : ℝ) / ((Fintype.card U).choose s : ℝ) := by
  classical
  have hsN : s ≤ Fintype.card U := hC ▸ C.card_le_univ
  have hset : {S : Finset U | C ⊆ S} =
      ((Finset.univ.filter (fun S : Finset U ↦ C ⊆ S) : Finset (Finset U)) : Set (Finset U)) := by
    ext S; simp
  have hinter : ((Finset.univ : Finset U).powersetCard n) ∩
      Finset.univ.filter (fun S : Finset U ↦ C ⊆ S) =
      ((Finset.univ : Finset U).powersetCard n).filter (C ⊆ ·) := by
    ext S; simp
  rw [jointInclusionProb_def]
  change (uniformSubsetMeasure U n).real {S : Finset U | C ⊆ S} = _
  rw [uniformSubsetMeasure_def, Measure.real, hset, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter, Finset.card_powersetCard,
    Finset.card_univ]
  rcases le_or_gt s n with hsn | hlt
  · have hcard_num : #(((Finset.univ : Finset U).powersetCard n).filter (C ⊆ ·)) =
        (Fintype.card U - s).choose (n - s) := by
      rw [Finset.card_filter_powersetCard_subset C Finset.univ n (Finset.subset_univ C) (hC ▸ hsn),
        Finset.card_univ, hC]
    rw [hcard_num]
    have hchN_ne : ((Fintype.card U).choose n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
    have hchs_ne : ((Fintype.card U).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hsN).ne'
    have hid : ((Fintype.card U - s).choose (n - s) : ℝ) * ((Fintype.card U).choose s : ℝ) =
        (n.choose s : ℝ) * ((Fintype.card U).choose n : ℝ) := by
      exact_mod_cast (by
        have h := Nat.choose_mul (n := Fintype.card U) hsn
        linarith :
        (Fintype.card U - s).choose (n - s) * (Fintype.card U).choose s =
          n.choose s * (Fintype.card U).choose n)
    rw [div_eq_div_iff hchN_ne hchs_ne]
    exact hid
  · have hemp : ((Finset.univ : Finset U).powersetCard n).filter (C ⊆ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hCS
      have hcardS : #S = n := (Finset.mem_powersetCard.mp hS).2
      have hle : s ≤ n := hC ▸ hcardS ▸ Finset.card_le_card hCS
      omega
    rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Falling-factorial form of the higher-order SRSWOR joint inclusion probability:
`jointInclusionProb (uniformSubsetMeasure U n) id C = n^{(s)} / |U|^{(s)}`. -/
theorem jointInclusionProb_uniformSubsetMeasure_eq_descFactorial {U : Type*} [Fintype U]
    {n s : ℕ} (hn : n ≤ Fintype.card U) {C : Finset U} (hC : #C = s) :
    jointInclusionProb (uniformSubsetMeasure U n) id C =
      (Nat.descFactorial n s : ℝ) / (Nat.descFactorial (Fintype.card U) s : ℝ) := by
  rw [jointInclusionProb_uniformSubsetMeasure hn hC, choose_div_choose_eq_descFactorial_div]

/-- Off-diagonal pairwise inclusion probability under SRSWOR (`n ≤ Fintype.card U`, `i ≠ j`):
`pairInclusionProb (uniformSubsetMeasure U n) id i j = n * (n - 1) / (|U| * (|U| - 1))`. -/
theorem pairInclusionProb_uniformSubsetMeasure_of_ne {U : Type*} [Fintype U] {n : ℕ}
    (hn : n ≤ Fintype.card U) {i j : U} (hij : i ≠ j) :
    pairInclusionProb (uniformSubsetMeasure U n) id i j =
      ((n : ℝ) * ((n : ℝ) - 1)) / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  classical
  rw [pairInclusionProb_eq_jointInclusionProb_pair,
    jointInclusionProb_uniformSubsetMeasure_eq_descFactorial hn (Finset.card_pair hij),
    cast_descFactorial_two, cast_descFactorial_two]

/-- Exact expectation of `sampleTotal` under SRSWOR (`1 ≤ n ≤ Fintype.card U`):
`∫ S, sampleTotal id f S ∂(uniformSubsetMeasure U n) = (n / |U|) * ∑ ℓ, f ℓ`. -/
theorem integral_sampleTotal_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card U) (f : U → ℝ) :
    ∫ S, sampleTotal id f S ∂(uniformSubsetMeasure U n) =
      ((n : ℝ) / (Fintype.card U : ℝ)) * ∑ ℓ : U, f ℓ := by
  have _ := isProbabilityMeasure_uniformSubsetMeasure hn
  rw [integral_sampleTotal (S := id) (fun ℓ ↦ measurableSet_mem_finset ℓ) f, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [inclusionProb_uniformSubsetMeasure hn1 hn ℓ]

/-- Exact variance of `sampleTotal` under SRSWOR (`2 ≤ Fintype.card U`,
`1 ≤ n ≤ Fintype.card U`). -/
theorem variance_sampleTotal_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card U) (f : U → ℝ) :
    Var[sampleTotal id f; uniformSubsetMeasure U n] =
      ((n : ℝ) * ((Fintype.card U : ℝ) - n) /
          ((Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1))) *
        ((Fintype.card U : ℝ) * ∑ ℓ : U, f ℓ ^ 2 - (∑ ℓ : U, f ℓ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  have hπ : ∀ i : U, inclusionProb (uniformSubsetMeasure U n) id i =
      (n : ℝ) / (Fintype.card U : ℝ) :=
    inclusionProb_uniformSubsetMeasure hn1 hn
  have hfun : sampleTotal (id : Finset U → Finset U) f =
      fun S ↦ ((n : ℝ) / (Fintype.card U : ℝ)) *
        horvitzThompsonEst (uniformSubsetMeasure U n) id f S := by
    ext S
    exact sampleTotal_eq_mul_horvitzThompsonEst (div_pos hn_pos hN_pos) hπ f S
  rw [hfun, variance_const_mul, variance_horvitzThompsonEst_uniformSubsetMeasure hU hn1 hn f]
  field_simp [hn_pos.ne', hN_pos.ne', hN1_ne]

/-- Exact variance of `subsetSampleMean` under SRSWOR (`2 ≤ Fintype.card U`,
`1 ≤ n ≤ Fintype.card U`). -/
theorem variance_subsetSampleMean_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card U) (f : U → ℝ) :
    Var[subsetSampleMean id f; uniformSubsetMeasure U n] =
      (((Fintype.card U : ℝ) - n) /
          ((n : ℝ) * (Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1))) *
        ((Fintype.card U : ℝ) * ∑ ℓ : U, f ℓ ^ 2 - (∑ ℓ : U, f ℓ) ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  have hae : subsetSampleMean (id : Finset U → Finset U) f =ᵐ[uniformSubsetMeasure U n]
      fun S ↦ (n : ℝ)⁻¹ * sampleTotal id f S := by
    rw [EventuallyEq, ae_iff]
    have hcompl_zero :
        uniformSubsetMeasure U n
          (((Finset.univ : Finset U).powersetCard n :
            Finset (Finset U)) : Set (Finset U))ᶜ = 0 := by
      have _ := isProbabilityMeasure_uniformSubsetMeasure (U := U) hn
      have hself : uniformSubsetMeasure U n
          (((Finset.univ : Finset U).powersetCard n : Finset (Finset U)) : Set (Finset U)) = 1 := by
        rw [uniformSubsetMeasure_def]
        exact uniformOn_self (Finset.finite_toSet _)
          (Finset.powersetCard_nonempty.mpr (by simpa using hn))
      rw [prob_compl_eq_one_sub (Finset.finite_toSet _).measurableSet, hself, tsub_self]
    have hsub : {S : Finset U | subsetSampleMean id f S ≠ (n : ℝ)⁻¹ * sampleTotal id f S} ⊆
        (((Finset.univ : Finset U).powersetCard n : Finset (Finset U)) : Set (Finset U))ᶜ := by
      intro S hS hmem
      apply hS
      have hcard : #S = n := (Finset.mem_powersetCard.mp hmem).2
      simp [subsetSampleMean_apply, sampleTotal_apply, hcard]
    exact measure_mono_null hsub hcompl_zero
  rw [variance_congr hae, variance_const_mul,
    variance_sampleTotal_uniformSubsetMeasure hU hn1 hn f]
  field_simp [hn_ne, hN_ne, hN1_ne]

end UniformSubsetInclusionAndMoments

/-! ### 4. Uniform block-design sampling and strength-`t` inclusion equivalence -/

section BlockDesignSampling

/-- Uniform sampling measure on a finite family of blocks `B : Finset (Finset U)`. -/
@[expose] noncomputable def uniformBlockMeasure {U : Type*} (B : Finset (Finset U)) :
    Measure (Finset U) :=
  uniformOn (B : Set (Finset U))

/-- Definitional unfolding of `ProbabilityTheory.uniformBlockMeasure`. -/
theorem uniformBlockMeasure_def {U : Type*} (B : Finset (Finset U)) :
    uniformBlockMeasure B = uniformOn (B : Set (Finset U)) := rfl

/-- Over a countable universe `U`, `ProbabilityTheory.uniformBlockMeasure B` is a probability
measure whenever the block family `B` is nonempty. -/
theorem isProbabilityMeasure_uniformBlockMeasure {U : Type*} [Countable U]
    {B : Finset (Finset U)} (hB : B.Nonempty) :
    IsProbabilityMeasure (uniformBlockMeasure B) := by
  rw [uniformBlockMeasure_def]
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet B) (by simpa using hB)

/-- Exact finite-sum expectation formula under `ProbabilityTheory.uniformBlockMeasure B` for any
nonempty block family `B` on a finite universe `U`:
`∫ S, g S ∂(uniformBlockMeasure B) = (#B : ℝ)⁻¹ * ∑ β ∈ B, g β`. -/
theorem integral_uniformBlockMeasure {U : Type*} [Finite U] {B : Finset (Finset U)}
    (hB : B.Nonempty) (g : Finset U → ℝ) :
    ∫ S, g S ∂(uniformBlockMeasure B) = (#B : ℝ)⁻¹ * ∑ β ∈ B, g β := by
  classical
  let _ := Fintype.ofFinite U
  have _ := isProbabilityMeasure_uniformBlockMeasure hB
  rw [uniformBlockMeasure_def, integral_fintype Integrable.of_finite]
  have hmass : ∀ S : Finset U,
      (uniformOn (B : Set (Finset U))).real {S} =
        if S ∈ B then (#B : ℝ)⁻¹ else 0 := by
    intro S
    rw [Measure.real,
      show ({S} : Set (Finset U)) = (({S} : Finset (Finset U)) : Set (Finset U)) by simp,
      uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    by_cases hS : S ∈ B
    · have hinter : B ∩ {S} = {S} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hS)
      rw [hinter]; simp [hS, div_eq_inv_mul]
    · simp [hS]
  calc ∑ S : Finset U, (uniformOn (B : Set (Finset U))).real {S} • g S
      = ∑ S : Finset U, if S ∈ B then (#B : ℝ)⁻¹ * g S else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by rw [smul_eq_mul, hmass S]; split_ifs <;> simp
    _ = ∑ β ∈ B, (#B : ℝ)⁻¹ * g β := by rw [← Finset.sum_filter]; congr 1; ext S; simp
    _ = (#B : ℝ)⁻¹ * ∑ β ∈ B, g β := by rw [Finset.mul_sum]

/-- **Strength-`t` block-design joint inclusion theorem**: if `B` is a `t`-`(N, n, lam)`-design on
`U` with `t ≤ N`, then for every `s ≤ t` and every `s`-element subset `C : Finset U`, uniform
block sampling from `B` assigns `C` joint inclusion probability
`(n.choose s : ℝ) / (N.choose s : ℝ)`. -/
theorem jointInclusionProb_uniformBlockMeasure_of_isTDesign {U : Type*} [Fintype U]
    {t N n lam s : ℕ} {B : Finset (Finset U)} (hB : B.IsTDesign t N n lam)
    (htN : t ≤ N) (hs : s ≤ t) {C : Finset U} (hC : #C = s) :
    jointInclusionProb (uniformBlockMeasure B) id C = (n.choose s : ℝ) / (N.choose s : ℝ) := by
  classical
  obtain ⟨htn, hnN⟩ := hB.le_of_isTDesign htN
  have hBne : B.Nonempty := hB.nonempty htN
  have hsn : s ≤ n := hs.trans htn
  have hsN : s ≤ N := hs.trans htN
  have hsub_cnt := hB.card_filter_subset_mul_choose_eq hC hs
  have htot_cnt := hB.card_mul_choose_eq
  have hpos_sub : 0 < (n - s).choose (t - s) := Nat.choose_pos (Nat.sub_le_sub_right htn s)
  have hmul_eq : (#(B.filter (C ⊆ ·)) * N.choose s) * (n - s).choose (t - s) =
      (#B * n.choose s) * (n - s).choose (t - s) := by
    calc (#(B.filter (C ⊆ ·)) * N.choose s) * (n - s).choose (t - s)
        = (#(B.filter (C ⊆ ·)) * (n - s).choose (t - s)) * N.choose s := by ring
      _ = lam * (N.choose s * (N - s).choose (t - s)) := by rw [hsub_cnt]; ring
      _ = (lam * N.choose t) * t.choose s := by rw [← Nat.choose_mul (n := N) hs]; ring
      _ = #B * (n.choose t * t.choose s) := by rw [← htot_cnt]; ring
      _ = (#B * n.choose s) * (n - s).choose (t - s) := by rw [Nat.choose_mul (n := n) hs]; ring
  have hnat_eq : #(B.filter (C ⊆ ·)) * N.choose s = n.choose s * #B := by
    linarith [Nat.eq_of_mul_eq_mul_right hpos_sub hmul_eq]
  have hset : {S : Finset U | C ⊆ S} =
      ((Finset.univ.filter (fun S : Finset U ↦ C ⊆ S) : Finset (Finset U)) : Set (Finset U)) := by
    ext S; simp
  have hinter : B ∩ Finset.univ.filter (fun S : Finset U ↦ C ⊆ S) = B.filter (C ⊆ ·) := by
    ext S; simp
  have hB_ne_zero : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBne.card_ne_zero
  have hNs_ne_zero : (N.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsN).ne'
  rw [jointInclusionProb_def]
  change (uniformBlockMeasure B).real {S : Finset U | C ⊆ S} = _
  rw [uniformBlockMeasure_def, Measure.real, hset, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter, div_eq_div_iff hB_ne_zero hNs_ne_zero]
  exact_mod_cast hnat_eq

/-- Falling-factorial form of the strength-`t` block-design joint inclusion probability:
`jointInclusionProb (uniformBlockMeasure B) id C = n^{(s)} / N^{(s)}`. -/
theorem jointInclusionProb_uniformBlockMeasure_eq_descFactorial_of_isTDesign {U : Type*}
    [Fintype U] {t N n lam s : ℕ} {B : Finset (Finset U)} (hB : B.IsTDesign t N n lam)
    (htN : t ≤ N) (hs : s ≤ t) {C : Finset U} (hC : #C = s) :
    jointInclusionProb (uniformBlockMeasure B) id C =
      (Nat.descFactorial n s : ℝ) / (Nat.descFactorial N s : ℝ) := by
  rw [jointInclusionProb_uniformBlockMeasure_of_isTDesign hB htN hs hC,
    choose_div_choose_eq_descFactorial_div]

/-- **Equivalence of block-design and SRSWOR inclusion probabilities through order `t`**: for any
`t`-`(N, n, lam)`-design `B` on `U` (`t ≤ N`), uniform block sampling from `B` reproduces all
joint inclusion probabilities of `uniformSubsetMeasure U n` of order `s ≤ t`. -/
theorem jointInclusionProb_uniformBlockMeasure_eq_uniformSubsetMeasure_of_isTDesign {U : Type*}
    [Fintype U] {t N n lam s : ℕ} {B : Finset (Finset U)} (hB : B.IsTDesign t N n lam)
    (htN : t ≤ N) (hs : s ≤ t) {C : Finset U} (hC : #C = s) :
    jointInclusionProb (uniformBlockMeasure B) id C =
      jointInclusionProb (uniformSubsetMeasure U n) id C := by
  have hnU : n ≤ Fintype.card U := hB.card_ground ▸ (hB.le_of_isTDesign htN).2
  rw [jointInclusionProb_uniformBlockMeasure_of_isTDesign hB htN hs hC,
    jointInclusionProb_uniformSubsetMeasure hnU hC, hB.card_ground]

/-- First-order inclusion probability under uniform sampling from an `(N, n, lam)`-BIBD (`2 ≤ N`):
`inclusionProb (uniformBlockMeasure B) id ℓ = n / N`. -/
theorem inclusionProb_uniformBlockMeasure_of_isBIBD {U : Type*} [Fintype U]
    {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) (ℓ : U) :
    inclusionProb (uniformBlockMeasure B) id ℓ = (n : ℝ) / (N : ℝ) := by
  have hT : B.IsTDesign 2 N n lam := (Finset.isBIBD_def N n lam B).mp hB
  rw [← jointInclusionProb_singleton,
    jointInclusionProb_uniformBlockMeasure_of_isTDesign hT hN (by norm_num)
      (Finset.card_singleton ℓ)]
  simp

/-- Off-diagonal pairwise inclusion probability under uniform sampling from an `(N, n, lam)`-BIBD
(`i ≠ j`): `pairInclusionProb (uniformBlockMeasure B) id i j = n * (n - 1) / (N * (N - 1))`. -/
theorem pairInclusionProb_uniformBlockMeasure_of_isBIBD_of_ne {U : Type*} [Fintype U]
    {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) {i j : U} (hij : i ≠ j) :
    pairInclusionProb (uniformBlockMeasure B) id i j =
      ((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  classical
  have hT : B.IsTDesign 2 N n lam := (Finset.isBIBD_def N n lam B).mp hB
  have hN : 2 ≤ N := hB.card_ground ▸ Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  rw [pairInclusionProb_eq_jointInclusionProb_pair,
    jointInclusionProb_uniformBlockMeasure_eq_descFactorial_of_isTDesign hT hN le_rfl
      (Finset.card_pair hij),
    cast_descFactorial_two, cast_descFactorial_two]

private lemma bibd_inclusionProb_and_pairInclusionProb_eq {U : Type*} [Fintype U]
    {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) :
    (∀ i : U, inclusionProb (uniformBlockMeasure B) id i =
        inclusionProb (uniformSubsetMeasure U n) id i) ∧
      (∀ i j : U, i ≠ j → pairInclusionProb (uniformBlockMeasure B) id i j =
        pairInclusionProb (uniformSubsetMeasure U n) id i j) := by
  have hT : B.IsTDesign 2 N n lam := (Finset.isBIBD_def N n lam B).mp hB
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← jointInclusionProb_singleton, ← jointInclusionProb_singleton]
    exact jointInclusionProb_uniformBlockMeasure_eq_uniformSubsetMeasure_of_isTDesign hT hN
      (by norm_num) (Finset.card_singleton i)
  · classical
    rw [pairInclusionProb_eq_jointInclusionProb_pair,
      pairInclusionProb_eq_jointInclusionProb_pair]
    exact jointInclusionProb_uniformBlockMeasure_eq_uniformSubsetMeasure_of_isTDesign hT hN
      le_rfl (Finset.card_pair hij)

/-- Sample-total expectation under uniform block sampling from an `(N, n, lam)`-BIBD (`2 ≤ N`)
equals the SRSWOR sample-total expectation for every response `f : U → ℝ`. -/
theorem integral_sampleTotal_uniformBlockMeasure_eq_uniformSubsetMeasure {U : Type*} [Fintype U]
    {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) (f : U → ℝ) :
    ∫ S, sampleTotal id f S ∂(uniformBlockMeasure B) =
      ∫ S, sampleTotal id f S ∂(uniformSubsetMeasure U n) := by
  have hT : B.IsTDesign 2 N n lam := (Finset.isBIBD_def N n lam B).mp hB
  have _ := isProbabilityMeasure_uniformBlockMeasure (hT.nonempty hN)
  have _ := isProbabilityMeasure_uniformSubsetMeasure (U := U)
    (hB.card_ground ▸ (hT.le_of_isTDesign hN).2)
  exact integral_sampleTotal_eq_of_inclusionProb_eq
    (fun ℓ ↦ measurableSet_mem_finset ℓ) (fun ℓ ↦ measurableSet_mem_finset ℓ)
    (bibd_inclusionProb_and_pairInclusionProb_eq hB hN).1 f

/-- Sample-total variance under uniform block sampling from an `(N, n, lam)`-BIBD (`2 ≤ N`) equals
the SRSWOR sample-total variance for every response `f : U → ℝ`. -/
theorem variance_sampleTotal_uniformBlockMeasure_eq_uniformSubsetMeasure {U : Type*} [Fintype U]
    {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) (f : U → ℝ) :
    Var[sampleTotal id f; uniformBlockMeasure B] =
      Var[sampleTotal id f; uniformSubsetMeasure U n] := by
  have hT : B.IsTDesign 2 N n lam := (Finset.isBIBD_def N n lam B).mp hB
  have _ := isProbabilityMeasure_uniformBlockMeasure (hT.nonempty hN)
  have _ := isProbabilityMeasure_uniformSubsetMeasure (U := U)
    (hB.card_ground ▸ (hT.le_of_isTDesign hN).2)
  obtain ⟨hπ₁, hπ₂⟩ := bibd_inclusionProb_and_pairInclusionProb_eq hB hN
  exact variance_sampleTotal_eq_of_pairInclusionProb_eq
    (fun ℓ ↦ measurableSet_mem_finset ℓ) (fun ℓ ↦ measurableSet_mem_finset ℓ) hπ₁ hπ₂ f

/-- Horvitz–Thompson expectation under uniform block sampling from an `(N, n, lam)`-BIBD (`2 ≤ N`)
equals the SRSWOR Horvitz–Thompson expectation for every response `f : U → ℝ`. -/
theorem integral_horvitzThompsonEst_uniformBlockMeasure_eq_uniformSubsetMeasure {U : Type*}
    [Fintype U] {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N)
    (f : U → ℝ) :
    ∫ S, horvitzThompsonEst (uniformBlockMeasure B) id f S ∂(uniformBlockMeasure B) =
      ∫ S, horvitzThompsonEst (uniformSubsetMeasure U n) id f S ∂(uniformSubsetMeasure U n) := by
  have hT : B.IsTDesign 2 N n lam := (Finset.isBIBD_def N n lam B).mp hB
  have _ := isProbabilityMeasure_uniformBlockMeasure (hT.nonempty hN)
  have _ := isProbabilityMeasure_uniformSubsetMeasure (U := U)
    (hB.card_ground ▸ (hT.le_of_isTDesign hN).2)
  exact integral_horvitzThompsonEst_eq_of_inclusionProb_eq
    (fun ℓ ↦ measurableSet_mem_finset ℓ) (fun ℓ ↦ measurableSet_mem_finset ℓ)
    (bibd_inclusionProb_and_pairInclusionProb_eq hB hN).1 f

/-- Horvitz–Thompson variance under uniform block sampling from an `(N, n, lam)`-BIBD (`2 ≤ N`)
equals the SRSWOR Horvitz–Thompson variance for every response `f : U → ℝ`. -/
theorem variance_horvitzThompsonEst_uniformBlockMeasure_eq_uniformSubsetMeasure {U : Type*}
    [Fintype U] {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N)
    (f : U → ℝ) :
    Var[horvitzThompsonEst (uniformBlockMeasure B) id f; uniformBlockMeasure B] =
      Var[horvitzThompsonEst (uniformSubsetMeasure U n) id f; uniformSubsetMeasure U n] := by
  have hT : B.IsTDesign 2 N n lam := (Finset.isBIBD_def N n lam B).mp hB
  have _ := isProbabilityMeasure_uniformBlockMeasure (hT.nonempty hN)
  have _ := isProbabilityMeasure_uniformSubsetMeasure (U := U)
    (hB.card_ground ▸ (hT.le_of_isTDesign hN).2)
  obtain ⟨hπ₁, hπ₂⟩ := bibd_inclusionProb_and_pairInclusionProb_eq hB hN
  exact variance_horvitzThompsonEst_eq_of_pairInclusionProb_eq
    (fun ℓ ↦ measurableSet_mem_finset ℓ) (fun ℓ ↦ measurableSet_mem_finset ℓ) hπ₁ hπ₂ f

end BlockDesignSampling

/-! ### 5. Finite-design sharpness witnesses -/

section FiniteDesignWitnesses

/-- Concrete `Fin 4` strength-`1` vs strength-`2` sharpness witness: the partition design
`{{0, 1}, {2, 3}}` on `Fin 4` is a `1`-`(4, 2, 1)`-design matching SRSWOR in all first-order
inclusion probabilities and sample-total expectations, but fails to be a BIBD and has strictly
different sample-total variance (`1 ≠ 1 / 3`) from `uniformSubsetMeasure (Fin 4) 2`. -/
theorem exists_fin4_oneDesign_not_bibd_variance_ne :
    ∃ (B : Finset (Finset (Fin 4))) (f : Fin 4 → ℝ),
      B.IsTDesign 1 4 2 1 ∧
      (∀ lam, ¬ B.IsBIBD 4 2 lam) ∧
      (∀ i : Fin 4,
        inclusionProb (uniformBlockMeasure B) id i =
          inclusionProb (uniformSubsetMeasure (Fin 4) 2) id i) ∧
      (∫ S, sampleTotal id f S ∂(uniformBlockMeasure B) =
        ∫ S, sampleTotal id f S ∂(uniformSubsetMeasure (Fin 4) 2)) ∧
      Var[sampleTotal id f; uniformBlockMeasure B] ≠
        Var[sampleTotal id f; uniformSubsetMeasure (Fin 4) 2] := by
  let B : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
  let f : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hT1 : B.IsTDesign 1 4 2 1 := by
    rw [Finset.isTDesign_iff, Fintype.card_fin]
    decide
  have hnotBIBD : ∀ lam, ¬ B.IsBIBD 4 2 lam := by
    intro lam hbibd
    have h01 := hbibd.card_filter_pair_eq (by decide : (0 : Fin 4) ≠ 1)
    have h02 := hbibd.card_filter_pair_eq (by decide : (0 : Fin 4) ≠ 2)
    have hc01 : #(B.filter (fun β ↦ (0 : Fin 4) ∈ β ∧ (1 : Fin 4) ∈ β)) = 1 := by decide
    have hc02 : #(B.filter (fun β ↦ (0 : Fin 4) ∈ β ∧ (2 : Fin 4) ∈ β)) = 0 := by decide
    omega
  have hπ1 : ∀ i : Fin 4,
      inclusionProb (uniformBlockMeasure B) id i =
        inclusionProb (uniformSubsetMeasure (Fin 4) 2) id i := by
    intro i
    rw [← jointInclusionProb_singleton, ← jointInclusionProb_singleton]
    exact jointInclusionProb_uniformBlockMeasure_eq_uniformSubsetMeasure_of_isTDesign
      hT1 (by norm_num) le_rfl (Finset.card_singleton i)
  have hBne : B.Nonempty := hT1.nonempty (by norm_num)
  have _ := isProbabilityMeasure_uniformBlockMeasure hBne
  have _ := isProbabilityMeasure_uniformSubsetMeasure (U := Fin 4) (q := 2) (by simp)
  have hexp : ∫ S, sampleTotal id f S ∂(uniformBlockMeasure B) =
      ∫ S, sampleTotal id f S ∂(uniformSubsetMeasure (Fin 4) 2) :=
    integral_sampleTotal_eq_of_inclusionProb_eq
      (fun ℓ ↦ measurableSet_mem_finset ℓ) (fun ℓ ↦ measurableSet_mem_finset ℓ) hπ1 f
  have hsum1 : ∑ ℓ : Fin 4, f ℓ = 2 := by
    rw [Fin.sum_univ_four]; norm_num [f]
  have hsum2 : ∑ ℓ : Fin 4, f ℓ ^ 2 = 2 := by
    rw [Fin.sum_univ_four]; norm_num [f]
  have hvar_srs : Var[sampleTotal id f; uniformSubsetMeasure (Fin 4) 2] = 1 / 3 := by
    rw [variance_sampleTotal_uniformSubsetMeasure (by simp) (by norm_num) (by simp) f]
    simp only [Fintype.card_fin]
    rw [hsum1, hsum2]; norm_num
  have hexp_B : ∫ S, sampleTotal id f S ∂(uniformBlockMeasure B) = 1 := by
    rw [hexp, integral_sampleTotal_uniformSubsetMeasure (by norm_num) (by simp) f]
    simp only [Fintype.card_fin]
    rw [hsum1]; norm_num
  have hvar_B : Var[sampleTotal id f; uniformBlockMeasure B] = 1 := by
    rw [variance_eq_integral (measurable_sampleTotal_id f).aemeasurable, hexp_B,
      integral_uniformBlockMeasure hBne]
    have hcardB : #B = 2 := by decide
    have hdisj : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
    rw [hcardB, show B = {{0, 1}, {2, 3}} from rfl, Finset.sum_pair hdisj]
    have ht01 : sampleTotal id f ({0, 1} : Finset (Fin 4)) = 2 := by
      rw [sampleTotal_apply, id_eq, Finset.sum_pair (by decide)]; norm_num [f]
    have ht23 : sampleTotal id f ({2, 3} : Finset (Fin 4)) = 0 := by
      rw [sampleTotal_apply, id_eq, Finset.sum_pair (by decide)]; norm_num [f]
    rw [ht01, ht23]; norm_num
  refine ⟨B, f, hT1, hnotBIBD, hπ1, hexp, ?_⟩
  rw [hvar_B, hvar_srs]; norm_num

/-- Concrete `Fin 7` Fano `(7, 3, 1)`-BIBD witness separating uniform block-design sampling from
SRSWOR (`uniformBlockMeasure B ≠ uniformSubsetMeasure (Fin 7) 3`, `#B = 7 ≠ 35`, and distinct
third-order inclusion probabilities `1 / 7 ≠ 1 / 35`) while exhibiting exact agreement of all
first- and second-order inclusion probabilities and identical, strictly positive Horvitz–Thompson
and sample-total variances (`4 / 3` and `12 / 49`). -/
example :
    ∃ (B : Finset (Finset (Fin 7))) (f : Fin 7 → ℝ) (C : Finset (Fin 7)),
      B.IsSymmetricBIBD 7 3 1 ∧
      uniformBlockMeasure B ≠ uniformSubsetMeasure (Fin 7) 3 ∧
      #C = 3 ∧
      jointInclusionProb (uniformBlockMeasure B) id C = 1 / 7 ∧
      jointInclusionProb (uniformSubsetMeasure (Fin 7) 3) id C = 1 / 35 ∧
      (∀ i : Fin 7,
        inclusionProb (uniformBlockMeasure B) id i =
          inclusionProb (uniformSubsetMeasure (Fin 7) 3) id i) ∧
      (∀ i j : Fin 7,
        pairInclusionProb (uniformBlockMeasure B) id i j =
          pairInclusionProb (uniformSubsetMeasure (Fin 7) 3) id i j) ∧
      Var[horvitzThompsonEst (uniformBlockMeasure B) id f; uniformBlockMeasure B] = 4 / 3 ∧
      Var[horvitzThompsonEst (uniformSubsetMeasure (Fin 7) 3) id f;
        uniformSubsetMeasure (Fin 7) 3] = 4 / 3 ∧
      Var[sampleTotal id f; uniformBlockMeasure B] = 12 / 49 ∧
      Var[sampleTotal id f; uniformSubsetMeasure (Fin 7) 3] = 12 / 49 := by
  let e : ZMod 7 ≃ Fin 7 := (ZMod.finEquiv 7).symm.toEquiv
  let B : Finset (Finset (Fin 7)) :=
    Finset.paleySevenDiffSet.differenceSetDevelopment.map
      (Finset.mapEmbedding e.toEmbedding).toEmbedding
  have hSym : B.IsSymmetricBIBD 7 3 1 :=
    e.isSymmetricBIBD_map_iff.mpr
      Finset.isSymmetricBIBD_differenceSetDevelopment_paleySevenDiffSet
  have hBIBD : B.IsBIBD 7 3 1 := hSym.isBIBD
  have hT2 : B.IsTDesign 2 7 3 1 := (Finset.isBIBD_def 7 3 1 B).mp hBIBD
  obtain ⟨C, hCB⟩ := hT2.nonempty (by norm_num)
  have hcardC : #C = 3 := hBIBD.card_block hCB
  have hcardB : #B = 7 := hSym.card_blocks
  have hC_B : jointInclusionProb (uniformBlockMeasure B) id C = 1 / 7 := by
    have hset : {S : Finset (Fin 7) | C ⊆ S} =
        ((Finset.univ.filter (fun S : Finset (Fin 7) ↦ C ⊆ S) : Finset (Finset (Fin 7))) :
          Set (Finset (Fin 7))) := by
      ext S; simp
    have hinter : B ∩ Finset.univ.filter (fun S : Finset (Fin 7) ↦ C ⊆ S) = {C} := by
      ext S
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨hSB, hCS⟩ ↦ (Finset.eq_of_subset_of_card_le hCS
        (by rw [hBIBD.card_block hSB, hcardC])).symm, ?_⟩
      rintro rfl
      exact ⟨hCB, Finset.Subset.rfl⟩
    rw [jointInclusionProb_def]
    change (uniformBlockMeasure B).real {S : Finset (Fin 7) | C ⊆ S} = _
    rw [uniformBlockMeasure_def, Measure.real, hset, uniformOn_apply_finset, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter, Finset.card_singleton, hcardB]
    norm_num
  have hC_SRS : jointInclusionProb (uniformSubsetMeasure (Fin 7) 3) id C = 1 / 35 := by
    rw [jointInclusionProb_uniformSubsetMeasure (by simp) hcardC, Fintype.card_fin,
      show Nat.choose 7 3 = 35 by decide]
    norm_num
  have hmeas_ne : uniformBlockMeasure B ≠ uniformSubsetMeasure (Fin 7) 3 := by
    intro heq
    have h := congr_arg (fun μ ↦ jointInclusionProb μ id C) heq
    rw [hC_B, hC_SRS] at h
    norm_num at h
  obtain ⟨hπ1, hπ2_ne⟩ := bibd_inclusionProb_and_pairInclusionProb_eq hBIBD (by norm_num)
  have hπ2 : ∀ i j : Fin 7,
      pairInclusionProb (uniformBlockMeasure B) id i j =
        pairInclusionProb (uniformSubsetMeasure (Fin 7) 3) id i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hπ1 i]
    · exact hπ2_ne i j hij
  let f : Fin 7 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hsum1 : ∑ ℓ : Fin 7, f ℓ = 1 := by
    simp [f]
  have hsum2 : ∑ ℓ : Fin 7, f ℓ ^ 2 = 1 := by
    have hsq : (fun ℓ : Fin 7 ↦ f ℓ ^ 2) = f := by
      ext ℓ; by_cases h0 : ℓ = 0 <;> simp [f, h0]
    rw [hsq, hsum1]
  have hvar_ht_srs : Var[horvitzThompsonEst (uniformSubsetMeasure (Fin 7) 3) id f;
      uniformSubsetMeasure (Fin 7) 3] = 4 / 3 := by
    rw [variance_horvitzThompsonEst_uniformSubsetMeasure (by simp) (by norm_num) (by simp) f]
    simp only [Fintype.card_fin]
    rw [hsum1, hsum2]; norm_num
  have hvar_ht_B : Var[horvitzThompsonEst (uniformBlockMeasure B) id f;
      uniformBlockMeasure B] = 4 / 3 := by
    rw [variance_horvitzThompsonEst_uniformBlockMeasure_eq_uniformSubsetMeasure
      hBIBD (by norm_num) f, hvar_ht_srs]
  have hvar_tot_srs : Var[sampleTotal id f; uniformSubsetMeasure (Fin 7) 3] = 12 / 49 := by
    rw [variance_sampleTotal_uniformSubsetMeasure (by simp) (by norm_num) (by simp) f]
    simp only [Fintype.card_fin]
    rw [hsum1, hsum2]; norm_num
  have hvar_tot_B : Var[sampleTotal id f; uniformBlockMeasure B] = 12 / 49 := by
    rw [variance_sampleTotal_uniformBlockMeasure_eq_uniformSubsetMeasure hBIBD (by norm_num) f,
      hvar_tot_srs]
  exact ⟨B, f, C, hSym, hmeas_ne, hcardC, hC_B, hC_SRS, hπ1, hπ2,
    hvar_ht_B, hvar_ht_srs, hvar_tot_B, hvar_tot_srs⟩

end FiniteDesignWitnesses

end ProbabilityTheory

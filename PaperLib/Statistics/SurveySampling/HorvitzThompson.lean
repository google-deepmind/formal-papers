module

public import PaperLib.Probability.Moments.DeltaMethod
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Horvitz–Thompson Finite-Population Estimation and Sub-Gaussian Tails

Scale-parameterized sub-Gaussian concentration, Horvitz–Thompson inverse-probability-weighted
finite-population estimation, exact without-replacement variance and unbiased sample-variance
estimation under uniform subset sampling, and root-scale Jensen and delta-method identities.

## Main declarations

* `ProbabilityTheory.IsSubgaussian`, `ProbabilityTheory.isSubgaussian_def`,
  `ProbabilityTheory.isSubgaussian_iff`, `ProbabilityTheory.IsSubgaussian.nonneg`,
  `ProbabilityTheory.IsSubgaussian.hasSubgaussianMGF_of_integral_eq_zero`,
  `ProbabilityTheory.IsSubgaussian.measureReal_ge_le`,
  `ProbabilityTheory.IsSubgaussian.measureReal_le_le`,
  `ProbabilityTheory.IsSubgaussian.measureReal_abs_ge_le`,
  `ProbabilityTheory.isSubgaussian_of_mem_Icc`.
* `ProbabilityTheory.inclusionProb`, `ProbabilityTheory.inclusionProb_def`,
  `ProbabilityTheory.inclusionProb_nonneg`, `ProbabilityTheory.inclusionProb_le_one`,
  `ProbabilityTheory.horvitzThompsonEst`, `ProbabilityTheory.horvitzThompsonEst_def`,
  `ProbabilityTheory.horvitzThompsonEst_zero`, `ProbabilityTheory.horvitzThompsonEst_add`,
  `ProbabilityTheory.horvitzThompsonEst_smul`,
  `ProbabilityTheory.measurable_horvitzThompsonEst`,
  `ProbabilityTheory.integrable_horvitzThompsonEst`,
  `ProbabilityTheory.integral_horvitzThompsonEst`,
  `ProbabilityTheory.filter_pos_nonempty_of_sum_pos`,
  `ProbabilityTheory.isSubgaussian_horvitzThompsonEst_rel`,
  `ProbabilityTheory.measureReal_sqrt_abs_sub_div_ge_le`,
  `ProbabilityTheory.measureReal_sqrt_sub_div_ge_le`.
* `ProbabilityTheory.uniformSubsetMeasure`, `ProbabilityTheory.uniformSubsetMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_uniformSubsetMeasure`,
  `ProbabilityTheory.inclusionProb_uniformSubsetMeasure`,
  `ProbabilityTheory.variance_horvitzThompsonEst_uniformSubsetMeasure`,
  `ProbabilityTheory.uniformSampleVarHT`, `ProbabilityTheory.uniformSampleVarHT_def`,
  `ProbabilityTheory.uniformSampleVarHT_zero`, `ProbabilityTheory.uniformSampleVarHT_empty`,
  `ProbabilityTheory.integral_uniformSampleVarHT_uniformSubsetMeasure`.
* `ProbabilityTheory.integral_sqrt_le_sqrt_integral`,
  `ProbabilityTheory.taylorMeanApprox_sqrt`, `ProbabilityTheory.deriv_sqrt_sq_mul`.
* `ProbabilityTheory.exists_uniformSubsetMeasure_fin3_witness`,
  `ProbabilityTheory.exists_nonuniform_horvitzThompson_witness`.

## References

* Lorenzo Lazzarino, Katherine J. Pearce, Nathaniel Pritchard, *Blind error estimation for CUR
  approximation*, arXiv:2609.23810 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Scale-parameterized sub-Gaussian predicate and bounded-range lemma -/

section Subgaussian

/-- Scale-parameterized sub-Gaussian predicate: `X` is `σ`-sub-Gaussian under `μ` if `0 ≤ σ` and
the centered random variable `X - ∫ y, X y ∂μ` has sub-Gaussian moment-generating function with
variance proxy `σ ^ 2`. -/
def IsSubgaussian {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σ : ℝ) (μ : Measure Ω) :
    Prop :=
  0 ≤ σ ∧ HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) ⟨σ ^ 2, sq_nonneg σ⟩ μ

/-- Definitional unfolding of `ProbabilityTheory.IsSubgaussian`. -/
theorem isSubgaussian_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σ : ℝ) (μ : Measure Ω) :
    IsSubgaussian X σ μ =
      (0 ≤ σ ∧ HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) ⟨σ ^ 2, sq_nonneg σ⟩ μ) := rfl

/-- Characterization of `ProbabilityTheory.IsSubgaussian`. -/
@[simp, grind =]
theorem isSubgaussian_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σ : ℝ) (μ : Measure Ω) :
    IsSubgaussian X σ μ ↔
      0 ≤ σ ∧ HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) ⟨σ ^ 2, sq_nonneg σ⟩ μ := Iff.rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {σ : ℝ}

/-- The scale parameter `σ` in `ProbabilityTheory.IsSubgaussian X σ μ` is nonnegative. -/
theorem IsSubgaussian.nonneg (h : IsSubgaussian X σ μ) : 0 ≤ σ := h.1

/-- If `X` is `σ`-sub-Gaussian under `μ` and has integral zero, then `X` has sub-Gaussian
moment-generating function with variance proxy `σ ^ 2`. -/
theorem IsSubgaussian.hasSubgaussianMGF_of_integral_eq_zero (h : IsSubgaussian X σ μ)
    (hm : ∫ y, X y ∂μ = 0) :
    HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ := by simpa [hm] using h.2

/-- Upper Chernoff tail bound for a `σ`-sub-Gaussian random variable: for all `t ≥ 0`,
`μ.real {ω | t ≤ X ω - ∫ y, X y ∂μ} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2))`. -/
theorem IsSubgaussian.measureReal_ge_le (h : IsSubgaussian X σ μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ X ω - ∫ y, X y ∂μ} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
  (h.2.measure_ge_le ht).trans_eq rfl

/-- Lower Chernoff tail bound for a `σ`-sub-Gaussian random variable: for all `t ≥ 0`,
`μ.real {ω | X ω - ∫ y, X y ∂μ ≤ -t} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2))`. -/
theorem IsSubgaussian.measureReal_le_le (h : IsSubgaussian X σ μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | X ω - ∫ y, X y ∂μ ≤ -t} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have hset : {ω | X ω - ∫ y, X y ∂μ ≤ -t} = {ω | t ≤ -(X ω - ∫ y, X y ∂μ)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; exact le_neg
  rw [hset]
  exact (h.2.neg.measure_ge_le ht).trans_eq rfl

/-- Two-sided Chernoff tail bound for a `σ`-sub-Gaussian random variable: for all `t ≥ 0`,
`μ.real {ω | t ≤ |X ω - ∫ y, X y ∂μ|} ≤ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))`. -/
theorem IsSubgaussian.measureReal_abs_ge_le (h : IsSubgaussian X σ μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω - ∫ y, X y ∂μ|} ≤ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  calc μ.real {ω | t ≤ |X ω - ∫ y, X y ∂μ|}
      ≤ μ.real {ω | t ≤ X ω - ∫ y, X y ∂μ} +
          μ.real {ω | t ≤ -(X ω - ∫ y, X y ∂μ)} := TauCeti.measureReal_le_abs_le_add
    _ = μ.real {ω | t ≤ X ω - ∫ y, X y ∂μ} +
          μ.real {ω | X ω - ∫ y, X y ∂μ ≤ -t} := by
        congr 2; ext ω; simp only [Set.mem_ofPred_eq]; exact le_neg.symm
    _ ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) + Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
        add_le_add (h.measureReal_ge_le ht) (h.measureReal_le_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by ring

/-- **Wainwright bounded-range sub-Gaussian lemma**: if `X` is a.e. measurable under a probability
measure `μ` with nonzero expectation `∫ ω, X ω ∂μ = m` and `(X - m) / m` lies almost surely in
`Set.Icc z₁ z₂`, then `(X - m) / m` is `((z₂ - z₁) / 2)`-sub-Gaussian under `μ`. -/
theorem isSubgaussian_of_mem_Icc [IsProbabilityMeasure μ] {m z₁ z₂ : ℝ}
    (hX : AEMeasurable X μ) (hint : ∫ ω, X ω ∂μ = m) (hm : m ≠ 0)
    (hmem : ∀ᵐ ω ∂μ, (X ω - m) / m ∈ Set.Icc z₁ z₂) :
    IsSubgaussian (fun ω ↦ (X ω - m) / m) ((z₂ - z₁) / 2) μ := by
  obtain ⟨ω₀, hω₀⟩ := hmem.exists
  have hz : z₁ ≤ z₂ := hω₀.1.trans hω₀.2
  have hZ_meas : AEMeasurable (fun ω ↦ (X ω - m) / m) μ := (hX.sub_const m).div_const m
  have hZ_int : Integrable (fun ω ↦ (X ω - m) / m) μ :=
    Integrable.of_mem_Icc z₁ z₂ hZ_meas hmem
  have hX_int : Integrable X μ := by
    refine ((hZ_int.const_mul m).add (integrable_const m)).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; field_simp [hm]; ring
  have hZ_mean : ∫ ω, (X ω - m) / m ∂μ = 0 := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_sub hX_int (integrable_const m), integral_const,
      probReal_univ, one_smul, hint, sub_self, zero_mul]
  have hmgf := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hZ_meas hmem hZ_mean
  have hparam : (‖z₂ - z₁‖₊ / 2) ^ 2 = ⟨((z₂ - z₁) / 2) ^ 2, sq_nonneg _⟩ := by
    ext; simp [Real.norm_of_nonneg (sub_nonneg.mpr hz)]; rfl
  rw [hparam] at hmgf
  refine ⟨by linarith, ?_⟩
  simpa [hZ_mean] using hmgf

end Subgaussian

/-! ### 2. Horvitz–Thompson finite-universe estimator and root-scale concentration -/

section HorvitzThompson

/-- First-order inclusion probability `π_ℓ = μ {ω | ℓ ∈ S ω}` of element `ℓ : U` under sampling
design `S : Ω → Finset U` and measure `μ`. -/
noncomputable def inclusionProb {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (ℓ : U) : ℝ :=
  μ.real {ω | ℓ ∈ S ω}

/-- Definitional unfolding of `ProbabilityTheory.inclusionProb`. -/
theorem inclusionProb_def {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (ℓ : U) :
    inclusionProb μ S ℓ = μ.real {ω | ℓ ∈ S ω} := rfl

/-- Inclusion probabilities are nonnegative. -/
theorem inclusionProb_nonneg {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (ℓ : U) :
    0 ≤ inclusionProb μ S ℓ := measureReal_nonneg

/-- On a probability space, every inclusion probability is at most `1`. -/
theorem inclusionProb_le_one {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Finset U) (ℓ : U) :
    inclusionProb μ S ℓ ≤ 1 := measureReal_le_one

/-- Horvitz–Thompson inverse-probability-weighted finite-population total estimator
`∑ ℓ ∈ S ω, (inclusionProb μ S ℓ)⁻¹ * f ℓ`. -/
noncomputable def horvitzThompsonEst {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) : ℝ :=
  ∑ ℓ ∈ S ω, (inclusionProb μ S ℓ)⁻¹ * f ℓ

/-- Definitional unfolding of `ProbabilityTheory.horvitzThompsonEst`. -/
theorem horvitzThompsonEst_def {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) (ω : Ω) :
    horvitzThompsonEst μ S f ω = ∑ ℓ ∈ S ω, (inclusionProb μ S ℓ)⁻¹ * f ℓ := rfl

/-- `ProbabilityTheory.horvitzThompsonEst` vanishes on the zero function. -/
@[simp, grind =]
theorem horvitzThompsonEst_zero {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (ω : Ω) :
    horvitzThompsonEst μ S 0 ω = 0 := by simp [horvitzThompsonEst_def]

/-- Additivity of `ProbabilityTheory.horvitzThompsonEst` in the integrand. -/
@[simp, grind =]
theorem horvitzThompsonEst_add {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (f g : U → ℝ) (ω : Ω) :
    horvitzThompsonEst μ S (f + g) ω =
      horvitzThompsonEst μ S f ω + horvitzThompsonEst μ S g ω := by
  simp only [horvitzThompsonEst_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `ProbabilityTheory.horvitzThompsonEst` in the integrand. -/
@[simp, grind =]
theorem horvitzThompsonEst_smul {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) (c : ℝ) (f : U → ℝ) (ω : Ω) :
    horvitzThompsonEst μ S (c • f) ω = c * horvitzThompsonEst μ S f ω := by
  simp only [horvitzThompsonEst_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

private lemma horvitzThompsonEst_eq_fun_sum_univ_indicator {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] (μ : Measure Ω) (S : Ω → Finset U) (f : U → ℝ) :
    horvitzThompsonEst μ S f =
      fun ω ↦ ∑ ℓ : U, {ω' | ℓ ∈ S ω'}.indicator (fun _ ↦ (inclusionProb μ S ℓ)⁻¹ * f ℓ) ω := by
  classical
  ext ω; rw [horvitzThompsonEst_def]
  have hsub : S ω = Finset.univ.filter (fun ℓ : U ↦ ℓ ∈ S ω) := by ext ℓ; simp
  conv_lhs => rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : ℓ ∈ S ω <;> simp [hℓ]

/-- Measurability of `ProbabilityTheory.horvitzThompsonEst` over a finite universe when each
element-inclusion event is measurable. -/
theorem measurable_horvitzThompsonEst {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} {S : Ω → Finset U} (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) :
    Measurable (horvitzThompsonEst μ S f) := by
  let _ := Fintype.ofFinite U
  rw [horvitzThompsonEst_eq_fun_sum_univ_indicator]
  exact Finset.measurable_fun_sum Finset.univ fun ℓ _ ↦ measurable_const.indicator (hS ℓ)

/-- Integrability of `ProbabilityTheory.horvitzThompsonEst` on any finite measure space over a
finite universe when each element-inclusion event `{ω | ℓ ∈ S ω}` is measurable. -/
theorem integrable_horvitzThompsonEst {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Finset U}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω}) (f : U → ℝ) :
    Integrable (horvitzThompsonEst μ S f) μ := by
  let _ := Fintype.ofFinite U
  rw [horvitzThompsonEst_eq_fun_sum_univ_indicator]
  exact integrable_finsetSum Finset.univ fun ℓ _ ↦
    (integrable_const ((inclusionProb μ S ℓ)⁻¹ * f ℓ)).indicator (hS ℓ)

/-- **Unbiasedness of the Horvitz–Thompson estimator**: if every element-inclusion event is
measurable and every element with `f ℓ ≠ 0` has positive inclusion probability, then
`∫ ω, horvitzThompsonEst μ S f ω ∂μ = ∑ ℓ, f ℓ`. -/
theorem integral_horvitzThompsonEst {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Finset U} {f : U → ℝ}
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (hπ : ∀ ℓ, f ℓ ≠ 0 → 0 < inclusionProb μ S ℓ) :
    ∫ ω, horvitzThompsonEst μ S f ω ∂μ = ∑ ℓ : U, f ℓ := by
  rw [horvitzThompsonEst_eq_fun_sum_univ_indicator, integral_finsetSum _ fun ℓ _ ↦
      (integrable_const ((inclusionProb μ S ℓ)⁻¹ * f ℓ)).indicator (hS ℓ)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_indicator (hS ℓ), setIntegral_const, smul_eq_mul, ← inclusionProb_def]
  by_cases hf0 : f ℓ = 0
  · simp [hf0]
  · rw [← mul_assoc, mul_inv_cancel₀ (hπ ℓ hf0).ne', one_mul]

/-- If `f ≥ 0` on `U` and `0 < ∑ ℓ, f ℓ`, then the positive support
`Finset.univ.filter (fun ℓ ↦ 0 < f ℓ)` is nonempty. -/
theorem filter_pos_nonempty_of_sum_pos {U : Type*} [Fintype U] {f : U → ℝ}
    (hf_nonneg : ∀ ℓ, 0 ≤ f ℓ) (hf_pos : 0 < ∑ ℓ, f ℓ) :
    (@Finset.filter U (fun ℓ ↦ 0 < f ℓ) (Classical.decPred _) Finset.univ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ ℓ, f ℓ = 0 := fun ℓ ↦ by
    by_contra hne
    have hmem : ℓ ∈ @Finset.filter U (fun ℓ ↦ 0 < f ℓ) (Classical.decPred _) Finset.univ := by
      simp [lt_of_le_of_ne (hf_nonneg ℓ) (Ne.symm hne)]
    rw [hemp] at hmem
    exact Finset.notMem_empty ℓ hmem
  linarith [Finset.sum_eq_zero (s := Finset.univ) fun ℓ _ ↦ hzero ℓ]

private lemma horvitzThompsonEst_nonneg {Ω U : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → Finset U) {f : U → ℝ} (hf_nonneg : ∀ ℓ, 0 ≤ f ℓ) (ω : Ω) :
    0 ≤ horvitzThompsonEst μ S f ω := by
  rw [horvitzThompsonEst_def]
  exact Finset.sum_nonneg fun ℓ _ ↦
    mul_nonneg (inv_nonneg.mpr (inclusionProb_nonneg μ S ℓ)) (hf_nonneg ℓ)

private lemma horvitzThompsonEst_le_sup_mul_sum {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} {S : Ω → Finset U} {f : U → ℝ}
    (hf_nonneg : ∀ ℓ, 0 ≤ f ℓ) (hf_pos : 0 < ∑ ℓ, f ℓ) (ω : Ω) :
    let supp := @Finset.filter U (fun ℓ ↦ 0 < f ℓ) (Classical.decPred _) Finset.univ
    let M := supp.sup' (filter_pos_nonempty_of_sum_pos hf_nonneg hf_pos)
      (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹)
    horvitzThompsonEst μ S f ω ≤ M * ∑ ℓ, f ℓ := by
  classical
  intro supp M
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨ℓ₀, hℓ₀⟩ := filter_pos_nonempty_of_sum_pos hf_nonneg hf_pos
    exact (inv_nonneg.mpr (inclusionProb_nonneg μ S ℓ₀)).trans
      (Finset.le_sup' (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹) hℓ₀)
  rw [horvitzThompsonEst_def, Finset.mul_sum]
  calc ∑ ℓ ∈ S ω, (inclusionProb μ S ℓ)⁻¹ * f ℓ
      ≤ ∑ ℓ ∈ S ω, M * f ℓ := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        by_cases hf0 : f ℓ = 0
        · simp [hf0]
        · have hmem : ℓ ∈ supp := by
            simp [supp, lt_of_le_of_ne (hf_nonneg ℓ) (Ne.symm hf0)]
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j ↦ (inclusionProb μ S j)⁻¹) hmem) (hf_nonneg ℓ)
    _ ≤ ∑ ℓ : U, M * f ℓ :=
        Finset.sum_le_univ_sum_of_nonneg fun ℓ ↦ mul_nonneg hM_nonneg (hf_nonneg ℓ)

private lemma one_le_sup_inv_inclusionProb {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U} {f : U → ℝ}
    (hf_nonneg : ∀ ℓ, 0 ≤ f ℓ) (hf_pos : 0 < ∑ ℓ, f ℓ)
    (hπ : ∀ ℓ, 0 < f ℓ → 0 < inclusionProb μ S ℓ) :
    let supp := @Finset.filter U (fun ℓ ↦ 0 < f ℓ) (Classical.decPred _) Finset.univ
    1 ≤ supp.sup' (filter_pos_nonempty_of_sum_pos hf_nonneg hf_pos)
      (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹) := by
  intro supp
  obtain ⟨ℓ₀, hℓ₀⟩ := filter_pos_nonempty_of_sum_pos hf_nonneg hf_pos
  have hfℓ₀ : 0 < f ℓ₀ := by simpa [supp] using hℓ₀
  have hinv : 1 ≤ (inclusionProb μ S ℓ₀)⁻¹ :=
    (one_le_inv₀ (hπ ℓ₀ hfℓ₀)).mpr (inclusionProb_le_one μ S ℓ₀)
  exact hinv.trans (Finset.le_sup' (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹) hℓ₀)

private lemma integral_rel_horvitzThompsonEst_eq_zero {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U} {f : U → ℝ}
    (hf_nonneg : ∀ ℓ, 0 ≤ f ℓ) (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (hπ : ∀ ℓ, 0 < f ℓ → 0 < inclusionProb μ S ℓ) :
    ∫ ω, (horvitzThompsonEst μ S f ω - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ ∂μ = 0 := by
  have hπ' : ∀ ℓ, f ℓ ≠ 0 → 0 < inclusionProb μ S ℓ := fun ℓ hne ↦
    hπ ℓ (lt_of_le_of_ne (hf_nonneg ℓ) (Ne.symm hne))
  have hint := integrable_horvitzThompsonEst (μ := μ) hS f
  have hexp := integral_horvitzThompsonEst (μ := μ) hS hπ'
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul, hexp, sub_self, zero_mul]

/-- **Relative-error sub-Gaussianity of the Horvitz–Thompson estimator**: for a nonnegative target
`f : U → ℝ` with positive total `F = ∑ ℓ, f ℓ > 0`, measurable element-inclusion events, and
positive inclusion probabilities on the support `supp = {ℓ | 0 < f ℓ}`, the relative error
`(horvitzThompsonEst μ S f - F) / F` is `(M / 2)`-sub-Gaussian where
`M = sup'_{ℓ ∈ supp} (inclusionProb μ S ℓ)⁻¹`. -/
theorem isSubgaussian_horvitzThompsonEst_rel {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U} {f : U → ℝ}
    (hf_nonneg : ∀ ℓ, 0 ≤ f ℓ) (hf_pos : 0 < ∑ ℓ, f ℓ)
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (hπ : ∀ ℓ, 0 < f ℓ → 0 < inclusionProb μ S ℓ) :
    let supp := @Finset.filter U (fun ℓ ↦ 0 < f ℓ) (Classical.decPred _) Finset.univ
    let M := supp.sup' (filter_pos_nonempty_of_sum_pos hf_nonneg hf_pos)
      (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹)
    IsSubgaussian (fun ω ↦ (horvitzThompsonEst μ S f ω - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ) (M / 2) μ := by
  intro supp M
  have hπ' : ∀ ℓ, f ℓ ≠ 0 → 0 < inclusionProb μ S ℓ := fun ℓ hne ↦
    hπ ℓ (lt_of_le_of_ne (hf_nonneg ℓ) (Ne.symm hne))
  have hmeas : AEMeasurable (horvitzThompsonEst μ S f) μ :=
    (measurable_horvitzThompsonEst hS f).aemeasurable
  have hexp : ∫ ω, horvitzThompsonEst μ S f ω ∂μ = ∑ ℓ, f ℓ :=
    integral_horvitzThompsonEst hS hπ'
  have hmem : ∀ᵐ ω ∂μ,
      (horvitzThompsonEst μ S f ω - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ ∈ Set.Icc (-1 : ℝ) (M - 1) := by
    refine ae_of_all _ fun ω ↦ ⟨?_, ?_⟩
    · rw [le_div_iff₀ hf_pos]; linarith [horvitzThompsonEst_nonneg μ S hf_nonneg ω]
    · rw [div_le_iff₀ hf_pos]
      linarith [horvitzThompsonEst_le_sup_mul_sum (μ := μ) (S := S) hf_nonneg hf_pos ω]
  have hsubG := isSubgaussian_of_mem_Icc (μ := μ) hmeas hexp hf_pos.ne' hmem
  simpa only [show ((M - 1) - (-1 : ℝ)) / 2 = M / 2 by ring] using hsubG

private lemma abs_sq_sub_div_ge_of_sqrt_abs_sub_div_ge {u s ε : ℝ}
    (hu : 0 ≤ u) (hs : 0 < s) (hε : 0 ≤ ε) (h : ε ≤ |u - s| / s) :
    |ε ^ 2 - 2 * ε| ≤ |(u ^ 2 - s ^ 2) / s ^ 2| := by
  set r : ℝ := (u - s) / s
  have hr_eq : (u ^ 2 - s ^ 2) / s ^ 2 = r ^ 2 + 2 * r := by
    dsimp [r]; field_simp [hs.ne']; ring
  have hε_abs : ε ≤ |r| := by simpa [r, abs_div, abs_of_pos hs] using h
  rw [hr_eq]
  rcases le_or_gt 0 r with hr_nonneg | hr_neg
  · have hε_le : ε ≤ r := by rwa [abs_of_nonneg hr_nonneg] at hε_abs
    have hsq : ε ^ 2 + 2 * ε ≤ r ^ 2 + 2 * r := by nlinarith
    have hpos : 0 ≤ r ^ 2 + 2 * r := by nlinarith
    rw [abs_of_nonneg hpos]
    rcases le_or_gt 0 (ε ^ 2 - 2 * ε) with hpos2 | hneg2
    · rw [abs_of_nonneg hpos2]; linarith
    · rw [abs_of_neg hneg2]; nlinarith [sq_nonneg ε]
  · have hr_ge : -1 ≤ r := by dsimp [r]; rw [le_div_iff₀ hs]; linarith
    have hε_le : ε ≤ -r := by rwa [abs_of_neg hr_neg] at hε_abs
    have hneg2 : ε ^ 2 - 2 * ε ≤ 0 := by nlinarith
    have hr_sq : r ^ 2 + 2 * r ≤ ε ^ 2 - 2 * ε := by nlinarith
    rw [abs_of_nonpos hneg2, abs_of_nonpos (hr_sq.trans hneg2)]
    linarith

/-- **Two-sided root-scale relative-error concentration for the Horvitz–Thompson estimator**:
for every `ε ≥ 0`,
`μ.real {ω | ε ≤ |√(HT) - √F| / √F} ≤ 2 * Real.exp (-2 * (ε ^ 2 - 2 * ε) ^ 2 / M ^ 2)`. -/
theorem measureReal_sqrt_abs_sub_div_ge_le {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U} {f : U → ℝ}
    (hf_nonneg : ∀ ℓ, 0 ≤ f ℓ) (hf_pos : 0 < ∑ ℓ, f ℓ)
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (hπ : ∀ ℓ, 0 < f ℓ → 0 < inclusionProb μ S ℓ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let supp := @Finset.filter U (fun ℓ ↦ 0 < f ℓ) (Classical.decPred _) Finset.univ
    let M := supp.sup' (filter_pos_nonempty_of_sum_pos hf_nonneg hf_pos)
      (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹)
    μ.real {ω | ε ≤ |Real.sqrt (horvitzThompsonEst μ S f ω) - Real.sqrt (∑ ℓ, f ℓ)| /
        Real.sqrt (∑ ℓ, f ℓ)} ≤
      2 * Real.exp (-2 * (ε ^ 2 - 2 * ε) ^ 2 / M ^ 2) := by
  intro supp M
  have hsubG : IsSubgaussian (fun ω ↦ (horvitzThompsonEst μ S f ω - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ)
      (M / 2) μ := isSubgaussian_horvitzThompsonEst_rel hf_nonneg hf_pos hS hπ
  have hM0 : M ≠ 0 := by linarith [one_le_sup_inv_inclusionProb hf_nonneg hf_pos hπ]
  have hmean := integral_rel_horvitzThompsonEst_eq_zero hf_nonneg hS hπ
  have hs_pos : 0 < Real.sqrt (∑ ℓ, f ℓ) := Real.sqrt_pos.mpr hf_pos
  have hsub : {ω | ε ≤ |Real.sqrt (horvitzThompsonEst μ S f ω) - Real.sqrt (∑ ℓ, f ℓ)| /
        Real.sqrt (∑ ℓ, f ℓ)} ⊆
      {ω | |ε ^ 2 - 2 * ε| ≤
        |(horvitzThompsonEst μ S f ω - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ -
          ∫ y, (horvitzThompsonEst μ S f y - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ ∂μ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hmean, sub_zero] at hω ⊢
    rw [← Real.sq_sqrt (horvitzThompsonEst_nonneg μ S hf_nonneg ω), ← Real.sq_sqrt hf_pos.le]
    exact abs_sq_sub_div_ge_of_sqrt_abs_sub_div_ge (Real.sqrt_nonneg _) hs_pos hε hω
  refine (measureReal_mono hsub).trans
    ((hsubG.measureReal_abs_ge_le (abs_nonneg _)).trans_eq ?_)
  rw [sq_abs]; congr 2; field_simp [hM0]

/-- **Upper one-sided root-scale relative-error concentration for the Horvitz–Thompson
estimator**: for every `ε ≥ 0`,
`μ.real {ω | ε ≤ (√(HT) - √F) / √F} ≤ Real.exp (-2 * (ε ^ 2 + 2 * ε) ^ 2 / M ^ 2)`. -/
theorem measureReal_sqrt_sub_div_ge_le {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset U} {f : U → ℝ}
    (hf_nonneg : ∀ ℓ, 0 ≤ f ℓ) (hf_pos : 0 < ∑ ℓ, f ℓ)
    (hS : ∀ ℓ, MeasurableSet {ω | ℓ ∈ S ω})
    (hπ : ∀ ℓ, 0 < f ℓ → 0 < inclusionProb μ S ℓ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let supp := @Finset.filter U (fun ℓ ↦ 0 < f ℓ) (Classical.decPred _) Finset.univ
    let M := supp.sup' (filter_pos_nonempty_of_sum_pos hf_nonneg hf_pos)
      (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹)
    μ.real {ω | ε ≤ (Real.sqrt (horvitzThompsonEst μ S f ω) - Real.sqrt (∑ ℓ, f ℓ)) /
        Real.sqrt (∑ ℓ, f ℓ)} ≤
      Real.exp (-2 * (ε ^ 2 + 2 * ε) ^ 2 / M ^ 2) := by
  intro supp M
  have hsubG : IsSubgaussian (fun ω ↦ (horvitzThompsonEst μ S f ω - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ)
      (M / 2) μ := isSubgaussian_horvitzThompsonEst_rel hf_nonneg hf_pos hS hπ
  have hM0 : M ≠ 0 := by linarith [one_le_sup_inv_inclusionProb hf_nonneg hf_pos hπ]
  have hmean := integral_rel_horvitzThompsonEst_eq_zero hf_nonneg hS hπ
  have hs_pos : 0 < Real.sqrt (∑ ℓ, f ℓ) := Real.sqrt_pos.mpr hf_pos
  have hsub : {ω | ε ≤ (Real.sqrt (horvitzThompsonEst μ S f ω) - Real.sqrt (∑ ℓ, f ℓ)) /
        Real.sqrt (∑ ℓ, f ℓ)} ⊆
      {ω | ε ^ 2 + 2 * ε ≤
        (horvitzThompsonEst μ S f ω - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ -
          ∫ y, (horvitzThompsonEst μ S f y - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ ∂μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hmean, sub_zero] at hω ⊢
    set u : ℝ := Real.sqrt (horvitzThompsonEst μ S f ω)
    set s : ℝ := Real.sqrt (∑ ℓ, f ℓ)
    set r : ℝ := (u - s) / s
    have hrel_eq : (horvitzThompsonEst μ S f ω - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ = r ^ 2 + 2 * r := by
      have hu2 : u ^ 2 = horvitzThompsonEst μ S f ω :=
        Real.sq_sqrt (horvitzThompsonEst_nonneg μ S hf_nonneg ω)
      have hs2 : s ^ 2 = ∑ ℓ, f ℓ := Real.sq_sqrt hf_pos.le
      dsimp [r]; rw [← hu2, ← hs2]; field_simp [hs_pos.ne']; ring
    rw [hrel_eq]; nlinarith
  refine (measureReal_mono hsub).trans ((hsubG.measureReal_ge_le (by positivity)).trans_eq ?_)
  congr 1; field_simp [hM0]

end HorvitzThompson

/-! ### 3. Uniform without-replacement subset sampling -/

section UniformSubsetSampling

/-- Uniform probability distribution on `q`-element subsets of a finite universe `U`. -/
noncomputable def uniformSubsetMeasure (U : Type*) [Fintype U] (q : ℕ) : Measure (Finset U) :=
  uniformOn ((Finset.univ : Finset U).powersetCard q : Set (Finset U))

/-- Definitional unfolding of `ProbabilityTheory.uniformSubsetMeasure`. -/
theorem uniformSubsetMeasure_def (U : Type*) [Fintype U] (q : ℕ) :
    uniformSubsetMeasure U q =
      uniformOn ((Finset.univ : Finset U).powersetCard q : Set (Finset U)) := rfl

/-- For `q ≤ Fintype.card U`, `ProbabilityTheory.uniformSubsetMeasure U q` is a probability
measure. -/
theorem isProbabilityMeasure_uniformSubsetMeasure {U : Type*} [Fintype U] {q : ℕ}
    (hq : q ≤ Fintype.card U) :
    IsProbabilityMeasure (uniformSubsetMeasure U q) := by
  rw [uniformSubsetMeasure_def]
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.powersetCard_nonempty.mpr (by simpa using hq))

private lemma integral_uniformSubsetMeasure {U : Type*} [Fintype U] (q : ℕ) (g : Finset U → ℝ) :
    ∫ S, g S ∂(uniformSubsetMeasure U q) =
      (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * ∑ S ∈ Finset.univ.powersetCard q, g S := by
  classical
  rw [uniformSubsetMeasure_def, integral_fintype Integrable.of_finite]
  have hcard : #((Finset.univ : Finset U).powersetCard q) = Nat.choose (Fintype.card U) q := by
    simp [Finset.card_powersetCard]
  have hmass : ∀ S : Finset U,
      (uniformOn ((Finset.univ : Finset U).powersetCard q : Set (Finset U))).real {S} =
        if S ∈ (Finset.univ : Finset U).powersetCard q then
          (Nat.choose (Fintype.card U) q : ℝ)⁻¹
        else 0 := by
    intro S
    rw [Measure.real,
      show ({S} : Set (Finset U)) = (({S} : Finset (Finset U)) : Set (Finset U)) by simp,
      uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      hcard]
    by_cases hS : S ∈ (Finset.univ : Finset U).powersetCard q
    · have hinter : (Finset.univ : Finset U).powersetCard q ∩ {S} = {S} :=
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hS)
      rw [hinter]; simp [hS, div_eq_inv_mul]
    · simp [hS]
  calc ∑ S : Finset U,
          (uniformOn ((Finset.univ : Finset U).powersetCard q : Set (Finset U))).real {S} • g S
      = ∑ S : Finset U, if S ∈ (Finset.univ : Finset U).powersetCard q then
          (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * g S else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by rw [smul_eq_mul, hmass S]; split_ifs <;> simp
    _ = ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
          (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * g S := by
        rw [← Finset.sum_filter]; congr 1; ext S; simp
    _ = (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset U).powersetCard q, g S := by rw [Finset.mul_sum]

/-- Under uniform `q`-subset sampling on `U` (`1 ≤ q ≤ Fintype.card U`), every element `ℓ : U`
has inclusion probability `q / Fintype.card U`. -/
theorem inclusionProb_uniformSubsetMeasure {U : Type*} [Fintype U] {q : ℕ}
    (hq1 : 1 ≤ q) (hqN : q ≤ Fintype.card U) (ℓ : U) :
    inclusionProb (uniformSubsetMeasure U q) id ℓ = (q : ℝ) / (Fintype.card U : ℝ) := by
  classical
  have hN1 : 1 ≤ Fintype.card U := hq1.trans hqN
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (Nat.choose (Fintype.card U) q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hqN).ne'
  have hchooseR : (Fintype.card U : ℝ) * (Nat.choose (Fintype.card U - 1) (q - 1) : ℝ) =
      (q : ℝ) * (Nat.choose (Fintype.card U) q : ℝ) := by
    exact_mod_cast (by
      have h := Nat.add_one_mul_choose_eq (Fintype.card U - 1) (q - 1)
      rw [Nat.sub_add_cancel hN1, Nat.sub_add_cancel hq1] at h; linarith :
      Fintype.card U * Nat.choose (Fintype.card U - 1) (q - 1) = q * Nat.choose (Fintype.card U) q)
  have hset : {S : Finset U | ℓ ∈ S} =
      ((Finset.univ.filter (fun S : Finset U ↦ ℓ ∈ S) : Finset (Finset U)) : Set (Finset U)) := by
    ext S; simp
  have hinter : ((Finset.univ : Finset U).powersetCard q) ∩
      Finset.univ.filter (fun S : Finset U ↦ ℓ ∈ S) =
      ((Finset.univ : Finset U).powersetCard q).filter ({ℓ} ⊆ ·) := by
    ext S; simp [Finset.singleton_subset_iff]
  have hcard_num : #(((Finset.univ : Finset U).powersetCard q).filter ({ℓ} ⊆ ·)) =
      Nat.choose (Fintype.card U - 1) (q - 1) := by
    rw [Finset.card_filter_powersetCard_subset {ℓ} Finset.univ q (Finset.subset_univ _)
      (by simpa using hq1), Finset.card_singleton, Finset.card_univ]
  rw [inclusionProb_def]
  change (uniformSubsetMeasure U q).real {S : Finset U | ℓ ∈ S} = _
  rw [uniformSubsetMeasure_def, Measure.real, hset, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter, hcard_num, Finset.card_powersetCard,
    Finset.card_univ]
  field_simp [hN_ne, hch_ne]; linarith

private lemma horvitzThompsonEst_uniformSubsetMeasure_eq_card_mul_miniBatchAvg {U : Type*}
    [Fintype U] {q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ Fintype.card U) (f : U → ℝ)
    {S : Finset U} (hS : S ∈ (Finset.univ : Finset U).powersetCard q) :
    horvitzThompsonEst (uniformSubsetMeasure U q) id f S =
      (Fintype.card U : ℝ) * miniBatchAvg f S := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardS : #S = q := (Finset.mem_powersetCard.mp hS).2
  rw [horvitzThompsonEst_def, miniBatchAvg_def, smul_eq_mul, hcardS]
  dsimp only [id_eq]
  have hterm : ∀ ℓ ∈ S,
      (inclusionProb (uniformSubsetMeasure U q) id ℓ)⁻¹ * f ℓ =
        ((Fintype.card U : ℝ) * (q : ℝ)⁻¹) * f ℓ := fun ℓ _ ↦ by
    rw [inclusionProb_uniformSubsetMeasure hq1 hqN ℓ, inv_div, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring

private lemma sum_univ_eq_card_mul_miniBatchAvg {U : Type*} [Fintype U] (f : U → ℝ)
    (hU : 1 ≤ Fintype.card U) :
    ∑ ℓ : U, f ℓ = (Fintype.card U : ℝ) * miniBatchAvg f Finset.univ := by
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [miniBatchAvg_def, Finset.card_univ, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]

/-- **Exact finite-population variance of the Horvitz–Thompson estimator under uniform subset
sampling**: for `2 ≤ Fintype.card U` and `1 ≤ q ≤ Fintype.card U`,
`Var[HT; uniformSubsetMeasure U q] = ((N - q) / (q * (N - 1))) * (N * ∑ f^2 - (∑ f)^2)`. -/
theorem variance_horvitzThompsonEst_uniformSubsetMeasure {U : Type*} [Fintype U] {q : ℕ}
    (hU : 2 ≤ Fintype.card U) (hq1 : 1 ≤ q) (hqN : q ≤ Fintype.card U) (f : U → ℝ) :
    Var[horvitzThompsonEst (uniformSubsetMeasure U q) id f; uniformSubsetMeasure U q] =
      (((Fintype.card U : ℝ) - q) / (q * ((Fintype.card U : ℝ) - 1))) *
        ((Fintype.card U : ℝ) * ∑ ℓ, f ℓ ^ 2 - (∑ ℓ, f ℓ) ^ 2) := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure U q) :=
    isProbabilityMeasure_uniformSubsetMeasure hqN
  have hS_meas : ∀ ℓ : U, MeasurableSet {S : Finset U | ℓ ∈ id S} :=
    fun ℓ ↦ measurableSet_mem_finset ℓ
  have hπ : ∀ ℓ : U, f ℓ ≠ 0 → 0 < inclusionProb (uniformSubsetMeasure U q) id ℓ := by
    intro ℓ _
    rw [inclusionProb_uniformSubsetMeasure hq1 hqN ℓ]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hmean := integral_horvitzThompsonEst hS_meas hπ
  have hmeas_ht : AEMeasurable (horvitzThompsonEst (uniformSubsetMeasure U q) id f)
      (uniformSubsetMeasure U q) := (measurable_horvitzThompsonEst hS_meas f).aemeasurable
  rw [variance_eq_integral hmeas_ht, hmean, integral_uniformSubsetMeasure]
  have hsum_univ := sum_univ_eq_card_mul_miniBatchAvg f (by omega)
  have hrew : ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
      (horvitzThompsonEst (uniformSubsetMeasure U q) id f S - ∑ ℓ, f ℓ) ^ 2 =
      (Fintype.card U : ℝ) ^ 2 *
        ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
          (miniBatchAvg f S - miniBatchAvg f Finset.univ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [horvitzThompsonEst_uniformSubsetMeasure_eq_card_mul_miniBatchAvg hq1 hqN f hS, hsum_univ]
    ring
  have hmb := inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq (S := Finset.univ)
    (b := q) hq1 (by simpa using hqN) (by simpa using hU) f
  simp only [Finset.card_univ, Real.norm_eq_abs, sq_abs] at hmb
  have hpop := sum_norm_sub_miniBatchAvg_sq_eq (Finset.univ : Finset U) f
  simp only [Finset.card_univ, Real.norm_eq_abs, sq_abs] at hpop
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
            (horvitzThompsonEst (uniformSubsetMeasure U q) id f S - ∑ ℓ, f ℓ) ^ 2
      = (Fintype.card U : ℝ) ^ 2 *
          ((Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
              (miniBatchAvg f S - miniBatchAvg f Finset.univ) ^ 2) := by rw [hrew]; ring
    _ = (Fintype.card U : ℝ) ^ 2 *
          ((((Fintype.card U : ℝ) - q) / (((Fintype.card U : ℝ) - 1) * q)) *
            ((Fintype.card U : ℝ)⁻¹ * ∑ r, (f r - miniBatchAvg f Finset.univ) ^ 2)) := by
          rw [hmb]
    _ = (((Fintype.card U : ℝ) - q) / (q * ((Fintype.card U : ℝ) - 1))) *
          ((Fintype.card U : ℝ) * ∑ r, (f r - miniBatchAvg f Finset.univ) ^ 2) := by
          field_simp [hN_ne, hN1_ne, hq_ne]
    _ = (((Fintype.card U : ℝ) - q) / (q * ((Fintype.card U : ℝ) - 1))) *
          ((Fintype.card U : ℝ) * ∑ ℓ, f ℓ ^ 2 - (∑ ℓ, f ℓ) ^ 2) := by
          rw [hpop, hsum_univ]; ring

/-- Finite-population Horvitz–Thompson sample variance estimator for a `q`-element subset `S`
drawn uniformly without replacement from a universe of size `N`. -/
noncomputable def uniformSampleVarHT {U : Type*} (N q : ℕ) (S : Finset U) (f : U → ℝ) : ℝ :=
  ((q : ℝ) * ((N : ℝ) - q) / ((N : ℝ) * ((q : ℝ) - 1))) *
    ∑ ℓ ∈ S, (((N : ℝ) / q) * f ℓ - (((N : ℝ) / q) * ∑ j ∈ S, f j) / q) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.uniformSampleVarHT`. -/
theorem uniformSampleVarHT_def {U : Type*} (N q : ℕ) (S : Finset U) (f : U → ℝ) :
    uniformSampleVarHT N q S f =
      ((q : ℝ) * ((N : ℝ) - q) / ((N : ℝ) * ((q : ℝ) - 1))) *
        ∑ ℓ ∈ S, (((N : ℝ) / q) * f ℓ - (((N : ℝ) / q) * ∑ j ∈ S, f j) / q) ^ 2 := rfl

/-- `ProbabilityTheory.uniformSampleVarHT` vanishes on the zero function. -/
@[simp, grind =]
theorem uniformSampleVarHT_zero {U : Type*} (N q : ℕ) (S : Finset U) :
    uniformSampleVarHT N q S 0 = 0 := by simp [uniformSampleVarHT_def]

/-- `ProbabilityTheory.uniformSampleVarHT` vanishes on the empty sample `∅`. -/
@[simp, grind =]
theorem uniformSampleVarHT_empty {U : Type*} (N q : ℕ) (f : U → ℝ) :
    uniformSampleVarHT N q (∅ : Finset U) f = 0 := by simp [uniformSampleVarHT_def]

private lemma uniformSampleVarHT_eq_of_card {U : Type*} {N q : ℕ} (hq : 2 ≤ q) (hN : q ≤ N)
    {S : Finset U} (hcard : #S = q) (f : U → ℝ) :
    uniformSampleVarHT N q S f =
      ((N : ℝ) * ((N : ℝ) - q) / ((q : ℝ) * ((q : ℝ) - 1))) *
        ((∑ ℓ ∈ S, f ℓ ^ 2) - (q : ℝ) * miniBatchAvg f S ^ 2) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have havg : (((N : ℝ) / q) * ∑ j ∈ S, f j) / q = ((N : ℝ) / q) * miniBatchAvg f S := by
    rw [miniBatchAvg_def, hcard, smul_eq_mul]; field_simp [hq_ne]
  have hsum_eq : ∑ ℓ ∈ S, (((N : ℝ) / q) * f ℓ - (((N : ℝ) / q) * ∑ j ∈ S, f j) / q) ^ 2 =
      ((N : ℝ) / q) ^ 2 * ∑ ℓ ∈ S, (f ℓ - miniBatchAvg f S) ^ 2 := by
    simp_rw [havg]
    rw [Finset.sum_congr rfl fun ℓ _ ↦
        (by ring : ((N : ℝ) / q * f ℓ - (N : ℝ) / q * miniBatchAvg f S) ^ 2 =
          ((N : ℝ) / q) ^ 2 * (f ℓ - miniBatchAvg f S) ^ 2),
      ← Finset.mul_sum]
  have hpop := sum_norm_sub_miniBatchAvg_sq_eq S f
  simp only [hcard, Real.norm_eq_abs, sq_abs] at hpop
  rw [uniformSampleVarHT_def, hsum_eq, hpop]; field_simp [hq_ne, hN_ne, hq1_ne]

private lemma inv_choose_mul_sum_powersetCard_miniBatchAvg_sq {U : Type*} [Fintype U] {q : ℕ}
    (hq1 : 1 ≤ q) (hqN : q ≤ Fintype.card U) (hU2 : 2 ≤ Fintype.card U) (f : U → ℝ) :
    (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset U).powersetCard q, miniBatchAvg f S ^ 2 =
      miniBatchAvg f Finset.univ ^ 2 +
        (((Fintype.card U : ℝ) - q) / (((Fintype.card U : ℝ) - 1) * q)) *
          ((Fintype.card U : ℝ)⁻¹ * ∑ ℓ : U, (f ℓ - miniBatchAvg f Finset.univ) ^ 2) := by
  have hch_ne : (Nat.choose (Fintype.card U) q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hqN).ne'
  have hmean_mb : (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
      ∑ S ∈ (Finset.univ : Finset U).powersetCard q, miniBatchAvg f S =
      miniBatchAvg f Finset.univ := by
    simpa [Finset.card_univ, smul_eq_mul] using
      miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset U)) (b := q) hq1 (by simpa) f
  have hvar_mb : (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
      ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
        (miniBatchAvg f S - miniBatchAvg f Finset.univ) ^ 2 =
      (((Fintype.card U : ℝ) - q) / (((Fintype.card U : ℝ) - 1) * q)) *
        ((Fintype.card U : ℝ)⁻¹ * ∑ ℓ : U, (f ℓ - miniBatchAvg f Finset.univ) ^ 2) := by
    simpa [Finset.card_univ, Real.norm_eq_abs, sq_abs] using
      inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
        (S := (Finset.univ : Finset U)) (b := q) hq1 (by simpa) (by simpa) f
  have hsum_exp : ∑ S ∈ (Finset.univ : Finset U).powersetCard q, miniBatchAvg f S ^ 2 =
      (∑ S ∈ (Finset.univ : Finset U).powersetCard q,
        (miniBatchAvg f S - miniBatchAvg f Finset.univ) ^ 2) +
        2 * miniBatchAvg f Finset.univ *
          (∑ S ∈ (Finset.univ : Finset U).powersetCard q, miniBatchAvg f S) -
        (Nat.choose (Fintype.card U) q : ℝ) * miniBatchAvg f Finset.univ ^ 2 := by
    have hid : ∀ S : Finset U, miniBatchAvg f S ^ 2 =
        (miniBatchAvg f S - miniBatchAvg f Finset.univ) ^ 2 +
          2 * miniBatchAvg f Finset.univ * miniBatchAvg f S -
          miniBatchAvg f Finset.univ ^ 2 := fun S ↦ by ring
    rw [Finset.sum_congr rfl fun S _ ↦ hid S, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  have hconst_term : (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
      ((Nat.choose (Fintype.card U) q : ℝ) * miniBatchAvg f Finset.univ ^ 2) =
      miniBatchAvg f Finset.univ ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ hch_ne, one_mul]
  rw [hsum_exp, mul_sub, mul_add, hvar_mb,
    show (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * (2 * miniBatchAvg f Finset.univ *
      ∑ S ∈ (Finset.univ : Finset U).powersetCard q, miniBatchAvg f S) =
      2 * miniBatchAvg f Finset.univ * ((Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset U).powersetCard q, miniBatchAvg f S) by ring,
    hmean_mb, hconst_term]; ring

/-- **Unbiasedness of the Horvitz–Thompson sample variance estimator under uniform subset
sampling**: for `2 ≤ q ≤ Fintype.card U`, the expectation of
`uniformSampleVarHT (Fintype.card U) q S f` under `uniformSubsetMeasure U q` equals the exact
variance `Var[horvitzThompsonEst (uniformSubsetMeasure U q) id f; uniformSubsetMeasure U q]`. -/
theorem integral_uniformSampleVarHT_uniformSubsetMeasure {U : Type*} [Fintype U] {q : ℕ}
    (hq2 : 2 ≤ q) (hqN : q ≤ Fintype.card U) (f : U → ℝ) :
    ∫ S, uniformSampleVarHT (Fintype.card U) q S f ∂(uniformSubsetMeasure U q) =
      Var[horvitzThompsonEst (uniformSubsetMeasure U q) id f; uniformSubsetMeasure U q] := by
  classical
  have hU2 : 2 ≤ Fintype.card U := hq2.trans hqN
  have hq1 : 1 ≤ q := by omega
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU2
    linarith
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  rw [variance_horvitzThompsonEst_uniformSubsetMeasure hU2 hq1 hqN f,
    integral_uniformSubsetMeasure]
  have hrew : ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
        uniformSampleVarHT (Fintype.card U) q S f =
      ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - q) / ((q : ℝ) * ((q : ℝ) - 1))) *
        ((∑ S ∈ (Finset.univ : Finset U).powersetCard q, ∑ ℓ ∈ S, f ℓ ^ 2) -
          (q : ℝ) * ∑ S ∈ (Finset.univ : Finset U).powersetCard q, miniBatchAvg f S ^ 2) := by
    rw [Finset.sum_congr rfl fun S hS ↦
        uniformSampleVarHT_eq_of_card hq2 hqN (Finset.mem_powersetCard.mp hS).2 f,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hfirst : (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
      ∑ S ∈ (Finset.univ : Finset U).powersetCard q, ∑ ℓ ∈ S, f ℓ ^ 2 =
      ((q : ℝ) / (Fintype.card U : ℝ)) * ∑ ℓ : U, f ℓ ^ 2 := by
    have hmb1 := miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset U)) (b := q)
      hq1 (by simpa) (fun ℓ ↦ f ℓ ^ 2)
    simp only [Finset.card_univ, smul_eq_mul, miniBatchAvg_def] at hmb1
    rw [show ∑ S ∈ (Finset.univ : Finset U).powersetCard q, (#S : ℝ)⁻¹ * ∑ ℓ ∈ S, f ℓ ^ 2 =
        (q : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset U).powersetCard q, ∑ ℓ ∈ S, f ℓ ^ 2 by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]] at hmb1
    calc (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset U).powersetCard q, ∑ ℓ ∈ S, f ℓ ^ 2
        = (q : ℝ) * ((Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
            ((q : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset U).powersetCard q, ∑ ℓ ∈ S, f ℓ ^ 2)) := by
          field_simp [hq_ne]
      _ = ((q : ℝ) / (Fintype.card U : ℝ)) * ∑ ℓ : U, f ℓ ^ 2 := by rw [hmb1]; ring
  have hsecond := inv_choose_mul_sum_powersetCard_miniBatchAvg_sq hq1 hqN hU2 f
  have hpop := sum_norm_sub_miniBatchAvg_sq_eq (Finset.univ : Finset U) f
  simp only [Finset.card_univ, Real.norm_eq_abs, sq_abs] at hpop
  have hsum_univ := sum_univ_eq_card_mul_miniBatchAvg f (by omega)
  calc (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
          uniformSampleVarHT (Fintype.card U) q S f
      = ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - q) / ((q : ℝ) * ((q : ℝ) - 1))) *
          (((q : ℝ) / (Fintype.card U : ℝ)) * ∑ ℓ : U, f ℓ ^ 2 -
            (q : ℝ) * (miniBatchAvg f Finset.univ ^ 2 +
              (((Fintype.card U : ℝ) - q) / (((Fintype.card U : ℝ) - 1) * q)) *
                ((Fintype.card U : ℝ)⁻¹ * ∑ ℓ : U, (f ℓ - miniBatchAvg f Finset.univ) ^ 2))) := by
          rw [hrew, mul_left_comm]
          congr 1
          rw [mul_sub, ← mul_assoc _ (q : ℝ), mul_comm _ (q : ℝ), mul_assoc (q : ℝ), hfirst,
            hsecond]
    _ = (((Fintype.card U : ℝ) - q) / (q * ((Fintype.card U : ℝ) - 1))) *
          ((Fintype.card U : ℝ) * ∑ ℓ, f ℓ ^ 2 - (∑ ℓ, f ℓ) ^ 2) := by
          rw [hpop, hsum_univ]; field_simp [hN_ne, hN1_ne, hq_ne, hq1_ne]; ring

end UniformSubsetSampling

/-! ### 4. Root-scale Jensen and delta-method identities -/

section RootScaleDeltaMethod

/-- **Root-scale Jensen inequality**: for any nonnegative integrable random variable `Z` on a
probability space `(Ω, μ)`, `∫ ω, Real.sqrt (Z ω) ∂μ ≤ Real.sqrt (∫ ω, Z ω ∂μ)`. -/
theorem integral_sqrt_le_sqrt_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_nonneg : 0 ≤ᵐ[μ] Z) (hZ_int : Integrable Z μ) :
    ∫ ω, Real.sqrt (Z ω) ∂μ ≤ Real.sqrt (∫ ω, Z ω ∂μ) := by
  have hsqrt_meas : AEStronglyMeasurable (Real.sqrt ∘ Z) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hZ_int.aestronglyMeasurable
  have hsqrt_int : Integrable (Real.sqrt ∘ Z) μ := by
    refine ((integrable_const (1 : ℝ)).add hZ_int.norm).mono' hsqrt_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply,
      Real.norm_eq_abs]
    rcases le_or_gt (Z ω) 1 with hle | hlt
    · exact (Real.sqrt_le_one.mpr hle).trans (le_add_of_nonneg_right (abs_nonneg _))
    · have hsq : Real.sqrt (Z ω) ≤ Z ω := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
      exact hsq.trans (by linarith [le_abs_self (Z ω)])
  exact strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici hZ_nonneg hZ_int hsqrt_int

/-- Second-order delta-method mean approximation for `Real.sqrt` at `0 < m`:
`taylorMeanApprox Real.sqrt m v = Real.sqrt m - v / (8 * m ^ (3 / 2 : ℝ))`. -/
theorem taylorMeanApprox_sqrt {m : ℝ} (hm : 0 < m) (v : ℝ) :
    taylorMeanApprox Real.sqrt m v = Real.sqrt m - v / (8 * m ^ (3 / 2 : ℝ)) := by
  have hfn : Real.sqrt = fun r : ℝ ↦ r ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
  have hm_pow_ne : m ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  rw [hfn, taylorMeanApprox_rpow (1 / 2 : ℝ) hm v, ← Real.sqrt_eq_rpow]
  have hpow : m ^ ((1 / 2 : ℝ) - 2) = (m ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show ((1 / 2 : ℝ) - 2) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hm.le]
  rw [hpow, Real.sqrt_eq_rpow]
  field_simp [hm_pow_ne]
  ring

/-- First-order squared-derivative variance coefficient for `Real.sqrt` at `0 < m`:
`(deriv Real.sqrt m) ^ 2 * v = v / (4 * m)`. -/
theorem deriv_sqrt_sq_mul {m : ℝ} (hm : 0 < m) (v : ℝ) :
    (deriv Real.sqrt m) ^ 2 * v = v / (4 * m) := by
  have hd : deriv Real.sqrt m = 1 / (2 * Real.sqrt m) := (Real.hasDerivAt_sqrt hm.ne').deriv
  have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  rw [hd, div_pow, one_pow, mul_pow, Real.sq_sqrt hm.le]
  field_simp [hm.ne', hsqrt_ne]
  ring

end RootScaleDeltaMethod

/-! ### 5. Nontrivial witnesses -/

section Witnesses

/-- Concrete `Fin 3`, `q = 2` uniform subset witness confirming probability measure, exact
Horvitz–Thompson expectation `6`, strictly positive exact variance `3 / 2`, and unbiased sample
variance expectation `3 / 2`. -/
theorem exists_uniformSubsetMeasure_fin3_witness :
    ∃ (f : Fin 3 → ℝ),
      IsProbabilityMeasure (uniformSubsetMeasure (Fin 3) 2) ∧
      (∫ S, horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f S ∂
        (uniformSubsetMeasure (Fin 3) 2) = 6) ∧
      (Var[horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f;
        uniformSubsetMeasure (Fin 3) 2] = 3 / 2) ∧
      (0 < Var[horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f;
        uniformSubsetMeasure (Fin 3) 2]) ∧
      (∫ S, uniformSampleVarHT 3 2 S f ∂(uniformSubsetMeasure (Fin 3) 2) = 3 / 2) := by
  let f : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
  have hprob := isProbabilityMeasure_uniformSubsetMeasure (U := Fin 3) (q := 2) (by simp)
  have hS : ∀ ℓ : Fin 3, MeasurableSet {S : Finset (Fin 3) | ℓ ∈ id S} :=
    fun ℓ ↦ measurableSet_mem_finset ℓ
  have hπ : ∀ ℓ : Fin 3, f ℓ ≠ 0 → 0 < inclusionProb (uniformSubsetMeasure (Fin 3) 2) id ℓ :=
    fun ℓ _ ↦ by rw [inclusionProb_uniformSubsetMeasure (by norm_num) (by simp) ℓ]; norm_num
  have hsum1 : ∑ ℓ : Fin 3, f ℓ = 6 := by rw [Fin.sum_univ_three]; norm_num [f]
  have hsum2 : ∑ ℓ : Fin 3, f ℓ ^ 2 = 14 := by rw [Fin.sum_univ_three]; norm_num [f]
  have hexp : ∫ S, horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f S ∂
      (uniformSubsetMeasure (Fin 3) 2) = 6 := by rw [integral_horvitzThompsonEst hS hπ, hsum1]
  have hvar : Var[horvitzThompsonEst (uniformSubsetMeasure (Fin 3) 2) id f;
      uniformSubsetMeasure (Fin 3) 2] = 3 / 2 := by
    rw [variance_horvitzThompsonEst_uniformSubsetMeasure (by simp) (by norm_num) (by simp) f]
    simp only [Fintype.card_fin]; rw [hsum1, hsum2]; norm_num
  have hsamp : ∫ S, uniformSampleVarHT 3 2 S f ∂(uniformSubsetMeasure (Fin 3) 2) = 3 / 2 := by
    have h := integral_uniformSampleVarHT_uniformSubsetMeasure (U := Fin 3) (q := 2)
      (by norm_num) (by simp) f
    simp only [Fintype.card_fin] at h; rw [h, hvar]
  exact ⟨f, hprob, hexp, hvar, by linarith, hsamp⟩

private noncomputable def nonuniformWitnessMeasure : Measure Bool :=
  (4⁻¹ : ℝ≥0∞) • Measure.dirac true + ((3 : ℝ≥0∞) / 4) • Measure.dirac false

private lemma isProbabilityMeasure_nonuniformWitnessMeasure :
    IsProbabilityMeasure nonuniformWitnessMeasure where
  measure_univ := by
    simp only [nonuniformWitnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [show (4⁻¹ : ℝ≥0∞) + (3 : ℝ≥0∞) / 4 = (1 + 3 : ℝ≥0∞) / 4 by rw [ENNReal.add_div, one_div],
      show (1 + 3 : ℝ≥0∞) = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]

private def nonuniformWitnessSample : Bool → Finset (Fin 2)
  | true => {0, 1}
  | false => {0}

/-- Concrete non-uniform inclusion-probability witness on `Fin 2` over `Bool` (`π₀ = 1`,
`π₁ = 1 / 4`, `M = 4`): demonstrates distinct inclusion probabilities, sub-Gaussianity of the
relative error at scale `M / 2 = 2`, positive tail probability, and the root-scale tail bound. -/
theorem exists_nonuniform_horvitzThompson_witness :
    ∃ (μ : Measure Bool) (S : Bool → Finset (Fin 2)) (f : Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧
      inclusionProb μ S 0 = 1 ∧
      inclusionProb μ S 1 = 1 / 4 ∧
      inclusionProb μ S 0 ≠ inclusionProb μ S 1 ∧
      IsSubgaussian (fun ω ↦ (horvitzThompsonEst μ S f ω - ∑ ℓ, f ℓ) / ∑ ℓ, f ℓ) 2 μ ∧
      (0 < μ.real {ω | (1 / 2 : ℝ) ≤
        |Real.sqrt (horvitzThompsonEst μ S f ω) - Real.sqrt (∑ ℓ, f ℓ)| /
          Real.sqrt (∑ ℓ, f ℓ)}) ∧
      (μ.real {ω | (1 / 2 : ℝ) ≤
        |Real.sqrt (horvitzThompsonEst μ S f ω) - Real.sqrt (∑ ℓ, f ℓ)| /
          Real.sqrt (∑ ℓ, f ℓ)} ≤
        2 * Real.exp (-2 * ((1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ)) ^ 2 / 4 ^ 2)) := by
  let μ := nonuniformWitnessMeasure
  let S := nonuniformWitnessSample
  have hprob := isProbabilityMeasure_nonuniformWitnessMeasure
  let f : Fin 2 → ℝ := fun _ ↦ 1
  have hS : ∀ ℓ : Fin 2, MeasurableSet {ω : Bool | ℓ ∈ S ω} :=
    fun _ ↦ (Set.toFinite _).measurableSet
  have hπ0 : inclusionProb μ S 0 = 1 := by
    have hset : {ω : Bool | (0 : Fin 2) ∈ S ω} = Set.univ := by
      ext b; cases b <;> simp [S, nonuniformWitnessSample]
    rw [inclusionProb_def, hset, probReal_univ]
  have hπ1 : inclusionProb μ S 1 = 1 / 4 := by
    have hset : {ω : Bool | (1 : Fin 2) ∈ S ω} = {true} := by
      ext b; cases b <;> simp [S, nonuniformWitnessSample]
    rw [inclusionProb_def, hset, Measure.real]
    simp [μ, nonuniformWitnessMeasure, Measure.dirac_apply' _ (measurableSet_singleton _),
      ENNReal.toReal_inv]
  have hf_nonneg : ∀ ℓ : Fin 2, 0 ≤ f ℓ := fun _ ↦ zero_le_one
  have hf_pos : 0 < ∑ ℓ : Fin 2, f ℓ := by simp [f]
  have hπ_pos : ∀ ℓ : Fin 2, 0 < f ℓ → 0 < inclusionProb μ S ℓ := fun ℓ _ ↦ by
    fin_cases ℓ <;> simp [hπ0, hπ1]
  have hM_eq : (@Finset.filter (Fin 2) (fun ℓ ↦ 0 < f ℓ) (Classical.decPred _) Finset.univ).sup'
      (filter_pos_nonempty_of_sum_pos hf_nonneg hf_pos) (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹) = 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun ℓ _ ↦ by fin_cases ℓ <;> simp [hπ0, hπ1]) ?_
    have hmem1 : (1 : Fin 2) ∈
        @Finset.filter (Fin 2) (fun ℓ ↦ 0 < f ℓ) (Classical.decPred _) Finset.univ := by simp [f]
    calc (4 : ℝ) = (inclusionProb μ S 1)⁻¹ := by rw [hπ1]; norm_num
      _ ≤ _ := Finset.le_sup' (fun ℓ ↦ (inclusionProb μ S ℓ)⁻¹) hmem1
  have hsubG := isSubgaussian_horvitzThompsonEst_rel hf_nonneg hf_pos hS hπ_pos
  have htail := measureReal_sqrt_abs_sub_div_ge_le hf_nonneg hf_pos hS hπ_pos
    (ε := 1 / 2) (by norm_num)
  dsimp only at hsubG htail; rw [hM_eq] at hsubG htail
  have htrue_mem : true ∈ {ω : Bool | (1 / 2 : ℝ) ≤
      |Real.sqrt (horvitzThompsonEst μ S f ω) - Real.sqrt (∑ ℓ, f ℓ)| /
        Real.sqrt (∑ ℓ, f ℓ)} := by
    simp only [Set.mem_ofPred_eq]
    have hht : horvitzThompsonEst μ S f true = 5 := by
      rw [horvitzThompsonEst_def, show S true = {0, 1} from rfl,
        Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hπ0, hπ1]
      norm_num [f]
    rw [hht, show ∑ ℓ : Fin 2, f ℓ = 2 by simp [f]]
    have hlt : 3 / 2 * Real.sqrt 2 < Real.sqrt 5 := by
      have hsq : (3 / 2 * Real.sqrt 2) ^ 2 < (Real.sqrt 5) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    have hpos_diff : 0 ≤ Real.sqrt 5 - Real.sqrt 2 := by
      have := Real.sqrt_nonneg 2; linarith
    rw [abs_of_nonneg hpos_diff, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  have hpos_prob : 0 < μ.real {ω | (1 / 2 : ℝ) ≤
      |Real.sqrt (horvitzThompsonEst μ S f ω) - Real.sqrt (∑ ℓ, f ℓ)| /
        Real.sqrt (∑ ℓ, f ℓ)} := by
    have htrue_prob : μ.real {true} = 1 / 4 := by
      rw [Measure.real]
      simp [μ, nonuniformWitnessMeasure, Measure.dirac_apply' _ (measurableSet_singleton _),
        ENNReal.toReal_inv]
    linarith [measureReal_mono (μ := μ) (Set.singleton_subset_iff.mpr htrue_mem)]
  refine ⟨μ, S, f, hprob, hπ0, hπ1, ?_, ?_, hpos_prob, htail⟩
  · rw [hπ0, hπ1]; norm_num
  · rwa [show (4 : ℝ) / 2 = 2 by norm_num] at hsubG

end Witnesses

end ProbabilityTheory

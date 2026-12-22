/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Centered Rescaled Bernoulli Sensing Matrices and Cross-Gram Concentration

Foundational probability and matrix algebra for i.i.d. $\mathrm{Bernoulli}(q)$ sensing designs
and their centered, rescaled surrogate normalization:

$$\tilde{A}_{i,j} = \frac{A_{i,j} - q}{\sqrt{|m|\, q (1 - q)}},
\qquad A_{i,j} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Bernoulli}(q),$$

with explicit sub-gamma and sub-Gaussian tail bounds for Bernoulli sums and cross-Gram residuals:

1. **Row/column independence and centered Bernoulli concentration**:
   extracting columnwise (`iIndepFun_col_of_entrywise`) and rowwise vector
   (`iIndepFun_row_of_entrywise`) independence from entrywise independence, plus two-sided and
   lower-tail Bernstein quantile bounds for centered Bernoulli sums and sub-Gaussian MGF bounds for
   $(X - q) / \sqrt{q (1 - q)}$ with variance proxy `(4 q (1 - q))⁻¹`
   (`ProbabilityTheory.hasSubgaussianMGF_centered_rescaled_bernoulli`).
2. **Surrogate Bernoulli matrix and cross-Gram residual error**:
   `Matrix.surrogateBernoulliMatrix`, `Matrix.surrogateBernoulliGramError`, the exact algebraic
   decomposition of $\tilde{A}^\top (\tilde{y}^* - \tilde{A} x^*)$ for noiseless responses
   $y^* = A x^*$ (`Matrix.surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse`), and the
   explicit-constant uniform entrywise cross-Gram residual tail bound
   (`ProbabilityTheory.bernoulli_surrogateGramError_tail` and
   `ProbabilityTheory.bernoulli_surrogateGramError_tail_const`).

## Main declarations

* `ProbabilityTheory.iIndepFun_col_of_entrywise`,
  `ProbabilityTheory.iIndepFun_row_of_entrywise`,
  `ProbabilityTheory.ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure`,
  `ProbabilityTheory.centered_bernoulli_properties`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_bernoulli`,
  `ProbabilityTheory.measureReal_abs_sum_sub_bernoulli_gt_le`,
  `ProbabilityTheory.measureReal_sum_sub_bernoulli_lt_le`,
  `ProbabilityTheory.measureReal_sum_bernoulli_le_of_quantile`,
  `ProbabilityTheory.hasSubgaussianMGF_centered_rescaled_bernoulli`.
* `Matrix.surrogateBernoulliMatrix`, `Matrix.surrogateBernoulliMatrix_def`,
  `Matrix.surrogateBernoulliMatrix_apply`, `Matrix.surrogateBernoulliGramError`,
  `Matrix.surrogateBernoulliGramError_def`, `Matrix.surrogateBernoulliGramError_apply`,
  `Matrix.surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse`,
  `Matrix.abs_surrogateBernoulliGramError_mulVec_le`.
* `ProbabilityTheory.bernoulli_surrogateGramError_tail`,
  `ProbabilityTheory.bernoulli_surrogateGramError_tail_const`.

## References

* Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade, *Performance Bounds for LASSO
  under Multiplicative Noise: Applications to Pooled RT-PCR Testing*, arXiv:2305.17429 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Row/Column Independence and Centered Bernoulli Concentration -/

section BernoulliIndependence

/-- Columnwise independence extracted from entrywise independence `Function.uncurry A`. -/
theorem iIndepFun_col_of_entrywise {Ω m J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : m → J → Ω → ℝ} (hA : iIndepFun (Function.uncurry A) μ) (j : J) :
    iIndepFun (fun i ω ↦ A i j ω) μ :=
  hA.precomp fun _ _ h ↦ (Prod.mk.inj h).1

/-- Entrywise-to-rowwise vector independence: if the scalar entries `A i j : Ω → ℝ` are mutually
independent across `(i, j) : m × J` and a.e. measurable, then the random row vectors
`i ↦ (ω ↦ fun j ↦ A i j ω)` are mutually independent under `μ`. -/
theorem iIndepFun_row_of_entrywise {Ω m J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Finite J] {A : m → J → Ω → ℝ} (hA : iIndepFun (Function.uncurry A) μ)
    (hmeas : ∀ i j, AEMeasurable (A i j) μ) :
    iIndepFun (fun i ω j ↦ A i j ω) μ := by
  classical
  cases nonempty_fintype J
  let A' : m → J → Ω → ℝ := fun i j ↦ (hmeas i j).mk (A i j)
  have hA'_meas : ∀ i j, Measurable (A' i j) := fun i j ↦ (hmeas i j).measurable_mk
  have hA_ae : ∀ i j, A i j =ᵐ[μ] A' i j := fun i j ↦ (hmeas i j).ae_eq_mk
  have hA'_indep : iIndepFun (Function.uncurry A') μ :=
    hA.congr fun p ↦ hA_ae p.1 p.2
  let S_pi : Set (Set (J → ℝ)) :=
    (fun s : J → Set ℝ ↦ Set.pi Set.univ s) '' {s : J → Set ℝ | ∀ j, MeasurableSet (s j)}
  have hpi_gen : (MeasurableSpace.pi : MeasurableSpace (J → ℝ)) =
      MeasurableSpace.generateFrom S_pi := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun j s hs ↦ ?_
      rcases hs with ⟨U, hU, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update (fun _ ↦ Set.univ) j U,
        fun k ↦ by by_cases hkj : k = j <;> simp [hkj, hU], ?_⟩
      ext x
      simp [Set.pi, Function.update]
    · rintro _ ⟨s, hs, rfl⟩
      exact MeasurableSet.univ_pi hs
  let row' : m → Ω → (J → ℝ) := fun i ω j ↦ A' i j ω
  have hrow'_meas : ∀ i, Measurable (row' i) := fun i ↦ measurable_pi_iff.mpr (hA'_meas i)
  let piFamily : m → Set (Set Ω) := fun i ↦ (fun B ↦ row' i ⁻¹' B) '' S_pi
  have hpi_isPi : ∀ i, IsPiSystem (piFamily i) := by
    rintro i _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ _
    refine ⟨Set.pi Set.univ (fun j ↦ s j ∩ t j), ⟨fun j ↦ s j ∩ t j,
      fun j ↦ (hs j).inter (ht j), rfl⟩, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_inter_iff, forall_const,
      forall_and]
  have hpi_comap : ∀ i, MeasurableSpace.comap (row' i) MeasurableSpace.pi =
      MeasurableSpace.generateFrom (piFamily i) := fun i ↦ by
    rw [hpi_gen, MeasurableSpace.comap_generateFrom]
  have hpi_indep : iIndepSets piFamily μ := by
    rw [iIndepSets_iff]
    intro S f hfS
    choose B hB_mem hB_eq using fun i (hi : i ∈ S) ↦ hfS i hi
    choose s hs_meas hs_eq using fun i (hi : i ∈ S) ↦ hB_mem i hi
    have hf_eq : ∀ i (hi : i ∈ S), f i = ⋂ j : J, A' i j ⁻¹' s i hi j := fun i hi ↦ by
      rw [← hB_eq i hi, ← hs_eq i hi]
      ext ω
      simp [row']
    have hbig : (⋂ i ∈ S, f i) =
        ⋂ p ∈ S ×ˢ (Finset.univ : Finset J),
          Function.uncurry A' p ⁻¹' (if h : p.1 ∈ S then s p.1 h p.2 else Set.univ) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_univ, and_true, Set.mem_preimage]
      constructor
      · intro h ⟨i, j⟩ hi
        have := (hf_eq i hi).subset (h i hi)
        simp only [Set.mem_iInter, Set.mem_preimage] at this
        simpa [hi] using this j
      · intro h i hi
        rw [hf_eq i hi]
        simp only [Set.mem_iInter, Set.mem_preimage]
        intro j
        simpa [hi] using h (i, j) hi
    have hprod_meas := hA'_indep.measure_inter_preimage_eq_mul (S ×ˢ (Finset.univ : Finset J))
      (sets := fun p ↦ if h : p.1 ∈ S then s p.1 h p.2 else Set.univ) fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
        simp [hp1, hs_meas p.1 hp1 p.2]
    rw [hbig, hprod_meas, Finset.prod_product]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hrow_col_indep : iIndepFun (fun j ω ↦ A' i j ω) μ :=
      hA'_indep.precomp fun _ _ h ↦ (Prod.mk.inj h).2
    have hrow_single := hrow_col_indep.measure_inter_preimage_eq_mul Finset.univ
      (sets := s i hi) fun j _ ↦ hs_meas i hi j
    have hiInter : (⋂ j ∈ (Finset.univ : Finset J), A' i j ⁻¹' s i hi j) = f i := by
      rw [hf_eq i hi]
      ext ω
      simp
    rw [hiInter] at hrow_single
    rw [hrow_single]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [hi, Function.uncurry]
  have hrow'_indep : iIndepFun row' μ :=
    iIndepSets.iIndep (fun i ↦ measurable_iff_comap_le.mp (hrow'_meas i)) piFamily hpi_isPi
      hpi_comap hpi_indep
  refine hrow'_indep.congr fun i ↦ ?_
  have hall : ∀ᵐ ω ∂μ, ∀ j : J, A' i j ω = A i j ω :=
    ae_all_iff.mpr fun j ↦ (hA_ae i j).symm
  exact hall.mono fun ω hω ↦ funext fun j ↦ hω j

end BernoulliIndependence

section BernoulliMomentsAndBernstein

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every random variable following `Ber((1 : ℝ), 0, q)` is `{0, 1}`-valued almost everywhere. -/
theorem ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure {X : Ω → ℝ} {q : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, q) μ) :
    ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1 := by
  have hmeas : MeasurableSet {x : ℝ | ¬ (x = 0 ∨ x = 1)} :=
    ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).compl
  have h0 : μ {ω | ¬ (X ω = 0 ∨ X ω = 1)} = 0 := by
    rw [hX.measure_eq hmeas]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q hmeas (by simp) (by simp)
  exact ae_iff.mpr h0

/-- A Bernoulli$(q)$ random variable has mean `q` and centered second moment `q (1 - q)`,
with centered magnitude bounded a.e. by `max q (1 - q)`. -/
lemma centered_bernoulli_properties {X : Ω → ℝ} {q : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, q) μ) :
    ∫ ω, (X ω - (q : ℝ)) ∂μ = 0 ∧
    ∫ ω, (X ω - (q : ℝ)) ^ 2 ∂μ = (q : ℝ) * (1 - (q : ℝ)) ∧
    ∀ᵐ ω ∂μ, |X ω - (q : ℝ)| ≤ max (q : ℝ) (1 - (q : ℝ)) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hmeanX : ∫ ω, X ω ∂μ = (q : ℝ) := by
    simpa using TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hX
  have hintX : Integrable X μ :=
    hX.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 q id)
  have hmean0 : ∫ ω, (X ω - (q : ℝ)) ∂μ = 0 := by
    rw [integral_sub hintX (integrable_const _), integral_const, probReal_univ, one_smul,
      hmeanX, sub_self]
  have hsq : ∫ ω, (X ω - (q : ℝ)) ^ 2 ∂μ = (q : ℝ) * (1 - (q : ℝ)) := by
    have hcomp := hX.integral_comp (f := fun x : ℝ ↦ (x - (q : ℝ)) ^ 2)
      (measurable_id.sub measurable_const |>.pow_const 2).aestronglyMeasurable
    simp only [Function.comp_def] at hcomp
    rw [hcomp, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
    ring
  have hae : ∀ᵐ ω ∂μ, |X ω - (q : ℝ)| ≤ max (q : ℝ) (1 - (q : ℝ)) := by
    filter_upwards [ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure hX] with ω hω
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.property.1
    have hq1 : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.property.2
    rcases hω with h0 | h1
    · rw [h0, zero_sub, abs_neg, abs_of_nonneg hq0]
      exact le_max_left _ _
    · rw [h1, abs_of_nonneg hq1]
      exact le_max_right _ _
  exact ⟨hmean0, hsq, hae⟩

/-- Centered Bernoulli random variables satisfy `HasTwoSidedSubGammaMGF` with variance
`q (1 - q)` and scale `max q (1 - q) / 3`. -/
lemma hasTwoSidedSubGammaMGF_sub_bernoulli {X : Ω → ℝ} {q : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, q) μ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ X ω - (q : ℝ))
      ⟨(q : ℝ) * (1 - (q : ℝ)), mul_nonneg q.property.1 (sub_nonneg.mpr q.property.2)⟩
      ⟨max (q : ℝ) (1 - (q : ℝ)) / 3,
        div_nonneg (le_max_of_le_left q.property.1) (by norm_num)⟩ μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  obtain ⟨hmean0, hsq, hae⟩ := centered_bernoulli_properties hX
  let b₀ : ℝ≥0 := ⟨max (q : ℝ) (1 - (q : ℝ)), le_max_of_le_left q.property.1⟩
  have hsg := hasTwoSidedSubGammaMGF_of_ae_abs_le (b := b₀)
    (hX.aemeasurable.sub measurable_const.aemeasurable) hmean0 hae
  have hv : Real.toNNReal (∫ ω, (X ω - (q : ℝ)) ^ 2 ∂μ) =
      ⟨(q : ℝ) * (1 - (q : ℝ)), mul_nonneg q.property.1 (sub_nonneg.mpr q.property.2)⟩ := by
    ext
    rw [Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _), hsq]; rfl
  have hc : b₀ / 3 =
      ⟨max (q : ℝ) (1 - (q : ℝ)) / 3,
        div_nonneg (le_max_of_le_left q.property.1) (by norm_num)⟩ := by
    ext; rw [NNReal.coe_div, NNReal.coe_ofNat]; rfl
  change HasTwoSidedSubGammaMGF (fun ω ↦ X ω - (q : ℝ))
    (Real.toNNReal (∫ ω, (X ω - (q : ℝ)) ^ 2 ∂μ)) (b₀ / 3) μ at hsg
  rwa [hv, hc] at hsg

private def bernoulliVarNN (q : unitInterval) : ℝ≥0 :=
  ⟨(q : ℝ) * (1 - (q : ℝ)), mul_nonneg q.property.1 (sub_nonneg.mpr q.property.2)⟩

private def bernoulliScaleNN (q : unitInterval) : ℝ≥0 :=
  ⟨max (q : ℝ) (1 - (q : ℝ)) / 3, div_nonneg (le_max_of_le_left q.property.1) (by norm_num)⟩

private lemma hasTwoSidedSubGammaMGF_sum_sub_bernoulli {m : Type*} [Fintype m]
    {X : m → Ω → ℝ} {q : unitInterval} (h_indep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, q) μ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : m, (X i ω - (q : ℝ)))
      ((Fintype.card m : ℝ≥0) * bernoulliVarNN q) (bernoulliScaleNN q) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hind_sub : iIndepFun (fun i ω ↦ X i ω - (q : ℝ)) μ :=
    h_indep.comp (fun _ x ↦ x - (q : ℝ)) fun _ ↦ measurable_id.sub measurable_const
  have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_sub (s := Finset.univ)
    (v := fun _ ↦ bernoulliVarNN q) (c := fun _ ↦ bernoulliScaleNN q)
    fun i _ ↦ hasTwoSidedSubGammaMGF_sub_bernoulli (hX i)
  refine hsum_sg.mono ?_ (Finset.sup_le fun _ _ ↦ le_rfl)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Two-sided Bernstein quantile bound for independent centered Bernoulli sums**:
for independent `X i ~ Ber(q)` (`i ∈ m`), every `θ ≥ 0`,
`P(|∑ i, (X i - q)| > √(2 |m| q (1 - q) θ) + max q (1 - q) θ / 3) ≤ 2 exp(-θ)`. -/
theorem measureReal_abs_sum_sub_bernoulli_gt_le {m : Type*} [Fintype m]
    {X : m → Ω → ℝ} {q : unitInterval} (h_indep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, q) μ) {θ : ℝ} (hθ : 0 ≤ θ) :
    μ.real {ω | Real.sqrt (2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) * θ) +
        max (q : ℝ) (1 - (q : ℝ)) * θ / 3 < |∑ i : m, (X i ω - (q : ℝ))|} ≤
      2 * Real.exp (-θ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have htail := (hasTwoSidedSubGammaMGF_sum_sub_bernoulli h_indep hX).measureReal_abs_gt_quantile_le
    hθ
  have hqeq :
      Real.sqrt (2 * (((Fintype.card m : ℝ≥0) * bernoulliVarNN q : ℝ≥0) : ℝ) * θ) +
        ((bernoulliScaleNN q : ℝ≥0) : ℝ) * θ =
      Real.sqrt (2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) * θ) +
        max (q : ℝ) (1 - (q : ℝ)) * θ / 3 := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    change Real.sqrt (2 * ((Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ)))) * θ) +
        (max (q : ℝ) (1 - (q : ℝ)) / 3) * θ = _
    congr 1
    · congr 1; ring
    · ring
  rwa [hqeq] at htail

/-- **One-sided lower Bernstein quantile bound for independent centered Bernoulli sums**:
`P(∑ i, (X i - q) < -(√(2 |m| q (1 - q) θ) + max q (1 - q) θ / 3)) ≤ exp(-θ)`. -/
theorem measureReal_sum_sub_bernoulli_lt_le {m : Type*} [Fintype m]
    {X : m → Ω → ℝ} {q : unitInterval} (h_indep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, q) μ) {θ : ℝ} (hθ : 0 ≤ θ) :
    μ.real {ω | ∑ i : m, (X i ω - (q : ℝ)) <
        -(Real.sqrt (2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) * θ) +
          max (q : ℝ) (1 - (q : ℝ)) * θ / 3)} ≤
      Real.exp (-θ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hneg_sg : HasSubGammaMGF (fun ω ↦ ∑ i : m, -(X i ω - (q : ℝ)))
      ((Fintype.card m : ℝ≥0) * bernoulliVarNN q) (bernoulliScaleNN q) μ :=
    (hasTwoSidedSubGammaMGF_sum_sub_bernoulli h_indep hX).neg_right.congr
      (.of_forall fun ω ↦ by simp)
  have htail := hneg_sg.measureReal_gt_quantile_le hθ
  have hset : {ω | ∑ i : m, (X i ω - (q : ℝ)) <
        -(Real.sqrt (2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) * θ) +
          max (q : ℝ) (1 - (q : ℝ)) * θ / 3)} =
      {ω | Real.sqrt (2 * (((Fintype.card m : ℝ≥0) * bernoulliVarNN q : ℝ≥0) : ℝ) * θ) +
        ((bernoulliScaleNN q : ℝ≥0) : ℝ) * θ < ∑ i : m, -(X i ω - (q : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, NNReal.coe_mul, NNReal.coe_natCast]
    change _ ↔ Real.sqrt (2 * ((Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ)))) * θ) +
        (max (q : ℝ) (1 - (q : ℝ)) / 3) * θ < _
    rw [show 2 * ((Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ)))) * θ =
        2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) * θ by ring,
      show max (q : ℝ) (1 - (q : ℝ)) / 3 * θ = max (q : ℝ) (1 - (q : ℝ)) * θ / 3 by ring]
    constructor <;> intro h <;> linarith only [h]
  rwa [hset]

/-- Lower-tail bound in uncentered form `∑ X i ≤ |m| q - C` when `0 < q < 1` and `m` is nonempty:
the weak inequality holds with probability at most `exp (-θ)`. -/
theorem measureReal_sum_bernoulli_le_of_quantile {m : Type*} [Fintype m] [Nonempty m]
    {X : m → Ω → ℝ} {q : unitInterval} (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1)
    (h_indep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, q) μ)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    μ.real {ω | ∑ i : m, X i ω ≤ (Fintype.card m : ℝ) * (q : ℝ) -
        (Real.sqrt (2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) * θ) +
          max (q : ℝ) (1 - (q : ℝ)) * θ / 3)} ≤
      Real.exp (-θ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hneg_sg : HasSubGammaMGF (fun ω ↦ ∑ i : m, -(X i ω - (q : ℝ)))
      ((Fintype.card m : ℝ≥0) * bernoulliVarNN q) (bernoulliScaleNN q) μ :=
    (hasTwoSidedSubGammaMGF_sum_sub_bernoulli h_indep hX).neg_right.congr
      (.of_forall fun ω ↦ by simp)
  have hv_pos : (0 : ℝ≥0) < (Fintype.card m : ℝ≥0) * bernoulliVarNN q := by
    change 0 < (Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ)))
    have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
    have hq1' : (0 : ℝ) < 1 - (q : ℝ) := sub_pos.mpr hq1
    positivity
  have htail := hneg_sg.measureReal_ge_quantile_le (Or.inl hv_pos) hθ
  have hset : {ω | ∑ i : m, X i ω ≤ (Fintype.card m : ℝ) * (q : ℝ) -
        (Real.sqrt (2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) * θ) +
          max (q : ℝ) (1 - (q : ℝ)) * θ / 3)} =
      {ω | Real.sqrt (2 * (((Fintype.card m : ℝ≥0) * bernoulliVarNN q : ℝ≥0) : ℝ) * θ) +
        ((bernoulliScaleNN q : ℝ≥0) : ℝ) * θ ≤ ∑ i : m, -(X i ω - (q : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    change _ ↔ Real.sqrt (2 * ((Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ)))) * θ) +
        (max (q : ℝ) (1 - (q : ℝ)) / 3) * θ ≤ _
    rw [show 2 * ((Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ)))) * θ =
        2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) * θ by ring,
      show max (q : ℝ) (1 - (q : ℝ)) / 3 * θ = max (q : ℝ) (1 - (q : ℝ)) * θ / 3 by ring]
    constructor <;> intro h <;> linarith only [h]
  rwa [hset]

/-- Centered and unit-variance normalized Bernoulli variable `(X - q) / √(q (1 - q))`
has zero mean, unit second moment, and `HasSubgaussianMGF` with variance proxy
`(4 q (1 - q))⁻¹` by Hoeffding's lemma. -/
theorem hasSubgaussianMGF_centered_rescaled_bernoulli {X : Ω → ℝ} {q : unitInterval}
    (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1) (hX : HasLaw X Ber((1 : ℝ), 0, q) μ) :
    ∫ ω, (X ω - (q : ℝ)) / Real.sqrt ((q : ℝ) * (1 - (q : ℝ))) ∂μ = 0 ∧
    ∫ ω, ((X ω - (q : ℝ)) / Real.sqrt ((q : ℝ) * (1 - (q : ℝ)))) ^ 2 ∂μ = 1 ∧
    HasSubgaussianMGF (fun ω ↦ (X ω - (q : ℝ)) / Real.sqrt ((q : ℝ) * (1 - (q : ℝ))))
      ⟨(4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹,
        inv_nonneg.mpr
          (mul_nonneg (mul_nonneg (by norm_num) hq0.le) (sub_nonneg.mpr hq1.le))⟩ μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  obtain ⟨hmean0, hsq, _⟩ := centered_bernoulli_properties hX
  set s : ℝ := Real.sqrt ((q : ℝ) * (1 - (q : ℝ)))
  have hvar_pos : 0 < (q : ℝ) * (1 - (q : ℝ)) := mul_pos hq0 (sub_pos.mpr hq1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvar_pos
  have hs_sq : s ^ 2 = (q : ℝ) * (1 - (q : ℝ)) := Real.sq_sqrt hvar_pos.le
  have hZ_mean : ∫ ω, (X ω - (q : ℝ)) / s ∂μ = 0 := by
    simp_rw [div_eq_mul_inv, mul_comm _ s⁻¹]
    rw [integral_const_mul, hmean0, mul_zero]
  have hZ_sq : ∫ ω, ((X ω - (q : ℝ)) / s) ^ 2 ∂μ = 1 := by
    have hpow : ∀ ω, ((X ω - (q : ℝ)) / s) ^ 2 = (s ^ 2)⁻¹ * (X ω - (q : ℝ)) ^ 2 := fun ω ↦ by
      rw [div_pow, div_eq_mul_inv, mul_comm]
    simp_rw [hpow]
    rw [integral_const_mul, hsq, hs_sq, inv_mul_cancel₀ hvar_pos.ne']
  have hZ_mem : ∀ᵐ ω ∂μ, (X ω - (q : ℝ)) / s ∈
      Set.Icc (-(q : ℝ) / s) ((1 - (q : ℝ)) / s) := by
    filter_upwards [ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure hX] with ω hω
    rcases hω with h0 | h1
    · rw [h0, zero_sub]
      exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith only) hs_pos.le⟩
    · rw [h1]
      exact ⟨div_le_div_of_nonneg_right (by linarith only) hs_pos.le, le_rfl⟩
  have hZ_meas : AEMeasurable (fun ω ↦ (X ω - (q : ℝ)) / s) μ :=
    (hX.aemeasurable.sub measurable_const.aemeasurable).div_const s
  have hhoeff := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hZ_meas hZ_mem hZ_mean
  have hwidth : ((1 - (q : ℝ)) / s) - (-(q : ℝ) / s) = s⁻¹ := by
    calc ((1 - (q : ℝ)) / s) - (-(q : ℝ) / s)
        = (1 : ℝ) / s := by ring
      _ = s⁻¹ := one_div s
  have hcoe_lhs : (((‖((1 - (q : ℝ)) / s) - (-(q : ℝ) / s)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) =
      (4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹ := by
    rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, hwidth,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), div_pow, inv_pow, hs_sq]
    field_simp [hvar_pos.ne']
    ring
  have hparam : (‖((1 - (q : ℝ)) / s) - (-(q : ℝ) / s)‖₊ / 2) ^ 2 =
      ⟨(4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹, inv_nonneg.mpr (by positivity)⟩ := by
    ext; exact hcoe_lhs
  rw [hparam] at hhoeff
  exact ⟨hZ_mean, hZ_sq, hhoeff⟩

end BernoulliMomentsAndBernstein

end ProbabilityTheory

/-! ### 2. Surrogate Bernoulli Matrix and Cross-Gram Error Bound -/

namespace Matrix

open PaperLib.Matrix

section SurrogateMatrix

variable {m J : Type*} [Fintype m]

/-- Centered and rescaled surrogate sensing matrix
$\tilde{A}_{i,j} = (A_{i,j} - q) / \sqrt{|m|\, q (1 - q)}$. -/
noncomputable def surrogateBernoulliMatrix (A : Matrix m J ℝ) (q : ℝ) : Matrix m J ℝ :=
  Matrix.of fun i j ↦ (A i j - q) / Real.sqrt ((Fintype.card m : ℝ) * q * (1 - q))

/-- Definitional unfolding of `Matrix.surrogateBernoulliMatrix`. -/
lemma surrogateBernoulliMatrix_def (A : Matrix m J ℝ) (q : ℝ) :
    surrogateBernoulliMatrix A q =
      Matrix.of fun i j ↦ (A i j - q) / Real.sqrt ((Fintype.card m : ℝ) * q * (1 - q)) := rfl

@[simp, grind =]
lemma surrogateBernoulliMatrix_apply (A : Matrix m J ℝ) (q : ℝ) (i : m) (j : J) :
    surrogateBernoulliMatrix A q i j =
      (A i j - q) / Real.sqrt ((Fintype.card m : ℝ) * q * (1 - q)) := rfl

/-- Exact residual cross-Gram error matrix capturing
$\tilde{A}^\top (\tilde{y}^* - \tilde{A} x^*) = M x^*$ for noiseless measurements $y^* = A x^*$. -/
noncomputable def surrogateBernoulliGramError (A : Matrix m J ℝ) (q : ℝ) : Matrix J J ℝ :=
  Matrix.of fun k j ↦
    -((∑ i : m, (A i k - q)) * (∑ l : m, (A l j - q)) -
        ∑ i : m, (A i k - q) * (A i j - q)) /
      ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1) * q * (1 - q))

/-- Definitional unfolding of `Matrix.surrogateBernoulliGramError`. -/
lemma surrogateBernoulliGramError_def (A : Matrix m J ℝ) (q : ℝ) :
    surrogateBernoulliGramError A q = Matrix.of fun k j ↦
      -((∑ i : m, (A i k - q)) * (∑ l : m, (A l j - q)) -
          ∑ i : m, (A i k - q) * (A i j - q)) /
        ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1) * q * (1 - q)) := rfl

@[simp, grind =]
lemma surrogateBernoulliGramError_apply (A : Matrix m J ℝ) (q : ℝ) (k j : J) :
    surrogateBernoulliGramError A q k j =
      -((∑ i : m, (A i k - q)) * (∑ l : m, (A l j - q)) -
          ∑ i : m, (A i k - q) * (A i j - q)) /
        ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1) * q * (1 - q)) := rfl

/-- Exact algebraic identity: for `2 ≤ |m|` and `0 < q < 1`, if `yStar = A *ᵥ x` and
`yTilde i = (|m| * yStar i - ∑ l, yStar l) / ((|m| - 1) * √(|m| q (1 - q)))`, then
`(surrogateBernoulliMatrix A q)ᵀ *ᵥ (yTilde - surrogateBernoulliMatrix A q *ᵥ x) =
  surrogateBernoulliGramError A q *ᵥ x` for every vector `x : J → ℝ`. -/
theorem surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse [Fintype J]
    (A : Matrix m J ℝ) (x : J → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hm : 2 ≤ Fintype.card m) :
    let n : ℝ := (Fintype.card m : ℝ)
    let yStar : m → ℝ := A *ᵥ x
    let yTilde : m → ℝ := fun i ↦ (n * yStar i - ∑ l : m, yStar l) /
      ((n - 1) * Real.sqrt (n * q * (1 - q)))
    (surrogateBernoulliMatrix A q)ᵀ *ᵥ (yTilde - surrogateBernoulliMatrix A q *ᵥ x) =
      surrogateBernoulliGramError A q *ᵥ x := by
  intro n yStar yTilde
  have hn_pos : 0 < n := by
    have : 2 ≤ Fintype.card m := hm
    dsimp [n]; exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 0 < 2) this
  have hn_sub1 : 0 < n - 1 := by
    have : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hm
    linarith
  have hden_pos : 0 < n * q * (1 - q) := mul_pos (mul_pos hn_pos hq0) (sub_pos.mpr hq1)
  have hsq : Real.sqrt (n * q * (1 - q)) ^ 2 = n * q * (1 - q) := Real.sq_sqrt hden_pos.le
  ext k
  simp only [mulVec, dotProduct, transpose_apply, surrogateBernoulliMatrix_apply, Pi.sub_apply]
  have hsplit : ∀ i : m,
      ((A i k - q) / Real.sqrt (n * q * (1 - q))) *
        (yTilde i - ∑ j : J, ((A i j - q) / Real.sqrt (n * q * (1 - q))) * x j) =
      ((A i k - q) * (n * yStar i - ∑ l : m, yStar l)) /
          (n * (n - 1) * q * (1 - q)) -
        (∑ j : J, (A i k - q) * (A i j - q) * x j) / (n * q * (1 - q)) := fun i ↦ by
    dsimp [yTilde]
    have hmul_sum :
        (A i k - q) / Real.sqrt (n * q * (1 - q)) *
          ∑ j : J, ((A i j - q) / Real.sqrt (n * q * (1 - q))) * x j =
        (∑ j : J, (A i k - q) * (A i j - q) * x j) / (n * q * (1 - q)) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc (A i k - q) / Real.sqrt (n * q * (1 - q)) *
              (((A i j - q) / Real.sqrt (n * q * (1 - q))) * x j)
          = ((A i k - q) * (A i j - q) * x j) / (Real.sqrt (n * q * (1 - q))) ^ 2 := by ring
        _ = ((A i k - q) * (A i j - q) * x j) / (n * q * (1 - q)) := by rw [hsq]
    rw [mul_sub, hmul_sum]
    congr 1
    rw [div_mul_div_comm, mul_left_comm (Real.sqrt (n * q * (1 - q))) (n - 1), ← sq, hsq]
    ring
  change ∑ i : m, ((A i k - q) / Real.sqrt (n * q * (1 - q))) *
      (yTilde i - ∑ j : J, ((A i j - q) / Real.sqrt (n * q * (1 - q))) * x j) = _
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div]
  have h1 : ∑ i : m, (A i k - q) * (n * yStar i - ∑ l : m, yStar l) =
      ∑ j : J, x j *
        (n * (∑ i : m, (A i k - q) * (A i j - q)) -
          (∑ i : m, (A i k - q)) * (∑ l : m, (A l j - q))) := by
    have hys : ∀ r : m, yStar r = (∑ j : J, (A r j - q) * x j) + q * ∑ j : J, x j := fun r ↦ by
      simp only [yStar, mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsub_q : ∑ i : m, (A i k - q) * (n * yStar i - ∑ l : m, yStar l) =
        ∑ i : m, (A i k - q) *
          (n * (∑ j : J, (A i j - q) * x j) - ∑ l : m, ∑ j : J, (A l j - q) * x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      simp_rw [hys, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * ((∑ j : J, (A i j - q) * x j) + q * ∑ j : J, x j) -
        ((∑ l : m, ∑ j : J, (A l j - q) * x j) + n * (q * ∑ j : J, x j)) = _
      ring
    have hcomm1 : (∑ i : m, (A i k - q) * (n * ∑ j : J, (A i j - q) * x j)) =
        ∑ j : J, x j * (n * ∑ i : m, (A i k - q) * (A i j - q)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hcomm2 : (∑ i : m, (A i k - q) * ∑ l : m, ∑ j : J, (A l j - q) * x j) =
        ∑ j : J, x j * ((∑ i : m, (A i k - q)) * ∑ l : m, (A l j - q)) := by
      have hlj : (∑ l : m, ∑ j : J, (A l j - q) * x j) =
          ∑ j : J, x j * ∑ l : m, (A l j - q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hlj, ← Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc ∑ i : m, (A i k - q) * (n * yStar i - ∑ l : m, yStar l)
        = ∑ i : m, (A i k - q) *
            (n * (∑ j : J, (A i j - q) * x j) - ∑ l : m, ∑ j : J, (A l j - q) * x j) := hsub_q
      _ = ∑ i : m, ((A i k - q) * (n * ∑ j : J, (A i j - q) * x j) -
            (A i k - q) * ∑ l : m, ∑ j : J, (A l j - q) * x j) :=
          Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
      _ = (∑ i : m, (A i k - q) * (n * ∑ j : J, (A i j - q) * x j)) -
            (∑ i : m, (A i k - q) * ∑ l : m, ∑ j : J, (A l j - q) * x j) :=
          Finset.sum_sub_distrib _ _
      _ = ∑ j : J, x j *
            (n * (∑ i : m, (A i k - q) * (A i j - q)) -
              (∑ i : m, (A i k - q)) * (∑ l : m, (A l j - q))) := by
          rw [hcomm1, hcomm2, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : m, ∑ j : J, (A i k - q) * (A i j - q) * x j =
      ∑ j : J, x j * ∑ i : m, (A i k - q) * (A i j - q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  simp only [surrogateBernoulliGramError_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [n] at hn_pos hn_sub1 ⊢
  have hq1_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  field_simp [hn_pos.ne', hn_sub1.ne', hq0.ne', hq1_ne]
  ring

/-- Every entry of `surrogateBernoulliGramError A q *ᵥ x` is bounded in magnitude by
`B * vecL1Norm x`, where `B` is any uniform entry bound on `|surrogateBernoulliGramError A q k j|`.
-/
lemma abs_surrogateBernoulliGramError_mulVec_le [Fintype J] (A : Matrix m J ℝ) (q : ℝ)
    (x : J → ℝ) {B : ℝ} (hB : ∀ k j : J, |surrogateBernoulliGramError A q k j| ≤ B) (k : J) :
    |(surrogateBernoulliGramError A q *ᵥ x) k| ≤ B * vecL1Norm x := by
  simp only [mulVec, dotProduct, vecL1Norm_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hB k j) (abs_nonneg _)

end SurrogateMatrix

end Matrix

namespace ProbabilityTheory

section CrossGramConcentration

private lemma centered_bernoulli_prod_properties {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {q : unitInterval} (hXY : X ⟂ᵢ[μ] Y)
    (hX : HasLaw X Ber((1 : ℝ), 0, q) μ) (hY : HasLaw Y Ber((1 : ℝ), 0, q) μ) :
    ∫ ω, (X ω - (q : ℝ)) * (Y ω - (q : ℝ)) ∂μ = 0 ∧
    ∫ ω, ((X ω - (q : ℝ)) * (Y ω - (q : ℝ))) ^ 2 ∂μ =
      ((q : ℝ) * (1 - (q : ℝ))) ^ 2 ∧
    ∀ᵐ ω ∂μ, |(X ω - (q : ℝ)) * (Y ω - (q : ℝ))| ≤
      max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  obtain ⟨hmX, hsqX, haeX⟩ := centered_bernoulli_properties hX
  obtain ⟨hmY, hsqY, haeY⟩ := centered_bernoulli_properties hY
  have hintX : Integrable (fun ω ↦ X ω - (q : ℝ)) μ :=
    (hX.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 q id)).sub (integrable_const _)
  have hintY : Integrable (fun ω ↦ Y ω - (q : ℝ)) μ :=
    (hY.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 q id)).sub (integrable_const _)
  have hsub_ind : (fun ω ↦ X ω - (q : ℝ)) ⟂ᵢ[μ] (fun ω ↦ Y ω - (q : ℝ)) :=
    hXY.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
  have hmean0 : ∫ ω, (X ω - (q : ℝ)) * (Y ω - (q : ℝ)) ∂μ = 0 := by
    rw [hsub_ind.integral_fun_mul_eq_mul_integral hintX.aestronglyMeasurable
      hintY.aestronglyMeasurable, hmX, zero_mul]
  have hsq_ind : (fun ω ↦ (X ω - (q : ℝ)) ^ 2) ⟂ᵢ[μ] (fun ω ↦ (Y ω - (q : ℝ)) ^ 2) :=
    hsub_ind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hXsq_int : AEStronglyMeasurable (fun ω ↦ (X ω - (q : ℝ)) ^ 2) μ :=
    (hX.aemeasurable.sub measurable_const.aemeasurable |>.pow_const 2).aestronglyMeasurable
  have hYsq_int : AEStronglyMeasurable (fun ω ↦ (Y ω - (q : ℝ)) ^ 2) μ :=
    (hY.aemeasurable.sub measurable_const.aemeasurable |>.pow_const 2).aestronglyMeasurable
  have hsq : ∫ ω, ((X ω - (q : ℝ)) * (Y ω - (q : ℝ))) ^ 2 ∂μ =
      ((q : ℝ) * (1 - (q : ℝ))) ^ 2 := calc
    ∫ ω, ((X ω - (q : ℝ)) * (Y ω - (q : ℝ))) ^ 2 ∂μ
        = ∫ ω, (X ω - (q : ℝ)) ^ 2 * (Y ω - (q : ℝ)) ^ 2 ∂μ := by
            congr 1; ext ω; ring
    _ = (∫ ω, (X ω - (q : ℝ)) ^ 2 ∂μ) * (∫ ω, (Y ω - (q : ℝ)) ^ 2 ∂μ) :=
            hsq_ind.integral_fun_mul_eq_mul_integral hXsq_int hYsq_int
    _ = ((q : ℝ) * (1 - (q : ℝ))) ^ 2 := by rw [hsqX, hsqY, sq]
  have hmax_sq : (max (q : ℝ) (1 - (q : ℝ))) ^ 2 = max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := by
    have hq0 : (0 : ℝ) ≤ q := q.property.1
    have hq1 : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.property.2
    rcases le_total (q : ℝ) (1 - (q : ℝ)) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hq0 h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hq1 h 2)]
  have hae : ∀ᵐ ω ∂μ, |(X ω - (q : ℝ)) * (Y ω - (q : ℝ))| ≤
      max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := by
    filter_upwards [haeX, haeY] with ω h1 h2
    rw [abs_mul, ← hmax_sq, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_of_le_left q.property.1)
  exact ⟨hmean0, hsq, hae⟩

private lemma centered_bernoulli_sq_sub_var_properties {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {q : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, q) μ) :
    ∫ ω, ((X ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))) ∂μ = 0 ∧
    ∫ ω, ((X ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))) ^ 2 ∂μ ≤
      (q : ℝ) * (1 - (q : ℝ)) * max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) ∧
    ∀ᵐ ω ∂μ, |(X ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))| ≤
      max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  obtain ⟨_, hsq, _⟩ := centered_bernoulli_properties hX
  have hq0 : (0 : ℝ) ≤ q := q.property.1
  have hq1 : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.property.2
  have hae_val : ∀ᵐ ω ∂μ,
      0 ≤ (X ω - (q : ℝ)) ^ 2 ∧
      (X ω - (q : ℝ)) ^ 2 ≤ max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := by
    filter_upwards [ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure hX] with ω hω
    refine ⟨sq_nonneg _, ?_⟩
    rcases hω with h0 | h1
    · rw [h0, zero_sub, neg_sq]; exact le_max_left _ _
    · rw [h1]; exact le_max_right _ _
  have hvar_le_max : (q : ℝ) * (1 - (q : ℝ)) ≤ max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := by
    have hmax_sq : (max (q : ℝ) (1 - (q : ℝ))) ^ 2 =
        max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := by
      rcases le_total (q : ℝ) (1 - (q : ℝ)) with h | h
      · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hq0 h 2)]
      · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hq1 h 2)]
    rw [← hmax_sq, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hq1 (le_max_of_le_left hq0)
  have hae_abs : ∀ᵐ ω ∂μ, |(X ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))| ≤
      max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := by
    filter_upwards [hae_val] with ω ⟨hlo, hhi⟩
    rw [abs_le]
    constructor <;> linarith [mul_nonneg hq0 hq1]
  have hint_sq : Integrable (fun ω ↦ (X ω - (q : ℝ)) ^ 2) μ := by
    refine Integrable.of_bound
      ((hX.aemeasurable.sub measurable_const.aemeasurable |>.pow_const 2).aestronglyMeasurable)
      (max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2)) ?_
    filter_upwards [hae_val] with ω ⟨hlo, hhi⟩
    rwa [Real.norm_of_nonneg hlo]
  have hmean0 : ∫ ω, ((X ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))) ∂μ = 0 := by
    rw [integral_sub hint_sq (integrable_const _), integral_const, probReal_univ, one_smul,
      hsq, sub_self]
  have h4_int : Integrable (fun ω ↦ ((X ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))) ^ 2) μ := by
    refine Integrable.of_bound
      (((hX.aemeasurable.sub measurable_const.aemeasurable |>.pow_const 2).sub
        measurable_const.aemeasurable |>.pow_const 2).aestronglyMeasurable)
      ((max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2)) ^ 2) ?_
    filter_upwards [hae_abs] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have h4_le : Integrable (fun ω ↦ (max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) -
      2 * ((q : ℝ) * (1 - (q : ℝ)))) * (X ω - (q : ℝ)) ^ 2 +
      ((q : ℝ) * (1 - (q : ℝ))) ^ 2) μ :=
    (hint_sq.const_mul _).add (integrable_const _)
  have hsq_le : ∫ ω, ((X ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))) ^ 2 ∂μ ≤
      (q : ℝ) * (1 - (q : ℝ)) * max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := by
    have hpt : (fun ω ↦ ((X ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))) ^ 2) ≤ᵐ[μ]
        (fun ω ↦ (max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) -
          2 * ((q : ℝ) * (1 - (q : ℝ)))) * (X ω - (q : ℝ)) ^ 2 +
          ((q : ℝ) * (1 - (q : ℝ))) ^ 2) := by
      filter_upwards [hae_val] with ω ⟨hlo, hhi⟩
      have hdiff : ((max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) -
            2 * ((q : ℝ) * (1 - (q : ℝ)))) * (X ω - (q : ℝ)) ^ 2 +
            ((q : ℝ) * (1 - (q : ℝ))) ^ 2) -
          ((X ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))) ^ 2 =
          (max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) - (X ω - (q : ℝ)) ^ 2) *
            (X ω - (q : ℝ)) ^ 2 := by ring
      have hnn : 0 ≤ (max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) - (X ω - (q : ℝ)) ^ 2) *
          (X ω - (q : ℝ)) ^ 2 := mul_nonneg (sub_nonneg.mpr hhi) hlo
      linarith
    have hmono := integral_mono_ae h4_int h4_le hpt
    rw [integral_add (hint_sq.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hsq] at hmono
    have hnn : 0 ≤ ((q : ℝ) * (1 - (q : ℝ))) ^ 2 := sq_nonneg _
    nlinarith
  exact ⟨hmean0, hsq_le, hae_abs⟩

private lemma two_sided_prod_sub_bernoulli_tail {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} {X Y : m → Ω → ℝ} {q : unitInterval}
    (h_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ) (hXY : ∀ i, X i ⟂ᵢ[μ] Y i)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, q) μ)
    (hY : ∀ i, HasLaw (Y i) Ber((1 : ℝ), 0, q) μ) {θ : ℝ} (hθ : 0 ≤ θ) :
    μ.real {ω | Real.sqrt (2 * (Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ))) ^ 2 * θ) +
        max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ / 3 <
        |∑ i : m, (X i ω - (q : ℝ)) * (Y i ω - (q : ℝ))|} ≤
      2 * Real.exp (-θ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let v₂ : ℝ≥0 := ⟨((q : ℝ) * (1 - (q : ℝ))) ^ 2, sq_nonneg _⟩
  let b_raw : ℝ≥0 := ⟨max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2), le_max_of_le_left (sq_nonneg _)⟩
  let b₂ : ℝ≥0 := b_raw / 3
  let Z : m → Ω → ℝ := fun i ω ↦ (X i ω - (q : ℝ)) * (Y i ω - (q : ℝ))
  have hZ_indep : iIndepFun Z μ :=
    h_indep.comp (fun _ p ↦ (p.1 - (q : ℝ)) * (p.2 - (q : ℝ)))
      fun _ ↦ (measurable_fst.sub measurable_const).mul (measurable_snd.sub measurable_const)
  have hZ_sg : ∀ i : m, HasTwoSidedSubGammaMGF (Z i) v₂ b₂ μ := fun i ↦ by
    obtain ⟨hm0, hsq, hae⟩ := centered_bernoulli_prod_properties (hXY i) (hX i) (hY i)
    have hZm : AEMeasurable (Z i) μ :=
      ((hX i).aemeasurable.sub measurable_const.aemeasurable).mul
        ((hY i).aemeasurable.sub measurable_const.aemeasurable)
    have hsg := hasTwoSidedSubGammaMGF_of_ae_abs_le (b := b_raw) hZm hm0 hae
    have hv : Real.toNNReal (∫ ω, Z i ω ^ 2 ∂μ) = v₂ := by
      ext; rw [Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _), hsq]; rfl
    rwa [hv] at hsg
  have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hZ_indep (s := Finset.univ)
    (v := fun _ ↦ v₂) (c := fun _ ↦ b₂) fun i _ ↦ hZ_sg i
  have hmono : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : m, Z i ω)
      ((Fintype.card m : ℝ≥0) * v₂) b₂ μ := by
    refine hsum_sg.mono ?_ (Finset.sup_le fun _ _ ↦ le_rfl)
    simp [Finset.sum_const, nsmul_eq_mul]
  have htail := hmono.measureReal_abs_gt_quantile_le hθ
  have hv_coe : (((Fintype.card m : ℝ≥0) * v₂ : ℝ≥0) : ℝ) =
      (Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ))) ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]; rfl
  have hb_coe : (b₂ : ℝ) = max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) / 3 := by
    rw [show b₂ = b_raw / 3 from rfl, NNReal.coe_div, NNReal.coe_ofNat]; rfl
  have hqeq : Real.sqrt (2 * (((Fintype.card m : ℝ≥0) * v₂ : ℝ≥0) : ℝ) * θ) + (b₂ : ℝ) * θ =
      Real.sqrt (2 * (Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ))) ^ 2 * θ) +
        max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ / 3 := by
    rw [hv_coe, hb_coe]; ring_nf
  rwa [hqeq] at htail

private lemma two_sided_sq_sub_var_bernoulli_tail {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} {X : m → Ω → ℝ} {q : unitInterval} (h_indep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, q) μ) {θ : ℝ} (hθ : 0 ≤ θ) :
    μ.real {ω | Real.sqrt (2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) *
          max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ) +
        max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ / 3 <
        |∑ i : m, ((X i ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ)))|} ≤
      2 * Real.exp (-θ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let v₃ : ℝ≥0 := ⟨(q : ℝ) * (1 - (q : ℝ)) * max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2),
    mul_nonneg (mul_nonneg q.property.1 (sub_nonneg.mpr q.property.2)) (le_max_of_le_left
        (sq_nonneg _))⟩
  let b_raw : ℝ≥0 := ⟨max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2), le_max_of_le_left (sq_nonneg _)⟩
  let b₃ : ℝ≥0 := b_raw / 3
  let Z : m → Ω → ℝ := fun i ω ↦ (X i ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ))
  have hZ_indep : iIndepFun Z μ :=
    h_indep.comp (fun _ x ↦ (x - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ)))
      fun _ ↦ ((measurable_id.sub measurable_const).pow_const 2).sub measurable_const
  have hZ_sg : ∀ i : m, HasTwoSidedSubGammaMGF (Z i) v₃ b₃ μ := fun i ↦ by
    obtain ⟨hm0, hsq, hae⟩ := centered_bernoulli_sq_sub_var_properties (hX i)
    have hZm : AEMeasurable (Z i) μ :=
      ((hX i).aemeasurable.sub measurable_const.aemeasurable |>.pow_const 2).sub
        measurable_const.aemeasurable
    have hsg := hasTwoSidedSubGammaMGF_of_ae_abs_le (b := b_raw) hZm hm0 hae
    have hv_le : Real.toNNReal (∫ ω, Z i ω ^ 2 ∂μ) ≤ v₃ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hsq
    exact hsg.mono hv_le le_rfl
  have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hZ_indep (s := Finset.univ)
    (v := fun _ ↦ v₃) (c := fun _ ↦ b₃) fun i _ ↦ hZ_sg i
  have hmono : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : m, Z i ω)
      ((Fintype.card m : ℝ≥0) * v₃) b₃ μ := by
    refine hsum_sg.mono ?_ (Finset.sup_le fun _ _ ↦ le_rfl)
    simp [Finset.sum_const, nsmul_eq_mul]
  have htail := hmono.measureReal_abs_gt_quantile_le hθ
  have hv_coe : (((Fintype.card m : ℝ≥0) * v₃ : ℝ≥0) : ℝ) =
      (Fintype.card m : ℝ) * ((q : ℝ) * (1 - (q : ℝ)) *
        max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2)) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]; rfl
  have hb_coe : (b₃ : ℝ) = max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) / 3 := by
    rw [show b₃ = b_raw / 3 from rfl, NNReal.coe_div, NNReal.coe_ofNat]; rfl
  have hqeq : Real.sqrt (2 * (((Fintype.card m : ℝ≥0) * v₃ : ℝ≥0) : ℝ) * θ) + (b₃ : ℝ) * θ =
      Real.sqrt (2 * (Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) *
        max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ) +
        max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ / 3 := by
    rw [hv_coe, hb_coe, mul_assoc (2 : ℝ) (Fintype.card m : ℝ) _]
    congr 1
    · congr 1; ring
    · ring
  rwa [hqeq] at htail

private lemma surrogateGramError_abs_le_of_sum_bounds {m J : Type*} [Fintype m]
    (A : Matrix m J ℝ) {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hm : 2 ≤ Fintype.card m)
    (hθ : 1 < θ) (k j : J)
    (hcol : ∀ l : J, |∑ i : m, (A i l - q)| ≤
      Real.sqrt (2 * (Fintype.card m : ℝ) * q * (1 - q) * θ) + max q (1 - q) * θ / 3)
    (hdiag : |∑ i : m, ((A i k - q) ^ 2 - q * (1 - q))| ≤
      Real.sqrt (2 * (Fintype.card m : ℝ) * q * (1 - q) * max (q ^ 2) ((1 - q) ^ 2) * θ) +
        max (q ^ 2) ((1 - q) ^ 2) * θ / 3)
    (hoff : k ≠ j → |∑ i : m, (A i k - q) * (A i j - q)| ≤
      Real.sqrt (2 * (Fintype.card m : ℝ) * (q * (1 - q)) ^ 2 * θ) +
        max (q ^ 2) ((1 - q) ^ 2) * θ / 3) :
    |Matrix.surrogateBernoulliGramError A q k j| ≤
      12 * (θ / (Fintype.card m : ℝ) +
        max (q ^ 2) ((1 - q) ^ 2) * θ ^ 2 / ((Fintype.card m : ℝ) ^ 2 * q * (1 - q))) := by
  let n : ℝ := (Fintype.card m : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hm
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hq_prod : 0 < q * (1 - q) := mul_pos hq0 hq1'
  let Mq : ℝ := max q (1 - q)
  let Mq2 : ℝ := max (q ^ 2) ((1 - q) ^ 2)
  have hMq2_eq : Mq ^ 2 = Mq2 := by
    dsimp [Mq, Mq2]
    rcases le_total q (1 - q) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hq0.le h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hq1'.le h 2)]
  let τ₁ : ℝ := Real.sqrt (2 * n * q * (1 - q) * θ) + Mq * θ / 3
  let τ₂ : ℝ := Real.sqrt (2 * n * (q * (1 - q)) ^ 2 * θ) + Mq2 * θ / 3
  let τ₃ : ℝ := Real.sqrt (2 * n * q * (1 - q) * Mq2 * θ) + Mq2 * θ / 3
  have hcol' : ∀ l : J, |∑ i : m, (A i l - q)| ≤ τ₁ := hcol
  have hdiag' : |∑ i : m, ((A i k - q) ^ 2 - q * (1 - q))| ≤ τ₃ := hdiag
  have hoff' : k ≠ j → |∑ i : m, (A i k - q) * (A i j - q)| ≤ τ₂ := hoff
  have hSkj : |∑ i : m, (A i k - q)| * |∑ l : m, (A l j - q)| ≤ τ₁ ^ 2 := by
    calc |∑ i : m, (A i k - q)| * |∑ l : m, (A l j - q)|
        ≤ τ₁ * τ₁ := mul_le_mul (hcol' k) (hcol' j) (abs_nonneg _) (by positivity)
      _ = τ₁ ^ 2 := (sq τ₁).symm
  have hτ₁_sq : τ₁ ^ 2 ≤ 4 * n * q * (1 - q) * θ + (2 / 9) * (Mq2 * θ ^ 2) := by
    have hsum_sq : (Real.sqrt (2 * n * q * (1 - q) * θ) + Mq * θ / 3) ^ 2 ≤
        2 * (Real.sqrt (2 * n * q * (1 - q) * θ)) ^ 2 + 2 * (Mq * θ / 3) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (2 * n * q * (1 - q) * θ) - Mq * θ / 3)]
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, hMq2_eq] at hsum_sq
    calc τ₁ ^ 2
        = (Real.sqrt (2 * n * q * (1 - q) * θ) + Mq * θ / 3) ^ 2 := rfl
      _ ≤ 2 * (2 * n * q * (1 - q) * θ) + 2 * (Mq2 * θ ^ 2 / 3 ^ 2) := hsum_sq
      _ = 4 * n * q * (1 - q) * θ + (2 / 9) * (Mq2 * θ ^ 2) := by ring
  have hdenom_inv : (n * (n - 1) * q * (1 - q))⁻¹ ≤ 2 / (n ^ 2 * q * (1 - q)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hn_pos.le hq0.le) hq1'.le]
  have hMq2_nn : 0 ≤ Mq2 * θ ^ 2 := mul_nonneg (le_max_of_le_left (sq_nonneg _)) (sq_nonneg _)
  have hnum_le : |(∑ i : m, (A i k - q)) * (∑ l : m, (A l j - q)) -
      ∑ i : m, (A i k - q) * (A i j - q)| ≤
      6 * n * q * (1 - q) * θ + 6 * (Mq2 * θ ^ 2) := by
    by_cases hkj : k = j
    · subst hkj
      have hsum3 : ∑ i : m, (A i k - q) * (A i k - q) =
          n * q * (1 - q) + ∑ i : m, ((A i k - q) ^ 2 - q * (1 - q)) := by
        simp_rw [← sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [n]; ring
      have hτ₃_le : τ₃ ≤ n * q * (1 - q) * θ + (5 / 6) * (Mq2 * θ ^ 2) := by
        have hamgm : Real.sqrt (2 * n * q * (1 - q) * Mq2 * θ) ≤
            n * q * (1 - q) * θ + (1 / 2) * Mq2 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          nlinarith [sq_nonneg (n * q * (1 - q) * θ - (1 / 2) * Mq2)]
        have hMq2_θ : (1 / 2 : ℝ) * Mq2 ≤ (1 / 2) * (Mq2 * θ ^ 2) := by
          have : Mq2 ≤ Mq2 * θ ^ 2 :=
            le_mul_of_one_le_right (le_max_of_le_left (sq_nonneg _)) (by nlinarith only [hθ])
          linarith only [this]
        have hθ_θ2 : Mq2 * θ / 3 ≤ (1 / 3) * (Mq2 * θ ^ 2) := by
          have : θ ≤ θ ^ 2 := by nlinarith only [hθ]
          have h0 : 0 ≤ Mq2 := le_max_of_le_left (sq_nonneg _)
          nlinarith only [this, h0]
        calc τ₃
            = Real.sqrt (2 * n * q * (1 - q) * Mq2 * θ) + Mq2 * θ / 3 := rfl
          _ ≤ (n * q * (1 - q) * θ + (1 / 2) * Mq2) + (1 / 3) * (Mq2 * θ ^ 2) :=
              add_le_add hamgm hθ_θ2
          _ ≤ (n * q * (1 - q) * θ + (1 / 2) * (Mq2 * θ ^ 2)) + (1 / 3) * (Mq2 * θ ^ 2) :=
              add_le_add (add_le_add le_rfl hMq2_θ) le_rfl
          _ = n * q * (1 - q) * θ + (5 / 6) * (Mq2 * θ ^ 2) := by ring
      have hnq1 : n * q * (1 - q) ≤ n * q * (1 - q) * θ :=
        le_mul_of_one_le_right (by positivity) hθ.le
      have htri3 : |∑ i : m, (A i k - q) * (A i k - q)| ≤ n * q * (1 - q) + τ₃ := by
        rw [hsum3]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity)]
        exact add_le_add le_rfl hdiag'
      calc |(∑ i : m, (A i k - q)) * (∑ l : m, (A l k - q)) -
              ∑ i : m, (A i k - q) * (A i k - q)|
          ≤ |(∑ i : m, (A i k - q)) * (∑ l : m, (A l k - q))| +
              |∑ i : m, (A i k - q) * (A i k - q)| := abs_sub _ _
        _ = |∑ i : m, (A i k - q)| * |∑ l : m, (A l k - q)| +
              |∑ i : m, (A i k - q) * (A i k - q)| := by rw [abs_mul]
        _ ≤ τ₁ ^ 2 + (n * q * (1 - q) + τ₃) := add_le_add hSkj htri3
        _ ≤ (4 * n * q * (1 - q) * θ + (2 / 9) * (Mq2 * θ ^ 2)) +
              (n * q * (1 - q) * θ + (n * q * (1 - q) * θ + (5 / 6) * (Mq2 * θ ^ 2))) :=
              add_le_add hτ₁_sq (add_le_add hnq1 hτ₃_le)
        _ ≤ 6 * n * q * (1 - q) * θ + 6 * (Mq2 * θ ^ 2) := by linarith only [hMq2_nn]
    · have h2kj : |∑ i : m, (A i k - q) * (A i j - q)| ≤ τ₂ := hoff' hkj
      have hτ₂_le : τ₂ ≤ 2 * n * q * (1 - q) * θ + (1 / 3) * (Mq2 * θ ^ 2) := by
        have hsqrt2 : Real.sqrt (2 * n * (q * (1 - q)) ^ 2 * θ) ≤ 2 * n * q * (1 - q) * θ := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          rw [show (2 * n * q * (1 - q) * θ) ^ 2 = 4 * n ^ 2 * (q * (1 - q)) ^ 2 * θ ^ 2 by ring]
          have hnn : n ≤ n ^ 2 := by nlinarith only [hn2]
          have hθθ : θ ≤ θ ^ 2 := by nlinarith only [hθ]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hnn, hn_pos])
            (sq_nonneg _)) hθθ (zero_le_one.trans hθ.le) (by positivity)
        have hθ_θ2 : Mq2 * θ / 3 ≤ (1 / 3) * (Mq2 * θ ^ 2) := by
          have : θ ≤ θ ^ 2 := by nlinarith only [hθ]
          have h0 : 0 ≤ Mq2 := le_max_of_le_left (sq_nonneg _)
          nlinarith only [this, h0]
        calc τ₂
            = Real.sqrt (2 * n * (q * (1 - q)) ^ 2 * θ) + Mq2 * θ / 3 := rfl
          _ ≤ 2 * n * q * (1 - q) * θ + (1 / 3) * (Mq2 * θ ^ 2) :=
              add_le_add hsqrt2 hθ_θ2
      calc |(∑ i : m, (A i k - q)) * (∑ l : m, (A l j - q)) -
              ∑ i : m, (A i k - q) * (A i j - q)|
          ≤ |(∑ i : m, (A i k - q)) * (∑ l : m, (A l j - q))| +
              |∑ i : m, (A i k - q) * (A i j - q)| := abs_sub _ _
        _ = |∑ i : m, (A i k - q)| * |∑ l : m, (A l j - q)| +
              |∑ i : m, (A i k - q) * (A i j - q)| := by rw [abs_mul]
        _ ≤ τ₁ ^ 2 + τ₂ := add_le_add hSkj h2kj
        _ ≤ (4 * n * q * (1 - q) * θ + (2 / 9) * (Mq2 * θ ^ 2)) +
              (2 * n * q * (1 - q) * θ + (1 / 3) * (Mq2 * θ ^ 2)) :=
              add_le_add hτ₁_sq hτ₂_le
        _ ≤ 6 * n * q * (1 - q) * θ + 6 * (Mq2 * θ ^ 2) := by linarith only [hMq2_nn]
  rw [Matrix.surrogateBernoulliGramError_apply, abs_div, abs_neg,
    show (Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1) * q * (1 - q) =
      n * (n - 1) * q * (1 - q) from rfl,
    abs_of_pos (show 0 < n * (n - 1) * q * (1 - q) by positivity), div_eq_mul_inv]
  calc |((∑ i : m, (A i k - q)) * (∑ l : m, (A l j - q)) -
          ∑ i : m, (A i k - q) * (A i j - q))| * (n * (n - 1) * q * (1 - q))⁻¹
      ≤ (6 * n * q * (1 - q) * θ + 6 * (Mq2 * θ ^ 2)) * (2 / (n ^ 2 * q * (1 - q))) :=
        mul_le_mul hnum_le hdenom_inv (inv_nonneg.mpr (by positivity)) (by positivity)
    _ = 12 * (θ / n + Mq2 * θ ^ 2 / (n ^ 2 * q * (1 - q))) := by
        field_simp [hn_pos.ne', hq0.ne', hq1'.ne']; ring

private lemma surrogateGramError_card_le {J : Type*} [Fintype J] [DecidableEq J] :
    let P_off := (Finset.univ : Finset (J × J)).filter fun p : J × J ↦ p.1 ≠ p.2
    (2 * Fintype.card J + P_off.card : ℝ) * 2 ≤ 4 * (Fintype.card J : ℝ) ^ 2 := by
  intro P_off
  have hP_le : P_off.card ≤ Fintype.card (J × J) := Finset.card_le_univ P_off
  rcases Nat.eq_zero_or_pos (Fintype.card J) with hJ0 | hJpos
  · have hp0 : P_off.card = 0 :=
      Nat.eq_zero_of_le_zero (hP_le.trans_eq (by rw [Fintype.card_prod, hJ0, zero_mul]))
    simp [hJ0, hp0]
  · have hJ1 : (1 : ℝ) ≤ Fintype.card J := Nat.one_le_cast.mpr hJpos
    have h2J : (Fintype.card J : ℝ) ≤ (Fintype.card J : ℝ) ^ 2 := by nlinarith
    have hinj : Finset.univ.image (fun k : J ↦ (k, k)) ⊆ P_offᶜ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
      simp [P_off]
    have hc1 : (Finset.univ.image (fun k : J ↦ (k, k))).card = Fintype.card J := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_univ]
    have hc2 := Finset.card_le_card hinj
    rw [hc1, Finset.card_compl, Fintype.card_prod] at hc2
    have hp_le_sq : P_off.card ≤ Fintype.card J * Fintype.card J :=
      Finset.card_le_univ _ |>.trans_eq (Fintype.card_prod _ _)
    have hc_nat : P_off.card + Fintype.card J ≤ Fintype.card J ^ 2 := by rw [sq]; omega
    have hdiag : (P_off.card : ℝ) + Fintype.card J ≤ (Fintype.card J : ℝ) ^ 2 := by
      exact_mod_cast hc_nat
    nlinarith

/-- **Uniform entrywise concentration for the surrogate Bernoulli cross-Gram residual**:
if $n = |m| \ge 2$, $\theta > 1$, $0 < q < 1$, and $A_{i,j} \stackrel{\mathrm{i.i.d.}}{\sim}
\mathrm{Ber}(q)$, then with failure probability at most $4 |J|^2 e^{-\theta}$, every entry
`surrogateBernoulliGramError A q k j` is bounded in magnitude by
$$12 \left(\frac{\theta}{n} + \frac{\max(q^2, (1-q)^2)}{n^2 q (1 - q)} \theta^2\right).$$ -/
theorem bernoulli_surrogateGramError_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) (hm : 2 ≤ Fintype.card m) {θ : ℝ} (hθ : 1 < θ)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) :
    μ.real {ω | ∃ k j : J,
        12 * (θ / (Fintype.card m : ℝ) +
          max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))) <
          |Matrix.surrogateBernoulliGramError (Matrix.of fun i l ↦ A i l ω) q k j|} ≤
      4 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) := by
  classical
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let n : ℝ := (Fintype.card m : ℝ)
  let Mq : ℝ := max (q : ℝ) (1 - (q : ℝ))
  let Mq2 : ℝ := max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2)
  have hrow_indep : iIndepFun (fun i ω j ↦ A i j ω) μ :=
    iIndepFun_row_of_entrywise hA_indep fun i j ↦ (hA_law i j).aemeasurable
  let τ₁ : ℝ := Real.sqrt (2 * n * (q : ℝ) * (1 - (q : ℝ)) * θ) + Mq * θ / 3
  let τ₂ : ℝ := Real.sqrt (2 * n * ((q : ℝ) * (1 - (q : ℝ))) ^ 2 * θ) + Mq2 * θ / 3
  let τ₃ : ℝ := Real.sqrt (2 * n * (q : ℝ) * (1 - (q : ℝ)) * Mq2 * θ) + Mq2 * θ / 3
  let E₁ : J → Set Ω := fun k ↦ {ω | τ₁ < |∑ i : m, (A i k ω - (q : ℝ))|}
  let E₃ : J → Set Ω := fun k ↦
    {ω | τ₃ < |∑ i : m, ((A i k ω - (q : ℝ)) ^ 2 - (q : ℝ) * (1 - (q : ℝ)))|}
  let P_off : Finset (J × J) := Finset.univ.filter fun p : J × J ↦ p.1 ≠ p.2
  let E₂ : J × J → Set Ω := fun p ↦
    {ω | τ₂ < |∑ i : m, (A i p.1 ω - (q : ℝ)) * (A i p.2 ω - (q : ℝ))|}
  let B : ℝ := 12 * (θ / n + Mq2 * θ ^ 2 / (n ^ 2 * (q : ℝ) * (1 - (q : ℝ))))
  let Target : Set Ω := {ω | ∃ k j : J,
    B < |Matrix.surrogateBernoulliGramError (Matrix.of fun i l ↦ A i l ω) q k j|}
  have hsub : Target ⊆ (⋃ k : J, E₁ k) ∪ (⋃ k : J, E₃ k) ∪ (⋃ p ∈ P_off, E₂ p) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, E₁, E₃, E₂, P_off,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, not_lt] at hnot
    rcases hnot with ⟨⟨h1, h3⟩, h2⟩
    rcases hω with ⟨k, j, hlt⟩
    have hM := surrogateGramError_abs_le_of_sum_bounds (Matrix.of fun i l ↦ A i l ω)
      hq0 hq1 hm hθ k j h1 (h3 k) fun hne ↦ h2 (k, j) hne
    exact hlt.not_ge hM
  have hθ0 : 0 ≤ θ := zero_le_one.trans hθ.le
  have hE1 : ∀ k : J, μ.real (E₁ k) ≤ 2 * Real.exp (-θ) := fun k ↦
    measureReal_abs_sum_sub_bernoulli_gt_le (iIndepFun_col_of_entrywise hA_indep k)
      (fun i ↦ hA_law i k) hθ0
  have hE3 : ∀ k : J, μ.real (E₃ k) ≤ 2 * Real.exp (-θ) := fun k ↦
    two_sided_sq_sub_var_bernoulli_tail (iIndepFun_col_of_entrywise hA_indep k)
      (fun i ↦ hA_law i k) hθ0
  have hE2 : ∀ p ∈ P_off, μ.real (E₂ p) ≤ 2 * Real.exp (-θ) := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hpair_indep : iIndepFun (fun i ω ↦ (A i p.1 ω, A i p.2 ω)) μ :=
      hrow_indep.comp (fun _ v ↦ (v p.1, v p.2))
        (fun _ ↦ (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))
    have hXY : ∀ i : m, A i p.1 ⟂ᵢ[μ] A i p.2 := fun i ↦
      hA_indep.indepFun (i := (i, p.1)) (j := (i, p.2))
        (by intro heq; exact hne (Prod.mk.inj heq).2)
    exact two_sided_prod_sub_bernoulli_tail hpair_indep hXY
      (fun i ↦ hA_law i p.1) (fun i ↦ hA_law i p.2) hθ0
  have hunion : μ.real Target ≤
      ∑ k : J, μ.real (E₁ k) + ∑ k : J, μ.real (E₃ k) + ∑ p ∈ P_off, μ.real (E₂ p) := by
    refine (measureReal_mono hsub).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add ?_ (measureReal_biUnion_finset_le _ _))
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · simpa using measureReal_biUnion_finset_le (Finset.univ : Finset J) E₁
    · simpa using measureReal_biUnion_finset_le (Finset.univ : Finset J) E₃
  have hsum_le :
      ∑ k : J, μ.real (E₁ k) + ∑ k : J, μ.real (E₃ k) + ∑ p ∈ P_off, μ.real (E₂ p) ≤
        ((2 * Fintype.card J + P_off.card : ℕ) : ℝ) * (2 * Real.exp (-θ)) := by
    have hs1 : ∑ k : J, μ.real (E₁ k) ≤ (Fintype.card J : ℝ) * (2 * Real.exp (-θ)) :=
      (Finset.sum_le_sum fun k _ ↦ hE1 k).trans (by simp)
    have hs3 : ∑ k : J, μ.real (E₃ k) ≤ (Fintype.card J : ℝ) * (2 * Real.exp (-θ)) :=
      (Finset.sum_le_sum fun k _ ↦ hE3 k).trans (by simp)
    have hs2 : ∑ p ∈ P_off, μ.real (E₂ p) ≤ (P_off.card : ℝ) * (2 * Real.exp (-θ)) :=
      (Finset.sum_le_sum hE2).trans (by simp)
    push_cast; linarith
  refine hunion.trans (hsum_le.trans ?_)
  calc ((2 * Fintype.card J + P_off.card : ℕ) : ℝ) * (2 * Real.exp (-θ))
      = ((2 * Fintype.card J + P_off.card : ℝ) * 2) * Real.exp (-θ) := by push_cast; ring
    _ ≤ (4 * (Fintype.card J : ℝ) ^ 2) * Real.exp (-θ) :=
        mul_le_mul_of_nonneg_right surrogateGramError_card_le (Real.exp_nonneg _)
    _ = 4 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) := by ring

/-- Specialization of `bernoulli_surrogateGramError_tail` with explicit constant `c₂ = 126`. -/
theorem bernoulli_surrogateGramError_tail_const {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) (hm : 2 ≤ Fintype.card m) {θ : ℝ} (hθ : 1 < θ)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) :
    μ.real {ω | ∃ k j : J,
        126 * (θ / (Fintype.card m : ℝ) +
          max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))) <
          |Matrix.surrogateBernoulliGramError (Matrix.of fun i l ↦ A i l ω) q k j|} ≤
      4 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) := by
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  have h12_126 : (12 : ℝ) ≤ 126 := by norm_num
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  refine (measureReal_mono ?_).trans (bernoulli_surrogateGramError_tail hq0 hq1 hm hθ
    hA_indep hA_law)
  rintro ω ⟨k, j, hlt⟩
  refine ⟨k, j, lt_of_le_of_lt ?_ hlt⟩
  exact mul_le_mul_of_nonneg_right h12_126 (by positivity)

end CrossGramConcentration

end ProbabilityTheory

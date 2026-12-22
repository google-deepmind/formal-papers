/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching
public import PaperLib.Probability.Concentration.HansonWright.ComplexHutchinson
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Pairwise-Symmetric Coordinate Selection and Randomized Sketching Matrix Moments

Measure-theoretic moment identities for random coordinate-selection projectors
`Matrix.rowBlockProj V (T ω)` and fourth-moment outer-product sandwiches of isotropic Rademacher
and multivariate Gaussian probing vectors:

1. **Pairwise-symmetric random subsets (`ProbabilityTheory.IsPairwiseSymmSubset`)**:
   measurability and pairwise symmetry `μ.real {ω | i ∈ T ω} = p₁` and
   `μ.real {ω | i ∈ T ω ∧ j ∈ T ω} = p₂` (`i ≠ j`), probability simplex inequalities
   `0 ≤ p₂ ≤ p₁ ≤ 1`, indicator integration formulas, pushforward/precomposition stability, and
   exact cardinality-to-marginal ratio identities.
2. **Canonical subset ensembles (`V → Bool`, `ProbabilityTheory.boolSubset`)**:
   uniform fixed-cardinality `t`-subset law `ProbabilityTheory.uniformBoolSubsetMeasure` with
   `p₁ = t / |V|` and `p₂ = t * (t - 1) / (|V| * (|V| - 1))`, and independent Bernoulli coordinate
   mask `ProbabilityTheory.bernoulliSubsetMeasure` with `p₁ = p` and `p₂ = p ^ 2`.
3. **Row-selection matrix moments (`Matrix`)**:
   first moment `matrixExpectation μ (fun ω ↦ rowBlockProj V (T ω)) = p₁ • 1`,
   two-sided row-block sandwich
   `matrixExpectation μ (fun ω ↦ rowBlockProj V (T ω) * Z * rowBlockProj V (T ω)) =`
   `p₂ • Z + (p₁ - p₂) • diagonal Z.diag`,
   and diagonal-projected Hadamard moment
   `matrixExpectation μ (fun ω ↦ rowBlockProj V (T ω) * U *`
   `diagonal (Vmat * rowBlockProj V (T ω) * W).diag) =`
   `p₂ • (U * diagonal (Vmat * W).diag) + (p₁ - p₂) • (U ⊙ Vmatᵀ ⊙ W)`.
4. **Fourth-moment outer-product sandwiches (`Matrix`)**:
   Rademacher fourth-moment matrix identity
   `E[(x xᵀ) * Z * (x xᵀ)] = Z + Zᵀ + Z.trace • 1 - 2 • diagonal Z.diag` and the
   covariance-weighted multivariate Gaussian identity
   `E[(y yᵀ) * Z * (y yᵀ)] = Λ * (Z + Zᵀ) * Λ + (Z * Λ).trace • Λ` for `y ~ N(0, Λ)`,
   together with concrete `[Nontrivial]` `Fin 2` positive and sharpness witnesses.

## Main declarations

- `ProbabilityTheory.IsPairwiseSymmSubset`, `ProbabilityTheory.isPairwiseSymmSubset_def`,
  `ProbabilityTheory.isPairwiseSymmSubset_iff`,
  `ProbabilityTheory.IsPairwiseSymmSubset.nonneg_single`,
  `ProbabilityTheory.IsPairwiseSymmSubset.single_le_one`,
  `ProbabilityTheory.IsPairwiseSymmSubset.nonneg_pair`,
  `ProbabilityTheory.IsPairwiseSymmSubset.pair_le_single`,
  `ProbabilityTheory.IsPairwiseSymmSubset.measurable`,
  `ProbabilityTheory.IsPairwiseSymmSubset.measurable_indicator`,
  `ProbabilityTheory.IsPairwiseSymmSubset.integrable_indicator`,
  `ProbabilityTheory.IsPairwiseSymmSubset.integral_indicator`,
  `ProbabilityTheory.IsPairwiseSymmSubset.integral_indicator_mul_of_ne`,
  `ProbabilityTheory.IsPairwiseSymmSubset.integral_indicator_mul`,
  `ProbabilityTheory.IsPairwiseSymmSubset.integral_card`,
  `ProbabilityTheory.IsPairwiseSymmSubset.single_eq_card_div`,
  `ProbabilityTheory.IsPairwiseSymmSubset.comp`.
- `ProbabilityTheory.boolSubset`, `ProbabilityTheory.boolSubset_def`,
  `ProbabilityTheory.mem_boolSubset_iff`, `ProbabilityTheory.uniformBoolSubsetPMF`,
  `ProbabilityTheory.uniformBoolSubsetPMF_def`, `ProbabilityTheory.uniformBoolSubsetPMF_apply`,
  `ProbabilityTheory.uniformBoolSubsetMeasure`, `ProbabilityTheory.uniformBoolSubsetMeasure_def`,
  `ProbabilityTheory.ae_card_boolSubset_uniformBoolSubsetMeasure`,
  `ProbabilityTheory.isPairwiseSymmSubset_uniformBoolSubsetMeasure`,
  `ProbabilityTheory.bernoulliSubsetMeasure`, `ProbabilityTheory.bernoulliSubsetMeasure_def`,
  `ProbabilityTheory.isPairwiseSymmSubset_bernoulliSubsetMeasure`.
- `ProbabilityTheory.IsPairwiseSymmSubset.measurable_rowBlockProj`,
  `Matrix.matrixExpectation_rowBlockProj`,
  `Matrix.matrixExpectation_rowBlockProj_mul`,
  `Matrix.matrixExpectation_rowBlockProj_mul_diagonal_apply`,
  `Matrix.matrixExpectation_rowBlockProj_mul_diagonal`.
- `Matrix.matrixExpectation_rademacher_outer_sandwich`,
  `Matrix.matrixExpectation_gaussian_outer_sandwich`,
  `Matrix.matrixExpectation_stdGaussian_outer_sandwich`.
- `Matrix.exists_sketchMoments_fin_two_witness`,
  `Matrix.exists_not_isPairwiseSymmSubset_and_gaussian_cov_trace_witness_fin_two`.

## References

* Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki, et al.,
  *Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector
  Products*, arXiv:2606.22629 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal unitInterval

/-! ### 1. Pairwise-symmetric random subsets and canonical laws -/

namespace ProbabilityTheory

section PairwiseSymmSubset

/-- A random subset `T : Ω → Finset V` on `(Ω, μ)` is pairwise symmetric with single-coordinate
probability `p₁` and distinct-pair probability `p₂` if each membership event `{ω | i ∈ T ω}` is
measurable with `μ.real {ω | i ∈ T ω} = p₁` and `μ.real {ω | i ∈ T ω ∧ j ∈ T ω} = p₂` for `i ≠ j`.
-/
structure IsPairwiseSymmSubset {Ω V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → Finset V) (p₁ p₂ : ℝ) : Prop where
  /-- Measurability of each single-coordinate inclusion event `{ω | i ∈ T ω}`. -/
  measurable_mem : ∀ i : V, MeasurableSet {ω | i ∈ T ω}
  /-- Constant first-order marginal inclusion probability `p₁` at every coordinate `i : V`. -/
  prob_mem : ∀ i : V, μ.real {ω | i ∈ T ω} = p₁
  /-- Constant second-order joint inclusion probability `p₂` at every distinct pair `i ≠ j`. -/
  prob_pair_mem : ∀ {i j : V}, i ≠ j → μ.real {ω | i ∈ T ω ∧ j ∈ T ω} = p₂

/-- Definitional expansion of `ProbabilityTheory.IsPairwiseSymmSubset`. -/
theorem isPairwiseSymmSubset_def {Ω V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → Finset V) (p₁ p₂ : ℝ) :
    IsPairwiseSymmSubset μ T p₁ p₂ ↔
      (∀ i : V, MeasurableSet {ω | i ∈ T ω}) ∧
        (∀ i : V, μ.real {ω | i ∈ T ω} = p₁) ∧
        (∀ {i j : V}, i ≠ j → μ.real {ω | i ∈ T ω ∧ j ∈ T ω} = p₂) :=
  ⟨fun h ↦ ⟨h.measurable_mem, h.prob_mem, h.prob_pair_mem⟩,
   fun ⟨hm, h1, h2⟩ ↦ ⟨hm, h1, h2⟩⟩

/-- Field-level `iff` characterization of `ProbabilityTheory.IsPairwiseSymmSubset`. -/
@[simp]
theorem isPairwiseSymmSubset_iff {Ω V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → Finset V) (p₁ p₂ : ℝ) :
    IsPairwiseSymmSubset μ T p₁ p₂ ↔
      (∀ i : V, MeasurableSet {ω | i ∈ T ω}) ∧
        (∀ i : V, μ.real {ω | i ∈ T ω} = p₁) ∧
        (∀ {i j : V}, i ≠ j → μ.real {ω | i ∈ T ω ∧ j ∈ T ω} = p₂) :=
  isPairwiseSymmSubset_def μ T p₁ p₂

namespace IsPairwiseSymmSubset

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Finset V} {p₁ p₂ : ℝ}

/-- The single-coordinate inclusion probability `p₁` is nonnegative when `V` is nonempty. -/
theorem nonneg_single [Nonempty V] (hT : IsPairwiseSymmSubset μ T p₁ p₂) : 0 ≤ p₁ := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rw [← hT.prob_mem i₀]
  exact measureReal_nonneg

/-- On a probability space with nonempty `V`, `p₁ ≤ 1`. -/
theorem single_le_one [Nonempty V] [IsProbabilityMeasure μ]
    (hT : IsPairwiseSymmSubset μ T p₁ p₂) : p₁ ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rw [← hT.prob_mem i₀]
  exact measureReal_le_one

/-- Whenever `V` has two distinct elements, `0 ≤ p₂`. -/
theorem nonneg_pair {i j : V} (hij : i ≠ j) (hT : IsPairwiseSymmSubset μ T p₁ p₂) : 0 ≤ p₂ := by
  rw [← hT.prob_pair_mem hij]
  exact measureReal_nonneg

/-- On a finite-measure space, whenever `V` has two distinct elements, `p₂ ≤ p₁`. -/
theorem pair_le_single [IsFiniteMeasure μ] {i j : V} (hij : i ≠ j)
    (hT : IsPairwiseSymmSubset μ T p₁ p₂) : p₂ ≤ p₁ := by
  rw [← hT.prob_pair_mem hij, ← hT.prob_mem i]
  exact measureReal_mono fun _ hω ↦ hω.1

/-- Every `IsPairwiseSymmSubset` random subset `T : Ω → Finset V` is measurable. -/
theorem measurable (hT : IsPairwiseSymmSubset μ T p₁ p₂) : Measurable T :=
  measurable_finset_iff.mpr fun i ↦ measurableSet_setOfPred.1 (hT.measurable_mem i)

/-- The coordinate membership indicator `{ω | i ∈ T ω}.indicator (fun _ ↦ (1 : ℝ))` is measurable.
-/
theorem measurable_indicator (hT : IsPairwiseSymmSubset μ T p₁ p₂) (i : V) :
    Measurable ({ω | i ∈ T ω}.indicator fun _ ↦ (1 : ℝ)) :=
  measurable_const.indicator (hT.measurable_mem i)

/-- The random row-selection projector `ω ↦ Matrix.rowBlockProj V (T ω)` is measurable into
`Matrix V V ℝ`. -/
theorem measurable_rowBlockProj [DecidableEq V] (hT : IsPairwiseSymmSubset μ T p₁ p₂) :
    Measurable (fun ω ↦ Matrix.rowBlockProj V (T ω)) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have heq : (fun ω ↦ Matrix.rowBlockProj V (T ω) i i) =
        {ω | i ∈ T ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω; simp [Matrix.rowBlockProj_apply, Set.indicator_apply]
    rw [heq]
    exact hT.measurable_indicator i
  · simp [Matrix.rowBlockProj_apply, hij]

/-- On a finite-measure space, `{ω | i ∈ T ω}.indicator (fun _ ↦ (1 : ℝ))` is integrable. -/
theorem integrable_indicator [IsFiniteMeasure μ] (hT : IsPairwiseSymmSubset μ T p₁ p₂) (i : V) :
    Integrable ({ω | i ∈ T ω}.indicator fun _ ↦ (1 : ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator (hT.measurable_mem i)

/-- Expectation of the single-coordinate membership indicator equals `p₁`. -/
theorem integral_indicator (hT : IsPairwiseSymmSubset μ T p₁ p₂) (i : V) :
    ∫ ω, {ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = p₁ := by
  rw [integral_indicator_const (1 : ℝ) (hT.measurable_mem i), smul_eq_mul, mul_one, hT.prob_mem i]

/-- Expectation of the product of two distinct coordinate membership indicators equals `p₂`. -/
theorem integral_indicator_mul_of_ne (hT : IsPairwiseSymmSubset μ T p₁ p₂) {i j : V}
    (hij : i ≠ j) :
    ∫ ω, {ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
        {ω' | j ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = p₂ := by
  have hmul :
      (fun ω ↦ {ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
        {ω' | j ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        {ω | i ∈ T ω ∧ j ∈ T ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    classical
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  have hm : MeasurableSet {ω | i ∈ T ω ∧ j ∈ T ω} :=
    (hT.measurable_mem i).inter (hT.measurable_mem j)
  rw [hmul, integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one, hT.prob_pair_mem hij]

/-- Expectation of the product of two coordinate membership indicators equals `p₁` when `i = j`
and `p₂` when `i ≠ j`. -/
theorem integral_indicator_mul [DecidableEq V] (hT : IsPairwiseSymmSubset μ T p₁ p₂) (i j : V) :
    ∫ ω, {ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
        {ω' | j ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
      if i = j then p₁ else p₂ := by
  by_cases hij : i = j
  · subst hij
    have hsq :
        (fun ω ↦ {ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
          {ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
          {ω | i ∈ T ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω
      classical
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> ring
    rw [hsq, hT.integral_indicator i]
    simp
  · rw [hT.integral_indicator_mul_of_ne hij]
    simp [hij]

/-- Expected cardinality of `T ω` over a finite `V` equals `|V| * p₁`. -/
theorem integral_card [Fintype V] [IsFiniteMeasure μ]
    (hT : IsPairwiseSymmSubset μ T p₁ p₂) :
    ∫ ω, ((T ω).card : ℝ) ∂μ = (Fintype.card V : ℝ) * p₁ := by
  have hcard (ω : Ω) :
      ((T ω).card : ℝ) = ∑ i : V, {ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    classical
    simp [Set.indicator_apply]
  simp_rw [hcard]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hT.integrable_indicator i]
  simp_rw [hT.integral_indicator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If `T ω` has constant cardinality `t` almost surely under a probability measure, then
`p₁ = (t : ℝ) / Fintype.card V`. -/
theorem single_eq_card_div [Fintype V] [Nonempty V] [IsProbabilityMeasure μ]
    (hT : IsPairwiseSymmSubset μ T p₁ p₂) {t : ℕ} (hcard : ∀ᵐ ω ∂μ, (T ω).card = t) :
    p₁ = (t : ℝ) / Fintype.card V := by
  have h1 : ∫ ω, ((T ω).card : ℝ) ∂μ = t := by
    calc
      ∫ ω, ((T ω).card : ℝ) ∂μ = ∫ _ : Ω, (t : ℝ) ∂μ :=
        integral_congr_ae (hcard.mono fun ω hω ↦ by simp [hω])
      _ = t := by simp
  rw [hT.integral_card] at h1
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact eq_div_of_mul_eq hV (by linarith)

/-- `IsPairwiseSymmSubset` pulls back along measurable maps preserving the measure (`μ'.map f = μ`).
-/
theorem comp {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} {f : Ω' → Ω}
    (hT : IsPairwiseSymmSubset μ T p₁ p₂) (hf : Measurable f) (hmap : μ'.map f = μ) :
    IsPairwiseSymmSubset μ' (fun ω' ↦ T (f ω')) p₁ p₂ := by
  refine ⟨fun i ↦ hf (hT.measurable_mem i), fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
  · have hmeas : MeasurableSet {ω | i ∈ T ω} := hT.measurable_mem i
    rw [show {ω' | i ∈ T (f ω')} = f ⁻¹' {ω | i ∈ T ω} from rfl,
      ← map_measureReal_apply hf hmeas, hmap, hT.prob_mem i]
  · have hmeas : MeasurableSet {ω | i ∈ T ω ∧ j ∈ T ω} :=
      (hT.measurable_mem i).inter (hT.measurable_mem j)
    rw [show {ω' | i ∈ T (f ω') ∧ j ∈ T (f ω')} = f ⁻¹' {ω | i ∈ T ω ∧ j ∈ T ω} from rfl,
      ← map_measureReal_apply hf hmeas, hmap, hT.prob_pair_mem hij]

end IsPairwiseSymmSubset

section CanonicalSubsetEnsembles

/-- Characteristic subset `Finset V` encoded by a Boolean indicator vector `x : V → Bool`. -/
def boolSubset {V : Type*} [Fintype V] (x : V → Bool) : Finset V :=
  Finset.univ.filter fun i ↦ x i = true

/-- Definitional expansion of `ProbabilityTheory.boolSubset`. -/
theorem boolSubset_def {V : Type*} [Fintype V] (x : V → Bool) :
    boolSubset x = Finset.univ.filter fun i ↦ x i = true := by rfl

/-- Membership characterization for `ProbabilityTheory.boolSubset`. -/
@[simp, grind =]
theorem mem_boolSubset_iff {V : Type*} [Fintype V] (x : V → Bool) (i : V) :
    i ∈ boolSubset x ↔ x i = true := by
  simp [boolSubset_def]

private def boolSubsetEquiv (V : Type*) [Fintype V] [DecidableEq V] : (V → Bool) ≃ Finset V where
  toFun := boolSubset
  invFun s i := decide (i ∈ s)
  left_inv x := funext fun i ↦ by simp
  right_inv s := by ext i; simp

private lemma sum_uniformBoolSubsetPMF_aux (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (ht : t ≤ Fintype.card V) :
    ∑ x : V → Bool, (if (boolSubset x).card = t then ((Fintype.card V).choose t : ℝ≥0∞)⁻¹ else 0) =
      1 := by
  rw [Fintype.sum_equiv (boolSubsetEquiv V)
    (fun x ↦ if (boolSubset x).card = t then ((Fintype.card V).choose t : ℝ≥0∞)⁻¹ else 0)
    (fun s : Finset V ↦ if s.card = t then ((Fintype.card V).choose t : ℝ≥0∞)⁻¹ else 0)
    fun _ ↦ rfl]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hflt : (Finset.univ : Finset (Finset V)).filter (fun s ↦ s.card = t) =
      (Finset.univ : Finset V).powersetCard t := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hflt, Finset.card_powersetCard, Finset.card_univ]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne')
    (ENNReal.natCast_ne_top _)

/-- Uniform `PMF` on `V → Bool` supported on subsets `boolSubset x` of exact cardinality `t`. -/
noncomputable def uniformBoolSubsetPMF (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (ht : t ≤ Fintype.card V) : PMF (V → Bool) :=
  PMF.ofFintype
    (fun x : V → Bool ↦
      if (boolSubset x).card = t then ((Fintype.card V).choose t : ℝ≥0∞)⁻¹ else 0)
    (by exact sum_uniformBoolSubsetPMF_aux V t ht)

/-- Definitional expansion of `ProbabilityTheory.uniformBoolSubsetPMF`. -/
theorem uniformBoolSubsetPMF_def (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (ht : t ≤ Fintype.card V) :
    uniformBoolSubsetPMF V t ht = PMF.ofFintype
      (fun x : V → Bool ↦
        if (boolSubset x).card = t then ((Fintype.card V).choose t : ℝ≥0∞)⁻¹ else 0)
      (by exact sum_uniformBoolSubsetPMF_aux V t ht) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.uniformBoolSubsetPMF`. -/
@[simp, grind =]
theorem uniformBoolSubsetPMF_apply (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (ht : t ≤ Fintype.card V) (x : V → Bool) :
    uniformBoolSubsetPMF V t ht x =
      if (boolSubset x).card = t then ((Fintype.card V).choose t : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformBoolSubsetPMF_def, PMF.ofFintype_apply]

/-- Canonical probability measure on `V → Bool` induced by
`ProbabilityTheory.uniformBoolSubsetPMF`. -/
noncomputable def uniformBoolSubsetMeasure (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (ht : t ≤ Fintype.card V) : Measure (V → Bool) :=
  (uniformBoolSubsetPMF V t ht).toMeasure

/-- Definitional expansion of `ProbabilityTheory.uniformBoolSubsetMeasure`. -/
theorem uniformBoolSubsetMeasure_def (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (ht : t ≤ Fintype.card V) :
    uniformBoolSubsetMeasure V t ht = (uniformBoolSubsetPMF V t ht).toMeasure := by rfl

/-- `ProbabilityTheory.uniformBoolSubsetMeasure` is a probability measure. -/
instance isProbabilityMeasure_uniformBoolSubsetMeasure (V : Type*) [Fintype V] [DecidableEq V]
    (t : ℕ) (ht : t ≤ Fintype.card V) :
    IsProbabilityMeasure (uniformBoolSubsetMeasure V t ht) := by
  rw [uniformBoolSubsetMeasure_def]; infer_instance

private lemma card_powersetCard_mem (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ) (ht1 : 1 ≤ t)
    (i : V) :
    (((Finset.univ : Finset V).powersetCard t).filter fun s ↦ i ∈ s).card =
      (Fintype.card V - 1).choose (t - 1) := by
  have hbij : (((Finset.univ : Finset V).powersetCard t).filter fun s ↦ i ∈ s).card =
      (((Finset.univ : Finset V).erase i).powersetCard (t - 1)).card := by
    refine Finset.card_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.erase_subset_erase i hs.1.1, by rw [Finset.card_erase_of_mem hs.2, hs.1.2]⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_filter] at hs₁ hs₂
      rw [← Finset.insert_erase hs₁.2, heq, Finset.insert_erase hs₂.2]
    · intro u hu
      rw [Finset.mem_powersetCard] at hu
      have hni : i ∉ u := fun hi ↦ (Finset.mem_erase.mp (hu.1 hi)).1 rfl
      refine ⟨insert i u, ?_, Finset.erase_insert hni⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem hni, hu.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

private lemma card_powersetCard_pair_mem (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (ht2 : 2 ≤ t) {i j : V} (hij : i ≠ j) :
    (((Finset.univ : Finset V).powersetCard t).filter fun s ↦ i ∈ s ∧ j ∈ s).card =
      (Fintype.card V - 2).choose (t - 2) := by
  have hbij : (((Finset.univ : Finset V).powersetCard t).filter fun s ↦ i ∈ s ∧ j ∈ s).card =
      ((((Finset.univ : Finset V).erase i).erase j).powersetCard (t - 2)).card := by
    refine Finset.card_bij (fun s _ ↦ (s.erase i).erase j) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
      have hsub : (s.erase i).erase j ⊆ (Finset.univ.erase i).erase j :=
        Finset.erase_subset_erase j (Finset.erase_subset_erase i hs.1.1)
      have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hs.2.2⟩
      exact ⟨hsub, by
        rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hs.2.1, hs.1.2]; omega⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_filter] at hs₁ hs₂
      have hj₁ : j ∈ s₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hs₁.2.2⟩
      have hj₂ : j ∈ s₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hs₂.2.2⟩
      have her := (Finset.insert_erase hj₁).symm.trans (by rw [heq, Finset.insert_erase hj₂])
      rw [← Finset.insert_erase hs₁.2.1, her, Finset.insert_erase hs₂.2.1]
    · intro u hu
      rw [Finset.mem_powersetCard] at hu
      have hnj : j ∉ u := fun hj ↦ (Finset.mem_erase.mp (hu.1 hj)).1 rfl
      have hni : i ∉ u := fun hi ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hu.1 hi))).1 rfl
      refine ⟨insert i (insert j u), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert_self, Finset.mem_insert, hij.symm, false_or, and_self, and_true]
        rw [Finset.card_insert_of_notMem (by simp [hij, hni]),
          Finset.card_insert_of_notMem hnj, hu.2]; omega
      · rw [Finset.erase_insert (by simp [hij, hni]), Finset.erase_insert hnj]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.sub_sub]

/-- Under `ProbabilityTheory.uniformBoolSubsetMeasure V t ht`, `boolSubset x` almost surely has
cardinality `t`. -/
theorem ae_card_boolSubset_uniformBoolSubsetMeasure (V : Type*) [Fintype V] [DecidableEq V]
    (t : ℕ) (ht : t ≤ Fintype.card V) :
    ∀ᵐ x ∂uniformBoolSubsetMeasure V t ht, (boolSubset x).card = t := by
  rw [ae_iff, uniformBoolSubsetMeasure_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    MeasurableSet.of_discrete, PMF.toOuterMeasure_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Set.indicator_apply]
  split_ifs with hx
  · have hne : (boolSubset x).card ≠ t := by simpa using hx
    simp [uniformBoolSubsetPMF_apply, hne]
  · rfl

/-- `ProbabilityTheory.uniformBoolSubsetMeasure V t ht` satisfies `IsPairwiseSymmSubset` with
`p₁ = t / |V|` and `p₂ = t * (t - 1) / (|V| * (|V| - 1))`. -/
theorem isPairwiseSymmSubset_uniformBoolSubsetMeasure (V : Type*) [Fintype V] [DecidableEq V]
    (t : ℕ) (ht : t ≤ Fintype.card V) :
    IsPairwiseSymmSubset (uniformBoolSubsetMeasure V t ht) boolSubset
      ((t : ℝ) / Fintype.card V)
      ((t : ℝ) * ((t : ℝ) - 1) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) := by
  have hNch_ne : ((Fintype.card V).choose t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
  have toReal_set (s : Set (V → Bool)) (hs : MeasurableSet s) :
      (uniformBoolSubsetMeasure V t ht).real s =
        ∑ x : V → Bool, by
          classical
          exact if x ∈ s ∧ (boolSubset x).card = t then
            ((Fintype.card V).choose t : ℝ)⁻¹ else 0 := by
    classical
    rw [measureReal_def, uniformBoolSubsetMeasure_def,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs, PMF.toOuterMeasure_apply, tsum_fintype]
    simp_rw [Set.indicator_apply, uniformBoolSubsetPMF_apply]
    rw [ENNReal.toReal_sum fun x _ ↦ by
      split_ifs <;> simp [(Nat.choose_pos ht).ne']]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxs : x ∈ s <;> by_cases hxc : (boolSubset x).card = t <;>
      simp [hxs, hxc, ENNReal.toReal_inv]
  refine ⟨fun _ ↦ MeasurableSet.of_discrete, fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
  · have hV : (Fintype.card V : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    rw [toReal_set _ MeasurableSet.of_discrete,
      Fintype.sum_equiv (boolSubsetEquiv V) _
        (fun s : Finset V ↦
          if i ∈ s ∧ s.card = t then ((Fintype.card V).choose t : ℝ)⁻¹ else 0)
        (fun x ↦ by simp [boolSubsetEquiv])]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : ((Finset.univ : Finset (Finset V)).filter fun s ↦ i ∈ s ∧ s.card = t) =
        ((Finset.univ : Finset V).powersetCard t).filter fun s ↦ i ∈ s := by
      ext s; simp [Finset.mem_powersetCard, and_comm]
    rw [hflt]
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · have hemp : (((Finset.univ : Finset V).powersetCard 0).filter fun s ↦ i ∈ s) = ∅ := by
        ext s
        simp only [Finset.powersetCard_zero, Finset.mem_filter, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        simp
      rw [hemp]
      simp
    · rw [card_powersetCard_mem V t ht1 i]
      have hbinom : (Fintype.card V : ℝ) * ((Fintype.card V - 1).choose (t - 1) : ℝ) =
          ((Fintype.card V).choose t : ℝ) * (t : ℝ) := by
        have hV1 : Fintype.card V - 1 + 1 = Fintype.card V := by omega
        have ht1' : t - 1 + 1 = t := by omega
        exact_mod_cast (by
          simpa [hV1, ht1'] using Nat.add_one_mul_choose_eq (Fintype.card V - 1) (t - 1))
      field_simp; linarith
  · have h2le : 2 ≤ Fintype.card V :=
      Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hV1 : ((Fintype.card V : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h2le
      linarith
    rw [toReal_set _ MeasurableSet.of_discrete,
      Fintype.sum_equiv (boolSubsetEquiv V) _
        (fun s : Finset V ↦
          if (i ∈ s ∧ j ∈ s) ∧ s.card = t then ((Fintype.card V).choose t : ℝ)⁻¹ else 0)
        (fun x ↦ by simp [boolSubsetEquiv])]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt :
        ((Finset.univ : Finset (Finset V)).filter fun s ↦ (i ∈ s ∧ j ∈ s) ∧ s.card = t) =
          ((Finset.univ : Finset V).powersetCard t).filter fun s ↦ i ∈ s ∧ j ∈ s := by
      ext s; simp [Finset.mem_powersetCard, and_comm]
    rw [hflt]
    rcases Nat.lt_or_ge t 2 with htlt | ht2
    · have hemp :
          (((Finset.univ : Finset V).powersetCard t).filter fun s ↦ i ∈ s ∧ j ∈ s) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
          iff_false, not_and]
        intro hs hi hj
        have h2s : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
      have ht_cases : t = 0 ∨ t = 1 := by omega
      rcases ht_cases with rfl | rfl <;> simp
    · rw [card_powersetCard_pair_mem V t ht2 hij]
      have h1 : (Fintype.card V - 1) * (Fintype.card V - 2).choose (t - 2) =
          (Fintype.card V - 1).choose (t - 1) * (t - 1) := by
        have hV1' : Fintype.card V - 2 + 1 = Fintype.card V - 1 := by omega
        have ht1' : t - 2 + 1 = t - 1 := by omega
        simpa [hV1', ht1'] using Nat.add_one_mul_choose_eq (Fintype.card V - 2) (t - 2)
      have h2 : Fintype.card V * (Fintype.card V - 1).choose (t - 1) =
          (Fintype.card V).choose t * t := by
        have hV1' : Fintype.card V - 1 + 1 = Fintype.card V := by omega
        have ht1' : t - 1 + 1 = t := by omega
        simpa [hV1', ht1'] using Nat.add_one_mul_choose_eq (Fintype.card V - 1) (t - 1)
      have hbinom : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
          ((Fintype.card V - 2).choose (t - 2) : ℝ) =
          ((Fintype.card V).choose t : ℝ) * (t : ℝ) * ((t : ℝ) - 1) := by
        have hnat : Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2).choose (t - 2) =
            (Fintype.card V).choose t * t * (t - 1) := by
          calc
            Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2).choose (t - 2)
                = Fintype.card V * ((Fintype.card V - 1) * (Fintype.card V - 2).choose (t - 2)) :=
                    mul_assoc ..
            _ = Fintype.card V * ((Fintype.card V - 1).choose (t - 1) * (t - 1)) := by rw [h1]
            _ = (Fintype.card V * (Fintype.card V - 1).choose (t - 1)) * (t - 1) := by
                  rw [mul_assoc]
            _ = (Fintype.card V).choose t * t * (t - 1) := by rw [h2]
        have hcast : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
            ((Fintype.card V - 2).choose (t - 2) : ℝ) =
            ((Fintype.card V).choose t : ℝ) * (t : ℝ) * ((t : ℝ) - 1) := by
          have := congr_arg (Nat.cast : ℕ → ℝ) hnat
          push_cast [show 1 ≤ Fintype.card V by omega, show 1 ≤ t by omega] at this
          exact this
        linarith
      field_simp; linarith

/-- Independent Bernoulli coordinate inclusion measure on `V → Bool` with inclusion parameter
`p : Set.Icc (0 : ℝ) 1`. -/
noncomputable def bernoulliSubsetMeasure (V : Type*) [Fintype V] (p : I) : Measure (V → Bool) :=
  Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false p

/-- Definitional expansion of `ProbabilityTheory.bernoulliSubsetMeasure`. -/
theorem bernoulliSubsetMeasure_def (V : Type*) [Fintype V] (p : I) :
    bernoulliSubsetMeasure V p =
      Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false p := by rfl

/-- `ProbabilityTheory.bernoulliSubsetMeasure` is a probability measure. -/
instance isProbabilityMeasure_bernoulliSubsetMeasure (V : Type*) [Fintype V] (p : I) :
    IsProbabilityMeasure (bernoulliSubsetMeasure V p) := by
  rw [bernoulliSubsetMeasure_def]; infer_instance

/-- Independent Bernoulli coordinate inclusion satisfies `IsPairwiseSymmSubset` with
`p₁ = p` and `p₂ = p ^ 2`. -/
theorem isPairwiseSymmSubset_bernoulliSubsetMeasure (V : Type*) [Fintype V] (p : I) :
    IsPairwiseSymmSubset (bernoulliSubsetMeasure V p) boolSubset (p : ℝ) ((p : ℝ) ^ 2) := by
  have hind : iIndepFun (fun (i : V) (x : V → Bool) ↦ x i) (bernoulliSubsetMeasure V p) := by
    rw [bernoulliSubsetMeasure_def]
    exact iIndepFun_pi (X := fun _ (b : Bool) ↦ b) fun _ ↦ aemeasurable_id
  have hsingle (i : V) :
      (bernoulliSubsetMeasure V p).real {x | i ∈ boolSubset x} = (p : ℝ) := by
    have hmap : (bernoulliSubsetMeasure V p).map (Function.eval i) =
        ProbabilityTheory.bernoulliMeasure true false p := by
      rw [bernoulliSubsetMeasure_def]
      exact (measurePreserving_eval (fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false p)
        i).map_eq
    have heq : {x : V → Bool | i ∈ boolSubset x} = (Function.eval i) ⁻¹' ({true} : Set Bool) := by
      ext x; simp
    rw [heq,
      ← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton (true : Bool)),
      hmap, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton (true : Bool))
        rfl (by decide)]
  refine ⟨fun i ↦ ((measurable_pi_apply i) (measurableSet_singleton (true : Bool))).congr ?_,
      hsingle, fun {i j} hij ↦ ?_⟩
  · ext x; simp
  · have hpi : (bernoulliSubsetMeasure V p).real
        ((fun x : V → Bool ↦ x i) ⁻¹' ({true} : Set Bool) ∩
          (fun x : V → Bool ↦ x j) ⁻¹' ({true} : Set Bool)) =
        (bernoulliSubsetMeasure V p).real ((fun x : V → Bool ↦ x i) ⁻¹' ({true} : Set Bool)) *
          (bernoulliSubsetMeasure V p).real ((fun x : V → Bool ↦ x j) ⁻¹' ({true} : Set Bool)) := by
      have hm := (hind.indepFun hij).measure_inter_preimage_eq_mul ({true} : Set Bool)
        ({true} : Set Bool) (measurableSet_singleton (true : Bool))
        (measurableSet_singleton (true : Bool))
      simpa only [measureReal_def, ENNReal.toReal_mul] using congr_arg ENNReal.toReal hm
    have hset : {x : V → Bool | i ∈ boolSubset x ∧ j ∈ boolSubset x} =
        ((fun x : V → Bool ↦ x i) ⁻¹' ({true} : Set Bool) ∩
          (fun x : V → Bool ↦ x j) ⁻¹' ({true} : Set Bool)) := by
      ext x; simp
    have hi : (fun x : V → Bool ↦ x i) ⁻¹' ({true} : Set Bool) = {x | i ∈ boolSubset x} := by
      ext x; simp
    have hj : (fun x : V → Bool ↦ x j) ⁻¹' ({true} : Set Bool) = {x | j ∈ boolSubset x} := by
      ext x; simp
    rw [hset, hpi, hi, hj, hsingle i, hsingle j, sq]

end CanonicalSubsetEnsembles

end PairwiseSymmSubset

end ProbabilityTheory

/-! ### 2. Row-selection and fourth-moment matrix expectation identities -/

namespace Matrix

section RowBlockMoments

/-- First moment of the random row-selection projector: `E[I_T] = p₁ I`. -/
theorem matrixExpectation_rowBlockProj {Ω V : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Finset V} {p₁ p₂ : ℝ} (hT : IsPairwiseSymmSubset μ T p₁ p₂) :
    matrixExpectation μ (fun ω ↦ rowBlockProj V (T ω)) = p₁ • (1 : Matrix V V ℝ) := by
  ext i j
  rw [matrixExpectation_apply, Matrix.smul_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · have hind_i : (fun ω ↦ rowBlockProj V (T ω) i i) =
        {ω | i ∈ T ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω; simp [rowBlockProj_apply, Set.indicator_apply]
    rw [hind_i, hT.integral_indicator i, Matrix.one_apply_eq, mul_one]
  · simp [rowBlockProj_apply, hij]

/-- **Row-block sandwich identity**: for any `Z : Matrix V V ℝ`,
`E[I_T Z I_T] = p₂ Z + (p₁ - p₂) Diag(Z)`. -/
theorem matrixExpectation_rowBlockProj_mul {Ω V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Finset V} {p₁ p₂ : ℝ}
    (hT : IsPairwiseSymmSubset μ T p₁ p₂) (Z : Matrix V V ℝ) :
    matrixExpectation μ (fun ω ↦ rowBlockProj V (T ω) * Z * rowBlockProj V (T ω)) =
      p₂ • Z + (p₁ - p₂) • Matrix.diagonal Z.diag := by
  ext i j
  have hent (ω : Ω) :
      (rowBlockProj V (T ω) * Z * rowBlockProj V (T ω)) i j =
        Z i j * ({ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
          {ω' | j ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    rw [rowBlockProj_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    ring
  rw [matrixExpectation_apply]
  simp_rw [hent, integral_const_mul, hT.integral_indicator_mul i j]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diag_apply,
    smul_eq_mul]
  split_ifs with hij
  · subst hij; ring
  · ring

/-- Entrywise **diagonal-projected row-block moment identity**. -/
theorem matrixExpectation_rowBlockProj_mul_diagonal_apply {Ω V : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Finset V} {p₁ p₂ : ℝ} (hT : IsPairwiseSymmSubset μ T p₁ p₂)
    (U Vmat W : Matrix V V ℝ) (i j : V) :
    matrixExpectation μ
      (fun ω ↦ rowBlockProj V (T ω) * U * Matrix.diagonal (Vmat * rowBlockProj V (T ω) * W).diag)
      i j = p₂ * U i j * (Vmat * W) j j - (p₂ - p₁) * U i j * Vmat j i * W i j := by
  have hent (ω : Ω) :
      (rowBlockProj V (T ω) * U * Matrix.diagonal (Vmat * rowBlockProj V (T ω) * W).diag) i j =
        ∑ k : V, (U i j * Vmat j k * W k j) *
          ({ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
            {ω' | k ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    have hdiag : (Vmat * rowBlockProj V (T ω) * W).diag j =
        ∑ k : V, Vmat j k * {ω' | k ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω * W k j := by
      rw [Matrix.diag_apply, rowBlockProj_def, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal]
      simp [Set.indicator_apply]
    rw [Matrix.mul_diagonal, hdiag, rowBlockProj_def, Matrix.diagonal_mul]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint (k : V) : Integrable (fun ω ↦ (U i j * Vmat j k * W k j) *
      ({ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
        {ω' | k ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)) μ := by
    have hmul := (hT.measurable_indicator i).mul (hT.measurable_indicator k)
    refine Integrable.of_bound ((hmul.const_mul (U i j * Vmat j k * W k j)).aestronglyMeasurable)
      |(U i j * Vmat j k * W k j)| (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> norm_num
  rw [matrixExpectation_apply]
  simp_rw [hent]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
  simp_rw [integral_const_mul, hT.integral_indicator_mul]
  have hsplit : (∑ k : V, U i j * Vmat j k * W k j * (if i = k then p₁ else p₂)) =
      ∑ k : V, (p₂ * U i j * (Vmat j k * W k j) +
        if k = i then (p₁ - p₂) * (U i j * Vmat j i * W i j) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k i with rfl | hki
    · simp only [↓reduceIte]; ring
    · simp [hki, hki.symm]; ring
  rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum, Matrix.mul_apply]
  ring

/-- Matrix form of the **diagonal-projected row-block moment identity**:
`E[I_T U Diag(V I_T W)] = p₂ U Diag(V W) + (p₁ - p₂) (U ⊙ Vᵀ ⊙ W)`. -/
theorem matrixExpectation_rowBlockProj_mul_diagonal {Ω V : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Finset V} {p₁ p₂ : ℝ} (hT : IsPairwiseSymmSubset μ T p₁ p₂)
    (U Vmat W : Matrix V V ℝ) :
    matrixExpectation μ (fun ω ↦
      rowBlockProj V (T ω) * U * Matrix.diagonal (Vmat * rowBlockProj V (T ω) * W).diag) =
      p₂ • (U * Matrix.diagonal (Vmat * W).diag) + (p₁ - p₂) • (U ⊙ Vmatᵀ ⊙ W) := by
  ext i j
  rw [matrixExpectation_rowBlockProj_mul_diagonal_apply hT U Vmat W i j]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diag_apply,
    Matrix.hadamard_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

end RowBlockMoments

section OuterProductSandwiches

private lemma rademacher_four_factor_offDiag {Ω V : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {x : V → Ω → ℝ} {μ : Measure Ω}
    (hind : iIndepFun x μ) (hx : ∀ i : V, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ)
    {i j k l : V} (hij : i ≠ j) :
    ∫ ω, x i ω * x k ω * x l ω * x j ω ∂μ =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 1 else 0 := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hsq (m : V) : ∀ᵐ ω ∂μ, x m ω * x m ω = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hx m).map_eq).mono
      fun _ hm ↦ by rcases hm with h | h <;> simp [h]
  have hmean (m : V) : ∫ ω, x m ω ∂μ = 0 := by
    rw [(hx m).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hsm (m : V) : AEStronglyMeasurable (x m) μ := (hx m).aemeasurable.aestronglyMeasurable
  have hind_single_triple (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
      ∫ ω, x a ω * (x b ω * x c ω * x d ω) ∂μ = 0 := by
    let S : Finset V := {a}
    let T : Finset V := {b, c, d}
    have hdisj : Disjoint S T := by simp [S, T, hab, hac, had]
    have hindST : IndepFun (x a) (fun ω ↦ x b ω * x c ω * x d ω) μ := by
      have hfin := (hind.indepFun_finset₀ S T hdisj fun m ↦ (hx m).aemeasurable)
      exact hfin.comp (measurable_pi_apply (⟨a, by simp [S]⟩ : S))
        (((measurable_pi_apply (⟨b, by simp [T]⟩ : T)).mul
          (measurable_pi_apply (⟨c, by simp [T]⟩ : T))).mul
            (measurable_pi_apply (⟨d, by simp [T]⟩ : T)))
    rw [IndepFun.integral_fun_mul_eq_mul_integral hindST (hsm a)
        (((hsm b).mul (hsm c)).mul (hsm d)), hmean a, zero_mul]
  have hpair_prod (a b : V) (hab : a ≠ b) : ∫ ω, x a ω * x b ω ∂μ = 0 := by
    rw [IndepFun.integral_fun_mul_eq_mul_integral (hind.indepFun hab) (hsm a) (hsm b), hmean a,
      zero_mul]
  split_ifs with hmatch
  · have hae : ∀ᵐ ω ∂μ, x i ω * x k ω * x l ω * x j ω = 1 := by
      rcases hmatch with ⟨hki, hlj⟩ | ⟨hkj, hli⟩
      · rw [hki, hlj]
        filter_upwards [hsq i, hsq j] with ω hi hj
        calc x i ω * x i ω * x j ω * x j ω = (x i ω * x i ω) * (x j ω * x j ω) := by ring
        _ = 1 := by rw [hi, hj, mul_one]
      · rw [hkj, hli]
        filter_upwards [hsq i, hsq j] with ω hi hj
        calc x i ω * x j ω * x i ω * x j ω = (x i ω * x i ω) * (x j ω * x j ω) := by ring
        _ = 1 := by rw [hi, hj, mul_one]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  · push Not at hmatch
    by_cases hki : k = i
    · by_cases hlj : l = j
      · exact False.elim (hmatch.1 hki hlj)
      · by_cases hli : l = i
        · have hrew : (fun ω ↦ x i ω * x k ω * x l ω * x j ω) =
              fun ω ↦ (x i ω * x i ω) * (x i ω * x j ω) := by
            funext ω; rw [hki, hli]; ring
          rw [hrew, integral_congr_ae ((hsq i).mono fun ω hi ↦ by rw [hi, one_mul]),
            hpair_prod i j hij]
        · have hrew : (fun ω ↦ x i ω * x k ω * x l ω * x j ω) =
              fun ω ↦ x j ω * (x i ω * x i ω * x l ω) := by
            funext ω; rw [hki]; ring
          rw [hrew]
          exact hind_single_triple j i i l hij.symm hij.symm (Ne.symm hlj)
    · by_cases hli : l = i
      · by_cases hkj : k = j
        · exact False.elim (hmatch.2 hkj hli)
        · have hrew : (fun ω ↦ x i ω * x k ω * x l ω * x j ω) =
              fun ω ↦ x j ω * (x i ω * x i ω * x k ω) := by
            funext ω; rw [hli]; ring
          rw [hrew]
          exact hind_single_triple j i i k hij.symm hij.symm (Ne.symm hkj)
      · have hrew : (fun ω ↦ x i ω * x k ω * x l ω * x j ω) =
            fun ω ↦ x i ω * (x k ω * x l ω * x j ω) := by funext ω; ring
        rw [hrew]
        exact hind_single_triple i k l j (Ne.symm hki) (Ne.symm hli) hij

/-- **Rademacher fourth-moment outer-product sandwich**: for any Rademacher vector
`x : V → Ω → ℝ` and any `Z : Matrix V V ℝ`, writing `X ω = x(ω) x(ω)ᵀ`,
`E[X Z X] = Z + Zᵀ + Tr(Z) I - 2 Diag(Z)`. -/
theorem matrixExpectation_rademacher_outer_sandwich {Ω V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {x : V → Ω → ℝ}
    (hind : iIndepFun x μ) (hx : ∀ i : V, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ)
    (Z : Matrix V V ℝ) :
    matrixExpectation μ
      (fun ω ↦ Matrix.vecMulVec (fun i ↦ x i ω) (fun i ↦ x i ω) * Z *
        Matrix.vecMulVec (fun i ↦ x i ω) (fun i ↦ x i ω)) =
      Z + Zᵀ + Z.trace • (1 : Matrix V V ℝ) - (2 : ℝ) • Matrix.diagonal Z.diag := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hae (m : V) : ∀ᵐ ω ∂μ, x m ω = 1 ∨ x m ω = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hx m).map_eq
  have hsq (m : V) : ∀ᵐ ω ∂μ, x m ω * x m ω = 1 :=
    (hae m).mono fun _ hm ↦ by rcases hm with h | h <;> simp [h]
  have hsm (m : V) : AEStronglyMeasurable (x m) μ := (hx m).aemeasurable.aestronglyMeasurable
  have hint4 (a b c d : V) (r : ℝ) :
      Integrable (fun ω ↦ r * (x a ω * x b ω * x c ω * x d ω)) μ := by
    refine Integrable.of_bound
      (((((hsm a).mul (hsm b)).mul (hsm c)).mul (hsm d)).const_mul r) |r| ?_
    filter_upwards [hae a, hae b, hae c, hae d] with ω ha hb hc hd
    have habs (u : ℝ) (hu : u = 1 ∨ u = -1) : |u| = 1 := by rcases hu with rfl | rfl <;> simp
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    simp [abs_mul, habs _ ha, habs _ hb, habs _ hc, habs _ hd]
  have hent (i j : V) (ω : Ω) :
      (Matrix.vecMulVec (fun r ↦ x r ω) (fun r ↦ x r ω) * Z *
        Matrix.vecMulVec (fun r ↦ x r ω) (fun r ↦ x r ω)) i j =
        ∑ k : V, ∑ l : V, Z k l * (x i ω * x k ω * x l ω * x j ω) := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  ext i j
  rw [matrixExpectation_apply]
  simp_rw [hent i j]
  rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint4 i k l j (Z k l)]
  have hinner_int (k : V) :
      (∫ ω, ∑ l : V, Z k l * (x i ω * x k ω * x l ω * x j ω) ∂μ) =
        ∑ l : V, Z k l * ∫ ω, x i ω * x k ω * x l ω * x j ω ∂μ := by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint4 i k l j (Z k l)]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  simp_rw [hinner_int]
  rcases eq_or_ne i j with rfl | hij
  · have hdiag (k l : V) : ∫ ω, x i ω * x k ω * x l ω * x i ω ∂μ = if k = l then 1 else 0 := by
      have hrew : (fun ω ↦ x i ω * x k ω * x l ω * x i ω) =ᵐ[μ]
          fun ω ↦ x k ω * x l ω :=
        (hsq i).mono fun ω hi ↦ by
          calc x i ω * x k ω * x l ω * x i ω = (x i ω * x i ω) * (x k ω * x l ω) := by ring
          _ = x k ω * x l ω := by rw [hi, one_mul]
      rw [integral_congr_ae hrew]
      by_cases hkl : k = l
      · rw [hkl]
        simp only [↓reduceIte]
        rw [integral_congr_ae (hsq l), integral_const, probReal_univ, one_smul]
      · simp only [hkl, ↓reduceIte]
        rw [IndepFun.integral_fun_mul_eq_mul_integral (hind.indepFun hkl)
          (hsm k) (hsm l), (hx k).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure,
          zero_mul]
    simp_rw [hdiag]
    have hsum : (∑ k : V, ∑ l : V, Z k l * if k = l then (1 : ℝ) else 0) = Z.trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [hsum]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.diag_apply, smul_eq_mul, mul_one]
    ring
  · simp_rw [rademacher_four_factor_offDiag hind hx hij]
    have hsum : (∑ k : V, ∑ l : V,
        Z k l * if k = i ∧ l = j ∨ k = j ∧ l = i then (1 : ℝ) else 0) = Z i j + Z j i := by
      have hinner (k : V) :
          (∑ l : V, Z k l * if k = i ∧ l = j ∨ k = j ∧ l = i then (1 : ℝ) else 0) =
            (if k = i then Z i j else 0) + if k = j then Z j i else 0 := by
        by_cases hki : k = i
        · rw [hki]; simp [hij]
        · by_cases hkj : k = j
          · rw [hkj]; simp [hij.symm]
          · simp [hki, hkj]
      simp_rw [hinner]
      simp [Finset.sum_add_distrib]
    rw [hsum]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, smul_eq_mul, mul_zero]
    ring

/-- **Multivariate Gaussian fourth-moment outer-product sandwich**:
for `y : Ω → EuclideanSpace ℝ V` with law `N(0, Λ)` (`Λ.PosSemidef`) and any `Z : Matrix V V ℝ`,
writing `Y ω = y(ω) y(ω)ᵀ`,
`E[Y Z Y] = Λ * (Z + Zᵀ) * Λ + (Z * Λ).trace • Λ`. -/
theorem matrixExpectation_gaussian_outer_sandwich {Ω V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {y : Ω → EuclideanSpace ℝ V} {Λ : Matrix V V ℝ} (hΛ : Λ.PosSemidef)
    (hy : HasLaw y (multivariateGaussian 0 Λ) μ) (Z : Matrix V V ℝ) :
    matrixExpectation μ
      (fun ω ↦ Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i) * Z *
        Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i)) =
      Λ * (Z + Zᵀ) * Λ + (Z * Λ).trace • Λ := by
  have hΛsymm : Λ.IsSymm := hΛ.isHermitian.isSymm
  have hint4 (k l i j : V) (r : ℝ) :
      Integrable (fun ω ↦ r * (y ω i * y ω k * y ω l * y ω j)) μ := by
    have hint_raw : Integrable (fun x : EuclideanSpace ℝ V ↦ x i * x k * x l * x j)
        (multivariateGaussian 0 Λ) := by
      let n : V → ℕ := fun m ↦
        (if m = i then 1 else 0) + (if m = k then 1 else 0) +
          (if m = l then 1 else 0) + (if m = j then 1 else 0)
      have hprod :
          (fun x : EuclideanSpace ℝ V ↦ ∏ m : V, (x m - (0 : EuclideanSpace ℝ V) m) ^ n m) =
            fun x ↦ x i * x k * x l * x j := by
        funext x
        simp only [PiLp.zero_apply, sub_zero, n, pow_add, Finset.prod_mul_distrib, pow_ite,
          pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hprod]
      exact TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian 0 0 Λ n
    exact (hy.integrable_comp hint_raw).const_mul r
  have hgauss4 (i k l j : V) :
      ∫ ω, y ω i * y ω k * y ω l * y ω j ∂μ =
        Λ i k * Λ l j + Λ i l * Λ k j + Λ i j * Λ k l := by
    simpa only [PiLp.zero_apply, sub_zero] using
      hy.integral_mul_mul_mul_sub_multivariateGaussian hΛ i k l j
  have hent (i j : V) (ω : Ω) :
      (Matrix.vecMulVec (fun r ↦ y ω r) (fun r ↦ y ω r) * Z *
        Matrix.vecMulVec (fun r ↦ y ω r) (fun r ↦ y ω r)) i j =
        ∑ k : V, ∑ l : V, Z k l * (y ω i * y ω k * y ω l * y ω j) := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  ext i j
  rw [matrixExpectation_apply]
  simp_rw [hent i j]
  rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint4 k l i j (Z k l)]
  have hinner_int (k : V) :
      (∫ ω, ∑ l : V, Z k l * (y ω i * y ω k * y ω l * y ω j) ∂μ) =
        ∑ l : V, Z k l * ∫ ω, y ω i * y ω k * y ω l * y ω j ∂μ := by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint4 k l i j (Z k l)]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  simp_rw [hinner_int, hgauss4]
  have hexpand :
      (∑ k : V, ∑ l : V, Z k l * (Λ i k * Λ l j + Λ i l * Λ k j + Λ i j * Λ k l)) =
        (∑ k : V, ∑ l : V, Λ i k * Z k l * Λ l j) +
          (∑ k : V, ∑ l : V, Λ i l * Z k l * Λ k j) +
          Λ i j * ∑ k : V, ∑ l : V, Z k l * Λ k l := by
    have hterm (k l : V) :
        Z k l * (Λ i k * Λ l j + Λ i l * Λ k j + Λ i j * Λ k l) =
          (Λ i k * Z k l * Λ l j + Λ i l * Z k l * Λ k j) + Λ i j * (Z k l * Λ k l) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand]
  have h1 : (∑ k : V, ∑ l : V, Λ i k * Z k l * Λ l j) = (Λ * Z * Λ) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : (∑ k : V, ∑ l : V, Λ i l * Z k l * Λ k j) = (Λ * Zᵀ * Λ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have h3 : (∑ k : V, ∑ l : V, Z k l * Λ k l) = (Z * Λ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hlk : Λ l k = Λ k l := by
      simpa [Matrix.IsSymm] using (congr_fun (congr_fun hΛsymm l) k).symm
    rw [hlk]
  rw [h1, h2, h3]
  simp only [Matrix.add_apply, Matrix.mul_add, Matrix.add_mul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Standard multivariate Gaussian specialization (`Λ = 1`):
`E[(y yᵀ) * Z * (y yᵀ)] = Z + Zᵀ + Tr(Z) I`. -/
theorem matrixExpectation_stdGaussian_outer_sandwich {Ω V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {y : Ω → EuclideanSpace ℝ V}
    (hy : HasLaw y (multivariateGaussian 0 (1 : Matrix V V ℝ)) μ)
    (Z : Matrix V V ℝ) :
    matrixExpectation μ
      (fun ω ↦ Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i) * Z *
        Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i)) =
      Z + Zᵀ + Z.trace • (1 : Matrix V V ℝ) := by
  simpa using matrixExpectation_gaussian_outer_sandwich PosSemidef.one hy Z

end OuterProductSandwiches

/-! ### 3. Concrete `[Nontrivial]` `Fin 2` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness on `Fin 2`: uniform `1`-subset
(`p₁ = 1 / 2`, `p₂ = 0`), Bernoulli `1 / 2` subset (`p₁ = 1 / 2`, `p₂ = 1 / 4`), Rademacher
fourth-moment matrix sandwich, and identity-covariance Gaussian fourth-moment matrix sandwich. -/
theorem exists_sketchMoments_fin_two_witness :
    let μU := uniformBoolSubsetMeasure (Fin 2) 1 (by decide)
    let μB := bernoulliSubsetMeasure (Fin 2) ⟨(1 / 2 : ℝ), by norm_num⟩
    let μR : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
    let μG := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
    IsPairwiseSymmSubset μU boolSubset (1 / 2 : ℝ) 0 ∧
      IsPairwiseSymmSubset μB boolSubset (1 / 2 : ℝ) (1 / 4 : ℝ) ∧
      matrixExpectation μU (fun x ↦ rowBlockProj (Fin 2) (boolSubset x) * Z *
        rowBlockProj (Fin 2) (boolSubset x)) =
        ((1 / 2 : ℝ) • Matrix.diagonal Z.diag) ∧
      matrixExpectation μR
        (fun x ↦ Matrix.vecMulVec x x * Z * Matrix.vecMulVec x x) =
        Z + Zᵀ + Z.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 : ℝ) • Matrix.diagonal Z.diag ∧
      matrixExpectation μG
        (fun y ↦ Matrix.vecMulVec (fun i ↦ y i) (fun i ↦ y i) * Z *
          Matrix.vecMulVec (fun i ↦ y i) (fun i ↦ y i)) =
        Z + Zᵀ + Z.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let μU := uniformBoolSubsetMeasure (Fin 2) 1 (by decide)
  let μB := bernoulliSubsetMeasure (Fin 2) ⟨(1 / 2 : ℝ), by norm_num⟩
  let μR : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let μG := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
  have hU : IsPairwiseSymmSubset μU boolSubset (1 / 2 : ℝ) 0 := by
    simpa [Fintype.card_fin, μU] using
      isPairwiseSymmSubset_uniformBoolSubsetMeasure (Fin 2) 1 (by decide)
  have hB : IsPairwiseSymmSubset μB boolSubset (1 / 2 : ℝ) (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = ((⟨(1 / 2 : ℝ), by norm_num⟩ : I) : ℝ) ^ 2 by norm_num]
    exact isPairwiseSymmSubset_bernoulliSubsetMeasure (Fin 2) ⟨(1 / 2 : ℝ), by norm_num⟩
  have hindR : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) μR :=
    iIndepFun_pi (X := fun _ (r : ℝ) ↦ r) fun _ ↦ aemeasurable_id
  have hxR (i : Fin 2) :
      HasLaw (fun x : Fin 2 → ℝ ↦ x i) TauCeti.Probability.rademacherMeasure μR :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).map_eq⟩
  have hyG : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) μG :=
    ⟨aemeasurable_id, by simp [μG]⟩
  refine ⟨hU, hB, ?_, matrixExpectation_rademacher_outer_sandwich hindR hxR Z,
    matrixExpectation_stdGaussian_outer_sandwich hyG Z⟩
  simpa using matrixExpectation_rowBlockProj_mul hU Z

/-- Concrete `[Nontrivial]` negative and sharpness witness on `Fin 2`:
1. The deterministic singleton measure `Measure.dirac (fun i ↦ decide (i = 0))` violates
   `IsPairwiseSymmSubset μ boolSubset p₁ p₂` for every `p₁ p₂`.
2. For `Λ = diagonal ![2, 1]` and `Z = diagonal ![1, 0]`, the Gaussian fourth-moment identity gives
   `(0, 0)` entry `12`, strictly differing from `Λ * (Z + Zᵀ) * Λ + Z.trace • Λ` (`10`). -/
theorem exists_not_isPairwiseSymmSubset_and_gaussian_cov_trace_witness_fin_two :
    (∀ p₁ p₂ : ℝ, ¬ IsPairwiseSymmSubset
      (Measure.dirac (fun i : Fin 2 ↦ decide (i = 0))) boolSubset p₁ p₂) ∧
    (let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
     let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
     let y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
     let μ := multivariateGaussian 0 Λ
     Λ.PosSemidef ∧
       (matrixExpectation μ
         (fun ω ↦ Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i) * Z *
           Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i))) 0 0 = 12 ∧
       (Λ * (Z + Zᵀ) * Λ + Z.trace • Λ) 0 0 = 10 ∧
       matrixExpectation μ
         (fun ω ↦ Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i) * Z *
           Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i)) ≠
         Λ * (Z + Zᵀ) * Λ + Z.trace • Λ) := by
  refine ⟨fun p₁ p₂ h ↦ ?_, ?_⟩
  · have h0 := h.prob_mem 0
    have h1 := h.prob_mem 1
    have hs0 : {x : Fin 2 → Bool | (0 : Fin 2) ∈ boolSubset x} =
        {x : Fin 2 → Bool | x 0 = true} := by ext x; simp
    have hs1 : {x : Fin 2 → Bool | (1 : Fin 2) ∈ boolSubset x} =
        {x : Fin 2 → Bool | x 1 = true} := by ext x; simp
    rw [hs0, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete] at h0
    rw [hs1, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete] at h1
    simp at h0 h1
    linarith
  · let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let μ := multivariateGaussian 0 Λ
    have hΛ : Λ.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hy : HasLaw y (multivariateGaussian 0 Λ) μ :=
      ⟨aemeasurable_id, by simp [μ, y]⟩
    have hE := matrixExpectation_gaussian_outer_sandwich hΛ hy Z
    have h00_true : (Λ * (Z + Zᵀ) * Λ + (Z * Λ).trace • Λ) 0 0 = 12 := by
      simp [Λ, Z, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    have h00_paper : (Λ * (Z + Zᵀ) * Λ + Z.trace • Λ) 0 0 = 10 := by
      simp [Λ, Z, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    refine ⟨hΛ, by rw [hE]; exact h00_true, h00_paper, fun heq ↦ ?_⟩
    have h00 := congr_fun (congr_fun heq 0) 0
    rw [hE] at h00
    linarith

end Witnesses

end Matrix

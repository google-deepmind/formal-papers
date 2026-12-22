module

public import PaperLib.MeasureTheory.VectorMeasure.Semivariation
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Vector Measures of Bounded Variation and Infinite-Variation $\ell^2(\mathbb{N})$ Witness

This module develops the Banach-space theory of countably additive vector measures of bounded
total variation and constructs the canonical harmonic diagonal vector measure into
$\ell^2(\mathbb{N}; \mathbb{R})$ of finite semivariation and infinite total variation:

1. **Bounded-variation vector measures (`MeasureTheory.VectorMeasure.HasBoundedVariation`)**:
   characterizes $\mu.\mathrm{variation}\;\mathrm{univ} < \infty$, proves closure under linear
   operations, restriction, pushforward, `MeasureTheory.Measure.withDensityᵥ`, continuous linear
   post-composition, and `RCLike` scalar targets ($\mathbb{R}$ and $\mathbb{C}$).
2. **Total-variation Banach space (`MeasureTheory.VectorMeasure.boundedVariationSubmodule`)**:
   equips $\mathcal{M}_{\mathrm{bv}}(X, E)$ with the total-variation norm $\lVert \mu \rVert =
   |\mu|(X)$, proves the four-term norm–semivariation–variation–total-variation inequality chain,
   identifies $\mathcal{M}_{\mathrm{bv}}(X, \mathbb{K}) = \top$ for `RCLike` scalar spaces, and
   establishes Banach-space completeness whenever $E$ is complete.
3. **Infinite-variation witness (`MeasureTheory.VectorMeasure.harmonicLp2Measure`)**: constructs
   $S \mapsto (\mathbf{1}_S(k) / (k + 1))_{k \in \mathbb{N}} \in \ell^2(\mathbb{N}; \mathbb{R})$,
   proving countable additivity, exact semivariation
   $\bigl(\sum_{k=0}^\infty (k + 1)^{-2}\bigr)^{1/2} < \infty$, and infinite total variation
   $|\mu_{\mathrm{harm}}|(\mathbb{N}) = \infty$.

## Main declarations

- `MeasureTheory.VectorMeasure.HasBoundedVariation`
- `MeasureTheory.VectorMeasure.boundedVariationSubmodule`
- `MeasureTheory.VectorMeasure.boundedVariationSubmodule_eq_top_of_rclike`
- `MeasureTheory.VectorMeasure.boundedVariationSubmodule.instCompleteSpace`
- `MeasureTheory.VectorMeasure.harmonicLp2Measure`
- `MeasureTheory.VectorMeasure.semivariation_harmonicLp2Measure_univ_eq`
- `MeasureTheory.VectorMeasure.variation_harmonicLp2Measure_univ_eq_top`
- `MeasureTheory.VectorMeasure.not_hasBoundedVariation_harmonicLp2Measure`

## Source correspondence

- Subsection:
  - Definition: `HasBoundedVariation`,
    `hasBoundedVariation_def`, `hasBoundedVariation_iff`,
    `hasBoundedVariation_iff_isFiniteMeasure_variation`,
    `HasBoundedVariation.of_isFiniteMeasure_variation`, `instIsFiniteMeasureVariation`,
    `boundedVariationSubmodule`, `boundedVariationSubmodule_def`, `mem_boundedVariationSubmodule`,
    `boundedVariationSubmodule.instHasBoundedVariationCoe`, `boundedVariationSubmodule.instNorm`,
    `boundedVariationSubmodule.norm_def`
  - Theorem: `instHasBoundedVariationZero`,
    `instHasBoundedVariationNeg`, `hasBoundedVariation_neg_iff`, `instHasBoundedVariationAdd`,
    `instHasBoundedVariationSub`, `hasBoundedVariation_finset_sum`, `instHasBoundedVariationSMul`,
    `instHasBoundedVariationRestrict`, `instHasBoundedVariationMap`, `instHasBoundedVariationDirac`,
    `instHasBoundedVariationOfFinite`, `instHasBoundedVariationWithDensityᵥ`,
    `variation_withDensityᵥ_univ`, `instHasBoundedVariationMapRangeL`,
    `instHasBoundedVariationRCLike`, `exists_ne_zero_hasBoundedVariation`,
    `boundedVariationSubmodule_eq_top_of_rclike`,
    `boundedVariationSubmodule.normedSpaceCore`, `boundedVariationSubmodule.instNormedAddCommGroup`,
    `boundedVariationSubmodule.instNormedSpace`, `boundedVariationSubmodule.enorm_eq`,
    `boundedVariationSubmodule.edist_eq_etvDist`, `boundedVariationSubmodule.dist_eq`,
    `boundedVariationSubmodule.norm_apply_le_toReal_semivariation`,
    `boundedVariationSubmodule.toReal_semivariation_le_variation_real`,
    `boundedVariationSubmodule.variation_real_le_norm`,
    `boundedVariationSubmodule.norm_apply_le`, `boundedVariationSubmodule.semivariation_le_enorm`,
    `boundedVariationSubmodule.semivariation_le_norm`, `boundedVariationSubmodule.instCompleteSpace`
  - Theorem: `summable_harmonic_sq`,
    `summable_harmonic_sq_subtype`, `harmonicLp2Measure`, `harmonicLp2Measure_coeFn`,
    `harmonicLp2Measure_apply_coe`, `norm_sq_harmonicLp2Measure_apply`,
    `norm_harmonicLp2Measure_apply`, `harmonicLp2Measure_singleton`,
    `norm_harmonicLp2Measure_singleton`, `semivariation_harmonicLp2Measure_univ_eq`,
    `semivariation_harmonicLp2Measure_univ_le`, `variation_harmonicLp2Measure_univ_eq_top`,
    `not_hasBoundedVariation_harmonicLp2Measure`, `exists_ne_zero_hasBoundedVariation_lp2`,
    `exists_not_hasBoundedVariation_lp2`, `boundedVariationSubmodule_lp2_ne_top`

## References

* Serhii Favorov, *Local Versions of the Wiener-Levi Theorem*, arXiv:1912.11298 (2019) (source
  licensed under CC0 1.0).
-/

public section

open Set Filter
open scoped ENNReal NNReal Topology Function

namespace MeasureTheory.VectorMeasure

/-! ### Vector measures of bounded variation and Banach-space structure -/

section HasBoundedVariation

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- Predicate class asserting that a vector measure $\mu : \Sigma \to E$ has finite total variation
$|\mu|(X) < \infty$ on `Set.univ`. -/
class HasBoundedVariation (μ : VectorMeasure X E) : Prop where
  /-- The total variation measure of $\mu$ is finite on `Set.univ`. -/
  variation_univ_lt_top : μ.variation Set.univ < ∞

/-- Definitional equivalence characterizing `HasBoundedVariation μ` as
`μ.variation Set.univ < ∞`. -/
theorem hasBoundedVariation_def (μ : VectorMeasure X E) :
    HasBoundedVariation μ ↔ μ.variation Set.univ < ∞ :=
  ⟨fun h ↦ h.variation_univ_lt_top, fun h ↦ ⟨h⟩⟩

/-- `HasBoundedVariation μ` holds iff `μ.variation Set.univ < ∞`. -/
@[simp, grind =]
theorem hasBoundedVariation_iff {μ : VectorMeasure X E} :
    HasBoundedVariation μ ↔ μ.variation Set.univ < ∞ :=
  hasBoundedVariation_def μ

/-- Every vector measure of bounded variation has a finite total-variation measure. -/
instance instIsFiniteMeasureVariation (μ : VectorMeasure X E) [h : HasBoundedVariation μ] :
    IsFiniteMeasure μ.variation := ⟨h.variation_univ_lt_top⟩

/-- Constructing `HasBoundedVariation` from `IsFiniteMeasure μ.variation`. -/
theorem HasBoundedVariation.of_isFiniteMeasure_variation {μ : VectorMeasure X E}
    [IsFiniteMeasure μ.variation] : HasBoundedVariation μ :=
  ⟨measure_lt_top μ.variation Set.univ⟩

/-- A vector measure has bounded variation iff its variation measure is finite. -/
theorem hasBoundedVariation_iff_isFiniteMeasure_variation {μ : VectorMeasure X E} :
    HasBoundedVariation μ ↔ IsFiniteMeasure μ.variation :=
  ⟨fun h ↦ ⟨h.variation_univ_lt_top⟩, fun h ↦ ⟨h.measure_univ_lt_top⟩⟩

/-- The zero vector measure has bounded variation. -/
instance instHasBoundedVariationZero : HasBoundedVariation (0 : VectorMeasure X E) := ⟨by simp⟩

/-- Negating a vector measure preserves bounded variation. -/
instance instHasBoundedVariationNeg (μ : VectorMeasure X E) [HasBoundedVariation μ] :
    HasBoundedVariation (-μ) := ⟨by simp⟩

/-- Negating a vector measure preserves `HasBoundedVariation` as an equivalence. -/
theorem hasBoundedVariation_neg_iff {μ : VectorMeasure X E} :
    HasBoundedVariation (-μ) ↔ HasBoundedVariation μ := by simp

/-- The sum of two vector measures of bounded variation has bounded variation. -/
instance instHasBoundedVariationAdd (μ ν : VectorMeasure X E) [HasBoundedVariation μ]
    [HasBoundedVariation ν] : HasBoundedVariation (μ + ν) :=
  ⟨(variation_add_le Set.univ).trans_lt
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩)⟩

/-- The difference of two vector measures of bounded variation has bounded variation. -/
instance instHasBoundedVariationSub (μ ν : VectorMeasure X E) [HasBoundedVariation μ]
    [HasBoundedVariation ν] : HasBoundedVariation (μ - ν) :=
  ⟨(variation_sub_le Set.univ).trans_lt
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩)⟩

/-- Any finite sum of vector measures of bounded variation has bounded variation. -/
theorem hasBoundedVariation_finset_sum {ι : Type*} (I : Finset ι) (μ : ι → VectorMeasure X E)
    (hμ : ∀ i ∈ I, HasBoundedVariation (μ i)) : HasBoundedVariation (∑ i ∈ I, μ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    have : HasBoundedVariation (μ i) := hμ i (Finset.mem_insert_self i I)
    have : HasBoundedVariation (∑ j ∈ I, μ j) :=
      ih fun j hj ↦ hμ j (Finset.mem_insert_of_mem hj)
    infer_instance

/-- Scalar multiplication over any normed field preserves bounded variation. -/
instance instHasBoundedVariationSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (μ : VectorMeasure X E) [HasBoundedVariation μ] : HasBoundedVariation (c • μ) :=
  ⟨by rw [variation_smul]; exact measure_lt_top _ _⟩

/-- Restricting a bounded-variation vector measure to any subset preserves bounded variation. -/
instance instHasBoundedVariationRestrict (μ : VectorMeasure X E) [HasBoundedVariation μ]
    (A : Set X) : HasBoundedVariation (μ.restrict A) :=
  HasBoundedVariation.of_isFiniteMeasure_variation

/-- Pushing forward a bounded-variation vector measure along any map preserves bounded variation. -/
instance instHasBoundedVariationMap {Y : Type*} [MeasurableSpace Y] (μ : VectorMeasure X E)
    [HasBoundedVariation μ] (f : X → Y) : HasBoundedVariation (μ.map f) :=
  HasBoundedVariation.of_isFiniteMeasure_variation

/-- Every Dirac vector measure $\delta_{x, v}$ has bounded variation. -/
instance instHasBoundedVariationDirac (x : X) (v : E) : HasBoundedVariation (dirac x v) :=
  HasBoundedVariation.of_isFiniteMeasure_variation

/-- Every vector measure on a finite type has bounded variation. -/
instance instHasBoundedVariationOfFinite [Finite X] (μ : VectorMeasure X E) :
    HasBoundedVariation μ :=
  HasBoundedVariation.of_isFiniteMeasure_variation

/-- Every scalar vector measure with values in an `RCLike` field ($\mathbb{R}$ or $\mathbb{C}$)
automatically has bounded variation. -/
instance instHasBoundedVariationRCLike {𝕜 : Type*} [RCLike 𝕜] (μ : VectorMeasure X 𝕜) :
    HasBoundedVariation μ :=
  HasBoundedVariation.of_isFiniteMeasure_variation

/-- On any nonempty measurable space with a nontrivial target normed group, there exists a nonzero
vector measure of bounded variation. -/
theorem exists_ne_zero_hasBoundedVariation [Nonempty X] [Nontrivial E] :
    ∃ μ : VectorMeasure X E, μ ≠ 0 ∧ HasBoundedVariation μ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨dirac x v, fun h0 ↦ hv ?_, inferInstance⟩
  have h_app : dirac x v Set.univ = 0 := by simp [h0]
  rwa [dirac_apply_of_mem MeasurableSet.univ (mem_univ x)] at h_app

end HasBoundedVariation

section HasBoundedVariationOperators

variable {X : Type*} [MeasurableSpace X]

/-- Every Bochner density vector measure $\nu.\mathrm{withDensity}_v\,f$ has bounded variation
(taking the zero vector measure when $f$ is not $\nu$-integrable). -/
instance instHasBoundedVariationWithDensityᵥ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure X) (f : X → E) : HasBoundedVariation (ν.withDensityᵥ f) := by
  by_cases hf : Integrable f ν
  · have : IsFiniteMeasure (ν.withDensity fun x ↦ ‖f x‖ₑ) := isFiniteMeasure_withDensity hf.2.ne
    have : IsFiniteMeasure (ν.withDensityᵥ f).variation :=
      isFiniteMeasure_of_le _ (Measure.variation_withDensityᵥ_le ν f)
    exact HasBoundedVariation.of_isFiniteMeasure_variation
  · rw [show ν.withDensityᵥ f = 0 from dite_eq_right hf]; infer_instance

/-- When $E$ is complete and $f \in L^1(\nu; E)$, the total variation of
$\nu.\mathrm{withDensity}_v\,f$ on `Set.univ` equals $\int_X \lVert f \rVert_e\,d\nu$. -/
theorem variation_withDensityᵥ_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ν : Measure X} {f : X → E} (hf : Integrable f ν) :
    (ν.withDensityᵥ f).variation Set.univ = ∫⁻ x, ‖f x‖ₑ ∂ν := by
  rw [Measure.variation_withDensityᵥ hf, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

/-- Applying a continuous linear map to the values of a bounded-variation vector measure preserves
bounded variation. -/
instance instHasBoundedVariationMapRangeL {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (φ : E →L[𝕜] F) (μ : VectorMeasure X E) [HasBoundedVariation μ] :
    HasBoundedVariation (mapRangeL φ μ) := by
  have : IsFiniteMeasure (mapRangeL φ μ).variation :=
    isFiniteMeasure_of_le _ (variation_mapRangeL_le φ μ)
  exact HasBoundedVariation.of_isFiniteMeasure_variation

end HasBoundedVariationOperators

section BoundedVariationSubmodule

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (X E) in
/-- The $\mathbb{R}$-submodule $\mathcal{M}_{\mathrm{bv}}(X, E)$ of $E$-valued vector measures of
bounded total variation on $X$. -/
noncomputable def boundedVariationSubmodule : Submodule ℝ (VectorMeasure X E) where
  carrier := {μ | HasBoundedVariation μ}
  add_mem' {μ ν} hμ hν := @instHasBoundedVariationAdd X E _ _ μ ν hμ hν
  zero_mem' := instHasBoundedVariationZero
  smul_mem' c μ hμ := @instHasBoundedVariationSMul X E _ _ ℝ _ _ c μ hμ

/-- Definitional carrier identity for `boundedVariationSubmodule X E`. -/
theorem boundedVariationSubmodule_def :
    (boundedVariationSubmodule X E : Set (VectorMeasure X E)) = {μ | HasBoundedVariation μ} := by
  rfl

/-- Membership in `boundedVariationSubmodule` is equivalent to `HasBoundedVariation`. -/
@[simp, grind =]
theorem mem_boundedVariationSubmodule {μ : VectorMeasure X E} :
    μ ∈ boundedVariationSubmodule X E ↔ HasBoundedVariation μ := by rfl

/-- For any scalar field $\mathbb{K}$ satisfying `RCLike` ($\mathbb{R}$ or $\mathbb{C}$), every
$\mathbb{K}$-valued vector measure has bounded variation, so
$\mathcal{M}_{\mathrm{bv}}(X, \mathbb{K}) = \top$. -/
@[simp]
theorem boundedVariationSubmodule_eq_top_of_rclike (𝕜 : Type*) [RCLike 𝕜] :
    boundedVariationSubmodule X 𝕜 = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ ↦ mem_boundedVariationSubmodule.mpr inferInstance

namespace boundedVariationSubmodule

/-- Every element of `boundedVariationSubmodule X E` has bounded variation. -/
instance instHasBoundedVariationCoe (μ : boundedVariationSubmodule X E) :
    HasBoundedVariation (μ : VectorMeasure X E) := μ.property

/-- The total-variation norm $\lVert \mu \rVert = |\mu|(X)$ on `boundedVariationSubmodule X E`. -/
noncomputable instance instNorm : Norm (boundedVariationSubmodule X E) where
  norm μ := (μ : VectorMeasure X E).variation.real Set.univ

/-- Definitional formula for the total-variation norm on `boundedVariationSubmodule X E`. -/
theorem norm_def (μ : boundedVariationSubmodule X E) :
    ‖μ‖ = (μ : VectorMeasure X E).variation.real Set.univ := by rfl

/-- `NormedSpace.Core` witness equipping `boundedVariationSubmodule X E` with the total-variation
norm over $\mathbb{R}$. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (boundedVariationSubmodule X E) where
  norm_nonneg _ := measureReal_nonneg
  norm_smul c μ := by simp [norm_def, variation_smul, measureReal_def]
  norm_triangle μ ν := by
    simp only [norm_def, Submodule.coe_add, measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (variation_add_le Set.univ)
  norm_eq_zero_iff μ := by
    rw [norm_def, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero, variation_eq_zero,
      ZeroMemClass.coe_eq_zero]

/-- `boundedVariationSubmodule X E` is a normed additive commutative group under the
total-variation norm. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (boundedVariationSubmodule X E) := .ofCore normedSpaceCore

/-- `boundedVariationSubmodule X E` is a real normed space under the total-variation norm. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (boundedVariationSubmodule X E) :=
  .ofCore normedSpaceCore

/-- The extended norm on `boundedVariationSubmodule X E` equals the variation on `Set.univ`. -/
@[simp, grind =]
theorem enorm_eq (μ : boundedVariationSubmodule X E) :
    ‖μ‖ₑ = (μ : VectorMeasure X E).variation Set.univ := by
  rw [← ofReal_norm, norm_def, ofReal_measureReal]

/-- The extended distance on `boundedVariationSubmodule X E` equals `etvDist`. -/
theorem edist_eq_etvDist (μ ν : boundedVariationSubmodule X E) :
    edist μ ν = etvDist (μ : VectorMeasure X E) (ν : VectorMeasure X E) := by
  rw [eDist_eq_eNorm_sub, enorm_eq, Submodule.coe_sub, etvDist]

/-- The metric distance on `boundedVariationSubmodule X E` equals $|\mu - \nu|(X)$. -/
theorem dist_eq (μ ν : boundedVariationSubmodule X E) :
    dist μ ν = ((μ : VectorMeasure X E) - (ν : VectorMeasure X E)).variation.real Set.univ := by
  rw [dist_eq_norm, norm_def, Submodule.coe_sub]

/-- For every $\mu \in \mathcal{M}_{\mathrm{bv}}(X, E)$ and $s \subseteq X$,
$\lVert \mu(s) \rVert \le \lVert \mu \rVert$. -/
theorem norm_apply_le (μ : boundedVariationSubmodule X E) (s : Set X) :
    ‖(μ : VectorMeasure X E) s‖ ≤ ‖μ‖ :=
  (norm_measure_le_variation).trans (measureReal_mono (subset_univ s))

/-- For every $\mu \in \mathcal{M}_{\mathrm{bv}}(X, E)$ and $s \subseteq X$,
$\mu.\mathrm{semivariation}(s) \le \lVert \mu \rVert_e$. -/
theorem semivariation_le_enorm (μ : boundedVariationSubmodule X E) (s : Set X) :
    (μ : VectorMeasure X E).semivariation s ≤ ‖μ‖ₑ := by
  rw [enorm_eq]
  exact semivariation_le_variation.trans (measure_mono (subset_univ s))

/-- For every $\mu \in \mathcal{M}_{\mathrm{bv}}(X, E)$ and $s \subseteq X$, the real value of the
semivariation on $s$ is bounded by $\lVert \mu \rVert$. -/
theorem semivariation_le_norm (μ : boundedVariationSubmodule X E) (s : Set X) :
    ((μ : VectorMeasure X E).semivariation s).toReal ≤ ‖μ‖ := by
  rw [norm_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (by simpa only [enorm_eq] using semivariation_le_enorm μ s)

/-- For every $\mu \in \mathcal{M}_{\mathrm{bv}}(X, E)$ and $s \subseteq X$,
$\lVert \mu(s) \rVert \le \lVert \mu \rVert_{\mathrm{sv}}(s)$. -/
theorem norm_apply_le_toReal_semivariation (μ : boundedVariationSubmodule X E) (s : Set X) :
    ‖(μ : VectorMeasure X E) s‖ ≤ ((μ : VectorMeasure X E).semivariation s).toReal := by
  rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  exact ENNReal.toReal_mono (semivariation_ne_top _ _) eNorm_apply_le_semivariation

/-- For every $\mu \in \mathcal{M}_{\mathrm{bv}}(X, E)$ and $s \subseteq X$,
$\lVert \mu \rVert_{\mathrm{sv}}(s) \le |\mu|(s)$ in $\mathbb{R}$. -/
theorem toReal_semivariation_le_variation_real (μ : boundedVariationSubmodule X E) (s : Set X) :
    ((μ : VectorMeasure X E).semivariation s).toReal ≤
      (μ : VectorMeasure X E).variation.real s := by
  rw [measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) semivariation_le_variation

/-- For every $\mu \in \mathcal{M}_{\mathrm{bv}}(X, E)$ and $s \subseteq X$,
$|\mu|(s) \le \lVert \mu \rVert$ in $\mathbb{R}$. -/
theorem variation_real_le_norm (μ : boundedVariationSubmodule X E) (s : Set X) :
    (μ : VectorMeasure X E).variation.real s ≤ ‖μ‖ := by
  rw [norm_def]
  exact measureReal_mono (subset_univ s)

private lemma sum_enorm_sub_limit_le {ι : Type*} (F : ℕ → boundedVariationSubmodule X E)
    (f : Set X → E)
    (hf_apply : ∀ s : Set X, Tendsto (fun n ↦ (F n : VectorMeasure X E) s) atTop (𝓝 (f s)))
    (I : Finset ι) (B : ι → Set X) (hB_disj : (I : Set ι).PairwiseDisjoint B)
    (n : ℕ) (C : ℝ≥0∞) (hC : ∀ᶠ m in atTop, edist (F n) (F m) ≤ C) :
    ∑ i ∈ I, ‖(F n : VectorMeasure X E) (B i) - f (B i)‖ₑ ≤ C := by
  classical
  let I' := I.filter (fun i ↦ B i ≠ ∅)
  have h_inj : Set.InjOn B (I' : Set ι) := fun i hi j hj hBij ↦ by
    simp only [I', Finset.coe_filter, Set.mem_ofPred_eq] at hi hj
    by_contra hij
    have hdisj : Disjoint (B i) (B j) :=
      hB_disj (Finset.mem_coe.mpr hi.1) (Finset.mem_coe.mpr hj.1) hij
    rw [hBij, disjoint_self, bot_eq_empty] at hdisj
    exact hj.2 hdisj
  have h_step : ∀ m : ℕ, ∑ i ∈ I, ‖(F n : VectorMeasure X E) (B i) -
        (F m : VectorMeasure X E) (B i)‖ₑ ≤ edist (F n) (F m) := fun m ↦ by
    have h_eq1 : ∑ i ∈ I, ‖(F n : VectorMeasure X E) (B i) - (F m : VectorMeasure X E) (B i)‖ₑ =
        ∑ i ∈ I', ‖(F n : VectorMeasure X E) (B i) - (F m : VectorMeasure X E) (B i)‖ₑ :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' ↦ by
        simp [show B i = ∅ by simpa [I', hi, Set.not_nonempty_iff_eq_empty] using hi']).symm
    have h_eq2 : ∑ i ∈ I', ‖(F n : VectorMeasure X E) (B i) - (F m : VectorMeasure X E) (B i)‖ₑ =
        ∑ p ∈ I'.image B, ‖(F n : VectorMeasure X E) p - (F m : VectorMeasure X E) p‖ₑ :=
      (Finset.sum_image (f := fun p ↦ ‖(F n : VectorMeasure X E) p -
        (F m : VectorMeasure X E) p‖ₑ) h_inj).symm
    rw [h_eq1, h_eq2, edist_eq_etvDist, etvDist]
    refine le_variation ((F n : VectorMeasure X E) - (F m : VectorMeasure X E))
      MeasurableSet.univ (fun t _ ↦ subset_univ t) fun p hp q hq hpq ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact hB_disj (Finset.mem_coe.mpr (Finset.filter_subset _ _ hi))
      (Finset.mem_coe.mpr (Finset.filter_subset _ _ hj)) (fun hij ↦ hpq (congrArg B hij))
  have h_lim : Tendsto (fun m ↦ ∑ i ∈ I, ‖(F n : VectorMeasure X E) (B i) -
      (F m : VectorMeasure X E) (B i)‖ₑ) atTop
      (𝓝 (∑ i ∈ I, ‖(F n : VectorMeasure X E) (B i) - f (B i)‖ₑ)) :=
    tendsto_finsetSum I fun i _ ↦
      (Continuous.tendsto (by fun_prop) _).comp (tendsto_const_nhds.sub (hf_apply (B i)))
  exact le_of_tendsto h_lim (hC.mono fun m hm ↦ (h_step m).trans hm)

/-- **Banach-space completeness of bounded-variation vector measures.** Whenever $E$ is complete,
`boundedVariationSubmodule X E` is complete under the total-variation norm. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (boundedVariationSubmodule X E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have h_lip : ∀ s : Set X,
      LipschitzWith 1 (fun μ : boundedVariationSubmodule X E ↦ (μ : VectorMeasure X E) s) :=
    fun s ↦ LipschitzWith.of_dist_le_mul fun μ ν ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      simpa only [Submodule.coe_sub, sub_apply] using norm_apply_le (μ - ν) s
  have h_uc : UniformContinuous
      (fun μ : boundedVariationSubmodule X E ↦ (⇑(μ : VectorMeasure X E) : Set X → E)) :=
    uniformContinuous_pi.mpr fun s ↦ (h_lip s).uniformContinuous
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (h_uc.comp_cauchySeq hF)
  have hf_apply : ∀ s : Set X, Tendsto (fun n ↦ (F n : VectorMeasure X E) s) atTop (𝓝 (f s)) :=
    tendsto_pi_nhds.mp hf
  have hf_empty : f ∅ = 0 := tendsto_nhds_unique (hf_apply ∅) (by simp)
  have hf_not_meas : ∀ ⦃s : Set X⦄, ¬ MeasurableSet s → f s = 0 := fun s hs ↦
    tendsto_nhds_unique (hf_apply s) (by simp [not_measurable _ hs])
  have hf_iUnion : ∀ ⦃B : ℕ → Set X⦄, (∀ i, MeasurableSet (B i)) → Pairwise (Disjoint on B) →
      HasSum (fun i ↦ f (B i)) (f (⋃ i, B i)) := fun B hB_meas hB_disj ↦ by
    rw [HasSum, Metric.tendsto_nhds]
    intro ε hε
    have hε3_nn : 0 ≤ ε / 3 := by positivity
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hF (ENNReal.ofReal (ε / 3))
      (ENNReal.ofReal_pos.mpr (by linarith))
    have hN_ev : ∀ᶠ m in atTop, edist (F N) (F m) ≤ ENNReal.ofReal (ε / 3) :=
      Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN N le_rfl m hm).le⟩
    have hFN_sum := (F N : VectorMeasure X E).m_iUnion hB_meas hB_disj
    rw [HasSum, Metric.tendsto_nhds] at hFN_sum
    refine (hFN_sum (ε / 3) (by linarith)).mono fun I hI ↦ ?_
    have h_part := sum_enorm_sub_limit_le F f hf_apply I B
      (fun i _ j _ hij ↦ hB_disj hij) N _ hN_ev
    have h_univ_B : ‖(F N : VectorMeasure X E) (⋃ i, B i) - f (⋃ i, B i)‖ₑ ≤
        ENNReal.ofReal (ε / 3) := by
      simpa using sum_enorm_sub_limit_le F f hf_apply ({0} : Finset ℕ) (fun _ ↦ ⋃ i, B i)
        (by simp [Set.PairwiseDisjoint]) N _ hN_ev
    have h_part_real : ‖∑ i ∈ I, (f (B i) - (F N : VectorMeasure X E) (B i))‖ ≤ ε / 3 := by
      refine (norm_sum_le _ _).trans ((ENNReal.ofReal_le_ofReal_iff hε3_nn).mp ?_)
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      simpa only [ofReal_norm, eNorm_sub_rev] using h_part
    have h_univ_real : ‖(F N : VectorMeasure X E) (⋃ i, B i) - f (⋃ i, B i)‖ ≤ ε / 3 := by
      rw [← ofReal_norm] at h_univ_B
      exact (ENNReal.ofReal_le_ofReal_iff hε3_nn).mp h_univ_B
    rw [dist_eq_norm] at hI ⊢
    have h_eq : (∑ i ∈ I, f (B i)) - f (⋃ i, B i) =
        (∑ i ∈ I, (f (B i) - (F N : VectorMeasure X E) (B i))) +
        ((∑ i ∈ I, (F N : VectorMeasure X E) (B i)) - (F N : VectorMeasure X E) (⋃ i, B i)) +
        ((F N : VectorMeasure X E) (⋃ i, B i) - f (⋃ i, B i)) := by
      rw [Finset.sum_sub_distrib]; abel
    exact (h_eq ▸ norm_add₃_le).trans_lt (by linarith)
  let μ : VectorMeasure X E := ⟨f, hf_empty, hf_not_meas, hf_iUnion⟩
  have h_etv_le : ∀ n : ℕ, ∀ C : ℝ≥0∞, (∀ᶠ m in atTop, edist (F n) (F m) ≤ C) →
      etvDist (F n : VectorMeasure X E) μ ≤ C := fun n C hC ↦ by
    rw [etvDist_eq_iSup_finPartition_eNorm]
    refine iSup_le fun P ↦ sum_enorm_sub_limit_le F f hf_apply P.parts Subtype.val
      (fun a ha b hb hab ↦ (disjoint_subtype_iff (fun _ _ hs ht ↦ hs.inter ht) _).mp
        (P.disjoint ha hb hab)) n C hC
  obtain ⟨N₀, hN₀⟩ := EMetric.cauchySeq_iff.mp hF 1 zero_lt_one
  have h_etv_N₀ : etvDist (F N₀ : VectorMeasure X E) μ ≤ 1 :=
    h_etv_le N₀ 1 (Filter.eventually_atTop.mpr ⟨N₀, fun m hm ↦ (hN₀ N₀ le_rfl m hm).le⟩)
  have hμ_bv : HasBoundedVariation μ := ⟨by
    rw [show μ = (F N₀ : VectorMeasure X E) - ((F N₀ : VectorMeasure X E) - μ) by abel]
    refine (variation_sub_le Set.univ).trans_lt ?_
    rw [add_apply, ENNReal.add_lt_top]
    exact ⟨measure_lt_top _ _, h_etv_N₀.trans_lt ENNReal.one_lt_top⟩⟩
  refine ⟨⟨μ, hμ_bv⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hε2_nn : 0 ≤ ε / 2 := by positivity
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hF (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (by linarith))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h_le := h_etv_le n _ (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN n hn m hm).le⟩)
  rw [dist_eq_norm]
  have h_norm : ‖F n - ⟨μ, hμ_bv⟩‖ ≤ ε / 2 :=
    (ENNReal.ofReal_le_ofReal_iff hε2_nn).mp (by rwa [ofReal_norm, enorm_eq])
  linarith

end boundedVariationSubmodule

end BoundedVariationSubmodule

/-! ### Harmonic diagonal measure in $\ell^2(\mathbb{N}; \mathbb{R})$ of infinite variation -/

section HarmonicLp2Witness

/-- The shifted inverse-square series $\sum_{k=0}^\infty (1 / (k + 1))^2$ is summable in
$\mathbb{R}$. -/
theorem summable_harmonic_sq : Summable (fun k : ℕ ↦ (1 / (k + 1 : ℝ)) ^ 2) := by
  simpa only [Nat.cast_add, Nat.cast_one, one_div_pow] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

/-- For any subset $S \subseteq \mathbb{N}$, the restricted inverse-square family
$k \in S \mapsto (1 / (k + 1))^2$ is summable in $\mathbb{R}$. -/
theorem summable_harmonic_sq_subtype (S : Set ℕ) :
    Summable (fun k : S ↦ (1 / ((k : ℕ) + 1 : ℝ)) ^ 2) :=
  summable_harmonic_sq.comp_injective Subtype.val_injective

private lemma memℓp_harmonicIndicator (S : Set ℕ) :
    Memℓp (S.indicator (fun k : ℕ ↦ 1 / (k + 1 : ℝ))) 2 := by
  have h_univ : Memℓp (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) 2 := by
    refine memℓp_gen ?_
    have h_eq : (fun k : ℕ ↦ ‖1 / (k + 1 : ℝ)‖ ^ (2 : ℝ≥0∞).toReal) =
        fun k : ℕ ↦ (1 / (k + 1 : ℝ)) ^ 2 := by
      ext k; rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat, Real.rpow_two]
    exact h_eq ▸ summable_harmonic_sq
  refine h_univ.mono fun k ↦ ?_
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk, Real.norm_of_nonneg (by positivity)]
  · rw [indicator_of_notMem hk, norm_zero]; positivity

private lemma hasSum_harmonicIndicator {A : ℕ → Set ℕ} (hA_disj : Pairwise (Disjoint on A)) :
    HasSum
      (fun j ↦ (⟨(A j).indicator (fun k : ℕ ↦ 1 / (k + 1 : ℝ)), memℓp_harmonicIndicator (A j)⟩ :
        lp (fun _ : ℕ ↦ ℝ) 2))
      ⟨(⋃ j, A j).indicator (fun k : ℕ ↦ 1 / (k + 1 : ℝ)),
        memℓp_harmonicIndicator (⋃ j, A j)⟩ := by
  classical
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  let g : ℕ → ℝ := fun k ↦ (1 / (k + 1 : ℝ)) ^ 2
  have hg_sum := summable_harmonic_sq.hasSum
  rw [HasSum, Metric.tendsto_nhds] at hg_sum
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hg_sum (ε ^ 2 / 2) (by positivity))
  have hK_tail : ∑' k, g k - ∑ k ∈ K, g k < ε ^ 2 / 2 := by
    have h1 := hK K Subset.rfl
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact (le_abs_self _).trans_lt h1
  choose jOf hjOf using fun k (hk : k ∈ ⋃ j, A j) ↦ mem_iUnion.mp hk
  let J₀ : Finset ℕ := (K.filter (fun k ↦ k ∈ ⋃ j, A j)).image
    (fun k ↦ if hk : k ∈ ⋃ j, A j then jOf k hk else 0)
  refine Filter.eventually_atTop.mpr ⟨J₀, fun J hJ ↦ ?_⟩
  rw [dist_eq_norm]
  set d : lp (fun _ : ℕ ↦ ℝ) 2 :=
    (∑ j ∈ J, ⟨(A j).indicator (fun k : ℕ ↦ 1 / (k + 1 : ℝ)), memℓp_harmonicIndicator (A j)⟩) -
      ⟨(⋃ j, A j).indicator (fun k : ℕ ↦ 1 / (k + 1 : ℝ)),
        memℓp_harmonicIndicator (⋃ j, A j)⟩
  let B : Set ℕ := (⋃ j, A j) \ (⋃ j ∈ J, A j)
  have hd_eq : ∀ k : ℕ, (d : ℕ → ℝ) k = -B.indicator (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) k := fun k ↦ by
    have hval : (d : ℕ → ℝ) k = (∑ j ∈ J, (A j).indicator (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) k) -
        (⋃ j, A j).indicator (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) k := by
      simp [d]
    rw [hval]
    by_cases hkU : k ∈ ⋃ j, A j
    · obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hkU
      rw [indicator_of_mem hkU]
      by_cases hj₀J : j₀ ∈ J
      · have hkB : k ∉ B := fun h ↦ h.2 (mem_biUnion hj₀J hj₀)
        rw [Finset.sum_eq_single j₀, indicator_of_mem hj₀, sub_self, indicator_of_notMem hkB,
          neg_zero]
        · exact fun j _ hne ↦ indicator_of_notMem
            (Disjoint.notMem_of_mem_left (hA_disj hne.symm) hj₀) _
        · exact fun hnot ↦ (hnot hj₀J).elim
      · have hk_not_UJ : k ∉ ⋃ j ∈ J, A j := fun hkUJ ↦ by
          obtain ⟨j, hjJ, hkj⟩ := mem_iUnion₂.mp hkUJ
          exact hj₀J ((by_contra fun hne ↦
            Disjoint.notMem_of_mem_left (hA_disj hne) hkj hj₀ : j = j₀) ▸ hjJ)
        have h0 : ∑ j ∈ J, (A j).indicator (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) k = 0 :=
          Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem
            (fun hkj ↦ hk_not_UJ (mem_biUnion hj hkj)) _
        have hkB : k ∈ B := ⟨hkU, hk_not_UJ⟩
        rw [h0, zero_sub, indicator_of_mem hkB]
    · have h_notin : ∀ j, k ∉ A j := fun j hj ↦ hkU (mem_iUnion.mpr ⟨j, hj⟩)
      have hkB : k ∉ B := fun h ↦ hkU h.1
      simp [hkU, h_notin, hkB]
  have hd_zero_on_K : ∀ k ∈ K, (d : ℕ → ℝ) k = 0 := fun k hkK ↦ by
    rw [hd_eq k, neg_eq_zero]
    refine indicator_of_notMem (fun hkB : k ∈ B ↦ hkB.2 ?_) _
    have hj_mem : jOf k hkB.1 ∈ J :=
      hJ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkK, hkB.1⟩, by simp [hkB.1]⟩)
    exact mem_biUnion hj_mem (hjOf k hkB.1)
  have hd_bound : ∀ k : ℕ, ‖(d : ℕ → ℝ) k‖ ≤ 1 / (k + 1 : ℝ) := fun k ↦ by
    rw [hd_eq k, norm_neg]
    by_cases hk : k ∈ B
    · rw [indicator_of_mem hk, Real.norm_of_nonneg (by positivity)]
    · rw [indicator_of_notMem hk, norm_zero]; positivity
  have h_norm_le : ‖d‖ ≤ ε / Real.sqrt 2 := by
    refine lp.norm_le_of_forall_sum_le (by simp) (by positivity) fun F ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, div_pow, Real.sq_sqrt zero_le_two]
    have hF_eq : ∑ k ∈ F, ‖(d : ℕ → ℝ) k‖ ^ 2 = ∑ k ∈ F \ K, ‖(d : ℕ → ℝ) k‖ ^ 2 :=
      (Finset.sum_subset Finset.sdiff_subset fun k hkF hkFK ↦ by
        simp [hd_zero_on_K k (by simpa [hkF] using hkFK)]).symm
    have hF_le : ∑ k ∈ F \ K, ‖(d : ℕ → ℝ) k‖ ^ 2 ≤ ∑ k ∈ F \ K, g k :=
      Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hd_bound k) 2
    have h_union : ∑ k ∈ K, g k + ∑ k ∈ F \ K, g k ≤ ∑' k, g k := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      exact summable_harmonic_sq.sum_le_tsum (K ∪ (F \ K)) (fun _ _ ↦ sq_nonneg _)
    linarith
  exact h_norm_le.trans_lt (div_lt_self hε (by rw [Real.lt_sqrt zero_le_one]; norm_num))

/-- **Harmonic diagonal vector measure in $\ell^2(\mathbb{N}; \mathbb{R})$.** Sends each subset
$S \subseteq \mathbb{N}$ to $(\mathbf{1}_S(k) / (k + 1))_{k \in \mathbb{N}}$ in
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def harmonicLp2Measure : VectorMeasure ℕ (lp (fun _ : ℕ ↦ ℝ) 2) where
  measureOf' S := ⟨S.indicator (fun k : ℕ ↦ 1 / (k + 1 : ℝ)), memℓp_harmonicIndicator S⟩
  empty' := by ext k; simp
  not_measurable' _ hS := (hS trivial).elim
  m_iUnion' _ _ hA_disj := hasSum_harmonicIndicator hA_disj

/-- Underlying sequence representation of `harmonicLp2Measure S` in $\mathbb{R}^{\mathbb{N}}$. -/
theorem harmonicLp2Measure_coeFn (S : Set ℕ) :
    (harmonicLp2Measure S : ℕ → ℝ) = S.indicator (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) := by rfl

/-- Evaluating `harmonicLp2Measure S` at coordinate $k \in \mathbb{N}$ yields $1 / (k + 1)$ when
$k \in S$ and $0$ otherwise. -/
@[simp, grind =]
theorem harmonicLp2Measure_apply_coe (S : Set ℕ) (k : ℕ) :
    (harmonicLp2Measure S : ℕ → ℝ) k = S.indicator (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) k := by rfl

/-- Squared $\ell^2$-norm formula $\lVert \mu_{\mathrm{harm}}(S) \rVert^2 =
\sum_{k \in S} (1 / (k + 1))^2$ for any subset $S \subseteq \mathbb{N}$. -/
theorem norm_sq_harmonicLp2Measure_apply (S : Set ℕ) :
    ‖harmonicLp2Measure S‖ ^ 2 = ∑' k : S, (1 / ((k : ℕ) + 1 : ℝ)) ^ 2 := by
  have hrpow := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (harmonicLp2Measure S)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hrpow
  have h_eq : (fun i : ℕ ↦ ‖(harmonicLp2Measure S : ℕ → ℝ) i‖ ^ 2) =
      S.indicator (fun k : ℕ ↦ (1 / (k + 1 : ℝ)) ^ 2) := by
    ext k; rw [harmonicLp2Measure_apply_coe]
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk, indicator_of_mem hk, Real.norm_of_nonneg (by positivity)]
    · rw [indicator_of_notMem hk, indicator_of_notMem hk, norm_zero, sq, zero_mul]
  rw [hrpow, h_eq, ← tsum_subtype S (fun k : ℕ ↦ (1 / (k + 1 : ℝ)) ^ 2)]

/-- Exact $\ell^2$-norm formula $\lVert \mu_{\mathrm{harm}}(S) \rVert =
\sqrt{\sum_{k \in S} (1 / (k + 1))^2}$ for any subset $S \subseteq \mathbb{N}$. -/
theorem norm_harmonicLp2Measure_apply (S : Set ℕ) :
    ‖harmonicLp2Measure S‖ = Real.sqrt (∑' k : S, (1 / ((k : ℕ) + 1 : ℝ)) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (harmonicLp2Measure S)), norm_sq_harmonicLp2Measure_apply]

/-- On a singleton $\{n\}$, `harmonicLp2Measure` evaluates to `lp.single 2 n (1 / (n + 1))`. -/
@[simp]
theorem harmonicLp2Measure_singleton (n : ℕ) :
    harmonicLp2Measure {n} = lp.single 2 n (1 / (n + 1 : ℝ)) := by
  ext k; by_cases hkn : k = n <;> simp [hkn]

/-- The $\ell^2$-norm of `harmonicLp2Measure` on $\{n\}$ equals $1 / (n + 1)$. -/
theorem norm_harmonicLp2Measure_singleton (n : ℕ) :
    ‖harmonicLp2Measure {n}‖ = 1 / (n + 1 : ℝ) := by
  rw [harmonicLp2Measure_singleton, lp.norm_single (by simp), Real.norm_of_nonneg (by positivity)]

/-- The global semivariation of `harmonicLp2Measure` on `Set.univ` equals
$\mathrm{ofReal}\bigl(\sqrt{\sum_{k=0}^\infty (1 / (k + 1))^2}\bigr)$. -/
theorem semivariation_harmonicLp2Measure_univ_eq :
    harmonicLp2Measure.semivariation Set.univ =
      ENNReal.ofReal (Real.sqrt (∑' k : ℕ, (1 / (k + 1 : ℝ)) ^ 2)) := by
  have h_univ_norm : ‖harmonicLp2Measure Set.univ‖ₑ =
      ENNReal.ofReal (Real.sqrt (∑' k : ℕ, (1 / (k + 1 : ℝ)) ^ 2)) := by
    rw [← ofReal_norm, norm_harmonicLp2Measure_apply]
    congr 2; exact tsum_univ (fun k : ℕ ↦ (1 / (k + 1 : ℝ)) ^ 2)
  rw [← h_univ_norm]
  refine le_antisymm ?_ eNorm_apply_le_semivariation
  rw [semivariation_def]
  refine iSup₂_le fun ℓ hℓ ↦ ?_
  rw [Set.mem_ofPred_eq] at hℓ
  let σ : SignedMeasure ℕ := harmonicLp2Measure.mapRange (ℓ : _ →+ ℝ) ℓ.continuous
  refine forall_lt_iff_le.mp fun a ha ↦ ?_
  obtain ⟨P, _, hP_disj, hP_meas, hP_sum⟩ := exists_lt_sum_of_lt_variation σ MeasurableSet.univ ha
  classical
  let Ppos := P.filter (fun p ↦ 0 ≤ σ p)
  let Pneg := P.filter (fun p ↦ ¬ 0 ≤ σ p)
  let Apos : Set ℕ := ⋃ p ∈ Ppos, p
  let Aneg : Set ℕ := ⋃ p ∈ Pneg, p
  have hA_disj : Disjoint Apos Aneg := by
    simp only [Apos, Aneg, disjoint_iUnion_left, disjoint_iUnion_right]
    intro q hq p hp
    exact hP_disj (Finset.mem_coe.mpr (Finset.filter_subset _ _ hp))
      (Finset.mem_coe.mpr (Finset.filter_subset _ _ hq))
      (fun h_eq ↦ (Finset.mem_filter.mp hq).2 (h_eq ▸ (Finset.mem_filter.mp hp).2))
  have h_pos_eq : σ Apos = ∑ p ∈ Ppos, |σ p| := by
    change σ (⋃ p ∈ Ppos, id p) = _
    rw [σ.of_biUnion_finset (hP_disj.subset (Finset.filter_subset _ _))
      fun p hp ↦ hP_meas p (Finset.filter_subset _ _ hp)]
    exact Finset.sum_congr rfl fun p hp ↦ (abs_of_nonneg (Finset.mem_filter.mp hp).2).symm
  have h_neg_eq : -σ Aneg = ∑ p ∈ Pneg, |σ p| := by
    change -σ (⋃ p ∈ Pneg, id p) = _
    rw [σ.of_biUnion_finset (hP_disj.subset (Finset.filter_subset _ _))
      fun p hp ↦ hP_meas p (Finset.filter_subset _ _ hp), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p hp ↦
      (abs_of_nonpos (le_of_not_ge (Finset.mem_filter.mp hp).2)).symm
  have h_tot : ∑ p ∈ P, ‖σ p‖ₑ = ENNReal.ofReal (σ Apos - σ Aneg) := by
    have h_abs : ∑ p ∈ P, |σ p| = σ Apos - σ Aneg := by
      rw [← Finset.sum_filter_add_sum_filter_not P (fun p ↦ 0 ≤ σ p), ← h_pos_eq, ← h_neg_eq,
        sub_eq_add_neg]
    rw [← h_abs, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← ofReal_norm, Real.norm_eq_abs]
  have h_diff_norm : ‖harmonicLp2Measure Apos - harmonicLp2Measure Aneg‖ ≤
      ‖harmonicLp2Measure Set.univ‖ := by
    refine lp.norm_mono (by simp) fun k ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, harmonicLp2Measure_apply_coe, harmonicLp2Measure_apply_coe,
      harmonicLp2Measure_apply_coe, indicator_univ]
    by_cases hk1 : k ∈ Apos
    · rw [indicator_of_mem hk1, indicator_of_notMem (Disjoint.notMem_of_mem_left hA_disj hk1),
        sub_zero]
    · by_cases hk2 : k ∈ Aneg
      · rw [indicator_of_notMem hk1, indicator_of_mem hk2, zero_sub, norm_neg]
      · rw [indicator_of_notMem hk1, indicator_of_notMem hk2, sub_self, norm_zero]; positivity
  have h_lin : ENNReal.ofReal (σ Apos - σ Aneg) ≤ ‖harmonicLp2Measure Set.univ‖ₑ := by
    rw [show σ Apos - σ Aneg = ℓ (harmonicLp2Measure Apos - harmonicLp2Measure Aneg) by simp [σ]]
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    rw [← Real.norm_eq_abs, ofReal_norm]
    calc ‖ℓ (harmonicLp2Measure Apos - harmonicLp2Measure Aneg)‖ₑ
      _ ≤ ‖ℓ‖ₑ * ‖harmonicLp2Measure Apos - harmonicLp2Measure Aneg‖ₑ := ℓ.le_opENorm _
      _ ≤ 1 * ‖harmonicLp2Measure Set.univ‖ₑ := by
          refine mul_le_mul' hℓ ?_
          rwa [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
      _ = ‖harmonicLp2Measure Set.univ‖ₑ := one_mul _
  exact hP_sum.trans_le (h_tot ▸ h_lin)

/-- The real value of the global semivariation of `harmonicLp2Measure` on `Set.univ` is bounded by
$\sqrt{\sum_{k=0}^\infty (1 / (k + 1))^2}$. -/
theorem semivariation_harmonicLp2Measure_univ_le :
    (harmonicLp2Measure.semivariation Set.univ).toReal ≤
      Real.sqrt (∑' k : ℕ, (1 / (k + 1 : ℝ)) ^ 2) := by
  rw [semivariation_harmonicLp2Measure_univ_eq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- **Infinite total variation of the harmonic $\ell^2(\mathbb{N})$ measure.** While
`harmonicLp2Measure` is countably additive and has finite semivariation, its total variation on
`Set.univ` equals $\infty$. -/
@[simp]
theorem variation_harmonicLp2Measure_univ_eq_top :
    harmonicLp2Measure.variation Set.univ = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop r).exists
  let P : Finset (Set ℕ) := (Finset.range N).image (fun n : ℕ ↦ ({n} : Set ℕ))
  have hP_disj : (P : Set (Set ℕ)).PairwiseDisjoint id := fun s hs t ht hst ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht
    exact disjoint_singleton.mpr fun hmn ↦ hst (congrArg singleton hmn)
  have h_sum : ∑ p ∈ P, ‖harmonicLp2Measure p‖ₑ =
      ENNReal.ofReal (∑ n ∈ Finset.range N, 1 / (n + 1 : ℝ)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ singleton_injective h),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← ofReal_norm, norm_harmonicLp2Measure_singleton]
  calc (r : ℝ≥0∞)
    _ = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (∑ n ∈ Finset.range N, 1 / (n + 1 : ℝ)) := ENNReal.ofReal_le_ofReal hN
    _ = ∑ p ∈ P, ‖harmonicLp2Measure p‖ₑ := h_sum.symm
    _ ≤ harmonicLp2Measure.variation Set.univ :=
        le_variation harmonicLp2Measure MeasurableSet.univ (fun t _ ↦ subset_univ t) hP_disj

/-- `harmonicLp2Measure` does not have bounded variation. -/
theorem not_hasBoundedVariation_harmonicLp2Measure :
    ¬ HasBoundedVariation harmonicLp2Measure := by
  simp

/-- Non-vacuity positive witness on $\ell^2(\mathbb{N}; \mathbb{R})$: the Dirac measure at $0$ with
mass $e_0 = \mathrm{single}\;2\;0\;1$ is a nonzero vector measure of bounded variation $1$. -/
theorem exists_ne_zero_hasBoundedVariation_lp2 :
    ∃ μ : VectorMeasure ℕ (lp (fun _ : ℕ ↦ ℝ) 2),
      μ ≠ 0 ∧ HasBoundedVariation μ ∧ μ.variation Set.univ = 1 := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ₑ = 1 := by rw [← ofReal_norm]; simp [e₀]
  refine ⟨dirac 0 e₀, fun h0 ↦ ?_, inferInstance, ?_⟩
  · have h_app : (dirac 0 e₀ Set.univ : ℕ → ℝ) 0 = 0 := by simp [h0]
    rw [dirac_apply_of_mem MeasurableSet.univ (mem_univ 0)] at h_app
    simp [e₀] at h_app
  · rw [variation_dirac, _root_.smul_apply, Measure.dirac_apply_of_mem (mem_univ 0),
      he₀_norm, smul_eq_mul, mul_one]

/-- Non-vacuity negative witness on $\ell^2(\mathbb{N}; \mathbb{R})$: there exists a countably
additive $\ell^2(\mathbb{N}; \mathbb{R})$-valued vector measure without bounded variation. -/
theorem exists_not_hasBoundedVariation_lp2 :
    ∃ μ : VectorMeasure ℕ (lp (fun _ : ℕ ↦ ℝ) 2), ¬ HasBoundedVariation μ :=
  ⟨harmonicLp2Measure, not_hasBoundedVariation_harmonicLp2Measure⟩

/-- The bounded-variation submodule $\mathcal{M}_{\mathrm{bv}}(\mathbb{N}, \ell^2(\mathbb{N};
\mathbb{R}))$ is a proper subspace of all $\ell^2(\mathbb{N}; \mathbb{R})$-valued vector
measures. -/
theorem boundedVariationSubmodule_lp2_ne_top :
    boundedVariationSubmodule ℕ (lp (fun _ : ℕ ↦ ℝ) 2) ≠ ⊤ := fun h_top ↦
  not_hasBoundedVariation_harmonicLp2Measure
    (mem_boundedVariationSubmodule.mp (h_top ▸ trivial))

end HarmonicLp2Witness

end MeasureTheory.VectorMeasure

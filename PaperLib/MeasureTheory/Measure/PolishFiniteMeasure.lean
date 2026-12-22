module

public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Polishness, Separability, and Giry–Borel Coincidence on Finite Measures

This module establishes the narrow topological, Borel, and Polish structure of
`MeasureTheory.FiniteMeasure X` equipped with the topology of weak convergence against bounded
continuous nonnegative functions and the Giry subtype `MeasurableSpace`, extending
`TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel` and
`PaperLib.MeasureTheory.Constructions.SuslinProbability`:

1. **Topological and Borel permanence on binary disjoint unions** (`X ⊕ Y`):
   `PseudoMetrizableSpace`, `T0Space`, `MetrizableSpace`, `OpensMeasurableSpace`, `BorelSpace`,
   and `HasOuterApproxClosed` instances on `X ⊕ Y`.
2. **Global closed embedding into `ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)`**:
   the canonical augmented mass–law map `MeasureTheory.FiniteMeasure.toMassAugmentedProbability`
   sending `μ` to `(μ.mass, μ.augmentedProbability)` where
   `μ.augmentedProbability = (1 + μ(X))⁻¹ • (Sum.inl_* μ + δ_{Sum.inr ()})`. Because
   `1 + μ.mass > 0` unconditionally and `{Sum.inr ()}` is clopen in `X ⊕ Unit`, this map is
   globally smooth across `μ = 0` (even when `X` is empty) and defines a Giry-measurable closed
   topological embedding on any topological space `X` with measurable open sets.
3. **Separability, metrizability, Polishness, Giry–Borel coincidence, and polar homeomorphism**:
   narrow separability, second countability, and metrizability on separable pseudometrizable
   spaces, `PolishSpace (FiniteMeasure X)` on Polish Borel spaces, Giry–Borel coincidence
   `BorelSpace (FiniteMeasure X)` (and iterated synthesis of `PolishSpace` and `BorelSpace` on
   `ProbabilityMeasure (FiniteMeasure X)`), the polar homeomorphism
   `{μ : FiniteMeasure X // μ ≠ 0} ≃ₜ ProbabilityMeasure X × Set.Ioi (0 : ℝ≥0)`, and nontriviality
   witnesses on `ℝ`.

## Main declarations

- `Sum.instPseudoMetrizableSpace`, `Sum.instT0Space`, `Sum.instMetrizableSpace`,
  `Sum.instOpensMeasurableSpace`, `Sum.instBorelSpace`, `Sum.instHasOuterApproxClosed`:
  topological and Borel permanence under binary disjoint unions.
- `MeasureTheory.FiniteMeasure.augmentedProbability`,
  `MeasureTheory.FiniteMeasure.toMassAugmentedProbability`,
  `MeasureTheory.FiniteMeasure.range_toMassAugmentedProbability`,
  `MeasureTheory.FiniteMeasure.isEmbedding_toMassAugmentedProbability`,
  `MeasureTheory.FiniteMeasure.isClosedEmbedding_toMassAugmentedProbability`:
  the one-point augmented mass–law map and its closed topological embedding.
- `Continuous.measurable_finiteMeasure`,
  `Topology.IsInducing.opensMeasurableSpace_finiteMeasure`,
  `Topology.IsInducing.borelSpace_finiteMeasure`,
  `MeasureTheory.FiniteMeasure.instSecondCountableTopologyOfOpensMeasurableSpace`,
  `MeasureTheory.FiniteMeasure.instSeparableSpaceOfOpensMeasurableSpace`,
  `MeasureTheory.FiniteMeasure.instPseudoMetrizableSpace`,
  `MeasureTheory.FiniteMeasure.instMetrizableSpace`,
  `MeasureTheory.FiniteMeasure.instPolishSpace`,
  `MeasureTheory.FiniteMeasure.instBorelSpaceOfHereditarilyLindelof`,
  `MeasureTheory.FiniteMeasure.instBorelSpace`,
  `MeasureTheory.FiniteMeasure.measurableSpace_eq_borel`,
  `MeasureTheory.FiniteMeasure.measurable_iff_forall_measurableSet_apply`,
  `MeasureTheory.FiniteMeasure.measurable_borel_iff_forall_measurableSet_apply`,
  `MeasureTheory.FiniteMeasure.polishSpace_and_borelSpace_probabilityMeasure`:
  Giry measurability of continuous maps, separability, second countability, metrizability,
  Polishness, and Giry–Borel coincidence for `FiniteMeasure X` and
  `ProbabilityMeasure (FiniteMeasure X)`.
- `MeasureTheory.FiniteMeasure.neZeroHomeomorphProbabilityMeasureProdIoi`,
  `MeasureTheory.FiniteMeasure.instNontrivial`,
  `MeasureTheory.FiniteMeasure.nontrivial_finiteMeasure_real`,
  `MeasureTheory.FiniteMeasure.instNontrivialProbabilityMeasure`,
  `MeasureTheory.FiniteMeasure.nontrivial_probabilityMeasure_finiteMeasure_real`:
  polar homeomorphism on nonzero finite measures and non-vacuity witnesses.

## References

* Jasper Hoeksema, Oliver Tse, *Generalized gradient structures for measure-valued population
  dynamics and their large-population limit*, arXiv:2207.00853 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory MeasurableSpace
  BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction Uniformity

/-! ### Part 1: Topological and Borel Instances on Disjoint Unions -/

section SumInstances

variable {X Y : Type*}

private lemma toTopologicalSpace_sum_uniformSpace [uX : UniformSpace X] [uY : UniformSpace Y] :
    @UniformSpace.toTopologicalSpace (X ⊕ Y) Sum.instUniformSpace =
      @instTopologicalSpaceSum X Y uX.toTopologicalSpace uY.toTopologicalSpace :=
  TopologicalSpace.ext_nhds fun _ ↦ rfl

/-- The disjoint union of two pseudometrizable spaces is pseudometrizable. -/
instance Sum.instPseudoMetrizableSpace [TopologicalSpace X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] : PseudoMetrizableSpace (X ⊕ Y) := by
  let uX : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have : (𝓤 X).IsCountablyGenerated := pseudoMetrizableSpaceUniformity_countably_generated X
  let uY : UniformSpace Y := pseudoMetrizableSpaceUniformity Y
  have : (𝓤 Y).IsCountablyGenerated := pseudoMetrizableSpaceUniformity_countably_generated Y
  exact ⟨⟨Sum.instUniformSpace, toTopologicalSpace_sum_uniformSpace, inferInstance⟩⟩

/-- The disjoint union of two `T₀` topological spaces is `T₀`. -/
instance Sum.instT0Space [TopologicalSpace X] [T0Space X] [TopologicalSpace Y] [T0Space Y] :
    T0Space (X ⊕ Y) := by
  rw [t0Space_iff_inseparable]
  rintro (x₁ | y₁) (x₂ | y₂) h
  · congr 1
    exact Inseparable.eq ((Topology.IsEmbedding.inl (X := X) (Y := Y)).inseparable_iff.mp h)
  · exfalso
    have hmem := h.mem_open_iff (isOpen_range_inl (X := X) (Y := Y))
    exact absurd (hmem.mp ⟨x₁, rfl⟩) (by simp)
  · exfalso
    have hmem := h.mem_open_iff (isOpen_range_inr (X := X) (Y := Y))
    exact absurd (hmem.mp ⟨y₁, rfl⟩) (by simp)
  · congr 1
    exact Inseparable.eq ((Topology.IsEmbedding.inr (X := X) (Y := Y)).inseparable_iff.mp h)

/-- The disjoint union of two metrizable spaces is metrizable. -/
instance Sum.instMetrizableSpace [TopologicalSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y] : MetrizableSpace (X ⊕ Y) where

/-- If open sets are measurable in `X` and `Y`, then open sets are measurable in `X ⊕ Y`. -/
instance Sum.instOpensMeasurableSpace [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] :
    OpensMeasurableSpace (X ⊕ Y) := by
  refine opensMeasurableSpace_iff_forall_measurableSet.mpr fun s hs ↦ ?_
  rw [isOpen_sum_iff] at hs
  exact ⟨hs.1.measurableSet, hs.2.measurableSet⟩

private lemma borel_measurableSet_inl_image [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] {s : Set X} (hs : MeasurableSet s) :
    @MeasurableSet (X ⊕ Y) (borel (X ⊕ Y)) (Sum.inl '' s) := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    exact GenerateMeasurable.basic _ (isOpenMap_inl U hU)
  | compl t _ iht =>
    have hcompl : (Sum.inl '' (tᶜ : Set X) : Set (X ⊕ Y)) =
        (range (Sum.inl : X → X ⊕ Y)) \ (Sum.inl '' t) := by
      ext (x | y) <;> simp
    rw [hcompl]
    exact @MeasurableSet.diff _ (borel (X ⊕ Y)) _ _
      (GenerateMeasurable.basic _ isOpen_range_inl) iht
  | iUnion f _ _ ihf =>
    rw [image_iUnion]
    exact @MeasurableSet.iUnion _ _ (borel (X ⊕ Y)) _ _ ihf

private lemma borel_measurableSet_inr_image [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s : Set Y} (hs : MeasurableSet s) :
    @MeasurableSet (X ⊕ Y) (borel (X ⊕ Y)) (Sum.inr '' s) := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    exact GenerateMeasurable.basic _ (isOpenMap_inr U hU)
  | compl t _ iht =>
    have hcompl : (Sum.inr '' (tᶜ : Set Y) : Set (X ⊕ Y)) =
        (range (Sum.inr : Y → X ⊕ Y)) \ (Sum.inr '' t) := by
      ext (x | y) <;> simp
    rw [hcompl]
    exact @MeasurableSet.diff _ (borel (X ⊕ Y)) _ _
      (GenerateMeasurable.basic _ isOpen_range_inr) iht
  | iUnion f _ _ ihf =>
    rw [image_iUnion]
    exact @MeasurableSet.iUnion _ _ (borel (X ⊕ Y)) _ _ ihf

/-- The disjoint union of two Borel spaces is a Borel space. -/
instance Sum.instBorelSpace [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] : BorelSpace (X ⊕ Y) := by
  refine ⟨le_antisymm ?_ OpensMeasurableSpace.borel_le⟩
  intro s hs
  rw [measurableSet_sum_iff] at hs
  have heq : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
    ext (x | y) <;> simp
  rw [heq]
  exact @MeasurableSet.union _ (borel (X ⊕ Y)) _ _
    (borel_measurableSet_inl_image hs.1) (borel_measurableSet_inr_image hs.2)

/-- Outer continuous approximation of closed sets is preserved under binary disjoint unions. -/
instance Sum.instHasOuterApproxClosed [TopologicalSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [HasOuterApproxClosed Y] : HasOuterApproxClosed (X ⊕ Y) := by
  refine ⟨fun F hF ↦ ?_⟩
  rw [isClosed_sum_iff] at hF
  let fX := hF.1.apprSeq
  let fY := hF.2.apprSeq
  let g : ℕ → X ⊕ Y → ℝ≥0 := fun n ↦ Sum.elim (fun x ↦ fX n x) (fun y ↦ fY n y)
  have hg_le : ∀ n z, g n z ≤ 1 := by
    rintro n (x | y)
    · exact HasOuterApproxClosed.apprSeq_apply_le_one hF.1 n x
    · exact HasOuterApproxClosed.apprSeq_apply_le_one hF.2 n y
  let fseq : ℕ → ((X ⊕ Y) →ᵇ ℝ≥0) := fun n ↦
    BoundedContinuousFunction.mkOfBound
      ⟨g n, (fX n).continuous.sumElim (fY n).continuous⟩ 1 fun z₁ z₂ ↦ by
        rw [NNReal.dist_eq]
        dsimp only [ContinuousMap.coe_mk]
        have h1 : (g n z₁ : ℝ) ≤ 1 := mod_cast hg_le n z₁
        have h2 : (g n z₂ : ℝ) ≤ 1 := mod_cast hg_le n z₂
        have h3 : (0 : ℝ) ≤ g n z₁ := (g n z₁).val_nonneg
        have h4 : (0 : ℝ) ≤ g n z₂ := (g n z₂).val_nonneg
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨fseq, hg_le, ?_, ?_⟩
  · rintro n (x | y) hz
    · exact (HasOuterApproxClosed.apprSeq_apply_eq_one hF.1 n hz).ge
    · exact (HasOuterApproxClosed.apprSeq_apply_eq_one hF.2 n hz).ge
  · rw [tendsto_pi_nhds]
    rintro (x | y)
    · have ht := tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF.1) x
      have heq : indicator F (fun _ ↦ (1 : ℝ≥0)) (Sum.inl x) =
          indicator (Sum.inl ⁻¹' F) (fun _ ↦ (1 : ℝ≥0)) x := by
        by_cases hx : Sum.inl x ∈ F
        · rw [indicator_of_mem hx, indicator_of_mem (mem_preimage.mpr hx)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (hx ∘ mem_preimage.mp)]
      rwa [heq]
    · have ht := tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF.2) y
      have heq : indicator F (fun _ ↦ (1 : ℝ≥0)) (Sum.inr y) =
          indicator (Sum.inr ⁻¹' F) (fun _ ↦ (1 : ℝ≥0)) y := by
        by_cases hy : Sum.inr y ∈ F
        · rw [indicator_of_mem hy, indicator_of_mem (mem_preimage.mpr hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (hy ∘ mem_preimage.mp)]
      rwa [heq]

end SumInstances

/-! ### Part 2: Closed Embedding into `ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)` -/

section AugmentedProbabilityEmbedding

namespace MeasureTheory.FiniteMeasure

variable {X : Type*}

section Measurable

variable [MeasurableSpace X]

private lemma isProbabilityMeasure_augmentedAux (μ : FiniteMeasure X) :
    IsProbabilityMeasure
      (((1 + (μ : Measure X) Set.univ)⁻¹) •
        ((μ : Measure X).map Sum.inl +
          (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit)))) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, add_apply, Measure.map_apply measurable_inl MeasurableSet.univ,
    preimage_univ, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    add_comm ((μ : Measure X) Set.univ) 1]
  exact ENNReal.inv_mul_cancel (by simp)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top (μ : Measure X) Set.univ⟩)

private lemma measurableSet_singleton_inr :
    MeasurableSet ({Sum.inr ()} : Set (X ⊕ Unit)) := by
  rw [← image_singleton]
  exact (MeasurableSet.singleton ()).inr_image

/-- The probability measure on `X ⊕ Unit` associated to a finite measure `μ` on `X`, defined by
`((1 + μ(X))⁻¹) • (Sum.inl_* μ + δ_{Sum.inr ()})`. Unlike mass normalization on `X`, this map is
globally defined and smooth across `μ = 0` without requiring `X` to be nonempty. -/
def augmentedProbability (μ : FiniteMeasure X) : ProbabilityMeasure (X ⊕ Unit) :=
  ⟨((1 + (μ : Measure X) Set.univ)⁻¹) •
      ((μ : Measure X).map Sum.inl + (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit))),
    isProbabilityMeasure_augmentedAux μ⟩

/-- Definitional unfolding of `augmentedProbability` on the underlying `Measure (X ⊕ Unit)`. -/
lemma augmentedProbability_def (μ : FiniteMeasure X) :
    (μ.augmentedProbability : Measure (X ⊕ Unit)) =
      ((1 + (μ : Measure X) Set.univ)⁻¹) •
        ((μ : Measure X).map Sum.inl + (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit))) := by
  rfl

/-- Coercion of `μ.augmentedProbability` to `Measure (X ⊕ Unit)` in terms of `μ.mass`. -/
@[simp, grind =]
theorem coe_augmentedProbability (μ : FiniteMeasure X) :
    (μ.augmentedProbability : Measure (X ⊕ Unit)) =
      (((1 + μ.mass : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) •
        ((μ : Measure X).map Sum.inl + (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit))) := by
  rw [augmentedProbability_def]
  congr 1
  rw [ENNReal.coe_inv (by positivity), ENNReal.coe_add, ENNReal.coe_one, ennreal_mass]

/-- The augmented probability measure of `0 : FiniteMeasure X` is `diracProba (Sum.inr ())`. -/
@[simp, grind =]
theorem augmentedProbability_zero :
    (0 : FiniteMeasure X).augmentedProbability = diracProba (Sum.inr ()) := by
  ext s hs
  simp [coe_augmentedProbability, diracProba_toMeasure_apply' _ hs, Measure.dirac_apply' _ hs]

/-- The canonical augmented mass-law map `Φ : FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)`
sending `μ` to `(μ.mass, μ.augmentedProbability)`. -/
def toMassAugmentedProbability (μ : FiniteMeasure X) :
    ℝ≥0 × ProbabilityMeasure (X ⊕ Unit) :=
  (μ.mass, μ.augmentedProbability)

/-- Definitional unfolding of `toMassAugmentedProbability`. -/
lemma toMassAugmentedProbability_def (μ : FiniteMeasure X) :
    μ.toMassAugmentedProbability = (μ.mass, μ.augmentedProbability) := by
  rfl

/-- First projection of `μ.toMassAugmentedProbability`, equal to `μ.mass`. -/
@[simp, grind =]
theorem toMassAugmentedProbability_fst (μ : FiniteMeasure X) :
    μ.toMassAugmentedProbability.1 = μ.mass := by
  rfl

/-- Second projection of `μ.toMassAugmentedProbability`, equal to `μ.augmentedProbability`. -/
@[simp, grind =]
theorem toMassAugmentedProbability_snd (μ : FiniteMeasure X) :
    μ.toMassAugmentedProbability.2 = μ.augmentedProbability := by
  rfl

/-- Evaluation of `toMassAugmentedProbability` at `0 : FiniteMeasure X`. -/
@[simp, grind =]
theorem toMassAugmentedProbability_zero :
    (0 : FiniteMeasure X).toMassAugmentedProbability = (0, diracProba (Sum.inr ())) := by
  ext <;> simp [toMassAugmentedProbability_def]

/-- Recovering `μ(s)` on measurable subsets `s ⊆ X` from `μ.toMassAugmentedProbability`. -/
theorem toMeasure_apply_eq_of_augmentedProbability (μ : FiniteMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    (μ : Measure X) s =
      ((1 + μ.mass : ℝ≥0) : ℝ≥0∞) *
        (μ.augmentedProbability : Measure (X ⊕ Unit)) (Sum.inl '' s) := by
  have himg : MeasurableSet (Sum.inl '' s : Set (X ⊕ Unit)) := hs.inl_image
  rw [coe_augmentedProbability, smul_apply, smul_eq_mul, ← mul_assoc,
    ← ENNReal.coe_mul, mul_inv_cancel₀ (by positivity), ENNReal.coe_one, one_mul,
    add_apply, Measure.map_apply measurable_inl himg,
    preimage_image_eq s Sum.inl_injective, Measure.dirac_apply' _ himg,
    indicator_of_notMem (by simp), add_zero]

/-- `toMassAugmentedProbability` is injective on arbitrary measurable spaces `X`. -/
theorem injective_toMassAugmentedProbability :
    Injective (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) := by
  intro μ ν h
  have hmass : μ.mass = ν.mass := by simpa using congrArg Prod.fst h
  have hprob : μ.augmentedProbability = ν.augmentedProbability := by simpa using congrArg Prod.snd h
  ext s hs
  rw [toMeasure_apply_eq_of_augmentedProbability μ hs,
    toMeasure_apply_eq_of_augmentedProbability ν hs, hmass, hprob]

/-- Giry measurability of `mass : FiniteMeasure X → ℝ≥0` on any measurable space `X`. -/
@[fun_prop]
theorem measurable_mass : Measurable (mass : FiniteMeasure X → ℝ≥0) := by
  have heq : (mass : FiniteMeasure X → ℝ≥0) =
      fun μ : FiniteMeasure X ↦ ((μ : Measure X) Set.univ).toNNReal := rfl
  rw [heq]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtypeVal).ennreal_toNNReal

/-- Giry measurability of `augmentedProbability` on any measurable space `X`. -/
@[fun_prop]
theorem measurable_augmentedProbability :
    Measurable (augmentedProbability : FiniteMeasure X → ProbabilityMeasure (X ⊕ Unit)) := by
  rw [ProbabilityMeasure.measurable_iff_forall_measurableSet_apply]
  intro C hC
  have hC' := measurableSet_sum_iff.mp hC
  have heq : (fun μ : FiniteMeasure X ↦ (μ.augmentedProbability : Measure (X ⊕ Unit)) C) =
      fun μ : FiniteMeasure X ↦
        (((1 + μ.mass : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
          ((μ : Measure X) (Sum.inl ⁻¹' C) +
            (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit)) C) := by
    ext μ
    rw [coe_augmentedProbability, smul_apply, smul_eq_mul, add_apply,
      Measure.map_apply measurable_inl hC]
  rw [heq]
  refine Measurable.mul ?_ ?_
  · exact ENNReal.continuous_coe.measurable.comp
      ((measurable_const.add measurable_mass).inv)
  · exact ((Measure.measurable_coe hC'.1).comp measurable_subtypeVal).add measurable_const

/-- Giry measurability of `toMassAugmentedProbability` on any measurable space `X`. -/
@[fun_prop]
theorem measurable_toMassAugmentedProbability :
    Measurable (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) :=
  measurable_mass.prodMk measurable_augmentedProbability

/-- Characterization of the image of `toMassAugmentedProbability` on arbitrary measurable spaces:
a pair `(m, Q)` lies in `Set.range toMassAugmentedProbability` if and only if
`(1 + m) * Q({Sum.inr ()}) = 1`. -/
theorem range_toMassAugmentedProbability :
    range (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) =
      {p : ℝ≥0 × ProbabilityMeasure (X ⊕ Unit) |
        ((1 + p.1 : ℝ≥0) : ℝ≥0∞) * (p.2 : Measure (X ⊕ Unit)) {Sum.inr ()} = 1} := by
  ext ⟨m, Q⟩
  simp only [mem_range, mem_ofPred_eq]
  refine ⟨?_, fun hQ_inr ↦ ?_⟩
  · rintro ⟨μ, hμ⟩
    have hm : μ.mass = m := by simpa using congrArg Prod.fst hμ
    have hQ : μ.augmentedProbability = Q := by simpa using congrArg Prod.snd hμ
    subst hm hQ
    rw [coe_augmentedProbability, smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.coe_mul,
      mul_inv_cancel₀ (by positivity), ENNReal.coe_one, one_mul, add_apply,
      Measure.map_apply measurable_inl measurableSet_singleton_inr,
      show (Sum.inl ⁻¹' ({Sum.inr ()} : Set (X ⊕ Unit))) = ∅ by ext x; simp,
      measure_empty, zero_add, Measure.dirac_apply_of_mem (mem_singleton _)]
  · let μ_raw : Measure X :=
      (((1 + m : ℝ≥0) : ℝ≥0∞) • (Q : Measure (X ⊕ Unit))).comap Sum.inl
    have hcomap_apply : ∀ s : Set X, MeasurableSet s →
        μ_raw s = ((1 + m : ℝ≥0) : ℝ≥0∞) * (Q : Measure (X ⊕ Unit)) (Sum.inl '' s) := by
      intro s hs
      rw [Measure.comap_apply Sum.inl Sum.inl_injective (fun _ ht ↦ ht.inl_image) _ hs,
        smul_apply, smul_eq_mul]
    have huniv_compl : (Sum.inl '' (Set.univ : Set X) : Set (X ⊕ Unit)) = {Sum.inr ()}ᶜ := by
      ext (x | ⟨⟩) <;> simp
    have hQ_inl_univ : ((1 + m : ℝ≥0) : ℝ≥0∞) *
        (Q : Measure (X ⊕ Unit)) (Sum.inl '' (Set.univ : Set X)) = m := by
      have hpart : (Q : Measure (X ⊕ Unit)) (Sum.inl '' (Set.univ : Set X)) +
          (Q : Measure (X ⊕ Unit)) {Sum.inr ()} = 1 := by
        rw [huniv_compl, measure_compl measurableSet_singleton_inr (measure_ne_top _ _),
          measure_univ]
        exact tsub_add_cancel_of_le prob_le_one
      have hmul := congrArg (fun t : ℝ≥0∞ ↦ ((1 + m : ℝ≥0) : ℝ≥0∞) * t) hpart
      rw [mul_add, hQ_inr, mul_one, add_comm _ (1 : ℝ≥0∞)] at hmul
      have hrhs : (((1 + m : ℝ≥0) : ℝ≥0∞)) = 1 + (m : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_one]
      rw [hrhs] at hmul ⊢
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hmul
    have hμ_fin : IsFiniteMeasure μ_raw := ⟨by
      rw [hcomap_apply Set.univ MeasurableSet.univ, hQ_inl_univ]
      exact ENNReal.coe_lt_top⟩
    let μ : FiniteMeasure X := ⟨μ_raw, hμ_fin⟩
    have hμ_mass : μ.mass = m := by
      rw [← ENNReal.coe_inj, ennreal_mass]
      exact (hcomap_apply Set.univ MeasurableSet.univ).trans hQ_inl_univ
    refine ⟨μ, Prod.ext (by simpa using hμ_mass) ?_⟩
    rw [toMassAugmentedProbability_snd]
    ext C hC
    rw [coe_augmentedProbability, hμ_mass, smul_apply,
      smul_eq_mul, add_apply, Measure.map_apply measurable_inl hC]
    have hC_meas := measurableSet_sum_iff.mp hC
    change (((1 + m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
      (μ_raw (Sum.inl ⁻¹' C) + (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit)) C) =
      (Q : Measure (X ⊕ Unit)) C
    rw [hcomap_apply (Sum.inl ⁻¹' C) hC_meas.1]
    have hC_decomp : C = (Sum.inl '' (Sum.inl ⁻¹' C)) ∪ (C ∩ {Sum.inr ()}) := by
      ext (x | ⟨⟩) <;> simp
    have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' C) : Set (X ⊕ Unit)) (C ∩ {Sum.inr ()}) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, _, rfl⟩ ⟨_, h⟩
      exact absurd (mem_singleton_iff.mp h) (by simp)
    have hdirac_eq : (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit)) C =
        ((1 + m : ℝ≥0) : ℝ≥0∞) * (Q : Measure (X ⊕ Unit)) (C ∩ {Sum.inr ()}) := by
      by_cases hin : Sum.inr () ∈ C
      · have hinter : C ∩ {Sum.inr ()} = {Sum.inr ()} :=
          inter_eq_right.mpr (singleton_subset_iff.mpr hin)
        rw [Measure.dirac_apply_of_mem hin, hinter, hQ_inr]
      · have hinter : C ∩ {Sum.inr ()} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun z ⟨hzC, hzr⟩ ↦ hin (mem_singleton_iff.mp hzr ▸ hzC)
        rw [Measure.dirac_apply' _ hC, indicator_of_notMem hin, hinter, measure_empty, mul_zero]
    rw [hdirac_eq, ← mul_add, ← mul_assoc, ← ENNReal.coe_mul,
      inv_mul_cancel₀ (by positivity), ENNReal.coe_one, one_mul,
      ← measure_union hdisj (hC.inter measurableSet_singleton_inr), ← hC_decomp]

end Measurable

section TopologicalAux

variable [TopologicalSpace X] [MeasurableSpace X]

private def extendZeroInr (f : X →ᵇ ℝ≥0) : (X ⊕ Unit) →ᵇ ℝ≥0 :=
  let g : X ⊕ Unit → ℝ≥0 := Sum.elim (fun x ↦ f x) (fun _ ↦ 0)
  BoundedContinuousFunction.mkOfBound
    ⟨g, f.continuous.sumElim continuous_const⟩
    (dist f 0) fun z₁ z₂ ↦ by
      have hle : ∀ z : X ⊕ Unit, (g z : ℝ) ≤ dist f 0 := by
        rintro (x | _)
        · have hd := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := 0) x
          rw [FunLike.coe_zero, Pi.zero_apply, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
            abs_of_nonneg (NNReal.coe_nonneg (f x))] at hd
          exact hd
        · exact dist_nonneg
      have hnn : ∀ z : X ⊕ Unit, (0 : ℝ) ≤ g z := fun z ↦ (g z).val_nonneg
      rw [NNReal.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      exact abs_sub_le_iff.mpr ⟨by linarith [hle z₁, hnn z₂], by linarith [hle z₂, hnn z₁]⟩

private def inrIndicatorBCNN : (X ⊕ Unit) →ᵇ ℝ≥0 :=
  let g : X ⊕ Unit → ℝ≥0 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  BoundedContinuousFunction.mkOfBound
    ⟨g, continuous_const.sumElim continuous_const⟩
    1 fun z₁ z₂ ↦ by
      have hle : ∀ z : X ⊕ Unit, (g z : ℝ) ≤ 1 := by
        rintro (_ | _) <;> simp [g]
      have hnn : ∀ z : X ⊕ Unit, (0 : ℝ) ≤ g z := fun z ↦ (g z).val_nonneg
      rw [NNReal.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      exact abs_sub_le_iff.mpr ⟨by linarith [hle z₁, hnn z₂], by linarith [hle z₂, hnn z₁]⟩

private lemma testAgainstNN_inrIndicatorBCNN (Q : ProbabilityMeasure (X ⊕ Unit)) :
    (Q.toFiniteMeasure.testAgainstNN (inrIndicatorBCNN (X := X)) : ℝ≥0∞) =
      (Q : Measure (X ⊕ Unit)) {Sum.inr ()} := by
  rw [testAgainstNN_coe_eq, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  have hind : (fun z : X ⊕ Unit ↦ (inrIndicatorBCNN (X := X) z : ℝ≥0∞)) =
      Set.indicator {Sum.inr ()} (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext (x | ⟨⟩) <;> simp [inrIndicatorBCNN]
  rw [hind, lintegral_indicator measurableSet_singleton_inr, lintegral_const, one_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]

end TopologicalAux

section TopologicalEmbedding

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Testing `μ.augmentedProbability` against `g : (X ⊕ Unit) →ᵇ ℝ≥0` evaluates to
`(1 + μ.mass)⁻¹ * (μ.testAgainstNN (g ∘ Sum.inl) + g (Sum.inr ()))`. -/
theorem augmentedProbability_testAgainstNN (μ : FiniteMeasure X) (g : (X ⊕ Unit) →ᵇ ℝ≥0) :
    μ.augmentedProbability.toFiniteMeasure.testAgainstNN g =
      (1 + μ.mass)⁻¹ *
        (μ.testAgainstNN (g.compContinuous ⟨Sum.inl, continuous_inl⟩) + g (Sum.inr ())) := by
  have hg_meas : Measurable (fun z : X ⊕ Unit ↦ (g z : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp g.continuous.measurable
  rw [← ENNReal.coe_inj, testAgainstNN_coe_eq,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    coe_augmentedProbability, lintegral_smul_measure, lintegral_add_measure,
    lintegral_map hg_meas measurable_inl, lintegral_dirac' _ hg_meas, smul_eq_mul,
    ENNReal.coe_mul, ENNReal.coe_add, testAgainstNN_coe_eq]
  rfl

private lemma testAgainstNN_extendZeroInr (μ : FiniteMeasure X) (f : X →ᵇ ℝ≥0) :
    μ.testAgainstNN f =
      (1 + μ.mass) *
        μ.augmentedProbability.toFiniteMeasure.testAgainstNN (extendZeroInr f) := by
  rw [augmentedProbability_testAgainstNN]
  have hcomp : (extendZeroInr f).compContinuous ⟨Sum.inl, continuous_inl⟩ = f := by
    ext x
    rfl
  have hinr : extendZeroInr f (Sum.inr ()) = 0 := rfl
  rw [hcomp, hinr, add_zero, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Continuity of `augmentedProbability` for the narrow topologies on any topological space `X`
with measurable open sets. -/
@[fun_prop]
theorem continuous_augmentedProbability :
    Continuous (augmentedProbability : FiniteMeasure X → ProbabilityMeasure (X ⊕ Unit)) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_lintegral]
  intro g
  have heq : (fun μ : FiniteMeasure X ↦ ∫⁻ z, g z ∂(μ.augmentedProbability : Measure (X ⊕ Unit))) =
      fun μ : FiniteMeasure X ↦
        ((μ.augmentedProbability.toFiniteMeasure.testAgainstNN g : ℝ≥0) : ℝ≥0∞) := by
    ext μ
    exact (testAgainstNN_coe_eq (μ := μ.augmentedProbability.toFiniteMeasure) (f := g)).symm
  rw [heq]
  refine ENNReal.continuous_coe.comp ?_
  simp_rw [augmentedProbability_testAgainstNN]
  have hpos : ∀ μ : FiniteMeasure X, 1 + μ.mass ≠ 0 := fun μ ↦ by positivity
  have hc1 : Continuous (fun μ : FiniteMeasure X ↦ (1 : ℝ≥0) + μ.mass) := by fun_prop
  have hc2 : Continuous (fun μ : FiniteMeasure X ↦
      μ.testAgainstNN (g.compContinuous ⟨Sum.inl, continuous_inl⟩) + g (Sum.inr ())) :=
    (continuous_testAgainstNN_eval _).add continuous_const
  exact (hc1.inv₀ hpos).mul hc2

/-- Continuity of `toMassAugmentedProbability` for the narrow topologies. -/
@[fun_prop]
theorem continuous_toMassAugmentedProbability :
    Continuous (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) :=
  continuous_mass.prodMk continuous_augmentedProbability

/-- On any topological space `X` with measurable open sets, `toMassAugmentedProbability` is a
topological embedding of `FiniteMeasure X` into `ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)`. -/
theorem isEmbedding_toMassAugmentedProbability :
    IsEmbedding (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) := by
  let Ψ : ℝ≥0 × ProbabilityMeasure (X ⊕ Unit) → (X →ᵇ ℝ≥0) → ℝ≥0 :=
    fun p f ↦ (1 + p.1) * p.2.toFiniteMeasure.testAgainstNN (extendZeroInr f)
  have hΨ_cont : Continuous Ψ :=
    continuous_pi fun f ↦
      (continuous_const.add continuous_fst).mul
        ((ProbabilityMeasure.continuous_testAgainstNN_eval (extendZeroInr f)).comp continuous_snd)
  have hind : IsInducing (Ψ ∘ toMassAugmentedProbability :
      FiniteMeasure X → (X →ᵇ ℝ≥0) → ℝ≥0) := by
    have heq : (Ψ ∘ toMassAugmentedProbability : FiniteMeasure X → (X →ᵇ ℝ≥0) → ℝ≥0) =
        fun μ f ↦ μ.toWeakDualBCNN f := by
      ext μ f
      dsimp only [Function.comp_apply, Ψ]
      rw [toMassAugmentedProbability_fst, toMassAugmentedProbability_snd,
        coe_toWeakDualBCNN, ← testAgainstNN_extendZeroInr]
    rw [heq]
    exact (IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (X →ᵇ ℝ≥0) ↦ (φ : (X →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp
      ⟨rfl⟩
  exact ⟨.of_comp continuous_toMassAugmentedProbability hΨ_cont hind,
    injective_toMassAugmentedProbability⟩

/-- **Closed embedding of `FiniteMeasure X` into `ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)`**: on any
topological space `X` with measurable open sets, `toMassAugmentedProbability` is a closed
topological embedding. -/
theorem isClosedEmbedding_toMassAugmentedProbability :
    IsClosedEmbedding (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) := by
  refine ⟨isEmbedding_toMassAugmentedProbability, ?_⟩
  have hrange : range (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) =
      {p : ℝ≥0 × ProbabilityMeasure (X ⊕ Unit) |
        (1 + p.1) * p.2.toFiniteMeasure.testAgainstNN (inrIndicatorBCNN (X := X)) = 1} := by
    rw [range_toMassAugmentedProbability]
    ext ⟨m, Q⟩
    simp only [mem_ofPred_eq, ← testAgainstNN_inrIndicatorBCNN, ← ENNReal.coe_mul,
      ← ENNReal.coe_one, ENNReal.coe_inj]
  rw [hrange]
  exact isClosed_eq
    ((continuous_const.add continuous_fst).mul
      ((ProbabilityMeasure.continuous_testAgainstNN_eval
        (inrIndicatorBCNN (X := X))).comp continuous_snd))
    continuous_const

end TopologicalEmbedding

end MeasureTheory.FiniteMeasure
end AugmentedProbabilityEmbedding

/-! ### Part 3: Metrizability, Separability, Polishness, Borel Structure, and Polar Map -/

section PolishAndBorelFiniteMeasure

namespace MeasureTheory

/-- **Weakly continuous maps into finite measures are Giry measurable.** If `X` is a Borel space
whose closed sets are approximated from outside by bounded continuous functions, and `α` has
measurable open sets, then any map `g : α → FiniteMeasure X` that is continuous for the narrow
topology is measurable for the Giry subtype `σ`-algebra. -/
theorem _root_.Continuous.measurable_finiteMeasure {X α : Type*}
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {g : α → FiniteMeasure X} (hg : Continuous g) : Measurable g := by
  have hm : Measurable (fun a ↦ (FiniteMeasure.augmentedProbability (g a))) :=
    (FiniteMeasure.continuous_augmentedProbability.comp hg).measurable_probabilityMeasure
  have hmass : Measurable (fun a ↦ (g a).mass) :=
    (FiniteMeasure.continuous_mass.comp hg).measurable
  refine (Measure.measurable_of_measurable_coe (fun a ↦ (g a : Measure X)) fun s hs ↦ ?_).subtype_mk
  have heq : (fun a ↦ (g a : Measure X) s) =
      fun a ↦ ((1 + (g a).mass : ℝ≥0) : ℝ≥0∞) *
        (FiniteMeasure.augmentedProbability (g a) : Measure (X ⊕ Unit)) (Sum.inl '' s) := by
    ext a
    exact FiniteMeasure.toMeasure_apply_eq_of_augmentedProbability (g a) hs
  rw [heq]
  exact (ENNReal.continuous_coe.measurable.comp (measurable_const.add hmass)).mul
    ((Measure.measurable_coe hs.inl_image).comp hm.subtypeVal)

/-- **Open sets are measurable in a hereditarily Lindelöf space of finite measures.** If
`g : α → FiniteMeasure X` is a Giry-measurable topological inducing map and `α` is hereditarily
Lindelöf (for instance second countable), then every open subset of `α` is measurable. -/
theorem _root_.Topology.IsInducing.opensMeasurableSpace_finiteMeasure {X α : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace α] [MeasurableSpace α] [HereditarilyLindelofSpace α]
    {g : α → FiniteMeasure X} (hg : IsInducing g) (hgm : Measurable g) :
    OpensMeasurableSpace α := by
  let Φ : α → (X →ᵇ ℝ≥0) → ℝ≥0 := fun a ↦ (g a).toWeakDualBCNN
  have hΦ : IsInducing Φ :=
    (IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (X →ᵇ ℝ≥0) ↦ (φ : (X →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
      (IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := X)) rfl).comp hg
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun f ↦ by
    simp only [Φ, FiniteMeasure.toWeakDualBCNN_apply]
    exact ((Measure.measurable_lintegral
      (ENNReal.continuous_coe.measurable.comp f.continuous.measurable)).comp
        hgm.subtypeVal).ennreal_toNNReal
  refine ⟨MeasurableSpace.generateFrom_le fun U hU ↦ ?_⟩
  obtain ⟨W, hW, rfl⟩ := hΦ.isOpen_iff.1 hU
  have hcyl : ∀ a : Φ ⁻¹' W, ∃ V : Set α, IsOpen V ∧ MeasurableSet V ∧ (a : α) ∈ V ∧
      V ⊆ Φ ⁻¹' W := fun a ↦ by
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hW _ a.property
    refine ⟨Φ ⁻¹' (I : Set (X →ᵇ ℝ≥0)).pi u, ?_, ?_, fun f hf ↦ (hu f hf).2,
      preimage_mono hsub⟩
    · exact (isOpen_set_pi I.finite_toSet fun f hf ↦ (hu f hf).1).preimage hΦ.continuous
    · exact hΦm (MeasurableSet.pi I.countable_toSet fun f hf ↦ (hu f hf).1.measurableSet)
  choose V hVo hVm hmem hsub using hcyl
  have hunion : ⋃ a, V a = Φ ⁻¹' W :=
    Subset.antisymm (iUnion_subset hsub) fun a ha ↦ mem_iUnion.2 ⟨⟨a, ha⟩, hmem _⟩
  obtain ⟨t, htc, ht⟩ := eq_open_union_countable V hVo
  rw [← hunion, ← ht]
  exact MeasurableSet.biUnion htc fun a _ ↦ hVm a

/-- **A hereditarily Lindelöf space of finite measures is a Borel space.** Let
`g : α → FiniteMeasure X` be a topological inducing map, and give `α` the measurable structure
pulled back along `g` from the Giry `σ`-algebra. If `X` is a Borel space satisfying
`HasOuterApproxClosed X` and `α` is hereditarily Lindelöf, then `α` is a `BorelSpace`. -/
theorem _root_.Topology.IsInducing.borelSpace_finiteMeasure {X α : Type*}
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace α] [MeasurableSpace α] [HereditarilyLindelofSpace α]
    {g : α → FiniteMeasure X} (hg : IsInducing g)
    (hm : ‹MeasurableSpace α› = .comap g inferInstance) : BorelSpace α := by
  have := hg.opensMeasurableSpace_finiteMeasure (measurable_iff_comap_le.2 hm.ge)
  refine ⟨le_antisymm ?_ OpensMeasurableSpace.borel_le⟩
  rw [hm]
  let : MeasurableSpace α := borel α
  have : BorelSpace α := ⟨rfl⟩
  exact hg.continuous.measurable_finiteMeasure.comap_le

namespace FiniteMeasure

/-- On a separable pseudometrizable space with measurable open sets, `FiniteMeasure X` is
second-countable in the narrow topology. -/
instance (priority := 100) instSecondCountableTopologyOfOpensMeasurableSpace (X : Type*)
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    SecondCountableTopology (FiniteMeasure X) :=
  (isEmbedding_toMassAugmentedProbability (X := X)).secondCountableTopology

/-- On a separable pseudometrizable space with measurable open sets, `FiniteMeasure X` is separable
in the narrow topology. -/
instance (priority := 100) instSeparableSpaceOfOpensMeasurableSpace (X : Type*)
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    SeparableSpace (FiniteMeasure X) := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  infer_instance

/-- On a separable pseudometrizable space with measurable open sets, the narrow topology on
`FiniteMeasure X` is pseudometrizable. -/
instance instPseudoMetrizableSpace (X : Type*) [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    PseudoMetrizableSpace (FiniteMeasure X) := by
  let _ : PseudoMetricSpace (X ⊕ Unit) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X ⊕ Unit)
  have : PseudoMetrizableSpace (ProbabilityMeasure (X ⊕ Unit)) :=
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := X ⊕ Unit)).isInducing.pseudoMetrizableSpace
  exact (isEmbedding_toMassAugmentedProbability (X := X)).toIsInducing.pseudoMetrizableSpace

/-- On a separable pseudometrizable Borel space, the narrow topology on `FiniteMeasure X` is
metrizable. -/
instance instMetrizableSpace (X : Type*) [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    MetrizableSpace (FiniteMeasure X) := by
  have : SeparableSpace (FiniteMeasure X) := inferInstance
  infer_instance

/-- **Polishness of `FiniteMeasure X`**: if `X` is a Polish space equipped with its Borel
`σ`-algebra, then `FiniteMeasure X` is a Polish space in the narrow topology. -/
instance instPolishSpace (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (FiniteMeasure X) :=
  (isClosedEmbedding_toMassAugmentedProbability (X := X)).polishSpace

/-- **Giry–Borel coincidence on `FiniteMeasure X`** (hereditarily Lindelöf generality): if `X` is a
Borel space satisfying `HasOuterApproxClosed X` and `FiniteMeasure X` is hereditarily Lindelöf (in
particular when `X` is a second-countable pseudometrizable Borel space or a Polish Borel space),
then the Giry subtype `MeasurableSpace (FiniteMeasure X)` coincides with `borel (FiniteMeasure X)`.
-/
instance (priority := 100) instBorelSpaceOfHereditarilyLindelof (X : Type*)
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    [HereditarilyLindelofSpace (FiniteMeasure X)] :
    BorelSpace (FiniteMeasure X) :=
  IsInducing.id.borelSpace_finiteMeasure MeasurableSpace.comap_id.symm

/-- **Giry–Borel coincidence on `FiniteMeasure X`**: on a second-countable pseudometrizable Borel
space `X`, the Giry subtype `MeasurableSpace` on `FiniteMeasure X` coincides with the Borel
`σ`-algebra of the narrow topology. -/
instance instBorelSpace (X : Type*) [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    BorelSpace (FiniteMeasure X) :=
  inferInstance

/-- Explicit equality between the Giry subtype `MeasurableSpace` and `borel (FiniteMeasure X)` on a
second-countable pseudometrizable Borel space `X`. -/
theorem measurableSpace_eq_borel (X : Type*) [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    (inferInstance : MeasurableSpace (FiniteMeasure X)) = borel (FiniteMeasure X) :=
  BorelSpace.measurable_eq

/-- On any measurable spaces `T` and `X`, a map `f : T → FiniteMeasure X` is measurable for the
Giry subtype `σ`-algebra if and only if `t ↦ (f t : Measure X) C` is measurable for every
measurable set `C ⊆ X`. -/
theorem measurable_iff_forall_measurableSet_apply {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] {f : T → FiniteMeasure X} :
    Measurable f ↔ ∀ C : Set X, MeasurableSet C → Measurable (fun t ↦ (f t : Measure X) C) :=
  ⟨fun hf _ hC ↦ (Measure.measurable_coe hC).comp hf.subtypeVal,
    fun h ↦ (Measure.measurable_of_measurable_coe (fun t ↦ (f t : Measure X)) h).subtype_mk⟩

/-- On a second-countable pseudometrizable Borel space `X`, a map `f : T → FiniteMeasure X` is
Borel measurable if and only if `t ↦ (f t : Measure X) C` is measurable for every Borel set
`C ⊆ X`. -/
theorem measurable_borel_iff_forall_measurableSet_apply {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {f : T → FiniteMeasure X} :
    @Measurable T (FiniteMeasure X) _ (borel (FiniteMeasure X)) f ↔
      ∀ C : Set X, MeasurableSet C → Measurable (fun t ↦ (f t : Measure X) C) := by
  rw [← measurableSpace_eq_borel X]
  exact measurable_iff_forall_measurableSet_apply

/-- **Iterated Polish and Borel synthesis**: if `X` is a Polish Borel space, then the space of laws
`ProbabilityMeasure (FiniteMeasure X)` of random finite measures on `X` is automatically both a
Polish space and a Borel space (with its Giry `σ`-algebra equal to its narrow Borel `σ`-algebra).
-/
theorem polishSpace_and_borelSpace_probabilityMeasure (X : Type*) [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (ProbabilityMeasure (FiniteMeasure X)) ∧
      BorelSpace (ProbabilityMeasure (FiniteMeasure X)) :=
  ⟨inferInstance, inferInstance⟩

/-! ### Polar Homeomorphism on Nonzero Finite Measures -/

section PolarHomeomorph

private lemma mass_smul_toFiniteMeasure {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) (m : ℝ≥0) :
    (m • P.toFiniteMeasure).mass = m := by
  change (m • P.toFiniteMeasure) Set.univ = m
  rw [smul_apply, smul_eq_mul, ProbabilityMeasure.toFiniteMeasure_apply_eq_apply,
    ProbabilityMeasure.coeFn_univ, mul_one]

private def neZeroNormalize (X : Type*) [MeasurableSpace X]
    (μ : {μ : FiniteMeasure X // μ ≠ 0}) : ProbabilityMeasure X :=
  ⟨μ.val.mass⁻¹ • (μ.val : Measure X), ⟨by
    have hm : μ.val.mass ≠ 0 := μ.val.mass_ne_zero_iff.mpr μ.property
    rw [smul_apply, Measure.nnreal_smul_coe_apply, ENNReal.coe_inv hm, ennreal_mass]
    have hm' : (μ.val : Measure X) Set.univ ≠ 0 := by
      rwa [← ennreal_mass, ENNReal.coe_ne_zero]
    exact ENNReal.inv_mul_cancel hm' (measure_ne_top _ _)⟩⟩

private def polarToFun (X : Type*) [MeasurableSpace X]
    (μ : {μ : FiniteMeasure X // μ ≠ 0}) : ProbabilityMeasure X × Set.Ioi (0 : ℝ≥0) :=
  (neZeroNormalize X μ, ⟨μ.val.mass,
    mem_Ioi.mpr (lt_of_le_of_ne zero_le (μ.val.mass_ne_zero_iff.mpr μ.property).symm)⟩)

private def polarInvFun (X : Type*) [MeasurableSpace X]
    (pm : ProbabilityMeasure X × Set.Ioi (0 : ℝ≥0)) : {μ : FiniteMeasure X // μ ≠ 0} :=
  ⟨(pm.2 : ℝ≥0) • pm.1.toFiniteMeasure, by
    rw [← mass_ne_zero_iff, mass_smul_toFiniteMeasure]
    exact (mem_Ioi.mp pm.2.property).ne'⟩

/-- On any topological space `X` with measurable open sets, the nonzero finite measures
`{μ : FiniteMeasure X // μ ≠ 0}` are homeomorphic via mass normalization to
`ProbabilityMeasure X × Set.Ioi (0 : ℝ≥0)`. -/
def neZeroHomeomorphProbabilityMeasureProdIoi (X : Type*) [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    {μ : FiniteMeasure X // μ ≠ 0} ≃ₜ ProbabilityMeasure X × Set.Ioi (0 : ℝ≥0) where
  toFun := polarToFun X
  invFun := polarInvFun X
  left_inv μ := by
    have hm : μ.val.mass ≠ 0 := μ.val.mass_ne_zero_iff.mpr μ.property
    ext1
    ext s hs
    change (μ.val.mass • (μ.val.mass⁻¹ • (μ.val : Measure X))) s = (μ.val : Measure X) s
    rw [smul_smul, mul_inv_cancel₀ hm, one_smul]
  right_inv pm := by
    have hm_ne : (pm.2 : ℝ≥0) ≠ 0 := (mem_Ioi.mp pm.2.property).ne'
    refine Prod.ext ?_ (Subtype.ext (mass_smul_toFiniteMeasure pm.1 pm.2))
    ext s hs
    change ((((pm.2 : ℝ≥0) • pm.1.toFiniteMeasure).mass⁻¹ •
      ((pm.2 : ℝ≥0) • (pm.1 : Measure X))) : Measure X) s = (pm.1 : Measure X) s
    rw [mass_smul_toFiniteMeasure, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  continuous_toFun := by
    refine Continuous.prodMk ?_ ((continuous_mass.comp continuous_subtypeVal).subtype_mk _)
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_lintegral]
    intro f
    have heq : (fun μ : {μ : FiniteMeasure X // μ ≠ 0} ↦
        ∫⁻ x, f x ∂(neZeroNormalize X μ : Measure X)) =
        fun μ : {μ : FiniteMeasure X // μ ≠ 0} ↦
          (((μ.val.mass⁻¹ * μ.val.testAgainstNN f : ℝ≥0) : ℝ≥0∞)) := by
      ext μ
      change ∫⁻ x, f x ∂(μ.val.mass⁻¹ • (μ.val : Measure X)) = _
      rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul,
        testAgainstNN_coe_eq]
    rw [heq]
    refine ENNReal.continuous_coe.comp ?_
    have hmass_ne : ∀ μ : {μ : FiniteMeasure X // μ ≠ 0}, μ.val.mass ≠ 0 :=
      fun μ ↦ μ.val.mass_ne_zero_iff.mpr μ.property
    exact ((continuous_mass.comp continuous_subtypeVal).inv₀ hmass_ne).mul
      ((continuous_testAgainstNN_eval f).comp continuous_subtypeVal)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtypeVal.comp continuous_snd).smul
      (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_fst)

/-- Underlying `Measure X` of the normalized probability component of
`neZeroHomeomorphProbabilityMeasureProdIoi X μ` (without requiring `Nonempty X`). -/
theorem neZeroHomeomorphProbabilityMeasureProdIoi_apply_fst_toMeasure {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : {μ : FiniteMeasure X // μ ≠ 0}) :
    ((neZeroHomeomorphProbabilityMeasureProdIoi X μ).1 : Measure X) =
      μ.val.mass⁻¹ • (μ.val : Measure X) := by
  rfl

/-- First projection of `neZeroHomeomorphProbabilityMeasureProdIoi X μ`, equal to `μ.1.normalize`
when `X` is nonempty. -/
@[simp, grind =]
theorem neZeroHomeomorphProbabilityMeasureProdIoi_apply_fst {X : Type*} [TopologicalSpace X]
    [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : {μ : FiniteMeasure X // μ ≠ 0}) :
    (neZeroHomeomorphProbabilityMeasureProdIoi X μ).1 = μ.val.normalize := by
  ext s hs
  rw [neZeroHomeomorphProbabilityMeasureProdIoi_apply_fst_toMeasure,
    μ.val.toMeasure_normalize_eq_of_ne_zero μ.property]

/-- Second projection of `neZeroHomeomorphProbabilityMeasureProdIoi X μ`, equal to `μ.1.mass`. -/
@[simp, grind =]
theorem neZeroHomeomorphProbabilityMeasureProdIoi_apply_snd_coe {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : {μ : FiniteMeasure X // μ ≠ 0}) :
    ((neZeroHomeomorphProbabilityMeasureProdIoi X μ).2 : ℝ≥0) = μ.val.mass := by
  rfl

/-- Inverse evaluation of `neZeroHomeomorphProbabilityMeasureProdIoi X`, scaling `pm.1` by `pm.2`.
-/
@[simp, grind =]
theorem neZeroHomeomorphProbabilityMeasureProdIoi_symm_apply_coe {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (pm : ProbabilityMeasure X × Set.Ioi (0 : ℝ≥0)) :
    ((neZeroHomeomorphProbabilityMeasureProdIoi X).symm pm : FiniteMeasure X) =
      (pm.2 : ℝ≥0) • pm.1.toFiniteMeasure := by
  rfl

end PolarHomeomorph

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Whenever `X` is nonempty, `FiniteMeasure X` is nontrivial (witnessed by `0` and `δ_x`). -/
instance instNontrivial {X : Type*} [MeasurableSpace X] [Nonempty X] :
    Nontrivial (FiniteMeasure X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨0, (diracProba x).toFiniteMeasure, fun h ↦ ?_⟩⟩
  exact (diracProba x).toFiniteMeasure_ne_zero h.symm

/-- Non-vacuity witness on `ℝ`: `FiniteMeasure ℝ` is a nontrivial Polish Borel space. -/
theorem nontrivial_finiteMeasure_real : Nontrivial (FiniteMeasure ℝ) := inferInstance

/-- Whenever `X` is nonempty, `ProbabilityMeasure (FiniteMeasure X)` is nontrivial (witnessed by
`diracProba 0` and `diracProba (diracProba x).toFiniteMeasure`). -/
instance instNontrivialProbabilityMeasure {X : Type*} [MeasurableSpace X] [Nonempty X] :
    Nontrivial (ProbabilityMeasure (FiniteMeasure X)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨diracProba 0, diracProba (diracProba x).toFiniteMeasure, fun h ↦ ?_⟩⟩
  have hmeas : MeasurableSet ({(0 : FiniteMeasure X)} : Set (FiniteMeasure X)) := by
    have heq : ({(0 : FiniteMeasure X)} : Set (FiniteMeasure X)) =
        (mass : FiniteMeasure X → ℝ≥0) ⁻¹' {0} := by
      ext μ
      simp [mass_zero_iff]
    rw [heq]
    exact measurable_mass (measurableSet_singleton 0)
  have heval := congrArg (fun P : ProbabilityMeasure (FiniteMeasure X) ↦
    (P : Measure (FiniteMeasure X)) {(0 : FiniteMeasure X)}) h
  simp only [diracProba_toMeasure_apply' _ hmeas, mem_singleton_iff, indicator_of_mem] at heval
  rw [indicator_of_notMem (diracProba x).toFiniteMeasure_ne_zero] at heval
  exact one_ne_zero heval

/-- Explicit non-vacuity witness for `ProbabilityMeasure (FiniteMeasure ℝ)`. -/
theorem nontrivial_probabilityMeasure_finiteMeasure_real :
    Nontrivial (ProbabilityMeasure (FiniteMeasure ℝ)) := inferInstance

end NonVacuity

end FiniteMeasure

end MeasureTheory
end PolishAndBorelFiniteMeasure

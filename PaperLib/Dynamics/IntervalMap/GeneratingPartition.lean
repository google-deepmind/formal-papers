module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Measurable Partitions, Inverse-Branch Families, and Generating Partitions

This module develops two foundational components connecting ambient real interval maps with
subspace ergodic theory and Kolmogorov–Sinai generator theory:

1. **Half-open interval restriction and measure bridges (`Set.Ico (0: ℝ) 1` $\leftrightarrow$
   $\mathbb{R}$)**: the half-open interval restriction `Dynamics.restrictIcoMap` of a real map
   $T: \mathbb{R} \to \mathbb{R}$, pushforward lift `Dynamics.liftIcoMeasure`, subspace pullback
   restriction `Dynamics.restrictIcoMeasure`, and transfer of `MeasureTheory.IsProbabilityMeasure`,
   `MeasureTheory.MeasurePreserving`, and Bochner integration (`MeasureTheory.Integrable`, `∫`).
2. **Measurable partitions, inverse branches, dynamical cylinders, and one-sided generating
   partitions**: indexed measurable partitions (`Dynamics.IsMeasurablePartition`), measurable
   inverse-branch families (`Dynamics.HasMeasurableInverseBranches`), rank-$n$ dynamical cylinders
   (`Dynamics.dynamicalCylinder`), the one-sided generated $\sigma$-algebra
   (`Dynamics.dynamicalSigmaAlgebra`), one-sided generating partitions
   (`Dynamics.IsGeneratingPartition`), and the vanishing extended/metric cylinder diameter criteria
   forcing `Dynamics.dynamicalSigmaAlgebra T P` to coincide with the Borel $\sigma$-algebra.

## Main declarations

- `Dynamics.restrictIcoMap`, `Dynamics.liftIcoMeasure`, `Dynamics.restrictIcoMeasure`
- `Dynamics.isProbabilityMeasure_liftIcoMeasure_iff`,
  `Dynamics.isProbabilityMeasure_restrictIcoMeasure`,
  `Dynamics.measurePreserving_liftIcoMeasure_iff`,
  `Dynamics.compl_Ico_measure_eq_zero_of_measurePreserving`,
  `Dynamics.measurePreserving_restrictIcoMeasure`,
  `Dynamics.integrable_liftIcoMeasure_iff`, `Dynamics.integral_liftIcoMeasure`
- `Dynamics.IsMeasurablePartition`, `Dynamics.HasMeasurableInverseBranches`,
  `Dynamics.dynamicalCylinder`, `Dynamics.dynamicalSigmaAlgebra`, `Dynamics.IsGeneratingPartition`
- `Dynamics.dynamicalSigmaAlgebra_eq_of_forall_exists_ediam_lt`,
  `Dynamics.isGeneratingPartition_of_forall_exists_ediam_lt`,
  `Dynamics.dynamicalSigmaAlgebra_eq_of_forall_exists_diam_lt`,
  `Dynamics.isGeneratingPartition_of_forall_exists_diam_lt`,
  `Dynamics.not_isGeneratingPartition_id_univ_Ico`

## Source correspondence

- Section: module overview.
- Definition:
  `Dynamics.restrictIcoMap`, `Dynamics.restrictIcoMap_def`, `Dynamics.liftIcoMeasure`,
  `Dynamics.liftIcoMeasure_def`, `Dynamics.restrictIcoMeasure`, `Dynamics.restrictIcoMeasure_def`.
- Proposition:
  `Dynamics.coe_iterate_restrictIcoMap_of_mapsTo`,
  `Dynamics.restrictIcoMeasure_liftIcoMeasure`, `Dynamics.liftIcoMeasure_compl_Ico`,
  `Dynamics.liftIcoMeasure_restrictIcoMeasure`,
  `Dynamics.isProbabilityMeasure_liftIcoMeasure_iff`,
  `Dynamics.isProbabilityMeasure_restrictIcoMeasure`,
  `Dynamics.measurePreserving_liftIcoMeasure_iff`,
  `Dynamics.compl_Ico_measure_eq_zero_of_measurePreserving`,
  `Dynamics.measurePreserving_restrictIcoMeasure`,
  `Dynamics.integrable_liftIcoMeasure_iff`, `Dynamics.integral_liftIcoMeasure`.
- Definition:
  `Dynamics.IsMeasurablePartition`, `Dynamics.isMeasurablePartition_iff`,
  `Dynamics.HasMeasurableInverseBranches`, `Dynamics.hasMeasurableInverseBranches_iff`,
  `Dynamics.dynamicalCylinder`, `Dynamics.dynamicalCylinder_def`,
  `Dynamics.dynamicalSigmaAlgebra`, `Dynamics.dynamicalSigmaAlgebra_def`,
  `Dynamics.IsGeneratingPartition`, `Dynamics.isGeneratingPartition_iff`.
- Theorem:
  `Dynamics.measurableSet_dynamicalCylinder_dynamicalSigmaAlgebra`,
  `Dynamics.dynamicalSigmaAlgebra_le`, `Dynamics.pairwise_disjoint_dynamicalCylinder`,
  `Dynamics.iUnion_dynamicalCylinder`,
  `Dynamics.dynamicalSigmaAlgebra_eq_of_forall_exists_ediam_lt`,
  `Dynamics.isGeneratingPartition_of_forall_exists_ediam_lt`,
  `Dynamics.dynamicalSigmaAlgebra_eq_of_forall_exists_diam_lt`,
  `Dynamics.isGeneratingPartition_of_forall_exists_diam_lt`,
  `Dynamics.isMeasurablePartition_univ_Ico`,
  `Dynamics.not_isGeneratingPartition_id_univ_Ico`.

## References

* Eduardo Garibaldi, Irene Inoquio-Renteria, *A Ruelle–Perron–Frobenius theorem for expanding
  circle maps with an indifferent fixed point*, arXiv:2111.12882 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section HalfOpenIntervalBridge

open Function MeasureTheory Set
open scoped ENNReal

/-- Restriction of an ambient real map $T : \mathbb{R} \to \mathbb{R}$ to the half-open unit
interval `Set.Ico (0 : ℝ) 1`, sending points whose image exits $[0, 1)$ to $0 \in [0, 1)$. -/
noncomputable def restrictIcoMap (T : ℝ → ℝ) (x : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  ⟨(Ico (0 : ℝ) 1).indicator id (T x.val),
    (Classical.em (T x.val ∈ Ico (0 : ℝ) 1)).elim
      (fun hy ↦ (indicator_of_mem hy id).symm ▸ hy)
      (fun hy ↦ (indicator_of_notMem hy id).symm ▸ ⟨le_rfl, zero_lt_one⟩)⟩

lemma restrictIcoMap_def (T : ℝ → ℝ) (x : Set.Ico (0 : ℝ) 1) :
    (restrictIcoMap T x).val = (Ico (0 : ℝ) 1).indicator id (T x.val) := rfl

@[simp, grind =]
lemma coe_restrictIcoMap_of_mem {T : ℝ → ℝ} {x : Set.Ico (0 : ℝ) 1}
    (hx : T x.val ∈ Set.Ico (0 : ℝ) 1) :
    (restrictIcoMap T x).val = T x.val := by
  rw [restrictIcoMap_def, indicator_of_mem hx, id_eq]

@[simp, grind =]
lemma coe_restrictIcoMap_of_notMem {T : ℝ → ℝ} {x : Set.Ico (0 : ℝ) 1}
    (hx : T x.val ∉ Set.Ico (0 : ℝ) 1) :
    (restrictIcoMap T x).val = 0 := by
  rw [restrictIcoMap_def, indicator_of_notMem hx]

/-- When $T$ maps $[0, 1)$ into $[0, 1)$, `restrictIcoMap T` agrees with $T$ upon coercion to
$\mathbb{R}$. -/
lemma coe_restrictIcoMap_of_mapsTo {T : ℝ → ℝ} (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    (x : Set.Ico (0 : ℝ) 1) :
    (restrictIcoMap T x).val = T x.val :=
  coe_restrictIcoMap_of_mem (hT x.property)

/-- Under forward invariance `Set.MapsTo T (Set.Ico 0 1) (Set.Ico 0 1)`, iterates of
`restrictIcoMap T` on `Set.Ico (0 : ℝ) 1` commute with the subtype inclusion into $\mathbb{R}$. -/
lemma coe_iterate_restrictIcoMap_of_mapsTo {T : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1)) (n : ℕ) (x : Set.Ico (0 : ℝ) 1) :
    (((restrictIcoMap T)^[n]) x).val = (T^[n]) x.val := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      coe_restrictIcoMap_of_mapsTo hT, ih]

@[simp, grind =]
lemma restrictIcoMap_id : restrictIcoMap (id : ℝ → ℝ) = id := by
  ext x
  exact coe_restrictIcoMap_of_mem x.property

/-- Restricting a constant map taking values in $[0, 1)$ produces the corresponding constant map on
`Set.Ico (0 : ℝ) 1`. -/
lemma coe_restrictIcoMap_const {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (x : Set.Ico (0 : ℝ) 1) :
    (restrictIcoMap (fun _ ↦ c) x).val = c :=
  coe_restrictIcoMap_of_mem (T := fun _ ↦ c) hc

/-- Borel measurability of `T : ℝ → ℝ` implies Borel measurability of `restrictIcoMap T`. -/
lemma measurable_restrictIcoMap {T : ℝ → ℝ} (hT : Measurable T) :
    Measurable (restrictIcoMap T) :=
  Measurable.subtype_mk
    ((measurable_id.indicator measurableSet_Ico).comp (hT.comp measurable_subtypeVal))

/-- Borel measurability of the indicator `(Set.Ico (0 : ℝ) 1).indicator T` suffices for Borel
measurability of `restrictIcoMap T`. -/
lemma measurable_restrictIcoMap_of_indicator {T : ℝ → ℝ}
    (hT : Measurable ((Ico (0 : ℝ) 1).indicator T)) :
    Measurable (restrictIcoMap T) := by
  have hsub : Measurable (fun x : Set.Ico (0 : ℝ) 1 ↦ T x.val) := by
    have heq : (fun x : Set.Ico (0 : ℝ) 1 ↦ T x.val) =
        fun x : Set.Ico (0 : ℝ) 1 ↦ (Ico (0 : ℝ) 1).indicator T x.val :=
      funext fun x ↦ (Set.indicator_of_mem x.property T).symm
    rw [heq]
    exact hT.comp measurable_subtypeVal
  exact Measurable.subtype_mk ((measurable_id.indicator measurableSet_Ico).comp hsub)

/-- Pushforward of a Borel measure on `Set.Ico (0 : ℝ) 1` to an ambient Borel measure on
$\mathbb{R}$ supported on $[0, 1)$. -/
noncomputable def liftIcoMeasure (ν : Measure (Set.Ico (0 : ℝ) 1)) : Measure ℝ :=
  Measure.map Subtype.val ν

lemma liftIcoMeasure_def (ν : Measure (Set.Ico (0 : ℝ) 1)) :
    liftIcoMeasure ν = Measure.map Subtype.val ν := rfl

@[simp, grind =]
lemma liftIcoMeasure_apply (ν : Measure (Set.Ico (0 : ℝ) 1)) {A : Set ℝ} (hA : MeasurableSet A) :
    liftIcoMeasure ν A = ν (Subtype.val ⁻¹' A) :=
  Measure.map_apply measurable_subtypeVal hA

/-- Every lifted measure `liftIcoMeasure ν` assigns measure zero to the complement of $[0, 1)$ in
$\mathbb{R}$. -/
lemma liftIcoMeasure_compl_Ico (ν : Measure (Set.Ico (0 : ℝ) 1)) :
    liftIcoMeasure ν (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  rw [liftIcoMeasure_apply ν measurableSet_Ico.compl]
  have hemp : Subtype.val ⁻¹' (Ico (0 : ℝ) 1)ᶜ = (∅ : Set (Set.Ico (0 : ℝ) 1)) :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx x.property
  rw [hemp, measure_empty]

/-- Subspace restriction (via `Measure.comap Subtype.val`) of an ambient Borel measure on
$\mathbb{R}$ to `Set.Ico (0 : ℝ) 1`. -/
noncomputable def restrictIcoMeasure (μ : Measure ℝ) : Measure (Set.Ico (0 : ℝ) 1) :=
  Measure.comap Subtype.val μ

lemma restrictIcoMeasure_def (μ : Measure ℝ) :
    restrictIcoMeasure μ = Measure.comap Subtype.val μ := rfl

@[simp, grind =]
lemma restrictIcoMeasure_apply (μ : Measure ℝ) {B : Set (Set.Ico (0 : ℝ) 1)}
    (hB : MeasurableSet B) :
    restrictIcoMeasure μ B = μ (Subtype.val '' B) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtypeVal measurableSet_Ico).measurableSet_image.mpr hs)
    μ hB

/-- Left-inverse identity `restrictIcoMeasure (liftIcoMeasure ν) = ν` for Borel measures on
`Set.Ico (0 : ℝ) 1`. -/
@[simp, grind =]
lemma restrictIcoMeasure_liftIcoMeasure (ν : Measure (Set.Ico (0 : ℝ) 1)) :
    restrictIcoMeasure (liftIcoMeasure ν) = ν := by
  ext B hB
  rw [restrictIcoMeasure_apply _ hB,
    liftIcoMeasure_apply _
      ((MeasurableEmbedding.subtypeVal measurableSet_Ico).measurableSet_image.mpr hB),
    Set.preimage_image_eq B Subtype.val_injective]

/-- Any Borel measure $\mu$ on $\mathbb{R}$ assigning measure zero to `(Set.Ico (0 : ℝ) 1)ᶜ`
equals the ambient lift of its subspace restriction `restrictIcoMeasure μ`. -/
lemma liftIcoMeasure_restrictIcoMeasure {μ : Measure ℝ}
    (hsupp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) :
    liftIcoMeasure (restrictIcoMeasure μ) = μ := by
  ext A hA
  rw [liftIcoMeasure_apply _ hA, restrictIcoMeasure_apply _ (hA.preimage measurable_subtypeVal),
    Subtype.image_preimage_coe]
  have hdiff : Ico (0 : ℝ) 1 ∩ A = A \ (Ico (0 : ℝ) 1)ᶜ := by
    ext x
    simp [and_comm]
  rw [hdiff, measure_sdiff_null hsupp]

/-- Equivalence of `IsProbabilityMeasure` between `ν` on `Set.Ico (0 : ℝ) 1` and `liftIcoMeasure ν`
on $\mathbb{R}$. -/
lemma isProbabilityMeasure_liftIcoMeasure_iff {ν : Measure (Set.Ico (0 : ℝ) 1)} :
    IsProbabilityMeasure (liftIcoMeasure ν) ↔ IsProbabilityMeasure ν := by
  refine ⟨fun h ↦ ⟨?_⟩, fun h ↦ ⟨?_⟩⟩
  · have h1 := h.measure_univ
    rwa [liftIcoMeasure_apply _ MeasurableSet.univ, preimage_univ] at h1
  · rw [liftIcoMeasure_apply _ MeasurableSet.univ, preimage_univ, measure_univ]

/-- Pullback of a probability measure $\mu$ on $\mathbb{R}$ supported on $[0, 1)$ to a probability
measure `restrictIcoMeasure μ` on `Set.Ico (0 : ℝ) 1`. -/
lemma isProbabilityMeasure_restrictIcoMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) :
    IsProbabilityMeasure (restrictIcoMeasure μ) := by
  rw [← isProbabilityMeasure_liftIcoMeasure_iff, liftIcoMeasure_restrictIcoMeasure hsupp]
  infer_instance

/-- Under forward invariance `Set.MapsTo T (Set.Ico 0 1) (Set.Ico 0 1)`, a Borel-measurable map
$T : \mathbb{R} \to \mathbb{R}$ preserves `liftIcoMeasure ν` if and only if `restrictIcoMap T`
preserves `ν`. -/
theorem measurePreserving_liftIcoMeasure_iff {T : ℝ → ℝ} (hT_meas : Measurable T)
    (hT : Set.MapsTo T (Set.Ico 0 1) (Set.Ico 0 1)) {ν : Measure (Set.Ico (0 : ℝ) 1)} :
    MeasurePreserving T (liftIcoMeasure ν) (liftIcoMeasure ν) ↔
      MeasurePreserving (restrictIcoMap T) ν ν := by
  have hcomp : T ∘ (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) = Subtype.val ∘ restrictIcoMap T :=
    funext fun x ↦ (coe_restrictIcoMap_of_mapsTo hT x).symm
  have hmap : Measure.map T (liftIcoMeasure ν) =
      liftIcoMeasure (Measure.map (restrictIcoMap T) ν) := by
    rw [liftIcoMeasure_def, Measure.map_map hT_meas measurable_subtypeVal, hcomp,
      ← Measure.map_map measurable_subtypeVal (measurable_restrictIcoMap hT_meas),
      ← liftIcoMeasure_def]
  refine ⟨fun h ↦ ⟨measurable_restrictIcoMap hT_meas, ?_⟩, fun h ↦ ⟨hT_meas, ?_⟩⟩
  · calc Measure.map (restrictIcoMap T) ν
        = restrictIcoMeasure (liftIcoMeasure (Measure.map (restrictIcoMap T) ν)) :=
          (restrictIcoMeasure_liftIcoMeasure _).symm
      _ = restrictIcoMeasure (Measure.map T (liftIcoMeasure ν)) := by rw [hmap]
      _ = restrictIcoMeasure (liftIcoMeasure ν) := by rw [h.map_eq]
      _ = ν := restrictIcoMeasure_liftIcoMeasure ν
  · rw [hmap, h.map_eq]

/-- Any $T$-invariant Borel measure on $\mathbb{R}$ assigns measure zero to `(Set.Ico (0 : ℝ) 1)ᶜ`
whenever $T(\mathbb{R}) \subseteq [0, 1)$. -/
lemma compl_Ico_measure_eq_zero_of_measurePreserving {T : ℝ → ℝ} {μ : Measure ℝ}
    (hT_meas : Measurable T) (hT_range : ∀ x : ℝ, T x ∈ Set.Ico 0 1)
    (hμ : MeasurePreserving T μ μ) :
    μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  rw [← hμ.map_eq, Measure.map_apply hT_meas measurableSet_Ico.compl]
  have hemp : T ⁻¹' (Ico (0 : ℝ) 1)ᶜ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (hT_range x)
  rw [hemp, measure_empty]

/-- Pullback of an ambient $T$-invariant Borel measure supported on $[0, 1)$ to an invariant
measure for `restrictIcoMap T` on `Set.Ico (0 : ℝ) 1`. -/
theorem measurePreserving_restrictIcoMeasure {T : ℝ → ℝ} (hT_meas : Measurable T)
    (hT : Set.MapsTo T (Set.Ico 0 1) (Set.Ico 0 1)) {μ : Measure ℝ}
    (hsupp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) (hμ : MeasurePreserving T μ μ) :
    MeasurePreserving (restrictIcoMap T) (restrictIcoMeasure μ) (restrictIcoMeasure μ) := by
  rwa [← measurePreserving_liftIcoMeasure_iff hT_meas hT,
    liftIcoMeasure_restrictIcoMeasure hsupp]

private lemma ae_eq_indicator_liftIcoMeasure (ν : Measure (Set.Ico (0 : ℝ) 1)) (f : ℝ → ℝ) :
    f =ᵐ[liftIcoMeasure ν] (Ico (0 : ℝ) 1).indicator f := by
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (liftIcoMeasure_compl_Ico ν)
  by_contra hmem
  exact hx (Set.indicator_of_mem (not_not.mp hmem) f).symm

/-- Equivalence of Bochner integrability with respect to `liftIcoMeasure ν` on $\mathbb{R}$ and
integrability of the subtype restriction with respect to $\nu$ on `Set.Ico (0 : ℝ) 1`. -/
lemma integrable_liftIcoMeasure_iff {ν : Measure (Set.Ico (0 : ℝ) 1)} {f : ℝ → ℝ}
    (hf : Measurable ((Set.Ico (0 : ℝ) 1).indicator f)) :
    Integrable f (liftIcoMeasure ν) ↔ Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ f x.val) ν := by
  rw [integrable_congr (ae_eq_indicator_liftIcoMeasure ν f), liftIcoMeasure_def,
    integrable_map_measure hf.aestronglyMeasurable measurable_subtypeVal.aemeasurable]
  exact integrable_congr (Filter.Eventually.of_forall fun x ↦ Set.indicator_of_mem x.property f)

/-- Equality of Bochner integrals with respect to `liftIcoMeasure ν` on $\mathbb{R}$ and with
respect to $\nu$ on `Set.Ico (0 : ℝ) 1`. -/
lemma integral_liftIcoMeasure {ν : Measure (Set.Ico (0 : ℝ) 1)} {f : ℝ → ℝ}
    (hf : Measurable ((Set.Ico (0 : ℝ) 1).indicator f)) :
    ∫ x, f x ∂(liftIcoMeasure ν) = ∫ x : Set.Ico (0 : ℝ) 1, f x.val ∂ν := by
  rw [integral_congr_ae (ae_eq_indicator_liftIcoMeasure ν f), liftIcoMeasure_def,
    integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Set.indicator_of_mem x.property f)

end HalfOpenIntervalBridge

section MeasurablePartition

open Function MeasureTheory Set
open scoped ENNReal

/-- An indexed family `P : ι → Set X` of subsets of a measurable space `X` is a measurable
partition if every atom `P i` is measurable, the atoms are pairwise disjoint, and their union is
`Set.univ`. -/
def IsMeasurablePartition {X ι : Type*} [MeasurableSpace X] (P : ι → Set X) : Prop :=
  (∀ i : ι, MeasurableSet (P i)) ∧ Pairwise (Function.onFun Disjoint P) ∧
    (⋃ i : ι, P i) = Set.univ

lemma isMeasurablePartition_def {X ι : Type*} [MeasurableSpace X] (P : ι → Set X) :
    IsMeasurablePartition P =
      ((∀ i : ι, MeasurableSet (P i)) ∧ Pairwise (Function.onFun Disjoint P) ∧
        (⋃ i : ι, P i) = Set.univ) := rfl

@[simp, grind =]
lemma isMeasurablePartition_iff {X ι : Type*} [MeasurableSpace X] {P : ι → Set X} :
    IsMeasurablePartition P ↔
      (∀ i : ι, MeasurableSet (P i)) ∧ Pairwise (Function.onFun Disjoint P) ∧
        (⋃ i : ι, P i) = Set.univ := Iff.rfl

namespace IsMeasurablePartition

variable {X ι : Type*} [MeasurableSpace X] {P : ι → Set X}

protected lemma measurableSet (hP : IsMeasurablePartition P) (i : ι) : MeasurableSet (P i) :=
  hP.1 i

protected lemma pairwise_disjoint (hP : IsMeasurablePartition P) :
    Pairwise (Function.onFun Disjoint P) :=
  hP.2.1

protected lemma iUnion_eq_univ (hP : IsMeasurablePartition P) : (⋃ i : ι, P i) = Set.univ :=
  hP.2.2

/-- Every point of `X` belongs to at least one atom of a measurable partition `P`. -/
lemma exists_mem (hP : IsMeasurablePartition P) (x : X) : ∃ i : ι, x ∈ P i :=
  mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ mem_univ x)

/-- Distinct indices cannot share a common point under a measurable partition `P`. -/
lemma eq_of_mem (hP : IsMeasurablePartition P) {i j : ι} {x : X} (hi : x ∈ P i) (hj : x ∈ P j) :
    i = j := by
  by_contra hne
  exact disjoint_left.mp (hP.pairwise_disjoint hne) hi hj

end IsMeasurablePartition

private def realHalfLinePartition : Fin 2 → Set ℝ :=
  fun i ↦ if i = 0 then Iio (0 : ℝ) else Ici 0

private lemma isMeasurablePartition_realHalfLinePartition :
    IsMeasurablePartition realHalfLinePartition := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [realHalfLinePartition, hi, measurableSet_Iio, measurableSet_Ici]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_left.mpr fun x (hx : x < 0) (hy : (0 : ℝ) ≤ x) ↦ not_lt_of_ge hy hx
    · exact disjoint_left.mpr fun x (hx : (0 : ℝ) ≤ x) (hy : x < 0) ↦ not_lt_of_ge hx hy
    · exact absurd rfl hij
  · ext x
    simp only [realHalfLinePartition, mem_iUnion, mem_univ, iff_true]
    rcases lt_or_ge x 0 with hx | hx
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨1, by simp [hx]⟩

/-- Non-vacuity witness for `IsMeasurablePartition` on the nontrivial Borel space $\mathbb{R}$ and
index type `Fin 2`. -/
lemma exists_isMeasurablePartition : ∃ P : Fin 2 → Set ℝ, IsMeasurablePartition P :=
  ⟨realHalfLinePartition, isMeasurablePartition_realHalfLinePartition⟩

/-- Non-tautology witness for `IsMeasurablePartition` on the nontrivial Borel space $\mathbb{R}$
and index type `Fin 2`. -/
lemma exists_not_isMeasurablePartition : ∃ P : Fin 2 → Set ℝ, ¬ IsMeasurablePartition P := by
  refine ⟨fun _ ↦ Set.univ, fun hP ↦ ?_⟩
  have hdisj : Disjoint (Set.univ : Set ℝ) Set.univ :=
    hP.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)
  exact disjoint_left.mp hdisj (mem_univ (0 : ℝ)) (mem_univ 0)

/-- Given a self-map `T : X → X` and an indexed family `P : ι → Set X` on a measurable space `X`,
`(D, ψ)` is a measurable inverse-branch family for `(T, P)` if every target set `D i` is
measurable, every branch inverse `ψ i : X → X` is measurable, `T` maps `P i` into `D i` with left
inverse `ψ i`, and `ψ i` maps `D i` into `P i` with left inverse `T`. -/
def HasMeasurableInverseBranches {X ι : Type*} [MeasurableSpace X] (T : X → X)
    (P D : ι → Set X) (ψ : ι → X → X) : Prop :=
  (∀ i : ι, MeasurableSet (D i)) ∧ (∀ i : ι, Measurable (ψ i)) ∧
    (∀ i : ι, ∀ y ∈ P i, T y ∈ D i ∧ ψ i (T y) = y) ∧
    (∀ i : ι, ∀ x ∈ D i, ψ i x ∈ P i ∧ T (ψ i x) = x)

lemma hasMeasurableInverseBranches_def {X ι : Type*} [MeasurableSpace X] (T : X → X)
    (P D : ι → Set X) (ψ : ι → X → X) :
    HasMeasurableInverseBranches T P D ψ =
      ((∀ i : ι, MeasurableSet (D i)) ∧ (∀ i : ι, Measurable (ψ i)) ∧
        (∀ i : ι, ∀ y ∈ P i, T y ∈ D i ∧ ψ i (T y) = y) ∧
        (∀ i : ι, ∀ x ∈ D i, ψ i x ∈ P i ∧ T (ψ i x) = x)) := rfl

@[simp, grind =]
lemma hasMeasurableInverseBranches_iff {X ι : Type*} [MeasurableSpace X] {T : X → X}
    {P D : ι → Set X} {ψ : ι → X → X} :
    HasMeasurableInverseBranches T P D ψ ↔
      (∀ i : ι, MeasurableSet (D i)) ∧ (∀ i : ι, Measurable (ψ i)) ∧
        (∀ i : ι, ∀ y ∈ P i, T y ∈ D i ∧ ψ i (T y) = y) ∧
        (∀ i : ι, ∀ x ∈ D i, ψ i x ∈ P i ∧ T (ψ i x) = x) := Iff.rfl

namespace HasMeasurableInverseBranches

variable {X ι : Type*} [MeasurableSpace X] {T : X → X} {P D : ι → Set X} {ψ : ι → X → X}

protected lemma measurableSet_domain (h : HasMeasurableInverseBranches T P D ψ) (i : ι) :
    MeasurableSet (D i) :=
  h.1 i

protected lemma measurable_inv (h : HasMeasurableInverseBranches T P D ψ) (i : ι) :
    Measurable (ψ i) :=
  h.2.1 i

lemma apply_mem_domain (h : HasMeasurableInverseBranches T P D ψ) (i : ι) {y : X} (hy : y ∈ P i) :
    T y ∈ D i :=
  (h.2.2.1 i y hy).1

lemma left_inv (h : HasMeasurableInverseBranches T P D ψ) (i : ι) {y : X} (hy : y ∈ P i) :
    ψ i (T y) = y :=
  (h.2.2.1 i y hy).2

lemma inv_mem_atom (h : HasMeasurableInverseBranches T P D ψ) (i : ι) {x : X} (hx : x ∈ D i) :
    ψ i x ∈ P i :=
  (h.2.2.2 i x hx).1

lemma right_inv (h : HasMeasurableInverseBranches T P D ψ) (i : ι) {x : X} (hx : x ∈ D i) :
    T (ψ i x) = x :=
  (h.2.2.2 i x hx).2

lemma mapsTo (h : HasMeasurableInverseBranches T P D ψ) (i : ι) : MapsTo T (P i) (D i) :=
  fun _ hy ↦ h.apply_mem_domain i hy

lemma mapsTo_inv (h : HasMeasurableInverseBranches T P D ψ) (i : ι) : MapsTo (ψ i) (D i) (P i) :=
  fun _ hx ↦ h.inv_mem_atom i hx

/-- Each branch `T` restricts to a bijection from `P i` onto `D i`. -/
lemma bijOn (h : HasMeasurableInverseBranches T P D ψ) (i : ι) : BijOn T (P i) (D i) := by
  refine ⟨h.mapsTo i, ?_, fun x hx ↦ ⟨ψ i x, h.inv_mem_atom i hx, h.right_inv i hx⟩⟩
  intro y₁ hy₁ y₂ hy₂ heq
  calc y₁ = ψ i (T y₁) := (h.left_inv i hy₁).symm
    _ = ψ i (T y₂) := by rw [heq]
    _ = y₂ := h.left_inv i hy₂

/-- On each branch `i`, intersecting the preimage `T ⁻¹' B` with `P i` equals the forward image
under `ψ i` of `D i ∩ B`. -/
lemma preimage_inter_eq_image (h : HasMeasurableInverseBranches T P D ψ) (i : ι) (B : Set X) :
    P i ∩ T ⁻¹' B = ψ i '' (D i ∩ B) := by
  ext y
  refine ⟨fun ⟨hyP, hyB⟩ ↦ ⟨T y, ⟨h.apply_mem_domain i hyP, hyB⟩, h.left_inv i hyP⟩, ?_⟩
  rintro ⟨x, ⟨hxD, hxB⟩, rfl⟩
  exact ⟨h.inv_mem_atom i hxD, by simpa [mem_preimage, h.right_inv i hxD] using hxB⟩

end HasMeasurableInverseBranches

/-- Non-vacuity witness for `HasMeasurableInverseBranches` on $\mathbb{R}$ over `Fin 2`. -/
lemma exists_hasMeasurableInverseBranches :
    ∃ (T : ℝ → ℝ) (P D : Fin 2 → Set ℝ) (ψ : Fin 2 → ℝ → ℝ),
      IsMeasurablePartition P ∧ HasMeasurableInverseBranches T P D ψ := by
  refine ⟨fun x ↦ 2 * x, realHalfLinePartition, realHalfLinePartition, fun _ x ↦ x / 2,
    isMeasurablePartition_realHalfLinePartition,
    isMeasurablePartition_realHalfLinePartition.measurableSet,
    fun _ ↦ measurable_id.div_const 2, ?_, ?_⟩
  · intro i y hy
    by_cases hi : i = 0
    · simp only [realHalfLinePartition, hi, ↓reduceIte, mem_Iio] at hy ⊢
      exact ⟨by linarith, by ring⟩
    · simp only [realHalfLinePartition, hi, ↓reduceIte, mem_Ici] at hy ⊢
      exact ⟨by linarith, by ring⟩
  · intro i x hx
    by_cases hi : i = 0
    · simp only [realHalfLinePartition, hi, ↓reduceIte, mem_Iio] at hx ⊢
      exact ⟨by linarith, by ring⟩
    · simp only [realHalfLinePartition, hi, ↓reduceIte, mem_Ici] at hx ⊢
      exact ⟨by linarith, by ring⟩

/-- Non-tautology witness for `HasMeasurableInverseBranches` on $\mathbb{R}$ over `Fin 2`. -/
lemma exists_not_hasMeasurableInverseBranches :
    ∃ (T : ℝ → ℝ) (P D : Fin 2 → Set ℝ) (ψ : Fin 2 → ℝ → ℝ),
      ¬ HasMeasurableInverseBranches T P D ψ := by
  refine ⟨fun _ ↦ 0, fun _ ↦ Ici 0, fun _ ↦ Ici 0, fun _ ↦ id, fun h ↦ ?_⟩
  have h1 : (1 : ℝ) = 0 := by
    simpa using (h.left_inv 0 (show (1 : ℝ) ∈ Ici 0 by norm_num)).symm
  norm_num at h1

end MeasurablePartition

section DynamicalCylindersAndGenerator

open Function MeasureTheory Set
open scoped ENNReal

/-- The rank-`n` dynamical cylinder `⋂ k : Fin n, (T^[k.1]) ⁻¹' P (u k)` associated with a
self-map `T : X → X`, an indexed family `P : ι → Set X`, and a finite word `u : Fin n → ι`. -/
def dynamicalCylinder {X ι : Type*} (T : X → X) (P : ι → Set X) (n : ℕ) (u : Fin n → ι) : Set X :=
  ⋂ k : Fin n, (T^[k.val]) ⁻¹' P (u k)

lemma dynamicalCylinder_def {X ι : Type*} (T : X → X) (P : ι → Set X) (n : ℕ) (u : Fin n → ι) :
    dynamicalCylinder T P n u = ⋂ k : Fin n, (T^[k.val]) ⁻¹' P (u k) := rfl

@[simp, grind =]
lemma mem_dynamicalCylinder_iff {X ι : Type*} {T : X → X} {P : ι → Set X} {n : ℕ}
    {u : Fin n → ι} {x : X} :
    x ∈ dynamicalCylinder T P n u ↔ ∀ k : Fin n, (T^[k.val]) x ∈ P (u k) := by
  simp [dynamicalCylinder_def]

@[simp, grind =]
lemma dynamicalCylinder_zero {X ι : Type*} (T : X → X) (P : ι → Set X) (u : Fin 0 → ι) :
    dynamicalCylinder T P 0 u = Set.univ := by
  simp [dynamicalCylinder_def]

/-- A rank-$1$ dynamical cylinder coincides with the initial partition atom `P (u 0)`. -/
lemma dynamicalCylinder_one {X ι : Type*} (T : X → X) (P : ι → Set X) (u : Fin 1 → ι) :
    dynamicalCylinder T P 1 u = P (u 0) := by
  ext x
  simp [Fin.forall_fin_one]

/-- Recursive decomposition of a rank-$(n + 1)$ dynamical cylinder into the initial atom `P (u 0)`
intersected with the preimage under `T` of the shifted rank-$n$ cylinder. -/
lemma dynamicalCylinder_succ {X ι : Type*} (T : X → X) (P : ι → Set X) (n : ℕ)
    (u : Fin (n + 1) → ι) :
    dynamicalCylinder T P (n + 1) u =
      P (u 0) ∩ T ⁻¹' dynamicalCylinder T P n (fun k ↦ u k.succ) := by
  ext x
  simp only [mem_dynamicalCylinder_iff, Fin.forall_fin_succ, Fin.val_zero, iterate_zero, id_eq,
    Fin.val_succ, iterate_succ_apply, mem_inter_iff, mem_preimage]

/-- Pairwise disjointness of `P` implies pairwise disjointness of the rank-$n$ dynamical cylinders
`dynamicalCylinder T P n`. -/
lemma pairwise_disjoint_dynamicalCylinder {X ι : Type*} (T : X → X) {P : ι → Set X}
    (hd : Pairwise (Function.onFun Disjoint P)) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (dynamicalCylinder T P n)) := by
  intro u v huv
  have hex : ∃ k : Fin n, u k ≠ v k := by
    by_contra hall
    push Not at hall
    exact huv (funext hall)
  obtain ⟨k, hk⟩ := hex
  exact disjoint_left.mpr fun x hxu hxv ↦
    disjoint_left.mp (hd hk) (mem_dynamicalCylinder_iff.mp hxu k)
      (mem_dynamicalCylinder_iff.mp hxv k)

/-- If the atoms of `P` cover `Set.univ`, then for every `n : ℕ` the rank-$n$ dynamical cylinders
`dynamicalCylinder T P n u` cover `Set.univ`. -/
lemma iUnion_dynamicalCylinder {X ι : Type*} (T : X → X) {P : ι → Set X}
    (hu : (⋃ i : ι, P i) = Set.univ) (n : ℕ) :
    (⋃ u : Fin n → ι, dynamicalCylinder T P n u) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  have hmem : ∀ k : Fin n, ∃ i : ι, (T^[k.val]) x ∈ P i := fun k ↦
    mem_iUnion.mp (hu.symm ▸ mem_univ ((T^[k.val]) x))
  choose u hu_mem using hmem
  exact mem_iUnion.mpr ⟨u, mem_dynamicalCylinder_iff.mpr hu_mem⟩

/-- The one-sided dynamical $\sigma$-algebra generated on `X` by the preimages `(T^[k]) ⁻¹' P i`
for `k : ℕ` and `i : ι`. -/
@[instance_reducible]
def dynamicalSigmaAlgebra {X ι : Type*} (T : X → X) (P : ι → Set X) : MeasurableSpace X :=
  MeasurableSpace.generateFrom {S : Set X | ∃ (k : ℕ) (i : ι), S = (T^[k]) ⁻¹' P i}

lemma dynamicalSigmaAlgebra_def {X ι : Type*} (T : X → X) (P : ι → Set X) :
    dynamicalSigmaAlgebra T P =
      MeasurableSpace.generateFrom {S : Set X | ∃ (k : ℕ) (i : ι), S = (T^[k]) ⁻¹' P i} := rfl

/-- Every iterate preimage `(T^[k]) ⁻¹' P i` belongs to `dynamicalSigmaAlgebra T P`. -/
lemma measurableSet_preimage_iterate_dynamicalSigmaAlgebra {X ι : Type*} (T : X → X)
    (P : ι → Set X) (k : ℕ) (i : ι) :
    MeasurableSet[dynamicalSigmaAlgebra T P] ((T^[k]) ⁻¹' P i) :=
  MeasurableSpace.measurableSet_generateFrom ⟨k, i, rfl⟩

/-- Every rank-$n$ dynamical cylinder belongs to `dynamicalSigmaAlgebra T P`. -/
lemma measurableSet_dynamicalCylinder_dynamicalSigmaAlgebra {X ι : Type*} (T : X → X)
    (P : ι → Set X) (n : ℕ) (u : Fin n → ι) :
    MeasurableSet[dynamicalSigmaAlgebra T P] (dynamicalCylinder T P n u) := by
  let _ : MeasurableSpace X := dynamicalSigmaAlgebra T P
  exact MeasurableSet.iInter fun k ↦
    measurableSet_preimage_iterate_dynamicalSigmaAlgebra T P k.val (u k)

/-- Whenever `T` is measurable and each atom `P i` is measurable, `dynamicalSigmaAlgebra T P` is a
sub-$\sigma$-algebra of the ambient measurable space on `X`. -/
lemma dynamicalSigmaAlgebra_le {X ι : Type*} [mX : MeasurableSpace X] {T : X → X}
    {P : ι → Set X} (hT : Measurable T) (hP : ∀ i : ι, MeasurableSet (P i)) :
    dynamicalSigmaAlgebra T P ≤ mX := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro S ⟨k, i, rfl⟩
  exact (hP i).preimage (hT.iterate k)

/-- For a measurable map `T` and measurable partition `P`, the rank-$n$ dynamical cylinders form an
indexed measurable partition of `X`. -/
lemma IsMeasurablePartition.dynamicalCylinder {X ι : Type*} [MeasurableSpace X]
    {P : ι → Set X} (hP : IsMeasurablePartition P) {T : X → X} (hT : Measurable T) (n : ℕ) :
    IsMeasurablePartition (Dynamics.dynamicalCylinder T P n) :=
  ⟨fun u ↦ dynamicalSigmaAlgebra_le hT hP.measurableSet _
      (measurableSet_dynamicalCylinder_dynamicalSigmaAlgebra T P n u),
    pairwise_disjoint_dynamicalCylinder T hP.pairwise_disjoint n,
    iUnion_dynamicalCylinder T hP.iUnion_eq_univ n⟩

/-- An indexed family `P : ι → Set X` is a one-sided generating partition for `(X, T, μ)` if `P` is
a measurable partition of `X` and every ambient measurable set `A` agrees `μ`-almost everywhere
(zero measure of symmetric difference) with a set in `dynamicalSigmaAlgebra T P`. -/
def IsGeneratingPartition {X ι : Type*} [mX : MeasurableSpace X] (T : X → X) (μ : Measure X)
    (P : ι → Set X) : Prop :=
  IsMeasurablePartition P ∧
    ∀ A : Set X, MeasurableSet[mX] A →
      ∃ B : Set X, MeasurableSet[dynamicalSigmaAlgebra T P] B ∧ μ (symmDiff A B) = 0

lemma isGeneratingPartition_def {X ι : Type*} [mX : MeasurableSpace X] (T : X → X)
    (μ : Measure X) (P : ι → Set X) :
    IsGeneratingPartition T μ P =
      (IsMeasurablePartition P ∧
        ∀ A : Set X, MeasurableSet[mX] A →
          ∃ B : Set X, MeasurableSet[dynamicalSigmaAlgebra T P] B ∧ μ (symmDiff A B) = 0) := rfl

@[simp, grind =]
lemma isGeneratingPartition_iff {X ι : Type*} [mX : MeasurableSpace X] {T : X → X}
    {μ : Measure X} {P : ι → Set X} :
    IsGeneratingPartition T μ P ↔
      IsMeasurablePartition P ∧
        ∀ A : Set X, MeasurableSet[mX] A →
          ∃ B : Set X, MeasurableSet[dynamicalSigmaAlgebra T P] B ∧ μ (symmDiff A B) = 0 :=
  Iff.rfl

protected lemma IsGeneratingPartition.isMeasurablePartition {X ι : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} {P : ι → Set X} (h : IsGeneratingPartition T μ P) :
    IsMeasurablePartition P :=
  h.1

/-- Whenever `P` is a measurable partition whose one-sided dynamical $\sigma$-algebra coincides with
the ambient measurable space `mX`, `P` is a one-sided generating partition for every measure `μ` on
`X`. -/
lemma isGeneratingPartition_of_dynamicalSigmaAlgebra_eq {X ι : Type*} [mX : MeasurableSpace X]
    {T : X → X} {μ : Measure X} {P : ι → Set X} (hP : IsMeasurablePartition P)
    (hσ : dynamicalSigmaAlgebra T P = mX) :
    IsGeneratingPartition T μ P :=
  ⟨hP, fun A hA ↦ ⟨A, hσ ▸ hA, by simp⟩⟩

/-- On any Borel pseudometric space `X` with a countable index type `ι`, if every positive threshold
`r > 0` admits a cylinder rank `n` at which all rank-`n` dynamical cylinders have extended diameter
strictly less than `ENNReal.ofReal r`, then `dynamicalSigmaAlgebra T P` coincides with the Borel
$\sigma$-algebra on `X`. -/
theorem dynamicalSigmaAlgebra_eq_of_forall_exists_ediam_lt {X ι : Type*}
    [PseudoMetricSpace X] [mX : MeasurableSpace X] [BorelSpace X] [Countable ι]
    {T : X → X} {P : ι → Set X} (hT : Measurable T) (hP : IsMeasurablePartition P)
    (hediam : ∀ r : ℝ, 0 < r →
      ∃ n : ℕ, ∀ u : Fin n → ι, Metric.ediam (dynamicalCylinder T P n u) < ENNReal.ofReal r) :
    dynamicalSigmaAlgebra T P = mX := by
  refine le_antisymm (dynamicalSigmaAlgebra_le hT hP.measurableSet) ?_
  rw [BorelSpace.measurable_eq (α := X)]
  refine MeasurableSpace.generateFrom_le ?_
  intro U hU
  let W := {q : Σ n : ℕ, Fin n → ι // dynamicalCylinder T P q.1 q.2 ⊆ U}
  have hU_eq : U = ⋃ p : W, dynamicalCylinder T P p.val.1 p.val.2 := by
    refine Subset.antisymm (fun x hxU ↦ ?_) (iUnion_subset fun p ↦ p.property)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨n, hn⟩ := hediam r hr
    have hx_univ : x ∈ ⋃ u : Fin n → ι, dynamicalCylinder T P n u := by
      rw [iUnion_dynamicalCylinder T hP.iUnion_eq_univ n]
      exact mem_univ x
    obtain ⟨u, hxu⟩ := mem_iUnion.mp hx_univ
    have hsub : dynamicalCylinder T P n u ⊆ U := fun y hyu ↦ hball <|
      edist_lt_ofReal.mp ((Metric.edist_le_ediam_of_mem hyu hxu).trans_lt (hn u))
    exact mem_iUnion.mpr ⟨⟨⟨n, u⟩, hsub⟩, hxu⟩
  let _ : MeasurableSpace X := dynamicalSigmaAlgebra T P
  rw [hU_eq]
  exact MeasurableSet.iUnion fun p ↦
    measurableSet_dynamicalCylinder_dynamicalSigmaAlgebra T P p.val.1 p.val.2

/-- Under the vanishing extended cylinder diameter hypothesis on a Borel pseudometric space with a
countable index set `ι`, `P` is a one-sided generating partition for every Borel measure `μ` on
`X`. -/
theorem isGeneratingPartition_of_forall_exists_ediam_lt {X ι : Type*}
    [PseudoMetricSpace X] [mX : MeasurableSpace X] [BorelSpace X] [Countable ι]
    {T : X → X} {μ : Measure X} {P : ι → Set X} (hT : Measurable T)
    (hP : IsMeasurablePartition P)
    (hediam : ∀ r : ℝ, 0 < r →
      ∃ n : ℕ, ∀ u : Fin n → ι, Metric.ediam (dynamicalCylinder T P n u) < ENNReal.ofReal r) :
    IsGeneratingPartition T μ P :=
  isGeneratingPartition_of_dynamicalSigmaAlgebra_eq hP
    (dynamicalSigmaAlgebra_eq_of_forall_exists_ediam_lt hT hP hediam)

/-- On any bounded Borel pseudometric space `X` with a countable index type `ι`, if every `r > 0`
admits a cylinder rank `n` at which all rank-`n` dynamical cylinders have metric diameter strictly
less than `r`, then `dynamicalSigmaAlgebra T P` coincides with the Borel $\sigma$-algebra on `X`. -/
theorem dynamicalSigmaAlgebra_eq_of_forall_exists_diam_lt {X ι : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [mX : MeasurableSpace X] [BorelSpace X] [Countable ι]
    {T : X → X} {P : ι → Set X} (hT : Measurable T) (hP : IsMeasurablePartition P)
    (hdiam : ∀ r : ℝ, 0 < r →
      ∃ n : ℕ, ∀ u : Fin n → ι, Metric.diam (dynamicalCylinder T P n u) < r) :
    dynamicalSigmaAlgebra T P = mX := by
  refine dynamicalSigmaAlgebra_eq_of_forall_exists_ediam_lt hT hP fun r hr ↦ ?_
  obtain ⟨n, hn⟩ := hdiam r hr
  refine ⟨n, fun u ↦ ?_⟩
  have hbdd : Bornology.IsBounded (dynamicalCylinder T P n u) :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  rw [← ENNReal.ofReal_toReal hbdd.ediam_ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (hn u)

/-- Under the vanishing metric cylinder diameter hypothesis on a bounded Borel pseudometric space
with a countable index set `ι`, `P` is a one-sided generating partition for every Borel measure `μ`
on `X`. -/
theorem isGeneratingPartition_of_forall_exists_diam_lt {X ι : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [mX : MeasurableSpace X] [BorelSpace X] [Countable ι]
    {T : X → X} {μ : Measure X} {P : ι → Set X} (hT : Measurable T)
    (hP : IsMeasurablePartition P)
    (hdiam : ∀ r : ℝ, 0 < r →
      ∃ n : ℕ, ∀ u : Fin n → ι, Metric.diam (dynamicalCylinder T P n u) < r) :
    IsGeneratingPartition T μ P :=
  isGeneratingPartition_of_dynamicalSigmaAlgebra_eq hP
    (dynamicalSigmaAlgebra_eq_of_forall_exists_diam_lt hT hP hdiam)

private lemma restrictIcoMeasure_volume_restrict_preimage_Ico {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    restrictIcoMeasure (volume.restrict (Ico (0 : ℝ) 1)) (Subtype.val ⁻¹' Ico a b) =
      ENNReal.ofReal (b - a) := by
  have hsub : Ico a b ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico ha hb
  rw [restrictIcoMeasure_apply _ (measurableSet_Ico.preimage measurable_subtypeVal),
    Subtype.image_preimage_coe, inter_eq_right.mpr hsub,
    Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub, Real.volume_Ico]

/-- The single-atom family `fun _ : Unit ↦ Set.univ` on `Set.Ico (0 : ℝ) 1` is an indexed
measurable partition. -/
lemma isMeasurablePartition_univ_Ico :
    IsMeasurablePartition (fun _ : Unit ↦ (Set.univ : Set (Set.Ico (0 : ℝ) 1))) :=
  ⟨fun _ ↦ MeasurableSet.univ, fun _ _ hne ↦ absurd (Subsingleton.elim _ _) hne, iUnion_const _⟩

/-- On `Set.Ico (0 : ℝ) 1` equipped with restricted Lebesgue measure and the identity map, the
single-atom partition `fun _ : Unit ↦ Set.univ` is not a one-sided generating partition. -/
theorem not_isGeneratingPartition_id_univ_Ico :
    ¬ IsGeneratingPartition (id : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
      (restrictIcoMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)))
      (fun _ : Unit ↦ Set.univ) := by
  intro hgen
  have hbot : dynamicalSigmaAlgebra (id : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
      (fun _ : Unit ↦ Set.univ) = ⊥ := by
    refine le_bot_iff.mp (MeasurableSpace.generateFrom_le ?_)
    rintro S ⟨k, _, rfl⟩
    simpa only [iterate_id, preimage_univ] using (@MeasurableSet.univ (Set.Ico (0 : ℝ) 1) ⊥)
  let A : Set (Set.Ico (0 : ℝ) 1) := Subtype.val ⁻¹' Ico (0 : ℝ) (1 / 2)
  have hA : MeasurableSet A := measurableSet_Ico.preimage measurable_subtypeVal
  obtain ⟨B, hB, hsymm⟩ := hgen.2 A hA
  rw [hbot] at hB
  rcases MeasurableSpace.measurableSet_bot_iff.mp hB with rfl | rfl
  · have hAE : symmDiff A ∅ = A := symmDiff_bot A
    rw [hAE,
      restrictIcoMeasure_volume_restrict_preimage_Ico (by norm_num) (by norm_num)] at hsymm
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hsymm
  · have hAU : symmDiff A Set.univ = Aᶜ := symmDiff_top A
    rw [hAU] at hsymm
    let C : Set (Set.Ico (0 : ℝ) 1) := Subtype.val ⁻¹' Ico (1 / 2 : ℝ) 1
    have hC_sub : C ⊆ Aᶜ := fun x hx hxA ↦ not_lt_of_ge hx.1 hxA.2
    have hC_zero : restrictIcoMeasure (volume.restrict (Ico (0 : ℝ) 1)) C = 0 :=
      measure_mono_null hC_sub hsymm
    rw [restrictIcoMeasure_volume_restrict_preimage_Ico (by norm_num) (by norm_num)] at hC_zero
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hC_zero

/-- Non-vacuity witness for `IsGeneratingPartition` on the nontrivial countable metric space
$\mathbb{Z}$ equipped with counting measure and the unit shift. -/
lemma exists_isGeneratingPartition :
    ∃ (T : ℤ → ℤ) (μ : Measure ℤ) (P : ℤ → Set ℤ),
      μ ≠ 0 ∧ IsGeneratingPartition T μ P := by
  refine ⟨fun k ↦ k + 1, Measure.count, fun k ↦ {k}, ?_, ?_⟩
  · intro hzero
    have h1 : Measure.count ({0} : Set ℤ) = 0 := by simp [hzero]
    simp at h1
  · refine isGeneratingPartition_of_forall_exists_ediam_lt (by fun_prop) ⟨?_, ?_, ?_⟩ fun r hr ↦ ?_
    · exact fun k ↦ measurableSet_singleton k
    · exact fun i j hij ↦ disjoint_singleton.mpr hij
    · ext k
      simp
    · refine ⟨1, fun u ↦ ?_⟩
      rw [dynamicalCylinder_one, Metric.ediam_singleton]
      exact ENNReal.ofReal_pos.mpr hr

/-- Non-tautology witness for `IsGeneratingPartition` over nontrivial carrier `Set.Ico (0 : ℝ) 1`
and nontrivial index type `Bool` with two positive-measure atoms under restricted Lebesgue
measure. -/
lemma exists_not_isGeneratingPartition :
    ∃ (T : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (μ : Measure (Set.Ico (0 : ℝ) 1))
      (P : Bool → Set (Set.Ico (0 : ℝ) 1)),
      IsProbabilityMeasure μ ∧ IsMeasurablePartition P ∧ ¬ IsGeneratingPartition T μ P := by
  let f : Set.Ico (0 : ℝ) 1 → Bool := fun x ↦ decide (x.val < 1 / 2)
  let P : Bool → Set (Set.Ico (0 : ℝ) 1) := fun b ↦ f ⁻¹' {b}
  let μ : Measure (Set.Ico (0 : ℝ) 1) := restrictIcoMeasure (volume.restrict (Ico (0 : ℝ) 1))
  have hsupp : (volume.restrict (Ico (0 : ℝ) 1)) (Ico (0 : ℝ) 1)ᶜ = 0 := by
    simp [Measure.restrict_apply measurableSet_Ico.compl]
  have hprob_amb : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  have hP : IsMeasurablePartition P := by
    refine ⟨?_, ?_, ?_⟩
    · intro b
      cases b
      · have heq : P false = Subtype.val ⁻¹' Ici (1 / 2 : ℝ) := by
          ext x
          simp [P, f]
        rw [heq]
        exact measurableSet_Ici.preimage measurable_subtypeVal
      · have heq : P true = Subtype.val ⁻¹' Iio (1 / 2 : ℝ) := by
          ext x
          simp [P, f]
        rw [heq]
        exact measurableSet_Iio.preimage measurable_subtypeVal
    · intro b₁ b₂ hne
      exact disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
    · ext x
      exact ⟨fun _ ↦ mem_univ x, fun _ ↦ mem_iUnion.mpr ⟨f x, rfl⟩⟩
  refine ⟨id, μ, P, isProbabilityMeasure_restrictIcoMeasure hsupp, hP, fun hgen ↦ ?_⟩
  have hle : dynamicalSigmaAlgebra id P ≤ MeasurableSpace.comap f ⊤ := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨k, b, rfl⟩
    exact ⟨{b}, trivial, by simp [P]⟩
  let A : Set (Set.Ico (0 : ℝ) 1) := Subtype.val ⁻¹' Ico (0 : ℝ) (1 / 4)
  have hA : MeasurableSet A := measurableSet_Ico.preimage measurable_subtypeVal
  obtain ⟨B, hB, hsymm⟩ := hgen.2 A hA
  obtain ⟨S, -, rfl⟩ := hle B hB
  by_cases htrue : true ∈ S
  · let C : Set (Set.Ico (0 : ℝ) 1) := Subtype.val ⁻¹' Ico (1 / 4 : ℝ) (1 / 2)
    have hC_sub : C ⊆ symmDiff A (f ⁻¹' S) := fun x hx ↦
      have hfx : f x = true := decide_eq_true hx.2
      Or.inr ⟨show f x ∈ S by rwa [hfx], fun hxA ↦ not_lt_of_ge hx.1 hxA.2⟩
    have hC_zero : μ C = 0 := measure_mono_null hC_sub hsymm
    rw [restrictIcoMeasure_volume_restrict_preimage_Ico (by norm_num) (by norm_num)] at hC_zero
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hC_zero
  · have hA_sub : A ⊆ symmDiff A (f ⁻¹' S) := fun x hxA ↦
      have hfx : f x = true := decide_eq_true (lt_trans hxA.2 (by norm_num))
      Or.inl ⟨hxA, fun (hxS : f x ∈ S) ↦ htrue (hfx ▸ hxS)⟩
    have hA_zero : μ A = 0 := measure_mono_null hA_sub hsymm
    rw [restrictIcoMeasure_volume_restrict_preimage_Ico (by norm_num) (by norm_num)] at hA_zero
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hA_zero

end DynamicalCylindersAndGenerator

end Dynamics

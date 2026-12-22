/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Covering.AsymptoticallyDoubling
public import PaperLib.MeasureTheory.Measure.SetUltrafilter
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Compactness.Lindelof

import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Tau-Additive Measures and Full Support

This module develops $\tau$-additive ($\tau$-smooth) measures (`MeasureTheory.IsTauAdditive`) and
full topological support (`MeasureTheory.HasFullSupport`) on topological and pseudometric spaces,
proved entirely under standard Lean axioms.

A measure $\mu$ on $(X, \Sigma)$ is $\tau$-additive if for every collection $\mathcal{U}$ of open
subsets of $X$,
$$
  \mu\Bigl(\bigcup \mathcal{U}\Bigr)
  = \sup\Bigl\{\mu\Bigl(\bigcup \mathcal{F}\Bigr) : \mathcal{F} \subseteq \mathcal{U}
  \text{ finite}\Bigr\}.
$$
Every $\tau$-additive measure has full support ($\mu(\mathrm{supp}\,\mu)^c = 0$), and conversely on
a pseudometric space with open sets measurable and closed balls of finite measure, `μ.support` is
separable (hence second countable), so full support implies $\tau$-additivity. In particular, all
measures on hereditarily Lindelöf spaces (such as separable or second-countable metric spaces) and
all compact-inner-regular (Radon) measures on arbitrary topological spaces are $\tau$-additive.

## Main definitions

* `MeasureTheory.IsTauAdditive`: typeclass for $\tau$-additive ($\tau$-smooth) measures.
* `MeasureTheory.HasFullSupport`: typeclass for measures whose topological support has null
  complement.

## Main results

* `MeasureTheory.isTauAdditive_iff_iUnion`: indexed-family characterization of $\tau$-additivity.
* `MeasureTheory.IsTauAdditive.measure_compl_support`,
  `MeasureTheory.instHasFullSupportOfIsTauAdditive`: every $\tau$-additive measure has full
  topological support.
* `MeasureTheory.instIsTauAdditiveZero`, `MeasureTheory.instIsTauAdditiveDirac`,
  `MeasureTheory.instIsTauAdditiveAdd`, `MeasureTheory.instIsTauAdditiveSMul`,
  `MeasureTheory.IsTauAdditive.map_of_continuous`: algebraic and continuous pushforward stability.
* `MeasureTheory.instIsTauAdditiveOfHereditarilyLindelof`,
  `MeasureTheory.isTauAdditive_of_innerRegularWRT_isCompact_isOpen`,
  `MeasureTheory.instIsTauAdditiveOfInnerRegular`, `MeasureTheory.instIsTauAdditiveOfRegular`:
  $\tau$-additivity on hereditarily Lindelöf spaces and for compact-inner-regular / regular
  measures.
* `MeasureTheory.IsTauAdditive.separableSpace_support`,
  `MeasureTheory.isTauAdditive_of_hasFullSupport_of_finite_closedBall`,
  `MeasureTheory.isTauAdditive_iff_hasFullSupport`: pseudometric equivalence with full support
  and automatic separability of `μ.support`.
* `MeasureTheory.isTauAdditive_volume_real`,
  `MeasureTheory.not_isTauAdditive_of_discrete_zeroOne_nullSingleton`,
  `MeasureTheory.exists_not_isTauAdditive_discrete_of_isTwoValuedMeasurable`: positive and
  negative separating witnesses.

## References

* V. I. Bogachev, *Measure Theory*, Vol. II, Section 7.2, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* D. H. Fremlin, *Measure Theory*, Vol. 4 (Topological Measure Spaces), Torres Fremlin,
  Colchester, 2003.
* V. I. Bogachev, *Weak Convergence of Measures*, Mathematical Surveys and Monographs 234,
  American Mathematical Society, 2018, doi:10.1090/surv/234.
* J. D. Knowles, *Measures on Topological Spaces*, Proc. London Math. Soc. (3) 17 (1967),
  139–156, doi:10.1112/plms/s3-17.1.139.
* J. M. Aldaz, A. Caldera, *Boundedness properties of modified averaging operators and
  geometrically doubling metric spaces*, arXiv:2403.10445 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Definitions and Basic Equivalences (`def:tau-additive-and-full-support`) -/

section Definitions

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A measure `μ` on a topological measurable space `X` is *`τ`-additive* (`τ`-smooth) if for
every family `𝒰` of open subsets of `X`, `μ (⋃₀ 𝒰)` equals the supremum of `μ (⋃₀ (ℱ : Set _))`
over all finite subcollections `ℱ ⊆ 𝒰`. -/
class IsTauAdditive (μ : Measure X) : Prop where
  /-- Measure of any union of open sets is the supremum of measures of its finite subunions. -/
  protected sUnion_eq_iSup :
    ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) →
      μ (⋃₀ 𝒰) = ⨆ (ℱ : Finset (Set X)) (_ : ↑ℱ ⊆ 𝒰), μ (⋃₀ (ℱ : Set (Set X)))

/-- Definitional unfolding of `MeasureTheory.IsTauAdditive`. -/
theorem isTauAdditive_def (μ : Measure X) :
    IsTauAdditive μ =
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) →
        μ (⋃₀ 𝒰) = ⨆ (ℱ : Finset (Set X)) (_ : ↑ℱ ⊆ 𝒰), μ (⋃₀ (ℱ : Set (Set X))) :=
  propext ⟨fun h ↦ h.sUnion_eq_iSup, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `MeasureTheory.IsTauAdditive`. -/
@[simp, grind =]
theorem isTauAdditive_iff {μ : Measure X} :
    IsTauAdditive μ ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) →
        μ (⋃₀ 𝒰) = ⨆ (ℱ : Finset (Set X)) (_ : ↑ℱ ⊆ 𝒰), μ (⋃₀ (ℱ : Set (Set X))) :=
  ⟨fun h ↦ h.sUnion_eq_iSup, fun h ↦ ⟨h⟩⟩

/-- A measure `μ` on a topological measurable space `X` has *full support* if the complement of its
topological support `μ.support` has measure zero. -/
class HasFullSupport (μ : Measure X) : Prop where
  /-- The complement of `μ.support` is `μ`-null. -/
  protected measure_compl_support : μ μ.supportᶜ = 0

/-- Definitional unfolding of `MeasureTheory.HasFullSupport`. -/
theorem hasFullSupport_def (μ : Measure X) :
    HasFullSupport μ = (μ μ.supportᶜ = 0) :=
  propext ⟨fun h ↦ h.measure_compl_support, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `MeasureTheory.HasFullSupport`. -/
@[simp, grind =]
theorem hasFullSupport_iff {μ : Measure X} :
    HasFullSupport μ ↔ μ μ.supportᶜ = 0 :=
  ⟨fun h ↦ h.measure_compl_support, fun h ↦ ⟨h⟩⟩

end Definitions

/-! ### 2. Indexed Families, Full Support, and Stability (`prop:tau-additive-basic`) -/

section MeasureSuprema

variable {X : Type*} [MeasurableSpace X]

private lemma Measure.measure_sUnion_finset_le_iSup_of_subset (μ : Measure X)
    {𝒰 : Set (Set X)} {ℱ : Finset (Set X)} (hℱ : (ℱ : Set (Set X)) ⊆ 𝒰) :
    μ (⋃₀ (ℱ : Set (Set X))) ≤
      ⨆ (ℱ' : Finset (Set X)) (_ : ↑ℱ' ⊆ 𝒰), μ (⋃₀ (ℱ' : Set (Set X))) :=
  le_iSup₂ (f := fun (ℱ' : Finset (Set X)) (_ : ↑ℱ' ⊆ 𝒰) ↦ μ (⋃₀ (ℱ' : Set (Set X)))) ℱ hℱ

private lemma Measure.iSup_finset_measure_sUnion_le (μ : Measure X) (𝒰 : Set (Set X)) :
    (⨆ (ℱ : Finset (Set X)) (_ : ↑ℱ ⊆ 𝒰), μ (⋃₀ (ℱ : Set (Set X)))) ≤ μ (⋃₀ 𝒰) :=
  iSup₂_le fun _ hℱ ↦ measure_mono (sUnion_mono hℱ)

private lemma Measure.measure_iUnion_le_iSup_finset_of_countable_cover {ι : Type*}
    (μ : Measure X) (U : ι → Set X) (f : ℕ → ι) :
    μ (⋃ n, U (f n)) ≤ ⨆ (ℱ : Finset ι), μ (⋃ i ∈ ℱ, U i) := by
  classical
  let V : ℕ → Set X := fun n ↦ ⋃ k ≤ n, U (f k)
  have hV_mono : Monotone V := fun m n hmn ↦
    iUnion₂_subset fun k hk ↦ subset_iUnion₂_of_subset k (hk.trans hmn) Subset.rfl
  have hsub : (⋃ n, U (f n)) ⊆ ⋃ n, V n :=
    iUnion_subset fun n ↦ subset_iUnion_of_subset n (subset_iUnion₂_of_subset n le_rfl Subset.rfl)
  refine (measure_mono hsub).trans ?_
  rw [hV_mono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  let ℱ : Finset ι := (Finset.range (n + 1)).image f
  refine le_trans (measure_mono ?_) (le_iSup (fun ℱ' : Finset ι ↦ μ (⋃ i ∈ ℱ', U i)) ℱ)
  refine iUnion₂_subset fun k hk ↦ ?_
  exact subset_iUnion₂_of_subset (f k)
    (Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) Subset.rfl

end MeasureSuprema

section BasicProperties

universe u

variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X]

/-- Evaluation of `μ (⋃₀ 𝒰)` under `IsTauAdditive`. -/
theorem IsTauAdditive.measure_sUnion {μ : Measure X} [IsTauAdditive μ]
    {𝒰 : Set (Set X)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) :
    μ (⋃₀ 𝒰) = ⨆ (ℱ : Finset (Set X)) (_ : ↑ℱ ⊆ 𝒰), μ (⋃₀ (ℱ : Set (Set X))) :=
  IsTauAdditive.sUnion_eq_iSup 𝒰 h𝒰

/-- Evaluation of `μ (⋃ i, U i)` for an indexed family of open sets under `IsTauAdditive`. -/
theorem IsTauAdditive.measure_iUnion {ι : Type*} {μ : Measure X} [IsTauAdditive μ]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) :
    μ (⋃ i, U i) = ⨆ (ℱ : Finset ι), μ (⋃ i ∈ ℱ, U i) := by
  classical
  refine le_antisymm ?_ (iSup_le fun ℱ ↦ measure_mono (iUnion₂_subset_iUnion _ _))
  have hmem : ∀ S ∈ Set.range U, IsOpen S := by rintro _ ⟨i, rfl⟩; exact hU i
  rw [← sUnion_range, IsTauAdditive.measure_sUnion hmem]
  refine iSup₂_le fun 𝒢 h𝒢 ↦ ?_
  have hchoose : ∀ S : 𝒢, ∃ i : ι, U i = S.val := fun S ↦ h𝒢 S.property
  choose idx hidx using hchoose
  let ℱ : Finset ι := Finset.univ.image idx
  refine le_trans (measure_mono ?_) (le_iSup (fun ℱ' : Finset ι ↦ μ (⋃ i ∈ ℱ', U i)) ℱ)
  intro x hx
  rcases mem_sUnion.mp hx with ⟨S, hS𝒢, hxS⟩
  refine mem_iUnion₂.mpr ⟨idx ⟨S, hS𝒢⟩, Finset.mem_image_of_mem idx (Finset.mem_univ _), ?_⟩
  simpa only [hidx ⟨S, hS𝒢⟩] using hxS

/-- Characterization of `IsTauAdditive` via indexed families of open sets in the same universe. -/
theorem isTauAdditive_iff_iUnion {μ : Measure X} :
    IsTauAdditive μ ↔
      ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) →
        μ (⋃ i, U i) = ⨆ (ℱ : Finset ι), μ (⋃ i ∈ ℱ, U i) := by
  refine ⟨fun h {ι} U hU ↦ @IsTauAdditive.measure_iUnion _ _ _ _ _ h U hU, fun h ↦ ⟨fun 𝒰 h𝒰 ↦ ?_⟩⟩
  refine le_antisymm ?_ (Measure.iSup_finset_measure_sUnion_le μ 𝒰)
  have heq := h (fun S : 𝒰 ↦ (S : Set X)) (fun S ↦ h𝒰 S.val S.property)
  rw [show (⋃ S : 𝒰, (S : Set X)) = ⋃₀ 𝒰 from by ext x; simp] at heq
  rw [heq]
  refine iSup_le fun ℱ ↦ ?_
  let 𝒢 : Finset (Set X) := ℱ.image Subtype.val
  have h𝒢 : (𝒢 : Set (Set X)) ⊆ 𝒰 := by
    intro S hS
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS) with ⟨S', -, rfl⟩
    exact S'.property
  refine le_trans (measure_mono ?_) (Measure.measure_sUnion_finset_le_iSup_of_subset μ h𝒢)
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨S', hS'ℱ, hxS'⟩
  exact mem_sUnion.mpr ⟨S'.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hS'ℱ), hxS'⟩

/-- Every `τ`-additive measure assigns zero mass to the complement of its topological support. -/
theorem IsTauAdditive.measure_compl_support (μ : Measure X) [IsTauAdditive μ] :
    μ μ.supportᶜ = 0 := by
  rw [Measure.compl_support_eq_sUnion,
    IsTauAdditive.measure_sUnion (μ := μ) fun _ h ↦ (Set.mem_ofPred_eq.mp h).1]
  refine iSup₂_eq_bot.mpr fun ℱ hℱ ↦ ?_
  rw [sUnion_eq_biUnion]
  exact (measure_biUnion_null_iff ℱ.countable_toSet).mpr fun S hS ↦ (hℱ hS).2

/-- Every `τ`-additive measure has full topological support. -/
instance (priority := 100) instHasFullSupportOfIsTauAdditive (μ : Measure X) [IsTauAdditive μ] :
    HasFullSupport μ :=
  ⟨IsTauAdditive.measure_compl_support μ⟩

/-- The zero measure is `τ`-additive. -/
instance instIsTauAdditiveZero : IsTauAdditive (0 : Measure X) :=
  ⟨fun _ _ ↦ by simp⟩

/-- Every Dirac measure `Measure.dirac x` is `τ`-additive when open sets are measurable. -/
instance instIsTauAdditiveDirac [OpensMeasurableSpace X] (x : X) :
    IsTauAdditive (Measure.dirac x) := by
  classical
  refine ⟨fun 𝒰 h𝒰 ↦ le_antisymm ?_ (Measure.iSup_finset_measure_sUnion_le _ 𝒰)⟩
  by_cases hx : x ∈ ⋃₀ 𝒰
  · rcases mem_sUnion.mp hx with ⟨U, hU𝒰, hxU⟩
    refine le_trans (measure_mono (subset_univ (⋃₀ 𝒰))) ?_
    refine le_trans ?_ (Measure.measure_sUnion_finset_le_iSup_of_subset (Measure.dirac x)
      (ℱ := {U}) (by simpa using hU𝒰))
    rw [Finset.coe_singleton, sUnion_singleton, Measure.dirac_apply' x (h𝒰 U hU𝒰).measurableSet,
      Measure.dirac_apply' x MeasurableSet.univ]
    simp [hxU]
  · have hm : MeasurableSet (⋃₀ 𝒰) := (isOpen_sUnion h𝒰).measurableSet
    have hzero : Measure.dirac x (⋃₀ 𝒰) = 0 := by
      rw [Measure.dirac_apply' x hm, Set.indicator_of_notMem hx]
    rw [hzero]
    exact bot_le

/-- The sum of two `τ`-additive measures is `τ`-additive. -/
instance instIsTauAdditiveAdd (μ ν : Measure X) [IsTauAdditive μ] [IsTauAdditive ν] :
    IsTauAdditive (μ + ν) := by
  classical
  refine ⟨fun 𝒰 h𝒰 ↦ le_antisymm ?_ (Measure.iSup_finset_measure_sUnion_le (μ + ν) 𝒰)⟩
  rw [add_apply, IsTauAdditive.measure_sUnion (μ := μ) h𝒰,
    IsTauAdditive.measure_sUnion (μ := ν) h𝒰]
  refine ENNReal.biSup_add_biSup_le' ⟨∅, by simp⟩ ⟨∅, by simp⟩ fun ℱ₁ hℱ₁ ℱ₂ hℱ₂ ↦ ?_
  have hsub : ((ℱ₁ ∪ ℱ₂ : Finset (Set X)) : Set (Set X)) ⊆ 𝒰 := by
    rw [Finset.coe_union]; exact union_subset hℱ₁ hℱ₂
  have hle : μ (⋃₀ (ℱ₁ : Set (Set X))) + ν (⋃₀ (ℱ₂ : Set (Set X))) ≤
      (μ + ν) (⋃₀ ((ℱ₁ ∪ ℱ₂ : Finset (Set X)) : Set (Set X))) := by
    rw [add_apply]
    exact add_le_add
      (measure_mono (sUnion_mono (by rw [Finset.coe_union]; exact subset_union_left)))
      (measure_mono (sUnion_mono (by rw [Finset.coe_union]; exact subset_union_right)))
  exact hle.trans (Measure.measure_sUnion_finset_le_iSup_of_subset (μ + ν) hsub)

/-- Scaling a `τ`-additive measure by `c : ℝ≥0∞` preserves `τ`-additivity. -/
instance instIsTauAdditiveSMul (c : ℝ≥0∞) (μ : Measure X) [IsTauAdditive μ] :
    IsTauAdditive (c • μ) := by
  refine ⟨fun 𝒰 h𝒰 ↦ le_antisymm ?_ (Measure.iSup_finset_measure_sUnion_le (c • μ) 𝒰)⟩
  rw [smul_apply, smul_eq_mul, IsTauAdditive.measure_sUnion (μ := μ) h𝒰]
  by_cases hc : c = 0
  · subst hc; simp
  · have : Nonempty {ℱ : Finset (Set X) // ↑ℱ ⊆ 𝒰} := ⟨⟨∅, by simp⟩⟩
    rw [iSup_subtype', ENNReal.mul_iSup]
    refine iSup_le fun ℱ ↦ ?_
    rw [← smul_eq_mul, ← smul_apply]
    exact Measure.measure_sUnion_finset_le_iSup_of_subset (c • μ) ℱ.property

/-- Pushforward of a `τ`-additive measure along a continuous map into a Borel space is
`τ`-additive whenever open sets in the domain are measurable. -/
theorem IsTauAdditive.map_of_continuous [OpensMeasurableSpace X] {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} [IsTauAdditive μ]
    {f : X → Y} (hf : Continuous f) : IsTauAdditive (μ.map f) := by
  refine ⟨fun 𝒰 h𝒰 ↦ le_antisymm ?_ (Measure.iSup_finset_measure_sUnion_le (μ.map f) 𝒰)⟩
  have hmeas_u : MeasurableSet (⋃₀ 𝒰) := (isOpen_sUnion h𝒰).measurableSet
  rw [Measure.map_apply hf.measurable hmeas_u, preimage_sUnion]
  have hopen_pre : ∀ S ∈ (fun U ↦ f ⁻¹' U) '' 𝒰, IsOpen S := by
    rintro _ ⟨U, hU𝒰, rfl⟩; exact (h𝒰 U hU𝒰).preimage hf
  have hbi : (⋃ U ∈ 𝒰, f ⁻¹' U) = ⋃₀ ((fun U ↦ f ⁻¹' U) '' 𝒰) := by
    ext x; simp
  rw [hbi, IsTauAdditive.measure_sUnion (μ := μ) hopen_pre]
  refine iSup₂_le fun 𝒢 h𝒢 ↦ ?_
  classical
  have hpre : ∀ S : 𝒢, ∃ U ∈ 𝒰, f ⁻¹' U = S.val := fun S ↦ h𝒢 S.property
  choose preU hpreU_mem hpreU_eq using hpre
  let ℱ : Finset (Set Y) := Finset.univ.image preU
  have hℱ : (ℱ : Set (Set Y)) ⊆ 𝒰 := by
    intro U hU
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hU) with ⟨S, -, rfl⟩
    exact hpreU_mem S
  have hsub : ⋃₀ (𝒢 : Set (Set X)) ⊆ f ⁻¹' (⋃₀ (ℱ : Set (Set Y))) := by
    intro x hx
    rcases mem_sUnion.mp hx with ⟨S, hS𝒢, hxS⟩
    refine mem_preimage.mpr (mem_sUnion.mpr ⟨preU ⟨S, hS𝒢⟩, ?_, ?_⟩)
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem preU (Finset.mem_univ _))
    · change x ∈ f ⁻¹' preU ⟨S, hS𝒢⟩
      rwa [hpreU_eq ⟨S, hS𝒢⟩]
  have hmeas_f : MeasurableSet (⋃₀ (ℱ : Set (Set Y))) :=
    (isOpen_sUnion fun U hU ↦ h𝒰 U (hℱ hU)).measurableSet
  calc μ (⋃₀ (𝒢 : Set (Set X)))
    _ ≤ μ (f ⁻¹' (⋃₀ (ℱ : Set (Set Y)))) := measure_mono hsub
    _ = (μ.map f) (⋃₀ (ℱ : Set (Set Y))) := (Measure.map_apply hf.measurable hmeas_f).symm
    _ ≤ ⨆ (ℱ' : Finset (Set Y)) (_ : ↑ℱ' ⊆ 𝒰), (μ.map f) (⋃₀ (ℱ' : Set (Set Y))) :=
      Measure.measure_sUnion_finset_le_iSup_of_subset (μ.map f) hℱ

end BasicProperties

/-! ### 3. Characterizations & Witnesses (`thm:tau-additive-characterizations`) -/

section CharacterizationsAndWitnesses

universe u'

variable {X : Type u'} [TopologicalSpace X] [MeasurableSpace X]

/-- Every measure on a hereditarily Lindelöf space (including all separable or second-countable
pseudometric spaces) is `τ`-additive. -/
instance (priority := 100) instIsTauAdditiveOfHereditarilyLindelof
    [HereditarilyLindelofSpace X] (μ : Measure X) : IsTauAdditive μ := by
  refine isTauAdditive_iff_iUnion.mpr fun {ι} U hU ↦ ?_
  refine le_antisymm ?_ (iSup_le fun ℱ ↦ measure_mono (iUnion₂_subset_iUnion _ _))
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [iUnion_of_empty U, measure_empty]
    exact bot_le
  · have hlind : IsLindelof (⋃ i, U i) := HereditarilyLindelofSpace.isLindelof (⋃ i, U i)
    obtain ⟨f, hsub⟩ := hlind.indexed_countable_subcover U hU Subset.rfl
    exact (measure_mono hsub).trans (Measure.measure_iUnion_le_iSup_finset_of_countable_cover μ U f)

/-- Every measure that is compact-inner-regular on open sets is `τ`-additive. -/
theorem isTauAdditive_of_innerRegularWRT_isCompact_isOpen (μ : Measure X)
    (hreg : μ.InnerRegularWRT IsCompact IsOpen) : IsTauAdditive μ := by
  refine ⟨fun 𝒰 h𝒰 ↦ le_antisymm ?_ (Measure.iSup_finset_measure_sUnion_le μ 𝒰)⟩
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  obtain ⟨K, hKsub, hKcomp, hKr⟩ := hreg (isOpen_sUnion h𝒰) r hr
  have hKsub' : K ⊆ ⋃ U ∈ 𝒰, U := by simpa only [sUnion_eq_biUnion] using hKsub
  obtain ⟨ℱ, hℱ𝒰, hℱfin, hKℱ⟩ := hKcomp.elim_finite_subcover_image (fun U hU ↦ h𝒰 U hU) hKsub'
  have hsub : K ⊆ ⋃₀ (hℱfin.toFinset : Set (Set X)) := by
    intro x hx
    rcases mem_iUnion₂.mp (hKℱ hx) with ⟨U, hUℱ, hxU⟩
    exact mem_sUnion.mpr ⟨U, hℱfin.mem_toFinset.mpr hUℱ, hxU⟩
  have hsub_𝒰 : (hℱfin.toFinset : Set (Set X)) ⊆ 𝒰 := fun U hU ↦ hℱ𝒰 (hℱfin.mem_toFinset.mp hU)
  exact hKr.le.trans
    ((measure_mono hsub).trans (Measure.measure_sUnion_finset_le_iSup_of_subset μ hsub_𝒰))

/-- Every compact-inner-regular measure is `τ`-additive when open sets are measurable. -/
instance (priority := 100) instIsTauAdditiveOfInnerRegular [OpensMeasurableSpace X]
    (μ : Measure X) [μ.InnerRegular] : IsTauAdditive μ :=
  isTauAdditive_of_innerRegularWRT_isCompact_isOpen μ fun _ hU r hr ↦
    Measure.InnerRegular.innerRegular hU.measurableSet r hr

/-- Every regular measure is `τ`-additive. -/
instance (priority := 100) instIsTauAdditiveOfRegular (μ : Measure X) [μ.Regular] :
    IsTauAdditive μ :=
  isTauAdditive_of_innerRegularWRT_isCompact_isOpen μ Measure.Regular.innerRegular

end CharacterizationsAndWitnesses

section PseudometricEquivalence

universe u''

variable {X : Type u''} [PseudoMetricSpace X] [MeasurableSpace X]

/-- If `μ` on a pseudometric space has finite closed balls and opens are measurable, then its
topological support is separable. -/
theorem IsTauAdditive.separableSpace_support [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (Metric.closedBall y t) < ⊤) :
    SeparableSpace (↥μ.support) :=
  separableSpace_support_of_finite_closedBall μ hfin

/-- On a pseudometric space with open sets measurable and finite closed balls, full support implies
`τ`-additivity. -/
theorem isTauAdditive_of_hasFullSupport_of_finite_closedBall [OpensMeasurableSpace X]
    (μ : Measure X) (hfin : ∀ (y : X) (t : ℝ), μ (Metric.closedBall y t) < ⊤)
    [HasFullSupport μ] : IsTauAdditive μ := by
  have : SeparableSpace (↥μ.support) := separableSpace_support_of_finite_closedBall μ hfin
  have : SecondCountableTopology (↥μ.support) := UniformSpace.secondCountable_of_separable _
  refine isTauAdditive_iff_iUnion.mpr fun {ι} U hU ↦ ?_
  refine le_antisymm ?_ (iSup_le fun ℱ ↦ measure_mono (iUnion₂_subset_iUnion _ _))
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [iUnion_of_empty U, measure_empty]
    exact bot_le
  · let Vsub : ι → Set (↥μ.support) := fun i ↦ (Subtype.val : ↥μ.support → X) ⁻¹' U i
    have hVsub_open : ∀ i, IsOpen (Vsub i) := fun i ↦ (hU i).preimage continuous_subtypeVal
    have hlind : IsLindelof (⋃ i, Vsub i) :=
      HereditarilyLindelofSpace.isLindelof (⋃ i, Vsub i)
    obtain ⟨f, hsub⟩ := hlind.indexed_countable_subcover Vsub hVsub_open Subset.rfl
    have hcov_supp : (⋃ i, U i) ∩ μ.support ⊆ ⋃ n, U (f n) := by
      intro x ⟨hxU, hxsupp⟩
      have hxsub : (⟨x, hxsupp⟩ : ↥μ.support) ∈ ⋃ i, Vsub i := by
        rcases mem_iUnion.mp hxU with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨i, hi⟩
      rcases mem_iUnion.mp (hsub hxsub) with ⟨n, hn⟩
      exact mem_iUnion.mpr ⟨n, hn⟩
    have hcompl_null : μ μ.supportᶜ = 0 := HasFullSupport.measure_compl_support
    have hμ_le : μ (⋃ i, U i) ≤ μ (⋃ n, U (f n)) := by
      calc μ (⋃ i, U i)
        _ ≤ μ ((⋃ i, U i) ∩ μ.support ∪ μ.supportᶜ) :=
          measure_mono fun x hx ↦ by
            by_cases hxs : x ∈ μ.support
            · exact Or.inl ⟨hx, hxs⟩
            · exact Or.inr hxs
        _ ≤ μ ((⋃ i, U i) ∩ μ.support) + μ μ.supportᶜ := measure_union_le _ _
        _ = μ ((⋃ i, U i) ∩ μ.support) := by rw [hcompl_null, add_zero]
        _ ≤ μ (⋃ n, U (f n)) := measure_mono hcov_supp
    exact hμ_le.trans (Measure.measure_iUnion_le_iSup_finset_of_countable_cover μ U f)

/-- On a pseudometric space with open sets measurable and closed balls of finite measure,
`τ`-additivity is equivalent to having full support. -/
theorem isTauAdditive_iff_hasFullSupport [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (Metric.closedBall y t) < ⊤) :
    IsTauAdditive μ ↔ HasFullSupport μ :=
  ⟨fun _ ↦ instHasFullSupportOfIsTauAdditive μ,
   fun _ ↦ isTauAdditive_of_hasFullSupport_of_finite_closedBall μ hfin⟩

end PseudometricEquivalence

section Witnesses

/-- Positive witness: Lebesgue measure `volume` on `ℝ` is `τ`-additive. -/
theorem isTauAdditive_volume_real : IsTauAdditive (volume : Measure ℝ) :=
  inferInstance

/-- Negative witness mechanism: if `X` carries the discrete topology and a nonzero measure `μ`
whose measurable null sets cover `X` (e.g. a `{0, 1}`-valued probability measure vanishing on
singletons), then `μ` is not `τ`-additive. -/
theorem not_isTauAdditive_of_discrete_zeroOne_nullSingleton
    {X : Type*} [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
    (μ : Measure X) (hne : μ ≠ 0) [NullSingletonClass μ] : ¬ IsTauAdditive μ := by
  intro htau
  let 𝒰 : Set (Set X) := Set.range fun x : X ↦ ({x} : Set X)
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := fun _ _ ↦ isOpen_discrete _
  have h𝒰_union : ⋃₀ 𝒰 = Set.univ := by
    ext x; exact ⟨fun _ ↦ mem_univ x, fun _ ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩
  have hEq := IsTauAdditive.measure_sUnion (μ := μ) h𝒰_open
  rw [h𝒰_union] at hEq
  have hbot : (⨆ (ℱ : Finset (Set X)) (_ : ↑ℱ ⊆ 𝒰), μ (⋃₀ (ℱ : Set (Set X)))) = 0 := by
    refine iSup₂_eq_bot.mpr fun ℱ hℱ ↦ ?_
    rw [sUnion_eq_biUnion]
    refine (measure_biUnion_null_iff ℱ.countable_toSet).mpr fun S hS ↦ ?_
    rcases hℱ hS with ⟨x, rfl⟩
    exact measure_singleton x
  rw [hbot] at hEq
  exact hne (Measure.measure_univ_eq_zero.mp hEq)

/-- Under the existence of a two-valued measurable cardinal `κ` (`Cardinal.IsTwoValuedMeasurable`),
`κ.ord.ToType` admits a discrete `{0, 1}`-valued metric space and a finite Borel probability
measure that is not `τ`-additive. -/
theorem exists_not_isTauAdditive_discrete_of_isTwoValuedMeasurable
    {κ : Cardinal} (hκ : Cardinal.IsTwoValuedMeasurable κ) :
    ∃ (met : MetricSpace κ.ord.ToType) (m : MeasurableSpace κ.ord.ToType)
      (μ : @Measure κ.ord.ToType m),
      (∀ x y : κ.ord.ToType, @dist κ.ord.ToType met.toDist x y = if x = y then 0 else 1) ∧
      @BorelSpace κ.ord.ToType met.toUniformSpace.toTopologicalSpace m ∧
      @IsFiniteMeasure κ.ord.ToType m μ ∧
      ¬ @IsTauAdditive κ.ord.ToType met.toUniformSpace.toTopologicalSpace m μ := by
  classical
  let met : MetricSpace κ.ord.ToType :=
    { dist := fun x y ↦ if x = y then 0 else 1
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle := fun x y z ↦ by split_ifs <;> simp_all
      eq_of_dist_eq_zero := fun {x y} h ↦ by by_contra hne; simp [hne] at h }
  let : MetricSpace κ.ord.ToType := met
  have hdisc : DiscreteTopology κ.ord.ToType := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hball : Metric.ball x (1 / 2 : ℝ) = ({x} : Set κ.ord.ToType) := by
      ext y
      simp only [Metric.mem_ball, Set.mem_singleton_iff]
      change (if y = x then (0 : ℝ) else 1) < 1 / 2 ↔ y = x
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ↓reduceIte, iff_false, not_lt]
        norm_num
    rw [← hball]; exact Metric.isOpen_ball
  obtain ⟨μ, -, hprob, hnull⟩ := (Cardinal.isTwoValuedMeasurable_iff).mp hκ
  let : MeasurableSpace κ.ord.ToType := ⊤
  have hborel : BorelSpace κ.ord.ToType := DiscreteMeasurableSpace.toBorelSpace
  have hne : μ ≠ 0 := fun h0 ↦ by
    have h1 : μ Set.univ = 1 := hprob.measure_univ
    rw [h0] at h1
    exact zero_ne_one h1
  exact ⟨met, ⊤, μ, fun x y ↦ rfl, hborel, inferInstance,
    not_isTauAdditive_of_discrete_zeroOne_nullSingleton μ hne⟩

end Witnesses

end MeasureTheory

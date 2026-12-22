/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units

import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Discrete
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.RestrictedProduct.Basic

/-!
# Restricted Product Haar Measures and Second Countability of Ideles

This file provides two pieces of adelic measure-theoretic infrastructure:

1. **Second countability and discreteness for restricted products and idele groups**:
   a restricted product of second-countable spaces over a countable index set with respect to open
   reference subsets is second countable
   (`RestrictedProduct.secondCountableTopology_of_countable`). Combining this with the countability
   of the finite places of a number field (`NumberField.countable_heightOneSpectrum`), the finite
   idele group, the full idele group, the idele class group, and the norm-one idele class group of
   a number field are all second countable; moreover, the principal ideles form a countable discrete
   subgroup of the Hausdorff idele group.
2. **Restricted product Haar measure**:
   for a countable family of locally compact, second-countable, Hausdorff topological groups `G i`
   with compact open subgroups `K i` and Haar measures `μ i` satisfying `μ i (K i) = 1` for all
   but finitely many `i`, `TauCeti.MeasureTheory.restrictedProductHaar` constructs the canonical
   Haar measure on `Πʳ i, [G i, (K i : Set (G i))]` normalized so that the integral subgroup
   `{x | ∀ i, x i ∈ K i}` has measure `∏ᶠ i, μ i (K i)`. We establish its finite-box factorization
   formula (`TauCeti.MeasureTheory.restrictedProductHaar_box`), uniqueness
   (`TauCeti.MeasureTheory.eq_restrictedProductHaar_of_box`), and box factorization for products
   with an auxiliary locally compact factor
   (`TauCeti.MeasureTheory.prod_restrictedProductHaar_box`).

## Main declarations

* `RestrictedProduct.secondCountableTopology_of_countable`: second countability of restricted
  products over a countable index type with open reference subsets.
* `NumberField.countable_heightOneSpectrum`: countability of the finite places of a number field.
* `TauCeti.GlobalNumberFields.FiniteAdeleRing.instSecondCountableTopologyUnits`,
  `TauCeti.GlobalNumberFields.IdeleGroup.instSecondCountableTopology`,
  `TauCeti.GlobalNumberFields.IdeleClassGroup.instSecondCountableTopology`,
  `TauCeti.GlobalNumberFields.IdeleClassGroup.instSecondCountableTopologyNormOne`,
  `TauCeti.GlobalNumberFields.IdeleGroup.instDiscreteTopologyPrincipalSubgroup`,
  `TauCeti.GlobalNumberFields.IdeleGroup.instCountablePrincipalSubgroup`,
  `TauCeti.GlobalNumberFields.IdeleGroup.instT2Space`: second countability, discreteness,
  countability, and separation instances for ideles and idele class groups.
* `TauCeti.MeasureTheory.integralPositiveCompacts`,
  `TauCeti.MeasureTheory.restrictedProductHaar`,
  `TauCeti.MeasureTheory.finprod_measure_pos`,
  `TauCeti.MeasureTheory.finprod_measure_ne_zero`,
  `TauCeti.MeasureTheory.finprod_measure_ne_top`,
  `TauCeti.MeasureTheory.isHaarMeasure_restrictedProductHaar`,
  `TauCeti.MeasureTheory.restrictedProductHaar_integralSubgroup`,
  `TauCeti.MeasureTheory.restrictedProductHaar_box`,
  `TauCeti.MeasureTheory.eq_restrictedProductHaar_of_box`,
  `TauCeti.MeasureTheory.prod_restrictedProductHaar_box`: restricted product Haar measure, box
  factorization, and uniqueness.

## Source correspondence

General adelic measure theory infrastructure for Tate's thesis and restricted product Haar
measures.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RestrictedProduct

/-! ### Second countability of restricted products -/

namespace RestrictedProduct

/-- A restricted product of second-countable topological spaces over a countable index type with
respect to open reference subsets is second countable. -/
theorem secondCountableTopology_of_countable {ι : Type*} [Countable ι]
    {G : ι → Type*} [∀ i, TopologicalSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    {A : ∀ i, Set (G i)} (hAopen : ∀ i, IsOpen (A i)) :
    SecondCountableTopology (Πʳ i, [G i, A i]) := by
  let U : Finset ι → Set (Πʳ i, [G i, A i]) :=
    fun S ↦ {x : Πʳ i, [G i, A i] | ∀ i, i ∉ S → x i ∈ A i}
  have hUopen : ∀ S : Finset ι, IsOpen (U S) :=
    fun S ↦ isOpen_forall_imp_mem hAopen
  have hUcov : ⋃ S : Finset ι, U S = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    have hfin : ({i : ι | x i ∉ A i}).Finite := Filter.eventually_cofinite.mp x.property
    refine ⟨hfin.toFinset, fun i hi ↦ ?_⟩
    by_contra hx
    exact hi (hfin.mem_toFinset.mpr hx)
  have hUsc : ∀ S : Finset ι, SecondCountableTopology (U S) := by
    intro S
    have hS : (cofinite : Filter ι) ≤ 𝓟 ((S : Set ι)ᶜ) :=
      le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
    let e : U S → Πʳ i, [G i, A i]_[𝓟 ((S : Set ι)ᶜ)] :=
      fun x ↦ ⟨x.val.val, eventually_principal.mpr fun i hi ↦ x.property i hi⟩
    have he_emb : IsEmbedding e := by
      have hincl : IsEmbedding (inclusion G A hS) := isEmbedding_inclusion_principal hS
      have hcomp : inclusion G A hS ∘ e = Subtype.val := rfl
      refine ⟨(hincl.isInducing.of_comp_iff).mp (hcomp ▸ IsInducing.subtypeVal), ?_⟩
      intro x y hxy
      exact Subtype.ext (congrArg (inclusion G A hS) hxy)
    have _ : SecondCountableTopology (Πʳ i, [G i, A i]_[𝓟 ((S : Set ι)ᶜ)]) :=
      isEmbedding_coe_of_principal.secondCountableTopology
    exact he_emb.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover hUopen hUcov

end RestrictedProduct

/-! ### Countability, second countability, and discreteness for number field ideles -/

namespace NumberField

open IsDedekindDomain

/-- The set of finite places (nonzero prime ideals of `𝓞 K`) of a number field `K` is countable. -/
theorem countable_heightOneSpectrum (K : Type*) [Field K] [NumberField K] :
    Countable (HeightOneSpectrum (𝓞 K)) := by
  have : Countable (𝓞 K) := Countable.of_moduleFinite (R := ℤ)
  have hfg : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ s : Finset (𝓞 K), Ideal.span (s : Set (𝓞 K)) = v.asIdeal :=
    fun v ↦ IsNoetherian.noetherian v.asIdeal
  choose s hs using hfg
  refine Function.Injective.countable (f := s) fun v w hvw ↦ ?_
  ext1
  rw [← hs v, ← hs w, hvw]

end NumberField

namespace TauCeti.GlobalNumberFields

open IsDedekindDomain NumberField

variable (K : Type*) [Field K] [NumberField K]

private lemma secondCountableTopology_units_of_secondCountable {M : Type*} [Monoid M]
    [TopologicalSpace M] [SecondCountableTopology M] :
    SecondCountableTopology Mˣ := by
  have _ : SecondCountableTopology Mᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The finite idele group `(FiniteAdeleRing (𝓞 K) K)ˣ` of a number field is second countable. -/
instance FiniteAdeleRing.instSecondCountableTopologyUnits :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ := by
  have _ : Countable (HeightOneSpectrum (𝓞 K)) := NumberField.countable_heightOneSpectrum K
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), SecondCountableTopology (v.adicCompletion K)ˣ :=
    fun v ↦ by
      have _ : IsNonarchimedeanLocalField (v.adicCompletion K) := inferInstance
      have _ : SecondCountableTopology (v.adicCompletion K) := inferInstance
      exact secondCountableTopology_units_of_secondCountable
  have hopen : ∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen (((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
        Subgroup (v.adicCompletion K)ˣ) : Set (v.adicCompletion K)ˣ) := fun v ↦
    Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)
  have _ : SecondCountableTopology
      (Πʳ v : HeightOneSpectrum (𝓞 K),
        [(v.adicCompletion K)ˣ,
          ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
            Set (v.adicCompletion K)ˣ)]) :=
    RestrictedProduct.secondCountableTopology_of_countable hopen
  exact (FiniteAdeleRing.unitsContinuousMulEquiv
    (𝓞 K) K).toHomeomorph.isEmbedding.secondCountableTopology

/-- The idele group `NumberField.IdeleGroup (𝓞 K) K` of a number field is second countable. -/
instance IdeleGroup.instSecondCountableTopology :
    SecondCountableTopology (IdeleGroup (𝓞 K) K) := by
  have _ : ∀ w : InfinitePlace K, SecondCountableTopology w.Completionˣ := fun w ↦ by
    have _ : SecondCountableTopology w.Completion :=
      (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
    exact secondCountableTopology_units_of_secondCountable
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ :=
    FiniteAdeleRing.instSecondCountableTopologyUnits K
  have _ : SecondCountableTopology
      (Πʳ v : HeightOneSpectrum (𝓞 K),
        [(v.adicCompletion K)ˣ,
          ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
            Set (v.adicCompletion K)ˣ)]) :=
    (FiniteAdeleRing.unitsContinuousMulEquiv
      (𝓞 K) K).symm.toHomeomorph.isEmbedding.secondCountableTopology
  exact (IdeleGroup.localUnitsEquiv (𝓞 K) K).toHomeomorph.isEmbedding.secondCountableTopology

/-- The idele class group `NumberField.IdeleClassGroup (𝓞 K) K` of a number field is second
countable. -/
instance IdeleClassGroup.instSecondCountableTopology :
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
  inferInstance

/-- The norm-one idele class group `TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K` of a
number field is second countable. -/
instance IdeleClassGroup.instSecondCountableTopologyNormOne :
    SecondCountableTopology (IdeleClassGroup.normOne K) :=
  IsEmbedding.subtypeVal.secondCountableTopology

/-- The subgroup of principal ideles in `NumberField.IdeleGroup (𝓞 K) K` carries the discrete
topology. -/
instance IdeleGroup.instDiscreteTopologyPrincipalSubgroup :
    DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 K) K) := by
  let f : IdeleGroup.principalSubgroup (𝓞 K) K → AdeleRing.principalSubgroup (𝓞 K) K :=
    fun x ↦ ⟨(x.val : AdeleRing (𝓞 K) K),
      (IdeleGroup.mem_principalSubgroup_iff (𝓞 K) K x.val).mp x.property⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp continuous_subtypeVal).subtype_mk _
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (Units.ext (congrArg Subtype.val hxy))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- The subgroup of principal ideles in `NumberField.IdeleGroup (𝓞 K) K` is countable. -/
instance IdeleGroup.instCountablePrincipalSubgroup :
    Countable (IdeleGroup.principalSubgroup (𝓞 K) K) := by
  have _ : Countable K := Countable.of_moduleFinite (R := ℚ)
  have _ : Countable Kˣ := Units.val_injective.countable
  exact Set.countable_range (IdeleGroup.unitEmbedding (𝓞 K) K)

/-- The idele group `NumberField.IdeleGroup (𝓞 K) K` of a number field is Hausdorff. -/
instance IdeleGroup.instT2Space : T2Space (IdeleGroup (𝓞 K) K) :=
  inferInstance

end TauCeti.GlobalNumberFields

/-! ### General restricted product Haar measure -/

namespace TauCeti.MeasureTheory

section RestrictedProductHelpers

private lemma isTopologicalGroupRG {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (K : ∀ i, Subgroup (G i)) (hKopen : ∀ i, IsOpen (K i : Set (G i))) :
    IsTopologicalGroup (Πʳ i, [G i, (K i : Set (G i))]) := by
  let _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨hKopen⟩
  exact RestrictedProduct.isTopologicalGroup G

private lemma locallyCompactSpaceRG {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)]
    (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i))) :
    LocallyCompactSpace (Πʳ i, [G i, (K i : Set (G i))]) := by
  let _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨hKopen⟩
  exact RestrictedProduct.locallyCompactSpace_of_group _ (.of_forall hKcompact)

private lemma secondCountableTopologyRG {ι : Type*} [Countable ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    (K : ∀ i, Subgroup (G i)) (hKopen : ∀ i, IsOpen (K i : Set (G i))) :
    SecondCountableTopology (Πʳ i, [G i, (K i : Set (G i))]) :=
  RestrictedProduct.secondCountableTopology_of_countable hKopen

private lemma hasFiniteMulSupport_measure {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (μ : ∀ i, Measure (G i))
    (hμ_ev : ∀ᶠ i in cofinite, μ i (K i : Set (G i)) = 1) :
    Function.HasFiniteMulSupport (fun i ↦ μ i (K i : Set (G i))) := by
  simpa [Function.HasFiniteMulSupport, Function.mulSupport, Filter.eventually_cofinite] using hμ_ev

private lemma measure_K_pos {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, MeasurableSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure] (i : ι) :
    0 < μ i (K i : Set (G i)) :=
  (hKopen i).measure_pos (μ i) ⟨1, (K i).one_mem⟩

private lemma measure_K_ne_zero {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, MeasurableSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure] (i : ι) :
    μ i (K i : Set (G i)) ≠ 0 :=
  (measure_K_pos K hKopen μ i).ne'

private lemma measure_K_ne_top {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, MeasurableSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (hKcompact : ∀ i, IsCompact (K i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure] (i : ι) :
    μ i (K i : Set (G i)) ≠ ∞ :=
  (hKcompact i).measure_lt_top.ne

private lemma finprod_measure_compl_ne_top {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, MeasurableSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (hKcompact : ∀ i, IsCompact (K i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (hμ_ev : ∀ᶠ i in cofinite, μ i (K i : Set (G i)) = 1) (S : Finset ι) :
    ∏ᶠ i : {i // i ∉ S}, μ i.val (K i.val : Set (G i.val)) ≠ ∞ := by
  classical
  have hfin : Function.HasFiniteMulSupport
      (fun i : {i // i ∉ S} ↦ μ i.val (K i.val : Set (G i.val))) :=
    (hasFiniteMulSupport_measure K μ hμ_ev).preimage Subtype.val_injective.injOn
  rw [finprod_eq_prod _ hfin]
  exact (ENNReal.prod_lt_top fun i _ ↦ (hKcompact i.val).measure_lt_top).ne

private lemma finprod_measure_eq_prod_mul_compl {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (μ : ∀ i, Measure (G i))
    (hμ_ev : ∀ᶠ i in cofinite, μ i (K i : Set (G i)) = 1) (S : Finset ι) :
    ∏ᶠ i, μ i (K i : Set (G i)) =
      (∏ i ∈ S, μ i (K i : Set (G i))) *
        ∏ᶠ i : {i // i ∉ S}, μ i.val (K i.val : Set (G i.val)) := by
  classical
  let f : ι → ℝ≥0∞ := fun i ↦ μ i (K i : Set (G i))
  have hfin : Function.HasFiniteMulSupport f := hasFiniteMulSupport_measure K μ hμ_ev
  have hdisj : Disjoint (S : Set ι) ((S : Set ι)ᶜ) := disjoint_compl_right
  have hunion : (S : Set ι) ∪ (S : Set ι)ᶜ = Set.univ := Set.union_compl_self _
  have h1 : ∏ᶠ i, f i = (∏ᶠ i ∈ (S : Set ι), f i) * ∏ᶠ i ∈ (S : Set ι)ᶜ, f i := by
    rw [← finprod_mem_union' hdisj (S.finite_toSet.inter_of_left _) (hfin.inter_of_right _),
      hunion, finprod_mem_univ]
  have h2 : ∏ᶠ i ∈ (S : Set ι), f i = ∏ i ∈ S, f i := finprod_mem_coe_finset f S
  have h3 : ∏ᶠ i ∈ (S : Set ι)ᶜ, f i = ∏ᶠ i : {i // i ∉ S}, f i.val := by
    simpa [Set.mem_compl_iff, Finset.mem_coe] using
      (finprod_subtype_eq_finprod_cond (f := f) (fun i ↦ i ∉ S)).symm
  rw [h1, h2, h3]

end RestrictedProductHelpers

section PositiveCompacts

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- The everywhere-integral compact open subgroup `{x | ∀ i, x i ∈ K i}` of
`Πʳ i, [G i, (K i : Set (G i))]`, packaged as a `PositiveCompacts`. -/
@[expose]
noncomputable def integralPositiveCompacts (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i))) :
    TopologicalSpace.PositiveCompacts (Πʳ i, [G i, (K i : Set (G i))]) where
  carrier := {x | ∀ i, x i ∈ K i}
  isCompact' := by
    have heq : {x : Πʳ i, [G i, (K i : Set (G i))] | ∀ i, x i ∈ K i} =
        (TauCeti.integralSubgroup K : Set (Πʳ i, [G i, (K i : Set (G i))])) := by
      ext x
      exact (TauCeti.mem_integralSubgroup K x).symm
    rw [heq]
    exact TauCeti.isCompact_integralSubgroup K hKcompact
  interior_nonempty' := by
    have hopen : IsOpen {x : Πʳ i, [G i, (K i : Set (G i))] | ∀ i, x i ∈ K i} :=
      RestrictedProduct.isOpen_forall_mem hKopen
    rw [hopen.interior_eq]
    exact ⟨⟨fun _ ↦ 1, .of_forall fun i ↦ (K i).one_mem⟩, fun i ↦ (K i).one_mem⟩

@[simp]
theorem coe_integralPositiveCompacts (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i))) :
    (integralPositiveCompacts K hKopen hKcompact : Set (Πʳ i, [G i, (K i : Set (G i))])) =
      {x | ∀ i, x i ∈ K i} :=
  rfl

end PositiveCompacts

section FinprodMeasure

variable {ι : Type*} {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, MeasurableSpace (G i)]

/-- The finite product `∏ᶠ i, μ i (K i)` of local measures of the compact open subgroups `K i`
is strictly positive. -/
theorem finprod_measure_pos (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (hμ_ev : ∀ᶠ i in cofinite, μ i (K i : Set (G i)) = 1) :
    0 < ∏ᶠ i, μ i (K i : Set (G i)) := by
  classical
  have hfin := hasFiniteMulSupport_measure K μ hμ_ev
  rw [finprod_eq_prod _ hfin, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ measure_K_ne_zero K hKopen μ i

/-- The finite product `∏ᶠ i, μ i (K i)` is nonzero. -/
theorem finprod_measure_ne_zero (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (hμ_ev : ∀ᶠ i in cofinite, μ i (K i : Set (G i)) = 1) :
    ∏ᶠ i, μ i (K i : Set (G i)) ≠ 0 :=
  (finprod_measure_pos K hKopen μ hμ_ev).ne'

/-- The finite product `∏ᶠ i, μ i (K i)` is finite (`≠ ∞`). -/
theorem finprod_measure_ne_top (K : ∀ i, Subgroup (G i))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (hμ_ev : ∀ᶠ i in cofinite, μ i (K i : Set (G i)) = 1) :
    ∏ᶠ i, μ i (K i : Set (G i)) ≠ ∞ := by
  classical
  have hfin := hasFiniteMulSupport_measure K μ hμ_ev
  rw [finprod_eq_prod _ hfin]
  exact (ENNReal.prod_lt_top fun i _ ↦ (hKcompact i).measure_lt_top).ne

end FinprodMeasure

section RestrictedProductHaarDef

variable {ι : Type*} {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, MeasurableSpace (G i)]

/-- The canonical restricted product Haar measure on `Πʳ i, [G i, (K i : Set (G i))]`, normalized
so that the integral subgroup `{x | ∀ i, x i ∈ K i}` has measure `∏ᶠ i, μ i (K i)`. -/
noncomputable def restrictedProductHaar (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i)))
    [MeasurableSpace (Πʳ i, [G i, ↑(K i)])]
    [BorelSpace (Πʳ i, [G i, ↑(K i)])]
    (μ : ∀ i, Measure (G i)) :
    Measure (Πʳ i, [G i, (K i : Set (G i))]) :=
  let _ : IsTopologicalGroup (Πʳ i, [G i, (K i : Set (G i))]) := isTopologicalGroupRG K hKopen
  (∏ᶠ i, μ i (K i : Set (G i))) •
    Measure.haarMeasure (integralPositiveCompacts K hKopen hKcompact)

/-- The restricted product Haar measure assigns to the integral subgroup `{x | ∀ i, x i ∈ K i}`
the finite product `∏ᶠ i, μ i (K i)`. -/
theorem restrictedProductHaar_integralSubgroup (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i)))
    [MeasurableSpace (Πʳ i, [G i, ↑(K i)])]
    [BorelSpace (Πʳ i, [G i, ↑(K i)])]
    (μ : ∀ i, Measure (G i)) :
    restrictedProductHaar K hKopen hKcompact μ {x | ∀ i, x i ∈ K i} =
      ∏ᶠ i, μ i (K i : Set (G i)) := by
  let _ : IsTopologicalGroup (Πʳ i, [G i, (K i : Set (G i))]) := isTopologicalGroupRG K hKopen
  simp only [restrictedProductHaar, smul_apply, smul_eq_mul,
    ← coe_integralPositiveCompacts K hKopen hKcompact, Measure.haarMeasure_self, mul_one]

/-- `restrictedProductHaar` is a Haar measure on `Πʳ i, [G i, (K i : Set (G i))]`. -/
theorem isHaarMeasure_restrictedProductHaar [Countable ι] [∀ i, SecondCountableTopology (G i)]
    (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i)))
    [MeasurableSpace (Πʳ i, [G i, ↑(K i)])]
    [BorelSpace (Πʳ i, [G i, ↑(K i)])]
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (hμ_ev : ∀ᶠ i in cofinite, μ i (K i : Set (G i)) = 1) :
    (restrictedProductHaar K hKopen hKcompact μ).IsHaarMeasure := by
  let _ : IsTopologicalGroup (Πʳ i, [G i, (K i : Set (G i))]) := isTopologicalGroupRG K hKopen
  let _ : SecondCountableTopology (Πʳ i, [G i, (K i : Set (G i))]) :=
    secondCountableTopologyRG K hKopen
  exact Measure.IsHaarMeasure.smul _
    (finprod_measure_ne_zero K hKopen μ hμ_ev)
    (finprod_measure_ne_top K hKcompact μ hμ_ev)

end RestrictedProductHaarDef

section RestrictedProductHaarProps

variable {ι : Type*} [Countable ι]
variable {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)]

/-- Uniqueness of the restricted product Haar measure: any Haar measure on
`Πʳ i, [G i, (K i : Set (G i))]` giving `{x | ∀ i, x i ∈ K i}` measure `∏ᶠ i, μ i (K i)` equals
`restrictedProductHaar`. -/
theorem eq_restrictedProductHaar_of_box (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i)))
    [MeasurableSpace (Πʳ i, [G i, ↑(K i)])]
    [BorelSpace (Πʳ i, [G i, ↑(K i)])]
    (μ : ∀ i, Measure (G i))
    (ν : Measure (Πʳ i, [G i, (K i : Set (G i))])) [ν.IsHaarMeasure]
    (hν : ν {x | ∀ i, x i ∈ K i} = ∏ᶠ i, μ i (K i : Set (G i))) :
    ν = restrictedProductHaar K hKopen hKcompact μ := by
  let _ := isTopologicalGroupRG K hKopen
  let _ := locallyCompactSpaceRG K hKopen hKcompact
  let _ := secondCountableTopologyRG K hKopen
  rw [Measure.haarMeasure_unique ν (integralPositiveCompacts K hKopen hKcompact),
    coe_integralPositiveCompacts, hν]
  rfl

private def stageOpenSubgroup {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (K : ∀ i, Subgroup (G i)) (hKopen : ∀ i, IsOpen (K i : Set (G i))) (S : Finset ι) :
    OpenSubgroup (Πʳ i, [G i, (K i : Set (G i))]) :=
  let _ := isTopologicalGroupRG K hKopen
  ⟨{ carrier := {x | ∀ i, i ∉ S → x i ∈ K i}
     mul_mem' := fun hx hy i hi ↦ (K i).mul_mem (hx i hi) (hy i hi)
     one_mem' := fun i _ ↦ (K i).one_mem
     inv_mem' := fun hx i hi ↦ (K i).inv_mem (hx i hi) },
    RestrictedProduct.isOpen_forall_imp_mem hKopen⟩

private noncomputable def stageEquiv {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (K : ∀ i, Subgroup (G i)) (hKopen : ∀ i, IsOpen (K i : Set (G i))) (S : Finset ι) :
    ((∀ i : S, G i.val) × (∀ i : {i // i ∉ S}, K i.val)) ≃ₜ* stageOpenSubgroup K hKopen S := by
  classical
  let H := stageOpenSubgroup K hKopen S
  let P := (∀ i : S, G i.val) × (∀ i : {i // i ∉ S}, K i.val)
  let φ_toFun : P → H := fun p ↦
    ⟨⟨fun i ↦ if hi : i ∈ S then p.1 ⟨i, hi⟩ else (p.2 ⟨i, hi⟩ : G i),
      Filter.eventually_cofinite.mpr <| S.finite_toSet.subset fun i hi ↦ by
        by_contra hnot
        have hnot' : i ∉ S := hnot
        have hmem : (if h : i ∈ S then p.1 ⟨i, h⟩ else (p.2 ⟨i, h⟩ : G i)) ∈ K i := by
          rw [dite_eq_right hnot']
          exact (p.2 ⟨i, hnot'⟩).property
        exact hi hmem⟩,
      fun i hi ↦ by
        change (if h : i ∈ S then p.1 ⟨i, h⟩ else (p.2 ⟨i, h⟩ : G i)) ∈ K i
        rw [dite_eq_right hi]
        exact (p.2 ⟨i, hi⟩).property⟩
  let φ_invFun : H → P := fun x ↦
    (fun i : S ↦ x.val i.val, fun i : {i // i ∉ S} ↦ ⟨x.val i.val, x.property i.val i.property⟩)
  have hS_le : (cofinite : Filter ι) ≤ 𝓟 ((S : Set ι)ᶜ) :=
    le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
  have h_emb_H : IsEmbedding (fun x : H ↦ (x.val : ∀ i, G i)) := by
    let g : H → Πʳ i, [G i, (K i : Set (G i))]_[𝓟 ((S : Set ι)ᶜ)] :=
      fun x ↦ ⟨x.val.val, eventually_principal.mpr fun i hi ↦ x.property i hi⟩
    have hg : IsEmbedding g := by
      have hincl := RestrictedProduct.isEmbedding_inclusion_principal (R := G)
        (A := fun i ↦ (K i : Set (G i))) hS_le
      have hcomp : RestrictedProduct.inclusion G (fun i ↦ (K i : Set (G i))) hS_le ∘ g =
          Subtype.val := rfl
      refine ⟨(hincl.isInducing.of_comp_iff).mp (hcomp ▸ IsInducing.subtypeVal), ?_⟩
      intro x y hxy
      exact Subtype.ext (congrArg
        (RestrictedProduct.inclusion G (fun i ↦ (K i : Set (G i))) hS_le) hxy)
    exact RestrictedProduct.isEmbedding_coe_of_principal.comp hg
  exact
    { toFun := φ_toFun
      invFun := φ_invFun
      left_inv := fun ⟨a, b⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ Subtype.ext ?_)
        · change (if h : i.val ∈ S then a ⟨i.val, h⟩ else (b ⟨i.val, h⟩ : G i.val)) = a i
          rw [dite_eq_left i.property]
        · change (if h : i.val ∈ S then a ⟨i.val, h⟩ else (b ⟨i.val, h⟩ : G i.val)) =
          (b i : G i.val)
          rw [dite_eq_right i.property]
      right_inv := fun x ↦ by
        refine Subtype.ext (DFunLike.ext _ _ fun i ↦ ?_)
        change (if h : i ∈ S then x.val i else x.val i) = x.val i
        split_ifs <;> rfl
      map_mul' := fun p q ↦ by
        refine Subtype.ext (DFunLike.ext _ _ fun i ↦ ?_)
        have hval (r : P) : (φ_toFun r).val i =
            if h : i ∈ S then r.1 ⟨i, h⟩ else (r.2 ⟨i, h⟩ : G i) := rfl
        change (φ_toFun (p * q)).val i = (φ_toFun p).val i * (φ_toFun q).val i
        rw [hval (p * q), hval p, hval q]
        by_cases hi : i ∈ S
        · rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
          rfl
        · rw [dite_eq_right hi, dite_eq_right hi, dite_eq_right hi]
          rfl
      continuous_toFun := by
        rw [h_emb_H.continuous_iff]
        refine continuous_pi fun i ↦ ?_
        by_cases hi : i ∈ S
        · have heq : (fun p : P ↦ ((fun x : H ↦ (x.val : ∀ j, G j)) ∘ φ_toFun) p i) =
              fun p : P ↦ p.1 ⟨i, hi⟩ := by
            funext p
            change (if h : i ∈ S then p.1 ⟨i, h⟩ else (p.2 ⟨i, h⟩ : G i)) = p.1 ⟨i, hi⟩
            rw [dite_eq_left hi]
          rw [heq]
          exact (continuous_apply (⟨i, hi⟩ : S)).comp continuous_fst
        · have heq : (fun p : P ↦ ((fun x : H ↦ (x.val : ∀ j, G j)) ∘ φ_toFun) p i) =
              fun p : P ↦ (p.2 ⟨i, hi⟩ : G i) := by
            funext p
            change (if h : i ∈ S then p.1 ⟨i, h⟩ else (p.2 ⟨i, h⟩ : G i)) = (p.2 ⟨i, hi⟩ : G i)
            rw [dite_eq_right hi]
          rw [heq]
          exact continuous_subtypeVal.comp
            ((continuous_apply (⟨i, hi⟩ : {j // j ∉ S})).comp continuous_snd)
      continuous_invFun := by
        refine Continuous.prodMk ?_ ?_
        · exact continuous_pi fun i ↦
            (RestrictedProduct.continuous_eval i.val).comp continuous_subtypeVal
        · exact continuous_pi fun i ↦
            ((RestrictedProduct.continuous_eval i.val).comp continuous_subtypeVal).subtype_mk _ }

/-- **Finite-box factorization of restricted product Haar measure**: for any finite set `S` and
sets `E i` agreeing with `K i` outside `S`, the restricted product Haar measure of the box
`{x | ∀ i, x i ∈ E i}` is `(∏ i ∈ S, μ i (E i)) * ∏ᶠ i : {i // i ∉ S}, μ i (K i)`. -/
theorem restrictedProductHaar_box [∀ i, BorelSpace (G i)]
    (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i)))
    [MeasurableSpace (Πʳ i, [G i, ↑(K i)])]
    [BorelSpace (Πʳ i, [G i, ↑(K i)])]
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (hμ_ev : ∀ᶠ i in cofinite, μ i (K i : Set (G i)) = 1)
    (S : Finset ι) (E : ∀ i, Set (G i))
    (hEout : ∀ i ∉ S, E i = (K i : Set (G i))) :
    restrictedProductHaar K hKopen hKcompact μ {x | ∀ i, x i ∈ E i} =
      (∏ i ∈ S, μ i (E i)) * ∏ᶠ i : {i // i ∉ S}, μ i.val (K i.val : Set (G i.val)) := by
  classical
  let _ := isTopologicalGroupRG K hKopen
  let _ := locallyCompactSpaceRG K hKopen hKcompact
  let _ := secondCountableTopologyRG K hKopen
  let H := stageOpenSubgroup K hKopen S
  let P := (∀ i : S, G i.val) × (∀ i : {i // i ∉ S}, K i.val)
  let φ : P ≃ₜ* H := stageEquiv K hKopen S
  -- Measurability / Borel structure on `P`.
  have _ : ∀ i : {i // i ∉ S}, SecondCountableTopology (K i.val) := fun _ ↦
    IsEmbedding.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (∀ i : S, G i.val) := inferInstance
  have _ : SecondCountableTopology (∀ i : {i // i ∉ S}, K i.val) := inferInstance
  have _ : BorelSpace (∀ i : S, G i.val) := inferInstance
  have _ : BorelSpace (∀ i : {i // i ∉ S}, K i.val) := inferInstance
  have _ : BorelSpace P := Prod.borelSpace
  -- Normalized probability Haar measures on each `K i` (`i ∉ S`).
  let νK : ∀ i : {i // i ∉ S}, Measure (K i.val) := fun i ↦
    (μ i.val (K i.val : Set (G i.val)))⁻¹ • (μ i.val).comap ((↑) : K i.val → G i.val)
  have _ : ∀ i : {i // i ∉ S}, IsProbabilityMeasure (νK i) := fun i ↦ by
    refine ⟨?_⟩
    have hKemb : MeasurableEmbedding ((↑) : K i.val → G i.val) :=
      MeasurableEmbedding.subtypeVal (hKopen i.val).measurableSet
    simp only [νK, smul_apply, smul_eq_mul, hKemb.comap_apply, Set.image_univ,
      Subtype.range_coe_subtype]
    exact ENNReal.inv_mul_cancel (measure_K_ne_zero K hKopen μ i.val)
      (measure_K_ne_top K hKcompact μ i.val)
  have _ : ∀ i : {i // i ∉ S}, (νK i).IsMulLeftInvariant := fun _ ↦
    isMulLeftInvariant_smul _
  -- Infinite product probability measure on `∀ i : {i // i ∉ S}, K i`.
  let μ_out : Measure (∀ i : {i // i ∉ S}, K i.val) := Measure.infinitePi νK
  have _ : μ_out.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    refine Measure.eq_infinitePi νK fun t s hs ↦ ?_
    rw [Measure.map_apply (measurable_const_mul g)
      (MeasurableSet.pi t.countable_toSet fun i hi ↦ hs i hi)]
    have hpre : (fun x : ∀ i : {i // i ∉ S}, K i.val ↦ g * x) ⁻¹' Set.pi (t : Set _) s =
        Set.pi (t : Set _) (fun i ↦ (g i * ·) ⁻¹' s i) := by
      ext x
      simp [Set.mem_pi]
    rw [hpre, Measure.infinitePi_pi νK fun i hi ↦ (measurable_const_mul (g i)) (hs i hi)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact measure_preimage_mul (νK i) (g i) (s i)
  -- Product measure on `P = (∀ i : S, G i) × (∀ i : {i // i ∉ S}, K i)`.
  let c_out : ℝ≥0∞ := ∏ᶠ i : {i // i ∉ S}, μ i.val (K i.val : Set (G i.val))
  let μ_S : Measure (∀ i : S, G i) := Measure.pi fun i : S ↦ μ i.val
  let μ_P : Measure P := μ_S.prod (c_out • μ_out)
  have hc_out_ne_top : c_out ≠ ∞ := finprod_measure_compl_ne_top K hKcompact μ hμ_ev S
  have _ : SigmaFinite (c_out • μ_out) := by
    have _ : IsFiniteMeasure (c_out • μ_out) :=
      ⟨by simp [smul_eq_mul, hc_out_ne_top.lt_top]⟩
    infer_instance
  have _ : μ_P.IsMulLeftInvariant := by
    have _ : (c_out • μ_out).IsMulLeftInvariant := isMulLeftInvariant_smul _
    infer_instance
  -- Compare `μ_P` and `(restrictedProductHaar ...).comap Subtype.val` transported along `φ`.
  let μ_RH : Measure H :=
    (restrictedProductHaar K hKopen hKcompact μ).comap
      ((↑) : H → Πʳ i, [G i, (K i : Set (G i))])
  let μ_RH_P : Measure P := μ_RH.map φ.symm
  have _ : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have _ : LocallyCompactSpace H := H.isOpen.locallyCompactSpace
  have _ : μ_RH.IsHaarMeasure := by
    have _ := isHaarMeasure_restrictedProductHaar K hKopen hKcompact μ hμ_ev
    exact OpenSubgroup.instIsHaarMeasureComap _ H
  have _ : SigmaFinite μ_RH := inferInstance
  have _ : SigmaFinite μ_RH_P :=
    φ.symm.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have _ : μ_RH_P.IsMulLeftInvariant :=
    isMulLeftInvariant_map φ.symm.toMulEquiv.toMulHom φ.symm.continuous.measurable
      φ.symm.surjective
  have _ : ∀ i : {i // i ∉ S}, CompactSpace (K i.val) := fun i ↦
    isCompact_iff_compactSpace.mp (hKcompact i.val)
  -- The compact open box `U₀_P = (Set.univ.pi (K ·)) ×ˢ Set.univ` in `P`.
  let U₀_P_set : Set P := (Set.univ.pi fun i : S ↦ (K i.val : Set (G i.val))) ×ˢ Set.univ
  have hU₀_P_open : IsOpen U₀_P_set :=
    (isOpen_set_pi Set.finite_univ fun i _ ↦ hKopen i.val).prod isOpen_univ
  have hU₀_P_compact : IsCompact U₀_P_set :=
    (isCompact_univ_pi fun i : S ↦ hKcompact i.val).prod isCompact_univ
  let U₀_P : TopologicalSpace.PositiveCompacts P :=
    ⟨⟨U₀_P_set, hU₀_P_compact⟩, by
      rw [hU₀_P_open.interior_eq]
      exact ⟨(1, 1), fun i _ ↦ (K i.val).one_mem, trivial⟩⟩
  have hφ_symm_fst : ∀ (y : H) (i : S),
      (φ.symm.toHomeomorph.toMeasurableEquiv y).1 i = y.val i.val := fun _ _ ↦ rfl
  -- Compute `μ_P U₀_P` and `μ_RH_P U₀_P`; both equal `∏ᶠ i, μ i (K i)`.
  have hμ_P_U₀ : μ_P U₀_P = ∏ᶠ i, μ i (K i : Set (G i)) := by
    change (μ_S.prod (c_out • μ_out)) U₀_P_set = _
    rw [Measure.prod_prod, Measure.pi_pi, smul_apply, smul_eq_mul,
      measure_univ, mul_one, finprod_measure_eq_prod_mul_compl K μ hμ_ev S]
    congr 1
    rw [Finset.univ_eq_attach, Finset.prod_attach S fun i ↦ μ i (K i : Set (G i))]
  have hμ_RH_P_U₀ : μ_RH_P U₀_P = ∏ᶠ i, μ i (K i : Set (G i)) := by
    have hHemb : MeasurableEmbedding ((↑) : H → Πʳ i, [G i, (K i : Set (G i))]) :=
      MeasurableEmbedding.subtypeVal H.isOpen.measurableSet
    change μ_RH.map φ.symm.toHomeomorph.toMeasurableEquiv (U₀_P : Set P) = _
    rw [φ.symm.toHomeomorph.toMeasurableEquiv.map_apply, hHemb.comap_apply]
    have himg : ((↑) : H → Πʳ i, [G i, (K i : Set (G i))]) ''
        (φ.symm.toHomeomorph.toMeasurableEquiv ⁻¹' (U₀_P : Set P)) =
        {x : Πʳ i, [G i, (K i : Set (G i))] | ∀ i, x i ∈ K i} := by
      ext x
      constructor
      · rintro ⟨y, hyU, rfl⟩ i
        by_cases hi : i ∈ S
        · have hy' : (φ.symm.toHomeomorph.toMeasurableEquiv y).1 ⟨i, hi⟩ ∈ K i :=
            hyU.1 ⟨i, hi⟩ trivial
          rwa [hφ_symm_fst] at hy'
        · exact y.property i hi
      · intro hx
        have hxH : x ∈ H := fun i _ ↦ hx i
        refine ⟨⟨x, hxH⟩, ⟨fun i _ ↦ ?_, trivial⟩, rfl⟩
        rw [hφ_symm_fst]
        exact hx i.val
    rw [himg, restrictedProductHaar_integralSubgroup K hKopen hKcompact μ]
  -- By uniqueness of left-invariant σ-finite measures on second-countable locally compact `P`,
  -- `μ_RH_P = μ_P`.
  have h_eq_P : μ_RH_P = μ_P := by
    rw [Measure.haarMeasure_unique μ_RH_P U₀_P, Measure.haarMeasure_unique μ_P U₀_P,
      hμ_RH_P_U₀, hμ_P_U₀]
  -- Evaluate both sides on the box `(Set.univ.pi (E ·)) ×ˢ Set.univ`.
  let box_P : Set P := (Set.univ.pi fun i : S ↦ E i.val) ×ˢ Set.univ
  have hbox_lhs : μ_RH_P box_P =
      restrictedProductHaar K hKopen hKcompact μ {x | ∀ i, x i ∈ E i} := by
    have hHemb : MeasurableEmbedding ((↑) : H → Πʳ i, [G i, (K i : Set (G i))]) :=
      MeasurableEmbedding.subtypeVal H.isOpen.measurableSet
    change μ_RH.map φ.symm.toHomeomorph.toMeasurableEquiv box_P = _
    rw [φ.symm.toHomeomorph.toMeasurableEquiv.map_apply, hHemb.comap_apply]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hyB, rfl⟩ i
      by_cases hi : i ∈ S
      · have hy' : (φ.symm.toHomeomorph.toMeasurableEquiv y).1 ⟨i, hi⟩ ∈ E i :=
          hyB.1 ⟨i, hi⟩ trivial
        rwa [hφ_symm_fst] at hy'
      · rw [hEout i hi]
        exact y.property i hi
    · intro hx
      have hxH : x ∈ H := fun i hi ↦ by
        change x i ∈ (K i : Set (G i))
        rw [← hEout i hi]
        exact hx i
      refine ⟨⟨x, hxH⟩, ⟨fun i _ ↦ ?_, trivial⟩, rfl⟩
      rw [hφ_symm_fst]
      exact hx i.val
  have hbox_rhs : μ_P box_P =
      (∏ i ∈ S, μ i (E i)) * ∏ᶠ i : {i // i ∉ S}, μ i.val (K i.val : Set (G i.val)) := by
    change (μ_S.prod (c_out • μ_out)) box_P = _
    rw [Measure.prod_prod, Measure.pi_pi, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    congr 1
    rw [Finset.univ_eq_attach, Finset.prod_attach S fun i ↦ μ i (E i)]
  rw [← hbox_lhs, h_eq_P, hbox_rhs]

/-- **Box factorization for a product with an auxiliary measure space**: for any measure `ν_inf`
on a measurable space `H`, the product measure `ν_inf.prod (restrictedProductHaar ...)` assigns to
every box `A ×ˢ {x | ∀ i, x i ∈ E i}` the product
`ν_inf A * (∏ i ∈ S, μ i (E i)) * ∏ᶠ i : {i // i ∉ S}, μ i (K i)`. -/
theorem prod_restrictedProductHaar_box [∀ i, BorelSpace (G i)]
    (K : ∀ i, Subgroup (G i))
    (hKopen : ∀ i, IsOpen (K i : Set (G i)))
    (hKcompact : ∀ i, IsCompact (K i : Set (G i)))
    [MeasurableSpace (Πʳ i, [G i, ↑(K i)])]
    [BorelSpace (Πʳ i, [G i, ↑(K i)])]
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (hμ_ev : ∀ᶠ i in cofinite, μ i (K i : Set (G i)) = 1)
    {H : Type*} [MeasurableSpace H] (ν_inf : Measure H)
    (A : Set H) (S : Finset ι) (E : ∀ i, Set (G i))
    (hEout : ∀ i ∉ S, E i = (K i : Set (G i))) :
    (ν_inf.prod (restrictedProductHaar K hKopen hKcompact μ)) (A ×ˢ {x | ∀ i, x i ∈ E i}) =
      ν_inf A * (∏ i ∈ S, μ i (E i)) * ∏ᶠ i : {i // i ∉ S}, μ i.val (K i.val : Set (G i.val)) := by
  let _ := isTopologicalGroupRG K hKopen
  let _ := locallyCompactSpaceRG K hKopen hKcompact
  let _ := secondCountableTopologyRG K hKopen
  have _ := isHaarMeasure_restrictedProductHaar K hKopen hKcompact μ hμ_ev
  rw [Measure.prod_prod, restrictedProductHaar_box K hKopen hKcompact μ hμ_ev S E hEout, mul_assoc]

end RestrictedProductHaarProps

end TauCeti.MeasureTheory

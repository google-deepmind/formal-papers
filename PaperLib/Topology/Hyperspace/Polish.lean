module

public import PaperLib.Topology.Metrizable.HilbertCube
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Sets.VietorisTopology

import PaperLib.Topology.Hyperspace.Vietoris
import Mathlib.Topology.UniformSpace.Closeds
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Metrizability, Polish Hyperspaces, and Coanalyticity of Countable Hyperspaces

This module establishes the metrizability, complete metrizability, and Polishness equivalences for
Mathlib's Vietoris compact hyperspaces `TopologicalSpace.Compacts X` and
`TopologicalSpace.NonemptyCompacts X`, introduces coanalytic subsets (`MeasureTheory.CoanalyticSet`)
and coanalytic topological spaces (`CoanalyticSpace`) together with their closure laws, Suslin
Borel criteria, and Hilbert cube embedding characterization, and proves that the compact
hyperspaces of every countable metrizable space (in particular $\mathbb{Q}$) are coanalytic spaces.

## Main declarations

- `TopologicalSpace.Compacts.instPseudoMetrizableSpace`,
  `TopologicalSpace.NonemptyCompacts.instPseudoMetrizableSpace`,
  `TopologicalSpace.Compacts.pseudoMetrizableSpace_iff`,
  `TopologicalSpace.NonemptyCompacts.pseudoMetrizableSpace_iff`,
  `TopologicalSpace.Compacts.instMetrizableSpace`,
  `TopologicalSpace.NonemptyCompacts.instMetrizableSpace`,
  `TopologicalSpace.Compacts.metrizableSpace_iff`,
  `TopologicalSpace.NonemptyCompacts.metrizableSpace_iff`,
  `TopologicalSpace.Compacts.instIsCompletelyMetrizableSpace`,
  `TopologicalSpace.NonemptyCompacts.instIsCompletelyMetrizableSpace`,
  `TopologicalSpace.Compacts.isCompletelyMetrizableSpace_iff`,
  `TopologicalSpace.NonemptyCompacts.isCompletelyMetrizableSpace_iff`,
  `TopologicalSpace.Compacts.instPolishSpace`,
  `TopologicalSpace.NonemptyCompacts.instPolishSpace`,
  `TopologicalSpace.Compacts.polishSpace_iff`,
  `TopologicalSpace.NonemptyCompacts.polishSpace_iff`:
  exact equivalences between pseudometrizability, metrizability, complete metrizability, and
  Polishness of $X$, `Compacts X`, and `NonemptyCompacts X`, with specializations to compact
  Hausdorff second-countable spaces and `TopologicalSpace.HilbertCube`.
- `MeasureTheory.CoanalyticSet`: coanalytic subsets $C \subseteq X$ (subsets whose complement
  $C^{\mathrm{c}}$ is `MeasureTheory.AnalyticSet`), with countable and binary intersection/union
  closure laws, continuous preimages from Polish spaces into Hausdorff spaces, Borel-set bridges,
  and Suslin's Borel criterion (`MeasureTheory.AnalyticSet.measurableSet_of_coanalyticSet`,
  `MeasureTheory.measurableSet_iff_analyticSet_and_coanalyticSet`).
- `CoanalyticSpace`, `coanalyticSpace_iff`, `coanalyticSpace_iff_exists_embedding_hilbertCube`:
  topological spaces admitting a topological embedding with coanalytic range into a Polish space
  (equivalently into `TopologicalSpace.HilbertCube`), together with Polish-to-coanalytic lifting,
  second-countability, separability, metrizability, homeomorphism invariance, and binary products.
- `TopologicalSpace.Compacts.coanalyticSet_range_map_of_countable`,
  `TopologicalSpace.NonemptyCompacts.coanalyticSet_range_map_of_countable`,
  `TopologicalSpace.Compacts.coanalyticSpace_of_countable_metrizable`,
  `TopologicalSpace.NonemptyCompacts.coanalyticSpace_of_countable_metrizable`,
  `TopologicalSpace.Compacts.instCoanalyticSpaceRat`,
  `TopologicalSpace.NonemptyCompacts.instCoanalyticSpaceRat`,
  `TopologicalSpace.coanalyticSpace_compacts_rat_prod_hilbertCube`:
  coanalyticity of pushforward ranges and Vietoris compact hyperspaces of countable metrizable
  spaces, with explicit instances and product corollaries for $\mathbb{Q}$.

## References

* Riccardo Camerlo, Carla Massaza, *Reducibility by polynomial functions*, arXiv:2301.12771
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace
open scoped Cardinal Uniformity

universe u

/-! ### Part 1: Metrizability, Complete Metrizability, and Polishness of Compact Hyperspaces -/

namespace TopologicalSpace

section MetrizableAndPolish
variable {X : Type*} [TopologicalSpace X]

namespace Compacts

/-- If $X$ is pseudometrizable, then its Vietoris compact hyperspace `Compacts X` is
pseudometrizable via the Hausdorff uniformity induced by a compatible pseudometric uniformity on
$X$. -/
instance instPseudoMetrizableSpace [PseudoMetrizableSpace X] :
    PseudoMetrizableSpace (Compacts X) := by
  let : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have : (𝓤 X).IsCountablyGenerated := pseudoMetrizableSpaceUniformity_countably_generated X
  obtain ⟨V, hB, -⟩ := UniformSpace.has_seq_basis X
  have : (𝓤 (Compacts X)).IsCountablyGenerated :=
    hB.toHasBasis.uniformity_compacts.isCountablyGenerated
  exact UniformSpace.pseudoMetrizableSpace

end Compacts

namespace NonemptyCompacts

/-- If $X$ is pseudometrizable, then `NonemptyCompacts X` is pseudometrizable as an embedded
subspace of `Compacts X`. -/
instance instPseudoMetrizableSpace [PseudoMetrizableSpace X] :
    PseudoMetrizableSpace (NonemptyCompacts X) :=
  NonemptyCompacts.isEmbedding_toCompacts.toIsInducing.pseudoMetrizableSpace

end NonemptyCompacts

/-- For any topological space $X$, `Compacts X` is pseudometrizable if and only if $X$ is
pseudometrizable. -/
@[simp]
theorem Compacts.pseudoMetrizableSpace_iff :
    PseudoMetrizableSpace (Compacts X) ↔ PseudoMetrizableSpace X :=
  ⟨fun _ ↦ Compacts.isEmbedding_singleton.toIsInducing.pseudoMetrizableSpace, fun _ ↦ inferInstance⟩

/-- For any topological space $X$, `NonemptyCompacts X` is pseudometrizable if and only if $X$ is
pseudometrizable. -/
@[simp]
theorem NonemptyCompacts.pseudoMetrizableSpace_iff :
    PseudoMetrizableSpace (NonemptyCompacts X) ↔ PseudoMetrizableSpace X :=
  ⟨fun _ ↦ NonemptyCompacts.isEmbedding_singleton.toIsInducing.pseudoMetrizableSpace,
    fun _ ↦ inferInstance⟩

/-- For any topological space $X$, `Compacts X` is pseudometrizable if and only if
`NonemptyCompacts X` is pseudometrizable. -/
theorem Compacts.pseudoMetrizableSpace_iff_nonemptyCompacts :
    PseudoMetrizableSpace (Compacts X) ↔ PseudoMetrizableSpace (NonemptyCompacts X) :=
  Compacts.pseudoMetrizableSpace_iff.trans NonemptyCompacts.pseudoMetrizableSpace_iff.symm

namespace Compacts

/-- If $X$ is metrizable, then its Vietoris compact hyperspace `Compacts X` is metrizable. -/
instance instMetrizableSpace [MetrizableSpace X] :
    MetrizableSpace (Compacts X) where

end Compacts

namespace NonemptyCompacts

/-- If $X$ is metrizable, then its Vietoris nonempty compact hyperspace `NonemptyCompacts X` is
metrizable. -/
instance instMetrizableSpace [MetrizableSpace X] :
    MetrizableSpace (NonemptyCompacts X) :=
  NonemptyCompacts.isEmbedding_toCompacts.metrizableSpace

end NonemptyCompacts

/-- For any topological space $X$, `Compacts X` is metrizable if and only if $X$ is metrizable. -/
@[simp]
theorem Compacts.metrizableSpace_iff :
    MetrizableSpace (Compacts X) ↔ MetrizableSpace X :=
  ⟨fun _ ↦ Compacts.isEmbedding_singleton.metrizableSpace, fun _ ↦ inferInstance⟩

/-- For any topological space $X$, `NonemptyCompacts X` is metrizable if and only if $X$ is
metrizable. -/
@[simp]
theorem NonemptyCompacts.metrizableSpace_iff :
    MetrizableSpace (NonemptyCompacts X) ↔ MetrizableSpace X :=
  ⟨fun _ ↦ NonemptyCompacts.isEmbedding_singleton.metrizableSpace, fun _ ↦ inferInstance⟩

/-- For any topological space $X$, `Compacts X` is metrizable if and only if `NonemptyCompacts X`
is metrizable. -/
theorem Compacts.metrizableSpace_iff_nonemptyCompacts :
    MetrizableSpace (Compacts X) ↔ MetrizableSpace (NonemptyCompacts X) :=
  Compacts.metrizableSpace_iff.trans NonemptyCompacts.metrizableSpace_iff.symm

namespace Compacts

/-- If $X$ is completely metrizable, then its Vietoris compact hyperspace `Compacts X` is
completely metrizable. -/
instance instIsCompletelyMetrizableSpace [IsCompletelyMetrizableSpace X] :
    IsCompletelyMetrizableSpace (Compacts X) := by
  let : MetricSpace X := completelyMetrizableMetric X
  have : CompleteSpace X := complete_completelyMetrizableMetric X
  obtain ⟨V, hB, -⟩ := UniformSpace.has_seq_basis X
  have : (𝓤 (Compacts X)).IsCountablyGenerated :=
    hB.toHasBasis.uniformity_compacts.isCountablyGenerated
  exact IsCompletelyMetrizableSpace.of_completeSpace_metrizable

end Compacts

namespace NonemptyCompacts

/-- If $X$ is completely metrizable, then `NonemptyCompacts X` is completely metrizable as a closed
subspace of `Compacts X`. -/
instance instIsCompletelyMetrizableSpace [IsCompletelyMetrizableSpace X] :
    IsCompletelyMetrizableSpace (NonemptyCompacts X) :=
  NonemptyCompacts.isClosedEmbedding_toCompacts.IsCompletelyMetrizableSpace

end NonemptyCompacts

/-- For any topological space $X$, `Compacts X` is completely metrizable if and only if $X$ is
completely metrizable. -/
@[simp]
theorem Compacts.isCompletelyMetrizableSpace_iff :
    IsCompletelyMetrizableSpace (Compacts X) ↔ IsCompletelyMetrizableSpace X :=
  ⟨fun _ ↦
    have : T2Space X := Compacts.t2Space_iff.mp inferInstance
    Compacts.isClosedEmbedding_singleton.IsCompletelyMetrizableSpace,
    fun _ ↦ inferInstance⟩

/-- For any topological space $X$, `NonemptyCompacts X` is completely metrizable if and only if $X$
is completely metrizable. -/
@[simp]
theorem NonemptyCompacts.isCompletelyMetrizableSpace_iff :
    IsCompletelyMetrizableSpace (NonemptyCompacts X) ↔ IsCompletelyMetrizableSpace X :=
  ⟨fun _ ↦
    have : T2Space X := NonemptyCompacts.t2Space_iff.mp inferInstance
    NonemptyCompacts.isClosedEmbedding_singleton.IsCompletelyMetrizableSpace,
    fun _ ↦ inferInstance⟩

/-- For any topological space $X$, `Compacts X` is completely metrizable if and only if
`NonemptyCompacts X` is completely metrizable. -/
theorem Compacts.isCompletelyMetrizableSpace_iff_nonemptyCompacts :
    IsCompletelyMetrizableSpace (Compacts X) ↔
      IsCompletelyMetrizableSpace (NonemptyCompacts X) :=
  Compacts.isCompletelyMetrizableSpace_iff.trans
    NonemptyCompacts.isCompletelyMetrizableSpace_iff.symm

namespace Compacts

/-- If $X$ is a Polish space, then its Vietoris compact hyperspace `Compacts X` is a Polish
space. -/
instance instPolishSpace [PolishSpace X] : PolishSpace (Compacts X) where

end Compacts

namespace NonemptyCompacts

/-- If $X$ is a Polish space, then its Vietoris nonempty compact hyperspace `NonemptyCompacts X` is
a Polish space. -/
instance instPolishSpace [PolishSpace X] : PolishSpace (NonemptyCompacts X) where

end NonemptyCompacts

/-- For any topological space $X$, `Compacts X` is a Polish space if and only if $X$ is a Polish
space. -/
@[simp]
theorem Compacts.polishSpace_iff : PolishSpace (Compacts X) ↔ PolishSpace X :=
  ⟨fun _ ↦
    have : SecondCountableTopology X := Compacts.secondCountableTopology_iff.mp inferInstance
    have : IsCompletelyMetrizableSpace X :=
      Compacts.isCompletelyMetrizableSpace_iff.mp inferInstance
    ⟨⟩,
    fun _ ↦ inferInstance⟩

/-- For any topological space $X$, `NonemptyCompacts X` is a Polish space if and only if $X$ is a
Polish space. -/
@[simp]
theorem NonemptyCompacts.polishSpace_iff :
    PolishSpace (NonemptyCompacts X) ↔ PolishSpace X :=
  ⟨fun _ ↦
    have : SecondCountableTopology X :=
      NonemptyCompacts.secondCountableTopology_iff.mp inferInstance
    have : IsCompletelyMetrizableSpace X :=
      NonemptyCompacts.isCompletelyMetrizableSpace_iff.mp inferInstance
    ⟨⟩,
    fun _ ↦ inferInstance⟩

/-- For any topological space $X$, `Compacts X` is a Polish space if and only if
`NonemptyCompacts X` is a Polish space. -/
theorem Compacts.polishSpace_iff_nonemptyCompacts :
    PolishSpace (Compacts X) ↔ PolishSpace (NonemptyCompacts X) :=
  Compacts.polishSpace_iff.trans NonemptyCompacts.polishSpace_iff.symm

/-- For every compact Hausdorff second-countable space $X$, `Compacts X` is a Polish space. -/
theorem Compacts.polishSpace_of_compact_t2_secondCountable
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] : PolishSpace (Compacts X) :=
  have : PolishSpace X := TopologicalSpace.polishSpace_of_compact_t2_secondCountable X
  inferInstance

/-- For every compact Hausdorff second-countable space $X$, `NonemptyCompacts X` is a Polish
space. -/
theorem NonemptyCompacts.polishSpace_of_compact_t2_secondCountable
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] : PolishSpace (NonemptyCompacts X) :=
  have : PolishSpace X := TopologicalSpace.polishSpace_of_compact_t2_secondCountable X
  inferInstance

/-- The Vietoris compact hyperspace `Compacts HilbertCube` of the Hilbert cube $[0, 1]^{\mathbb{N}}$
is a Polish space. -/
theorem Compacts.polishSpace_hilbertCube : PolishSpace (Compacts HilbertCube) :=
  Compacts.polishSpace_of_compact_t2_secondCountable

/-- The Vietoris nonempty compact hyperspace `NonemptyCompacts HilbertCube` of the Hilbert cube
$[0, 1]^{\mathbb{N}}$ is a Polish space. -/
theorem NonemptyCompacts.polishSpace_hilbertCube : PolishSpace (NonemptyCompacts HilbertCube) :=
  NonemptyCompacts.polishSpace_of_compact_t2_secondCountable

end MetrizableAndPolish

end TopologicalSpace

/-! ### Part 2: Coanalytic Subsets, Closure Laws, and Lusin–Suslin Borel Criteria -/

namespace MeasureTheory

section CoanalyticSetBasic
variable {ι X : Type*} [TopologicalSpace X]

/-- A subset $C \subseteq X$ of a topological space $X$ is *coanalytic* ($\mathbf{\Pi}^1_1$) if its
complement $C^{\mathrm{c}}$ is an analytic subset (`MeasureTheory.AnalyticSet`) of $X$. -/
def CoanalyticSet (C : Set X) : Prop :=
  AnalyticSet Cᶜ

/-- Explicit equational unfolding of `MeasureTheory.CoanalyticSet`. -/
lemma coanalyticSet_def (C : Set X) : CoanalyticSet C = AnalyticSet Cᶜ :=
  rfl

/-- Logical characterization of `MeasureTheory.CoanalyticSet` in terms of `AnalyticSet` of the
complement. -/
@[grind =]
lemma coanalyticSet_iff {C : Set X} : CoanalyticSet C ↔ AnalyticSet Cᶜ :=
  Iff.rfl

/-- A complement $A^{\mathrm{c}}$ is coanalytic if and only if $A$ is analytic. -/
@[simp, grind =]
lemma coanalyticSet_compl_iff {A : Set X} : CoanalyticSet Aᶜ ↔ AnalyticSet A := by
  simp [coanalyticSet_iff]

/-- In every topological space $X$, the whole space `Set.univ` is coanalytic because its complement
is empty. -/
@[simp]
theorem coanalyticSet_univ : CoanalyticSet (Set.univ : Set X) := by
  rw [coanalyticSet_iff, Set.compl_univ]
  exact analyticSet_empty

/-- A countable intersection of coanalytic subsets of any topological space $X$ is coanalytic. -/
theorem CoanalyticSet.iInter [Countable ι] {C : ι → Set X} (hC : ∀ i, CoanalyticSet (C i)) :
    CoanalyticSet (⋂ i, C i) := by
  rw [coanalyticSet_iff, Set.compl_iInter]
  exact AnalyticSet.iUnion fun i ↦ coanalyticSet_iff.mp (hC i)

/-- The binary intersection of two coanalytic subsets of any topological space $X$ is coanalytic. -/
theorem CoanalyticSet.inter {C₁ C₂ : Set X} (h₁ : CoanalyticSet C₁) (h₂ : CoanalyticSet C₂) :
    CoanalyticSet (C₁ ∩ C₂) := by
  rw [coanalyticSet_iff, Set.compl_inter]
  exact (coanalyticSet_iff.mp h₁).union (coanalyticSet_iff.mp h₂)

/-- In a Hausdorff space $X$, a nonempty countable union of coanalytic subsets is coanalytic. -/
theorem CoanalyticSet.iUnion [Nonempty ι] [Countable ι] [T2Space X] {C : ι → Set X}
    (hC : ∀ i, CoanalyticSet (C i)) : CoanalyticSet (⋃ i, C i) := by
  rw [coanalyticSet_iff, Set.compl_iUnion]
  exact AnalyticSet.iInter fun i ↦ coanalyticSet_iff.mp (hC i)

/-- In a Hausdorff space $X$, the binary union of two coanalytic subsets is coanalytic. -/
theorem CoanalyticSet.union [T2Space X] {C₁ C₂ : Set X}
    (h₁ : CoanalyticSet C₁) (h₂ : CoanalyticSet C₂) : CoanalyticSet (C₁ ∪ C₂) := by
  rw [coanalyticSet_iff, Set.compl_union]
  exact (coanalyticSet_iff.mp h₁).inter (coanalyticSet_iff.mp h₂)

end CoanalyticSetBasic

section CoanalyticSetPolishAndBorel

/-- In any Polish space $P$, the empty set is coanalytic because its complement `Set.univ` is
analytic. -/
theorem coanalyticSet_empty {P : Type*} [TopologicalSpace P] [PolishSpace P] :
    CoanalyticSet (∅ : Set P) := by
  rw [coanalyticSet_iff, Set.compl_empty]
  exact isClosed_univ.analyticSet

/-- Continuous preimages of coanalytic subsets of a Hausdorff space $Y$ along maps from a Polish
space $P$ are coanalytic in $P$. -/
theorem CoanalyticSet.preimage {P Y : Type*} [TopologicalSpace P] [PolishSpace P]
    [TopologicalSpace Y] [T2Space Y] {f : P → Y} (hf : Continuous f) {C : Set Y}
    (hC : CoanalyticSet C) : CoanalyticSet (f ⁻¹' C) := by
  rw [coanalyticSet_iff, ← Set.preimage_compl]
  exact (coanalyticSet_iff.mp hC).preimage hf

/-- Every open subset of a Polish space is coanalytic. -/
theorem _root_.IsOpen.coanalyticSet {P : Type*} [TopologicalSpace P] [PolishSpace P]
    {U : Set P} (hU : IsOpen U) : CoanalyticSet U :=
  hU.isClosed_compl.analyticSet

/-- Every closed subset of a Polish space is coanalytic. -/
theorem _root_.IsClosed.coanalyticSet {P : Type*} [TopologicalSpace P] [PolishSpace P]
    {F : Set P} (hF : IsClosed F) : CoanalyticSet F := by
  borelize P
  exact hF.measurableSet.compl.analyticSet

/-- Every Borel-measurable subset of a Polish Borel space is coanalytic. -/
theorem _root_.MeasurableSet.coanalyticSet {P : Type*} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] {B : Set P} (hB : MeasurableSet B) : CoanalyticSet B :=
  hB.compl.analyticSet

/-- Every Borel-measurable subset of a Polish Borel space is simultaneously analytic and
coanalytic. -/
theorem _root_.MeasurableSet.analyticSet_and_coanalyticSet {P : Type*} [TopologicalSpace P]
    [PolishSpace P] [MeasurableSpace P] [BorelSpace P] {B : Set P} (hB : MeasurableSet B) :
    AnalyticSet B ∧ CoanalyticSet B :=
  ⟨hB.analyticSet, hB.coanalyticSet⟩

/-- **Suslin's Borel criterion**: in any Hausdorff space $X$ with `OpensMeasurableSpace X`, every
subset $C \subseteq X$ that is both analytic and coanalytic is measurable. -/
theorem AnalyticSet.measurableSet_of_coanalyticSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X}
    (hA : AnalyticSet C) (hC : CoanalyticSet C) : MeasurableSet C :=
  hA.measurableSet_of_compl (coanalyticSet_iff.mp hC)

/-- **Suslin's theorem on Polish Borel spaces**: a subset of a Polish Borel space is measurable if
and only if it is both analytic and coanalytic. -/
theorem measurableSet_iff_analyticSet_and_coanalyticSet {P : Type*} [TopologicalSpace P]
    [PolishSpace P] [MeasurableSpace P] [BorelSpace P] {C : Set P} :
    MeasurableSet C ↔ AnalyticSet C ∧ CoanalyticSet C :=
  ⟨MeasurableSet.analyticSet_and_coanalyticSet,
    fun ⟨hA, hC⟩ ↦ hA.measurableSet_of_coanalyticSet hC⟩

end CoanalyticSetPolishAndBorel

end MeasureTheory

/-! ### Part 3: Coanalytic Topological Spaces and Hilbert Cube Characterization -/

/-- A topological space $X$ is a *coanalytic space* if there exist a Polish space $P$ and a
topological embedding $j : X \hookrightarrow P$ whose range $j(X)$ is a coanalytic subset of $P$. -/
class CoanalyticSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Existence of a topological embedding into a Polish space with coanalytic range. -/
  exists_isEmbedding_coanalyticSet :
    ∃ (P : Type u) (tP : TopologicalSpace P),
      @PolishSpace P tP ∧
        ∃ j : X → P, @Topology.IsEmbedding X P _ tP j ∧
          @MeasureTheory.CoanalyticSet P tP (Set.range j)

/-- Unpacked characterization of `CoanalyticSpace X` in terms of an ambient Polish space in the
same universe. -/
theorem coanalyticSpace_iff {X : Type u} [TopologicalSpace X] :
    CoanalyticSpace X ↔
      ∃ (P : Type u) (tP : TopologicalSpace P),
        @PolishSpace P tP ∧
          ∃ j : X → P, @Topology.IsEmbedding X P _ tP j ∧
            @MeasureTheory.CoanalyticSet P tP (Set.range j) :=
  ⟨fun h ↦ h.exists_isEmbedding_coanalyticSet, fun h ↦ ⟨h⟩⟩

private lemma compl_range_comp_eq_of_injective {X P Q : Type*} {j₀ : X → P} {k : P → Q}
    (hk : Injective k) :
    (Set.range (k ∘ j₀))ᶜ = (Set.range k)ᶜ ∪ k '' (Set.range j₀)ᶜ := by
  ext z
  by_cases hz : z ∈ Set.range k
  · rcases hz with ⟨p, rfl⟩
    simp [hk.eq_iff]
  · exact ⟨fun _ ↦ Or.inl hz, fun _ ⟨x, hx⟩ ↦ hz ⟨j₀ x, hx⟩⟩

/-- **Hilbert cube characterization of coanalytic spaces**: a topological space $X$ (in any
universe) is a coanalytic space if and only if $X$ admits a topological embedding into
`TopologicalSpace.HilbertCube` ($[0, 1]^{\mathbb{N}}$) with coanalytic range. -/
theorem coanalyticSpace_iff_exists_embedding_hilbertCube {X : Type*} [TopologicalSpace X] :
    CoanalyticSpace X ↔
      ∃ j : X → TopologicalSpace.HilbertCube,
        Topology.IsEmbedding j ∧ MeasureTheory.CoanalyticSet (Set.range j) := by
  constructor
  · rintro ⟨P, tP, hP, j₀, hj₀, hC₀⟩
    let _ : TopologicalSpace P := tP
    have : PolishSpace P := hP
    obtain ⟨k, hk⟩ := TopologicalSpace.exists_isEmbedding_hilbertCube P
    refine ⟨k ∘ j₀, hk.comp hj₀, ?_⟩
    rw [MeasureTheory.coanalyticSet_iff, compl_range_comp_eq_of_injective hk.injective]
    have : PolishSpace HilbertCube := TopologicalSpace.polishSpace_hilbertCube
    have h_pol_rk : PolishSpace (Set.range k) :=
      hk.toHomeomorph.symm.isClosedEmbedding.polishSpace
    have h_gd : IsGδ (Set.range k) := TauCeti.isGδ_iff_polishSpace.mpr h_pol_rk
    borelize HilbertCube
    exact h_gd.measurableSet.compl.analyticSet.union
      ((MeasureTheory.coanalyticSet_iff.mp hC₀).image_of_continuous hk.continuous)
  · rintro ⟨j, hj, hC⟩
    have : PolishSpace HilbertCube := TopologicalSpace.polishSpace_hilbertCube
    let e : HilbertCube ≃ₜ ULift HilbertCube := Homeomorph.ulift.symm
    have h_pol_u : PolishSpace (ULift HilbertCube) :=
      Homeomorph.ulift.isClosedEmbedding.polishSpace
    refine ⟨ULift HilbertCube, inferInstance, h_pol_u, e ∘ j, e.isEmbedding.comp hj, ?_⟩
    have h_rng : Set.range (e ∘ j) = Homeomorph.ulift ⁻¹' Set.range j := by
      ext z
      simp [e, Homeomorph.symm_apply_eq]
    rw [h_rng]
    exact MeasureTheory.CoanalyticSet.preimage Homeomorph.ulift.continuous hC

/-- Universe-polymorphic constructor for `CoanalyticSpace`: if $X$ embeds topologically into any
Polish space $P$ (possibly in a different universe) with coanalytic range, then $X$ is a coanalytic
space. -/
theorem CoanalyticSpace.of_isEmbedding {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [PolishSpace P] {j : X → P} (hj : Topology.IsEmbedding j)
    (hC : MeasureTheory.CoanalyticSet (Set.range j)) : CoanalyticSpace X := by
  obtain ⟨k, hk⟩ := TopologicalSpace.exists_isEmbedding_hilbertCube P
  refine coanalyticSpace_iff_exists_embedding_hilbertCube.mpr ⟨k ∘ j, hk.comp hj, ?_⟩
  rw [MeasureTheory.coanalyticSet_iff, compl_range_comp_eq_of_injective hk.injective]
  have : PolishSpace HilbertCube := TopologicalSpace.polishSpace_hilbertCube
  have h_pol_rk : PolishSpace (Set.range k) :=
    hk.toHomeomorph.symm.isClosedEmbedding.polishSpace
  have h_gd : IsGδ (Set.range k) := TauCeti.isGδ_iff_polishSpace.mpr h_pol_rk
  borelize HilbertCube
  exact h_gd.measurableSet.compl.analyticSet.union
    ((MeasureTheory.coanalyticSet_iff.mp hC).image_of_continuous hk.continuous)

namespace PolishSpace

/-- Every Polish space is a coanalytic space via the identity embedding. -/
instance (priority := 100) toCoanalyticSpace {P : Type*} [TopologicalSpace P]
    [PolishSpace P] : CoanalyticSpace P :=
  CoanalyticSpace.of_isEmbedding Topology.IsEmbedding.id (by simp)

end PolishSpace

namespace CoanalyticSpace

/-- Every coanalytic space has a second-countable topology. -/
instance (priority := 100) toSecondCountableTopology {X : Type*}
    [TopologicalSpace X] [CoanalyticSpace X] : SecondCountableTopology X := by
  obtain ⟨j, hj, -⟩ := coanalyticSpace_iff_exists_embedding_hilbertCube.mp ‹_›
  exact hj.secondCountableTopology

/-- Every coanalytic space is separable. -/
instance (priority := 100) toSeparableSpace {X : Type*}
    [TopologicalSpace X] [CoanalyticSpace X] : SeparableSpace X :=
  inferInstance

/-- Every coanalytic space is metrizable. -/
instance (priority := 100) toMetrizableSpace {X : Type*}
    [TopologicalSpace X] [CoanalyticSpace X] : MetrizableSpace X := by
  obtain ⟨j, hj, -⟩ := coanalyticSpace_iff_exists_embedding_hilbertCube.mp ‹_›
  exact hj.metrizableSpace

end CoanalyticSpace

/-- Any topological space homeomorphic to a coanalytic space is a coanalytic space. -/
theorem Homeomorph.coanalyticSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [CoanalyticSpace X] : CoanalyticSpace Y := by
  obtain ⟨j, hj, hC⟩ := coanalyticSpace_iff_exists_embedding_hilbertCube.mp ‹_›
  exact coanalyticSpace_iff_exists_embedding_hilbertCube.mpr
    ⟨j ∘ e.symm, hj.comp e.symm.isEmbedding, by rwa [e.symm.surjective.range_comp]⟩

/-- Two homeomorphic topological spaces are simultaneously coanalytic or non-coanalytic. -/
theorem Homeomorph.coanalyticSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : CoanalyticSpace X ↔ CoanalyticSpace Y :=
  ⟨fun _ ↦ e.coanalyticSpace, fun _ ↦ e.symm.coanalyticSpace⟩

namespace CoanalyticSpace

/-- The binary product of two coanalytic spaces is a coanalytic space. -/
instance prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CoanalyticSpace X] [CoanalyticSpace Y] : CoanalyticSpace (X × Y) := by
  obtain ⟨jX, hjX, hCX⟩ := coanalyticSpace_iff_exists_embedding_hilbertCube.mp ‹CoanalyticSpace X›
  obtain ⟨jY, hjY, hCY⟩ := coanalyticSpace_iff_exists_embedding_hilbertCube.mp ‹CoanalyticSpace Y›
  have : PolishSpace HilbertCube := TopologicalSpace.polishSpace_hilbertCube
  refine CoanalyticSpace.of_isEmbedding (hjX.prodMap hjY) ?_
  have h_rng : Set.range (Prod.map jX jY) =
      (Prod.fst ⁻¹' Set.range jX) ∩ (Prod.snd ⁻¹' Set.range jY) := by
    ext ⟨a, b⟩
    simp
  rw [h_rng]
  exact (hCX.preimage continuous_fst).inter (hCY.preimage continuous_snd)

end CoanalyticSpace

/-! ### Part 4: Coanalyticity of Compact Hyperspaces of Countable Metrizable Spaces -/

namespace TopologicalSpace

section CountableHyperspaces

/-- If $X$ is a countable topological space and $j : X \hookrightarrow Y$ is a topological embedding
into a Polish space $Y$, then the pushforward range of `Compacts.map j hj.continuous` is a
coanalytic subset of `Compacts Y`. -/
theorem Compacts.coanalyticSet_range_map_of_countable {X Y : Type*}
    [TopologicalSpace X] [Countable X] [TopologicalSpace Y] [PolishSpace Y]
    {j : X → Y} (hj : Topology.IsEmbedding j) :
    MeasureTheory.CoanalyticSet (Set.range (Compacts.map j hj.continuous)) := by
  rw [MeasureTheory.coanalyticSet_iff, Compacts.range_map_eq_vietorisUpper hj.isInducing,
    Compacts.compl_vietorisUpper]
  have h_proj : Compacts.vietorisLower (Set.range j)ᶜ =
      Prod.fst '' (Compacts.incidenceSet Y ∩ (Set.univ ×ˢ (Set.range j)ᶜ)) := by
    ext K
    simp only [Compacts.mem_vietorisLower_iff, Set.Nonempty, Set.mem_inter_iff,
      Set.mem_compl_iff, SetLike.mem_coe, Set.mem_image, Prod.exists,
      Compacts.mem_incidenceSet_iff, Set.mem_prod, Set.mem_univ, true_and, exists_and_right,
      exists_eq_right]
  rw [h_proj]
  borelize Y (Compacts Y)
  have hm_inc : MeasurableSet (Compacts.incidenceSet Y) :=
    Compacts.isClosed_incidenceSet.measurableSet
  have hm_compl : MeasurableSet (Set.univ ×ˢ (Set.range j)ᶜ : Set (Compacts Y × Y)) :=
    MeasurableSet.univ.prod (Set.countable_range j).measurableSet.compl
  exact (hm_inc.inter hm_compl).analyticSet.image_of_continuous continuous_fst

/-- If $X$ is a countable topological space and $j : X \hookrightarrow Y$ is a topological embedding
into a Polish space $Y$, then the pushforward range of `NonemptyCompacts.map j hj.continuous` is a
coanalytic subset of `NonemptyCompacts Y`. -/
theorem NonemptyCompacts.coanalyticSet_range_map_of_countable {X Y : Type*}
    [TopologicalSpace X] [Countable X] [TopologicalSpace Y] [PolishSpace Y]
    {j : X → Y} (hj : Topology.IsEmbedding j) :
    MeasureTheory.CoanalyticSet (Set.range (NonemptyCompacts.map j hj.continuous)) := by
  have h_eq : Set.range (NonemptyCompacts.map j hj.continuous) =
      NonemptyCompacts.toCompacts ⁻¹' Set.range (Compacts.map j hj.continuous) := by
    rw [NonemptyCompacts.range_map_eq_vietorisUpper hj.isInducing,
      Compacts.range_map_eq_vietorisUpper hj.isInducing,
      NonemptyCompacts.preimage_toCompacts_vietorisUpper]
  rw [h_eq]
  exact MeasureTheory.CoanalyticSet.preimage NonemptyCompacts.continuous_toCompacts
    (Compacts.coanalyticSet_range_map_of_countable hj)

/-- For every countable metrizable space $X$, the Vietoris compact hyperspace `Compacts X` is a
coanalytic space. -/
theorem Compacts.coanalyticSpace_of_countable_metrizable {X : Type*}
    [TopologicalSpace X] [Countable X] [MetrizableSpace X] :
    CoanalyticSpace (Compacts X) := by
  obtain ⟨j, hj⟩ := exists_isEmbedding_hilbertCube X
  have : PolishSpace HilbertCube := TopologicalSpace.polishSpace_hilbertCube
  exact CoanalyticSpace.of_isEmbedding hj.compacts_map
    (Compacts.coanalyticSet_range_map_of_countable hj)

/-- For every countable metrizable space $X$, the Vietoris nonempty compact hyperspace
`NonemptyCompacts X` is a coanalytic space. -/
theorem NonemptyCompacts.coanalyticSpace_of_countable_metrizable {X : Type*}
    [TopologicalSpace X] [Countable X] [MetrizableSpace X] :
    CoanalyticSpace (NonemptyCompacts X) := by
  obtain ⟨j, hj⟩ := exists_isEmbedding_hilbertCube X
  have : PolishSpace HilbertCube := TopologicalSpace.polishSpace_hilbertCube
  exact CoanalyticSpace.of_isEmbedding hj.nonemptyCompacts_map
    (NonemptyCompacts.coanalyticSet_range_map_of_countable hj)

namespace Compacts

/-- The Vietoris compact hyperspace `Compacts ℚ` of the rational numbers is a coanalytic space. -/
instance instCoanalyticSpaceRat : CoanalyticSpace (Compacts ℚ) :=
  Compacts.coanalyticSpace_of_countable_metrizable

end Compacts

/-- Explicit theorem form of `Compacts.instCoanalyticSpaceRat`: `Compacts ℚ` is a coanalytic
space. -/
theorem Compacts.coanalyticSpace_rat : CoanalyticSpace (Compacts ℚ) :=
  inferInstance

namespace NonemptyCompacts

/-- The Vietoris nonempty compact hyperspace `NonemptyCompacts ℚ` of the rational numbers is a
coanalytic space. -/
instance instCoanalyticSpaceRat : CoanalyticSpace (NonemptyCompacts ℚ) :=
  NonemptyCompacts.coanalyticSpace_of_countable_metrizable

end NonemptyCompacts

/-- Explicit theorem form of `NonemptyCompacts.instCoanalyticSpaceRat`: `NonemptyCompacts ℚ` is a
coanalytic space. -/
theorem NonemptyCompacts.coanalyticSpace_rat : CoanalyticSpace (NonemptyCompacts ℚ) :=
  inferInstance

/-- The product space $\mathcal{K}(\mathbb{Q}) \times [0, 1]^{\mathbb{N}}$ (`Compacts ℚ ×
HilbertCube`) is a coanalytic space. -/
theorem coanalyticSpace_compacts_rat_prod_hilbertCube :
    CoanalyticSpace (Compacts ℚ × HilbertCube) :=
  have : PolishSpace HilbertCube := polishSpace_hilbertCube
  inferInstance

end CountableHyperspaces

end TopologicalSpace

/-! ### Part 5: Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section PolishAndCoanalyticWitnesses

/-- Positive non-vacuity witness on $\mathbb{Q}$: the punctured rational line
$\mathbb{Q} \setminus \{0\}$ is a proper nonempty coanalytic subset of the nontrivial space
$\mathbb{Q}$. -/
theorem MeasureTheory.exists_nontrivial_coanalyticSet :
    ∃ (X : Type) (tX : TopologicalSpace X),
      Nontrivial X ∧ ∃ C : Set X, C.Nonempty ∧ Cᶜ.Nonempty ∧ @MeasureTheory.CoanalyticSet X tX C :=
  ⟨ℚ, inferInstance, inferInstance, {(0 : ℚ)}ᶜ, ⟨1, by simp⟩,
    ⟨0, by simp⟩, by
      rw [MeasureTheory.coanalyticSet_compl_iff]
      have h_rng : Set.range (fun _ : ℕ → ℕ ↦ (0 : ℚ)) = {(0 : ℚ)} :=
        Set.range_const
      rw [← h_rng]
      exact MeasureTheory.analyticSet_range_of_polishSpace continuous_const⟩

/-- On $\mathcal{P}(\mathcal{P}(\mathbb{N}))$ equipped with the discrete topology $\bot$, the empty
subset $\emptyset$ is not coanalytic because its complement `Set.univ` has cardinality
$2^{\mathfrak{c}} > \mathfrak{c}$ and therefore is not analytic. -/
theorem MeasureTheory.not_coanalyticSet_empty_discrete_set_set_nat :
    ¬ @MeasureTheory.CoanalyticSet (Set (Set ℕ)) ⊥ ∅ := by
  let _ : TopologicalSpace (Set (Set ℕ)) := ⊥
  change ¬ MeasureTheory.CoanalyticSet (∅ : Set (Set (Set ℕ)))
  rw [MeasureTheory.coanalyticSet_iff, Set.compl_empty]
  intro hA
  have hle := hA.mk_le_continuum
  rw [Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat,
    Cardinal.two_power_aleph0] at hle
  exact not_lt_of_ge hle (Cardinal.cantor 𝔠)

/-- Negative non-tautology witness for `MeasureTheory.CoanalyticSet` on a nontrivial carrier. -/
theorem MeasureTheory.exists_nontrivial_not_coanalyticSet :
    ∃ (X : Type) (tX : TopologicalSpace X),
      Nontrivial X ∧ ∃ C : Set X, ¬ @MeasureTheory.CoanalyticSet X tX C :=
  ⟨Set (Set ℕ), ⊥, ⟨∅, Set.univ, Set.empty_ne_univ⟩, ∅,
    MeasureTheory.not_coanalyticSet_empty_discrete_set_set_nat⟩

/-- Positive non-vacuity witness for `CoanalyticSpace`: `Compacts ℚ` is a nontrivial coanalytic
space. -/
theorem TopologicalSpace.exists_nontrivial_coanalyticSpace :
    ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ @CoanalyticSpace X tX :=
  ⟨Compacts ℚ, inferInstance,
    ⟨⊥, {0}, fun h ↦ by
      have hcoe := congrArg (SetLike.coe : Compacts ℚ → Set ℚ) h
      simp only [Compacts.coe_bot, Compacts.coe_singleton] at hcoe
      exact (Set.singleton_nonempty (0 : ℚ)).ne_empty hcoe.symm⟩,
    inferInstance⟩

/-- Negative non-tautology witness for `CoanalyticSpace`: the nontrivial indiscrete space
`(Bool, ⊤)` is not a coanalytic space because every coanalytic space is metrizable (hence
Hausdorff). -/
theorem not_coanalyticSpace_bool_top : ¬ @CoanalyticSpace Bool ⊤ := by
  intro hC
  let _ : TopologicalSpace Bool := ⊤
  have : CoanalyticSpace Bool := hC
  have hT2 : T2Space Bool := inferInstance
  obtain ⟨U, V, hU, -, htU, hfV, hdisj⟩ := t2_separation (by decide : true ≠ false)
  have hU_top : IsOpen[⊤] U := hU
  rw [TopologicalSpace.isOpen_top_iff] at hU_top
  rcases hU_top with rfl | rfl
  · exact htU
  · exact Set.disjoint_left.mp hdisj (Set.mem_univ false) hfV

/-- Negative non-tautology witness for `CoanalyticSpace` on a nontrivial carrier. -/
theorem exists_nontrivial_not_coanalyticSpace :
    ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ ¬ @CoanalyticSpace X tX :=
  ⟨Bool, ⊤, inferInstance, not_coanalyticSpace_bool_top⟩

end PolishAndCoanalyticWitnesses

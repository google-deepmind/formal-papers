module

public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.WithTopology

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# F-Open and C-Open Sets, Associated Operators, and Covering Properties

This module develops $F$-open, $F$-closed, $C$-open, and $C$-closed subsets of an arbitrary
topological space $X$, together with the associated $C$-operators, $F$- and $C$-maps,
$C$-homeomorphisms, $F$- and $C$-covering classes, and separation witnesses.

## Main declarations

- `IsFOpen`, `IsFClosed`, `IsCOpen`, `IsCClosed`: frontier-bounded open and closed subsets,
  complement duality, inclusion hierarchy, finite lattice closure, and `Homeomorph` invariance.
- `cInterior`, `cClosure`, `cDerivedSet`, `cBorder`, `cFrontier`, `cExterior`: $C$-operators and
  their Kuratowski/duality calculus.
- `FContinuous`, `CContinuous`, `IsFOpenMap`, `IsCOpenMap`, `IsFClosedMap`, `IsCClosedMap`,
  `CHomeomorph`: maps and equivalences preserving $F$- and $C$-structure.
- `FCompactSpace`, `CCompactSpace`, `FLindelofSpace`, `CLindelofSpace`,
  `FCountablyCompactSpace`, `CCountablyCompactSpace`, `IsCCompact`: covering classes, hierarchy,
  and preservation under surjective $C$- and $F$-maps.
- `isFOpen_Ioo_zero_one_real`, `isCOpen_compl_range_intCast_real`,
  `not_isFOpen_compl_range_intCast_real`, `fortissimoSumTopology`,
  `cBorder_range_inl_fortissimoSum`, `not_isCOpen_range_inl_fortissimoSum`: witnesses.

## References

* M. H. Alqahtani, *C-open Sets on Topological Spaces*, arXiv:2305.03166 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set Filter Topology

section FCOpenClosed

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $U \subseteq X$ is **$F$-open** if $U$ is open and $\overline{U} \setminus U$ is
finite. -/
def IsFOpen (U : Set X) : Prop := IsOpen U ∧ (closure U \ U).Finite

/-- Explicit equational unfolding of `TopologicalSpace.IsFOpen`. -/
lemma isFOpen_def (U : Set X) : IsFOpen U = (IsOpen U ∧ (closure U \ U).Finite) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsFOpen`. -/
@[simp, grind =]
lemma isFOpen_iff {U : Set X} : IsFOpen U ↔ IsOpen U ∧ (closure U \ U).Finite := Iff.rfl

/-- A subset $F \subseteq X$ is **$F$-closed** if $F$ is closed and $F \setminus \mathrm{int}(F)$
is finite. -/
def IsFClosed (F : Set X) : Prop := IsClosed F ∧ (F \ interior F).Finite

/-- Explicit equational unfolding of `TopologicalSpace.IsFClosed`. -/
lemma isFClosed_def (F : Set X) : IsFClosed F = (IsClosed F ∧ (F \ interior F).Finite) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsFClosed`. -/
@[simp, grind =]
lemma isFClosed_iff {F : Set X} : IsFClosed F ↔ IsClosed F ∧ (F \ interior F).Finite := Iff.rfl

/-- A subset $U \subseteq X$ is **$C$-open** if $U$ is open and $\overline{U} \setminus U$ is
countable. -/
def IsCOpen (U : Set X) : Prop := IsOpen U ∧ (closure U \ U).Countable

/-- Explicit equational unfolding of `TopologicalSpace.IsCOpen`. -/
lemma isCOpen_def (U : Set X) : IsCOpen U = (IsOpen U ∧ (closure U \ U).Countable) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsCOpen`. -/
@[simp, grind =]
lemma isCOpen_iff {U : Set X} : IsCOpen U ↔ IsOpen U ∧ (closure U \ U).Countable := Iff.rfl

/-- A subset $F \subseteq X$ is **$C$-closed** if $F$ is closed and $F \setminus \mathrm{int}(F)$
is countable. -/
def IsCClosed (F : Set X) : Prop := IsClosed F ∧ (F \ interior F).Countable

/-- Explicit equational unfolding of `TopologicalSpace.IsCClosed`. -/
lemma isCClosed_def (F : Set X) : IsCClosed F = (IsClosed F ∧ (F \ interior F).Countable) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsCClosed`. -/
@[simp, grind =]
lemma isCClosed_iff {F : Set X} : IsCClosed F ↔ IsClosed F ∧ (F \ interior F).Countable := Iff.rfl

/-- A subset $U \subseteq X$ is $F$-open if and only if $U$ is open and `frontier U` is finite. -/
theorem isFOpen_iff_frontier {U : Set X} : IsFOpen U ↔ IsOpen U ∧ (frontier U).Finite :=
  ⟨fun h ↦ ⟨h.1, h.1.frontier_eq ▸ h.2⟩, fun h ↦ ⟨h.1, h.1.frontier_eq ▸ h.2⟩⟩

/-- $U \subseteq X$ is $C$-open iff $U$ is open and `frontier U` is countable. -/
theorem isCOpen_iff_frontier {U : Set X} : IsCOpen U ↔ IsOpen U ∧ (frontier U).Countable :=
  ⟨fun h ↦ ⟨h.1, h.1.frontier_eq ▸ h.2⟩, fun h ↦ ⟨h.1, h.1.frontier_eq ▸ h.2⟩⟩

/-- $F \subseteq X$ is $F$-closed iff $F$ is closed and `frontier F` is finite. -/
theorem isFClosed_iff_frontier {F : Set X} : IsFClosed F ↔ IsClosed F ∧ (frontier F).Finite :=
  ⟨fun h ↦ ⟨h.1, h.1.frontier_eq ▸ h.2⟩, fun h ↦ ⟨h.1, h.1.frontier_eq ▸ h.2⟩⟩

/-- $F \subseteq X$ is $C$-closed iff $F$ is closed and `frontier F` is countable. -/
theorem isCClosed_iff_frontier {F : Set X} : IsCClosed F ↔ IsClosed F ∧ (frontier F).Countable :=
  ⟨fun h ↦ ⟨h.1, h.1.frontier_eq ▸ h.2⟩, fun h ↦ ⟨h.1, h.1.frontier_eq ▸ h.2⟩⟩

/-- Complement duality: $F^c$ is $F$-open if and only if $F$ is $F$-closed. -/
theorem isFOpen_compl_iff_isFClosed {F : Set X} : IsFOpen Fᶜ ↔ IsFClosed F := by
  rw [isFOpen_iff_frontier, isFClosed_iff_frontier, isOpen_compl_iff, frontier_compl]

/-- Complement duality: $U^c$ is $F$-closed if and only if $U$ is $F$-open. -/
theorem isFClosed_compl_iff_isFOpen {U : Set X} : IsFClosed Uᶜ ↔ IsFOpen U := by
  rw [← isFOpen_compl_iff_isFClosed, compl_compl]

/-- Complement duality: $F^c$ is $C$-open if and only if $F$ is $C$-closed. -/
theorem isCOpen_compl_iff_isCClosed {F : Set X} : IsCOpen Fᶜ ↔ IsCClosed F := by
  rw [isCOpen_iff_frontier, isCClosed_iff_frontier, isOpen_compl_iff, frontier_compl]

/-- Complement duality: $U^c$ is $C$-closed if and only if $U$ is $C$-open. -/
theorem isCClosed_compl_iff_isCOpen {U : Set X} : IsCClosed Uᶜ ↔ IsCOpen U := by
  rw [← isCOpen_compl_iff_isCClosed, compl_compl]

/-- Every $F$-open subset of a topological space is $C$-open. -/
theorem IsFOpen.isCOpen {U : Set X} (hU : IsFOpen U) : IsCOpen U := ⟨hU.1, hU.2.countable⟩

/-- Every $F$-closed subset of a topological space is $C$-closed. -/
theorem IsFClosed.isCClosed {F : Set X} (hF : IsFClosed F) : IsCClosed F := ⟨hF.1, hF.2.countable⟩

/-- Every $C$-open subset of a topological space is open. -/
theorem IsCOpen.isOpen {U : Set X} (hU : IsCOpen U) : IsOpen U := hU.1

/-- Every $F$-open subset of a topological space is open. -/
theorem IsFOpen.isOpen {U : Set X} (hU : IsFOpen U) : IsOpen U := hU.1

/-- Every $C$-closed subset of a topological space is closed. -/
theorem IsCClosed.isClosed {F : Set X} (hF : IsCClosed F) : IsClosed F := hF.1

/-- Every $F$-closed subset of a topological space is closed. -/
theorem IsFClosed.isClosed {F : Set X} (hF : IsFClosed F) : IsClosed F := hF.1

/-- Every clopen subset of a topological space is $F$-open. -/
theorem _root_.IsClopen.isFOpen {U : Set X} (hU : IsClopen U) : IsFOpen U :=
  ⟨hU.isOpen, by rw [hU.isClosed.closure_eq, sdiff_self]; exact finite_empty⟩

/-- Every clopen subset of a topological space is $F$-closed. -/
theorem _root_.IsClopen.isFClosed {F : Set X} (hF : IsClopen F) : IsFClosed F :=
  isFOpen_compl_iff_isFClosed.mp hF.compl.isFOpen

/-- Every clopen subset of a topological space is $C$-open. -/
theorem _root_.IsClopen.isCOpen {U : Set X} (hU : IsClopen U) : IsCOpen U := hU.isFOpen.isCOpen

/-- Every clopen subset of a topological space is $C$-closed. -/
theorem _root_.IsClopen.isCClosed {F : Set X} (hF : IsClopen F) : IsCClosed F :=
  hF.isFClosed.isCClosed

/-- Every finite closed subset of a topological space is $F$-closed. -/
theorem _root_.Set.Finite.isFClosed {F : Set X} (hFf : F.Finite) (hF : IsClosed F) : IsFClosed F :=
  ⟨hF, hFf.subset sdiff_subset⟩

/-- Every countable closed subset of a topological space is $C$-closed. -/
theorem _root_.Set.Countable.isCClosed {F : Set X} (hFc : F.Countable) (hF : IsClosed F) :
    IsCClosed F := ⟨hF, hFc.mono sdiff_subset⟩

/-- The empty set is $F$-open. -/
theorem isFOpen_empty : IsFOpen (∅ : Set X) := isClopen_empty.isFOpen

/-- The whole space `Set.univ` is $F$-open. -/
theorem isFOpen_univ : IsFOpen (Set.univ : Set X) := isClopen_univ.isFOpen

/-- The empty set is $C$-open. -/
theorem isCOpen_empty : IsCOpen (∅ : Set X) := isFOpen_empty.isCOpen

/-- The whole space `Set.univ` is $C$-open. -/
theorem isCOpen_univ : IsCOpen (Set.univ : Set X) := isFOpen_univ.isCOpen

/-- The empty set is $F$-closed. -/
theorem isFClosed_empty : IsFClosed (∅ : Set X) := isClopen_empty.isFClosed

/-- The whole space `Set.univ` is $F$-closed. -/
theorem isFClosed_univ : IsFClosed (Set.univ : Set X) := isClopen_univ.isFClosed

/-- The empty set is $C$-closed. -/
theorem isCClosed_empty : IsCClosed (∅ : Set X) := isFClosed_empty.isCClosed

/-- The whole space `Set.univ` is $C$-closed. -/
theorem isCClosed_univ : IsCClosed (Set.univ : Set X) := isFClosed_univ.isCClosed

/-- In a discrete topological space, every subset is $F$-open. -/
theorem isFOpen_of_discreteTopology [DiscreteTopology X] (U : Set X) : IsFOpen U :=
  (isClopen_discrete U).isFOpen

/-- In a discrete topological space, every subset is $C$-open. -/
theorem isCOpen_of_discreteTopology [DiscreteTopology X] (U : Set X) : IsCOpen U :=
  (isClopen_discrete U).isCOpen

/-- In a discrete topological space, every subset is $F$-closed. -/
theorem isFClosed_of_discreteTopology [DiscreteTopology X] (F : Set X) : IsFClosed F :=
  (isClopen_discrete F).isFClosed

/-- In a discrete topological space, every subset is $C$-closed. -/
theorem isCClosed_of_discreteTopology [DiscreteTopology X] (F : Set X) : IsCClosed F :=
  (isClopen_discrete F).isCClosed

/-- In a countable topological space, every open set is $C$-open. -/
theorem isCOpen_of_countable [Countable X] {U : Set X} (hU : IsOpen U) : IsCOpen U :=
  ⟨hU, to_countable _⟩

/-- In a countable topological space, every closed set is $C$-closed. -/
theorem isCClosed_of_countable [Countable X] {F : Set X} (hF : IsClosed F) : IsCClosed F :=
  ⟨hF, to_countable _⟩

/-- The union of two $F$-open sets is $F$-open. -/
theorem IsFOpen.union {U V : Set X} (hU : IsFOpen U) (hV : IsFOpen V) : IsFOpen (U ∪ V) := by
  rw [isFOpen_iff_frontier] at hU hV ⊢
  refine ⟨hU.1.union hV.1, (hU.2.union hV.2).subset ?_⟩
  exact (frontier_union_subset U V).trans (union_subset_union inter_subset_left inter_subset_right)

/-- A finite union of $F$-open sets indexed by a `Finset` is $F$-open. -/
theorem isFOpen_biUnion_finset {ι : Type*} (s : Finset ι) {U : ι → Set X}
    (hU : ∀ i ∈ s, IsFOpen (U i)) : IsFOpen (⋃ i ∈ s, U i) := by
  rw [isFOpen_iff_frontier]; refine ⟨isOpen_biUnion fun i hi ↦ (hU i hi).isOpen, ?_⟩
  exact (s.finite_toSet.biUnion fun i hi ↦ (isFOpen_iff_frontier.mp (hU i hi)).2).subset
    (s.frontier_biUnion_subset U)

/-- The intersection of two $F$-open sets is $F$-open. -/
theorem IsFOpen.inter {U V : Set X} (hU : IsFOpen U) (hV : IsFOpen V) : IsFOpen (U ∩ V) := by
  rw [isFOpen_iff_frontier] at hU hV ⊢
  refine ⟨hU.1.inter hV.1, (hU.2.union hV.2).subset ?_⟩
  exact (frontier_inter_subset U V).trans (union_subset_union inter_subset_left inter_subset_right)

/-- A finite intersection of $F$-open sets indexed by a `Finset` is $F$-open. -/
theorem isFOpen_biInter_finset {ι : Type*} (s : Finset ι) {U : ι → Set X}
    (hU : ∀ i ∈ s, IsFOpen (U i)) : IsFOpen (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, isFOpen_univ]
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hU a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

/-- The intersection of two $F$-closed sets is $F$-closed. -/
theorem IsFClosed.inter {F G : Set X} (hF : IsFClosed F) (hG : IsFClosed G) :
    IsFClosed (F ∩ G) := by
  rw [← isFOpen_compl_iff_isFClosed, compl_inter]
  exact (isFOpen_compl_iff_isFClosed.mpr hF).union (isFOpen_compl_iff_isFClosed.mpr hG)

/-- A finite intersection of $F$-closed sets indexed by a `Finset` is $F$-closed. -/
theorem isFClosed_biInter_finset {ι : Type*} (s : Finset ι) {F : ι → Set X}
    (hF : ∀ i ∈ s, IsFClosed (F i)) : IsFClosed (⋂ i ∈ s, F i) := by
  rw [← isFOpen_compl_iff_isFClosed, compl_iInter₂]
  exact isFOpen_biUnion_finset s fun i hi ↦ isFOpen_compl_iff_isFClosed.mpr (hF i hi)

/-- The union of two $F$-closed sets is $F$-closed. -/
theorem IsFClosed.union {F G : Set X} (hF : IsFClosed F) (hG : IsFClosed G) :
    IsFClosed (F ∪ G) := by
  rw [← isFOpen_compl_iff_isFClosed, compl_union]
  exact (isFOpen_compl_iff_isFClosed.mpr hF).inter (isFOpen_compl_iff_isFClosed.mpr hG)

/-- A finite union of $F$-closed sets indexed by a `Finset` is $F$-closed. -/
theorem isFClosed_biUnion_finset {ι : Type*} (s : Finset ι) {F : ι → Set X}
    (hF : ∀ i ∈ s, IsFClosed (F i)) : IsFClosed (⋃ i ∈ s, F i) := by
  rw [← isFOpen_compl_iff_isFClosed, compl_iUnion₂]
  exact isFOpen_biInter_finset s fun i hi ↦ isFOpen_compl_iff_isFClosed.mpr (hF i hi)

/-- The union of two $C$-open sets is $C$-open. -/
theorem IsCOpen.union {U V : Set X} (hU : IsCOpen U) (hV : IsCOpen V) : IsCOpen (U ∪ V) := by
  rw [isCOpen_iff_frontier] at hU hV ⊢
  refine ⟨hU.1.union hV.1, (hU.2.union hV.2).mono ?_⟩
  exact (frontier_union_subset U V).trans (union_subset_union inter_subset_left inter_subset_right)

/-- A finite union of $C$-open sets indexed by a `Finset` is $C$-open. -/
theorem isCOpen_biUnion_finset {ι : Type*} (s : Finset ι) {U : ι → Set X}
    (hU : ∀ i ∈ s, IsCOpen (U i)) : IsCOpen (⋃ i ∈ s, U i) := by
  rw [isCOpen_iff_frontier]; refine ⟨isOpen_biUnion fun i hi ↦ (hU i hi).isOpen, ?_⟩
  exact (s.countable_toSet.biUnion fun i hi ↦ (isCOpen_iff_frontier.mp (hU i hi)).2).mono
    (s.frontier_biUnion_subset U)

/-- The intersection of two $C$-open sets is $C$-open. -/
theorem IsCOpen.inter {U V : Set X} (hU : IsCOpen U) (hV : IsCOpen V) : IsCOpen (U ∩ V) := by
  rw [isCOpen_iff_frontier] at hU hV ⊢
  refine ⟨hU.1.inter hV.1, (hU.2.union hV.2).mono ?_⟩
  exact (frontier_inter_subset U V).trans (union_subset_union inter_subset_left inter_subset_right)

/-- A finite intersection of $C$-open sets indexed by a `Finset` is $C$-open. -/
theorem isCOpen_biInter_finset {ι : Type*} (s : Finset ι) {U : ι → Set X}
    (hU : ∀ i ∈ s, IsCOpen (U i)) : IsCOpen (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, isCOpen_univ]
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hU a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

/-- The intersection of two $C$-closed sets is $C$-closed. -/
theorem IsCClosed.inter {F G : Set X} (hF : IsCClosed F) (hG : IsCClosed G) :
    IsCClosed (F ∩ G) := by
  rw [← isCOpen_compl_iff_isCClosed, compl_inter]
  exact (isCOpen_compl_iff_isCClosed.mpr hF).union (isCOpen_compl_iff_isCClosed.mpr hG)

/-- A finite intersection of $C$-closed sets indexed by a `Finset` is $C$-closed. -/
theorem isCClosed_biInter_finset {ι : Type*} (s : Finset ι) {F : ι → Set X}
    (hF : ∀ i ∈ s, IsCClosed (F i)) : IsCClosed (⋂ i ∈ s, F i) := by
  rw [← isCOpen_compl_iff_isCClosed, compl_iInter₂]
  exact isCOpen_biUnion_finset s fun i hi ↦ isCOpen_compl_iff_isCClosed.mpr (hF i hi)

/-- The union of two $C$-closed sets is $C$-closed. -/
theorem IsCClosed.union {F G : Set X} (hF : IsCClosed F) (hG : IsCClosed G) :
    IsCClosed (F ∪ G) := by
  rw [← isCOpen_compl_iff_isCClosed, compl_union]
  exact (isCOpen_compl_iff_isCClosed.mpr hF).inter (isCOpen_compl_iff_isCClosed.mpr hG)

/-- A finite union of $C$-closed sets indexed by a `Finset` is $C$-closed. -/
theorem isCClosed_biUnion_finset {ι : Type*} (s : Finset ι) {F : ι → Set X}
    (hF : ∀ i ∈ s, IsCClosed (F i)) : IsCClosed (⋃ i ∈ s, F i) := by
  rw [← isCOpen_compl_iff_isCClosed, compl_iUnion₂]
  exact isCOpen_biInter_finset s fun i hi ↦ isCOpen_compl_iff_isCClosed.mpr (hF i hi)

/-- Homeomorphisms preserve and reflect $C$-open subsets under preimage. -/
theorem _root_.Homeomorph.isCOpen_preimage (e : X ≃ₜ Y) {U : Set Y} :
    IsCOpen (e ⁻¹' U) ↔ IsCOpen U := by
  rw [isCOpen_iff_frontier, isCOpen_iff_frontier, e.isOpen_preimage, ← e.preimage_frontier]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.preimage e.injective⟩
  simpa only [Set.image_preimage_eq _ e.surjective] using h.image e

/-- Homeomorphisms preserve and reflect $C$-open subsets under direct image. -/
theorem _root_.Homeomorph.isCOpen_image (e : X ≃ₜ Y) {U : Set X} :
    IsCOpen (e '' U) ↔ IsCOpen U := by rw [e.image_eq_preimage_symm, e.symm.isCOpen_preimage]

/-- Homeomorphisms preserve and reflect $F$-open subsets under preimage. -/
theorem _root_.Homeomorph.isFOpen_preimage (e : X ≃ₜ Y) {U : Set Y} :
    IsFOpen (e ⁻¹' U) ↔ IsFOpen U := by
  rw [isFOpen_iff_frontier, isFOpen_iff_frontier, e.isOpen_preimage, ← e.preimage_frontier]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.preimage e.injective.injOn⟩
  simpa only [Set.image_preimage_eq _ e.surjective] using h.image e

/-- Homeomorphisms preserve and reflect $F$-open subsets under direct image. -/
theorem _root_.Homeomorph.isFOpen_image (e : X ≃ₜ Y) {U : Set X} :
    IsFOpen (e '' U) ↔ IsFOpen U := by rw [e.image_eq_preimage_symm, e.symm.isFOpen_preimage]

/-- Homeomorphisms preserve and reflect $C$-closed subsets under preimage. -/
theorem _root_.Homeomorph.isCClosed_preimage (e : X ≃ₜ Y) {F : Set Y} :
    IsCClosed (e ⁻¹' F) ↔ IsCClosed F := by
  rw [← isCOpen_compl_iff_isCClosed, ← preimage_compl, e.isCOpen_preimage,
    isCOpen_compl_iff_isCClosed]

/-- Homeomorphisms preserve and reflect $C$-closed subsets under direct image. -/
theorem _root_.Homeomorph.isCClosed_image (e : X ≃ₜ Y) {F : Set X} :
    IsCClosed (e '' F) ↔ IsCClosed F := by rw [e.image_eq_preimage_symm, e.symm.isCClosed_preimage]

/-- Homeomorphisms preserve and reflect $F$-closed subsets under preimage. -/
theorem _root_.Homeomorph.isFClosed_preimage (e : X ≃ₜ Y) {F : Set Y} :
    IsFClosed (e ⁻¹' F) ↔ IsFClosed F := by
  rw [← isFOpen_compl_iff_isFClosed, ← preimage_compl, e.isFOpen_preimage,
    isFOpen_compl_iff_isFClosed]

/-- Homeomorphisms preserve and reflect $F$-closed subsets under direct image. -/
theorem _root_.Homeomorph.isFClosed_image (e : X ≃ₜ Y) {F : Set X} :
    IsFClosed (e '' F) ↔ IsFClosed F := by rw [e.image_eq_preimage_symm, e.symm.isFClosed_preimage]

end FCOpenClosed

section COperators

variable {X : Type*} [TopologicalSpace X]

/-- The **$C$-interior** $\mathrm{int}^C(K)$ of a subset $K \subseteq X$ is the union of all
$C$-open subsets of $X$ contained in $K$. -/
def cInterior (K : Set X) : Set X :=
  ⋃₀ {U : Set X | IsCOpen U ∧ U ⊆ K}

/-- Explicit equational unfolding of `TopologicalSpace.cInterior`. -/
lemma cInterior_def (K : Set X) :
    cInterior K = ⋃₀ {U : Set X | IsCOpen U ∧ U ⊆ K} :=
  rfl

/-- The **$C$-closure** $\mathrm{cl}^C(K)$ is the intersection of all $C$-closed supersets of
$K$. -/
def cClosure (K : Set X) : Set X := ⋂₀ {F : Set X | IsCClosed F ∧ K ⊆ F}

/-- Explicit equational unfolding of `TopologicalSpace.cClosure`. -/
lemma cClosure_def (K : Set X) : cClosure K = ⋂₀ {F : Set X | IsCClosed F ∧ K ⊆ F} := rfl

/-- The **$C$-derived set** $D^C(K)$ consists of points whose $C$-open neighborhoods meet
$K \setminus \{x\}$. -/
def cDerivedSet (K : Set X) : Set X :=
  {x : X | ∀ V : Set X, IsCOpen V → x ∈ V → ∃ y ∈ V ∩ K, y ≠ x}

/-- Explicit equational unfolding of `TopologicalSpace.cDerivedSet`. -/
lemma cDerivedSet_def (K : Set X) :
    cDerivedSet K = {x : X | ∀ V : Set X, IsCOpen V → x ∈ V → ∃ y ∈ V ∩ K, y ≠ x} := rfl

/-- The **$C$-border** $\mathrm{Bd}^C(K) = K \setminus \mathrm{int}^C(K)$ of $K \subseteq X$. -/
def cBorder (K : Set X) : Set X := K \ cInterior K

/-- Explicit equational unfolding of `TopologicalSpace.cBorder`. -/
lemma cBorder_def (K : Set X) : cBorder K = K \ cInterior K := rfl

/-- The **$C$-frontier** $\mathrm{Fr}^C(K) = \mathrm{cl}^C(K) \setminus \mathrm{int}^C(K)$ of
$K \subseteq X$. -/
def cFrontier (K : Set X) : Set X := cClosure K \ cInterior K

/-- Explicit equational unfolding of `TopologicalSpace.cFrontier`. -/
lemma cFrontier_def (K : Set X) : cFrontier K = cClosure K \ cInterior K := rfl

/-- The **$C$-exterior** $\mathrm{Ext}^C(K) = \mathrm{int}^C(K^c)$ of $K \subseteq X$. -/
def cExterior (K : Set X) : Set X := cInterior Kᶜ

/-- Explicit equational unfolding of `TopologicalSpace.cExterior`. -/
lemma cExterior_def (K : Set X) : cExterior K = cInterior Kᶜ := rfl

/-- $x \in \mathrm{int}^C(K)$ iff there exists a $C$-open set $U$ with $x \in U \subseteq K$. -/
theorem mem_cInterior_iff {x : X} {K : Set X} :
    x ∈ cInterior K ↔ ∃ U : Set X, IsCOpen U ∧ x ∈ U ∧ U ⊆ K :=
  ⟨fun ⟨U, ⟨hU, hUK⟩, hxU⟩ ↦ ⟨U, hU, hxU, hUK⟩, fun ⟨U, hU, hxU, hUK⟩ ↦ ⟨U, ⟨hU, hUK⟩, hxU⟩⟩

/-- The $C$-interior $\mathrm{int}^C(K)$ is contained in $K$. -/
theorem cInterior_subset {K : Set X} : cInterior K ⊆ K := sUnion_subset fun _ ↦ And.right

/-- The $C$-interior $\mathrm{int}^C(K)$ is contained in $\mathrm{int}(K)$. -/
theorem cInterior_subset_interior {K : Set X} : cInterior K ⊆ interior K :=
  sUnion_subset fun _ hU ↦ interior_maximal hU.2 hU.1.isOpen

/-- The $C$-interior $\mathrm{int}^C(K)$ is always open (though not necessarily $C$-open). -/
theorem isOpen_cInterior {K : Set X} : IsOpen (cInterior K) := isOpen_sUnion fun _ hU ↦ hU.1.isOpen

/-- Monotonicity of $\mathrm{int}^C$ with respect to set inclusion. -/
@[mono, gcongr] theorem cInterior_mono {A B : Set X} (h : A ⊆ B) : cInterior A ⊆ cInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- Any $C$-open subset contained in $K$ is contained in $\mathrm{int}^C(K)$. -/
theorem cInterior_maximal {U K : Set X} (hUK : U ⊆ K) (hU : IsCOpen U) : U ⊆ cInterior K :=
  subset_sUnion_of_mem ⟨hU, hUK⟩

/-- If $U \subseteq X$ is $C$-open, then $\mathrm{int}^C(U) = U$. -/
theorem IsCOpen.cInterior_eq {U : Set X} (hU : IsCOpen U) : cInterior U = U :=
  Subset.antisymm cInterior_subset (cInterior_maximal Subset.rfl hU)

/-- The $C$-interior of the empty set is empty. -/
@[simp, grind =] theorem cInterior_empty : cInterior (∅ : Set X) = ∅ := isCOpen_empty.cInterior_eq

/-- The $C$-interior of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem cInterior_univ : cInterior (Set.univ : Set X) = Set.univ := isCOpen_univ.cInterior_eq

/-- Idempotence of $C$-interior: $\mathrm{int}^C(\mathrm{int}^C(K)) = \mathrm{int}^C(K)$. -/
theorem cInterior_idem {K : Set X} : cInterior (cInterior K) = cInterior K := by
  refine Subset.antisymm cInterior_subset fun x hx ↦ ?_
  obtain ⟨U, hU, hxU, hUK⟩ := mem_cInterior_iff.mp hx
  exact mem_cInterior_iff.mpr ⟨U, hU, hxU, cInterior_maximal hUK hU⟩

/-- Binary intersection preservation: $\mathrm{int}^C(A \cap B) = \mathrm{int}^C(A) \cap
\mathrm{int}^C(B)$. -/
theorem cInterior_inter {A B : Set X} : cInterior (A ∩ B) = cInterior A ∩ cInterior B := by
  refine Subset.antisymm
    (subset_inter (cInterior_mono inter_subset_left) (cInterior_mono inter_subset_right))
    fun x ⟨hxA, hxB⟩ ↦ ?_
  obtain ⟨U, hU, hxU, hUA⟩ := mem_cInterior_iff.mp hxA
  obtain ⟨V, hV, hxV, hVB⟩ := mem_cInterior_iff.mp hxB
  exact mem_cInterior_iff.mpr ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, inter_subset_inter hUA hVB⟩

/-- Union super-inclusion: $\mathrm{int}^C(A) \cup \mathrm{int}^C(B) \subseteq
\mathrm{int}^C(A \cup B)$. -/
theorem cInterior_union_subset {A B : Set X} : cInterior A ∪ cInterior B ⊆ cInterior (A ∪ B) :=
  union_subset (cInterior_mono subset_union_left) (cInterior_mono subset_union_right)

/-- Every subset $K \subseteq X$ is contained in its $C$-closure. -/
theorem subset_cClosure {K : Set X} : K ⊆ cClosure K := subset_sInter fun _ ↦ And.right

/-- The topological closure $\overline{K}$ is contained in $\mathrm{cl}^C(K)$. -/
theorem closure_subset_cClosure {K : Set X} : closure K ⊆ cClosure K :=
  subset_sInter fun _ hF ↦ closure_minimal hF.2 hF.1.isClosed

/-- The $C$-closure $\mathrm{cl}^C(K)$ is always closed (though not necessarily $C$-closed). -/
theorem isClosed_cClosure {K : Set X} : IsClosed (cClosure K) :=
  isClosed_sInter fun _ hF ↦ hF.1.isClosed

/-- Monotonicity of $\mathrm{cl}^C$ with respect to set inclusion. -/
@[mono, gcongr] theorem cClosure_mono {A B : Set X} (h : A ⊆ B) : cClosure A ⊆ cClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- Any $C$-closed superset of $K$ contains $\mathrm{cl}^C(K)$. -/
theorem cClosure_minimal {K F : Set X} (hKF : K ⊆ F) (hF : IsCClosed F) : cClosure K ⊆ F :=
  sInter_subset_of_mem ⟨hF, hKF⟩

/-- If $F \subseteq X$ is $C$-closed, then $\mathrm{cl}^C(F) = F$. -/
theorem IsCClosed.cClosure_eq {F : Set X} (hF : IsCClosed F) : cClosure F = F :=
  Subset.antisymm (cClosure_minimal Subset.rfl hF) subset_cClosure

/-- The $C$-closure of the empty set is empty. -/
@[simp, grind =] theorem cClosure_empty : cClosure (∅ : Set X) = ∅ := isCClosed_empty.cClosure_eq

/-- The $C$-closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem cClosure_univ : cClosure (Set.univ : Set X) = Set.univ := isCClosed_univ.cClosure_eq

/-- Complement duality: $(\mathrm{int}^C(K))^c = \mathrm{cl}^C(K^c)$. -/
theorem compl_cInterior {K : Set X} : (cInterior K)ᶜ = cClosure Kᶜ := by
  rw [cInterior_def, cClosure_def, compl_sUnion]
  congr 1; ext F; constructor
  · rintro ⟨U, ⟨hU, hUK⟩, rfl⟩
    exact ⟨isCClosed_compl_iff_isCOpen.mpr hU, compl_subset_compl.mpr hUK⟩
  · rintro ⟨hF, hKF⟩
    refine ⟨Fᶜ, ⟨isCOpen_compl_iff_isCClosed.mpr hF, ?_⟩, compl_compl F⟩
    simpa only [compl_compl] using compl_subset_compl.mpr hKF

/-- Complement duality: $(\mathrm{cl}^C(K))^c = \mathrm{int}^C(K^c)$. -/
theorem compl_cClosure {K : Set X} : (cClosure K)ᶜ = cInterior Kᶜ := by
  have h := congrArg compl (compl_cInterior (K := Kᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality: $\mathrm{int}^C(K) = (\mathrm{cl}^C(K^c))^c$. -/
theorem cInterior_eq_compl_cClosure_compl {K : Set X} : cInterior K = (cClosure Kᶜ)ᶜ := by
  rw [← compl_cInterior, compl_compl]

/-- Complement duality: $\mathrm{cl}^C(K) = (\mathrm{int}^C(K^c))^c$. -/
theorem cClosure_eq_compl_cInterior_compl {K : Set X} : cClosure K = (cInterior Kᶜ)ᶜ := by
  rw [← compl_cClosure, compl_compl]

/-- $x \in \mathrm{cl}^C(K)$ iff every $C$-open set containing $x$ meets $K$. -/
theorem mem_cClosure_iff {x : X} {K : Set X} :
    x ∈ cClosure K ↔ ∀ U : Set X, IsCOpen U → x ∈ U → (U ∩ K).Nonempty := by
  rw [← not_notMem, ← mem_compl_iff, compl_cClosure, mem_cInterior_iff]; push Not
  refine forall₂_congr fun U _ ↦ forall_congr' fun _ ↦ ?_
  rw [subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

/-- Idempotence of $C$-closure: $\mathrm{cl}^C(\mathrm{cl}^C(K)) = \mathrm{cl}^C(K)$. -/
theorem cClosure_idem {K : Set X} : cClosure (cClosure K) = cClosure K := by
  rw [← compl_inj_iff, compl_cClosure, compl_cClosure, cInterior_idem]

/-- Binary union additivity: $\mathrm{cl}^C(A \cup B) = \mathrm{cl}^C(A) \cup \mathrm{cl}^C(B)$. -/
theorem cClosure_union {A B : Set X} : cClosure (A ∪ B) = cClosure A ∪ cClosure B := by
  rw [← compl_inj_iff, compl_cClosure, compl_union, compl_union, compl_cClosure, compl_cClosure,
    cInterior_inter]

/-- Pointwise membership characterization of `TopologicalSpace.cDerivedSet`. -/
lemma mem_cDerivedSet_iff {x : X} {K : Set X} :
    x ∈ cDerivedSet K ↔ ∀ V : Set X, IsCOpen V → x ∈ V → ∃ y ∈ V ∩ K, y ≠ x := Iff.rfl

/-- The topological derived set $D(K)$ is contained in $D^C(K)$. -/
theorem derivedSet_subset_cDerivedSet {K : Set X} : derivedSet K ⊆ cDerivedSet K :=
  fun _ hx V hV hxV ↦ accPt_iff_nhds.mp (mem_derivedSet.mp hx) V (hV.isOpen.mem_nhds hxV)

/-- Monotonicity of $D^C$ with respect to set inclusion. -/
@[mono, gcongr] theorem cDerivedSet_mono {A B : Set X} (h : A ⊆ B) :
    cDerivedSet A ⊆ cDerivedSet B :=
  fun _ hx V hV hxV ↦ let ⟨y, ⟨hyV, hyA⟩, hyx⟩ := hx V hV hxV; ⟨y, ⟨hyV, h hyA⟩, hyx⟩

/-- The $C$-derived set of the empty set is empty. -/
@[simp, grind =] theorem cDerivedSet_empty : cDerivedSet (∅ : Set X) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨y, ⟨_, hy⟩, _⟩ := hx Set.univ isCOpen_univ (mem_univ x); exact hy

/-- Binary union additivity: $D^C(A \cup B) = D^C(A) \cup D^C(B)$. -/
theorem cDerivedSet_union {A B : Set X} : cDerivedSet (A ∪ B) = cDerivedSet A ∪ cDerivedSet B := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (cDerivedSet_mono subset_union_left) (cDerivedSet_mono subset_union_right))
  by_contra hnot; simp only [mem_union, not_or, mem_cDerivedSet_iff] at hnot; push Not at hnot
  obtain ⟨⟨U, hU, hxU, hUA⟩, ⟨V, hV, hxV, hVB⟩⟩ := hnot
  obtain ⟨y, ⟨hyUV, hyAB⟩, hyx⟩ := hx (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩
  rcases hyAB with hyA | hyB
  · exact hyx (hUA y ⟨hyUV.1, hyA⟩)
  · exact hyx (hVB y ⟨hyUV.2, hyB⟩)

/-- Binary intersection sub-inclusion: $D^C(A \cap B) \subseteq D^C(A) \cap D^C(B)$. -/
theorem cDerivedSet_inter_subset {A B : Set X} :
    cDerivedSet (A ∩ B) ⊆ cDerivedSet A ∩ cDerivedSet B :=
  subset_inter (cDerivedSet_mono inter_subset_left) (cDerivedSet_mono inter_subset_right)

/-- Decomposition $\mathrm{cl}^C(K) = K \cup D^C(K)$. -/
theorem cClosure_eq_self_union_cDerivedSet {K : Set X} : cClosure K = K ∪ cDerivedSet K := by
  ext x; by_cases hxK : x ∈ K
  · simp [hxK, subset_cClosure hxK]
  · simp only [mem_cClosure_iff, mem_union, hxK, false_or, mem_cDerivedSet_iff]
    exact ⟨fun h V hV hxV ↦ let ⟨y, hy⟩ := h V hV hxV; ⟨y, hy, fun heq ↦ hxK (heq ▸ hy.2)⟩,
      fun h V hV hxV ↦ let ⟨y, hy, _⟩ := h V hV hxV; ⟨y, hy⟩⟩

/-- The topological border $K \setminus \mathrm{int}(K)$ is contained in $\mathrm{Bd}^C(K)$. -/
theorem border_subset_cBorder {K : Set X} : K \ interior K ⊆ cBorder K :=
  sdiff_subset_sdiff_right cInterior_subset_interior

/-- Decomposition $K = \mathrm{int}^C(K) \cup \mathrm{Bd}^C(K)$. -/
theorem cInterior_union_cBorder {K : Set X} : cInterior K ∪ cBorder K = K :=
  union_sdiff_cancel cInterior_subset

/-- Disjointness of $\mathrm{int}^C(K)$ and $\mathrm{Bd}^C(K)$. -/
theorem disjoint_cInterior_cBorder {K : Set X} : Disjoint (cInterior K) (cBorder K) :=
  disjoint_sdiff_self_right

/-- Every $C$-open set has empty $C$-border. -/
theorem IsCOpen.cBorder_eq_empty {U : Set X} (hU : IsCOpen U) : cBorder U = ∅ := by
  rw [cBorder_def, hU.cInterior_eq, sdiff_self]

/-- The $C$-border $\mathrm{Bd}^C(K)$ is empty if and only if $\mathrm{int}^C(K) = K$. -/
theorem cBorder_eq_empty_iff {K : Set X} : cBorder K = ∅ ↔ cInterior K = K := by
  rw [cBorder_def, sdiff_eq_empty]; exact ⟨fun h ↦ cInterior_subset.antisymm h, fun h ↦ h.ge⟩

/-- The $C$-interior of any $C$-border is empty. -/
theorem cInterior_cBorder {K : Set X} : cInterior (cBorder K) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hx ↦ (cInterior_subset hx).2 (cInterior_mono sdiff_subset hx)

/-- Idempotence of $C$-border: $\mathrm{Bd}^C(\mathrm{Bd}^C(K)) = \mathrm{Bd}^C(K)$. -/
theorem cBorder_cBorder {K : Set X} : cBorder (cBorder K) = cBorder K := by
  rw [cBorder_def, cInterior_cBorder, sdiff_empty]

/-- Intersection expression for $C$-border: $\mathrm{Bd}^C(K) = K \cap \mathrm{cl}^C(K^c)$. -/
theorem cBorder_eq_inter_cClosure_compl {K : Set X} : cBorder K = K ∩ cClosure Kᶜ := by
  rw [cBorder_def, sdiff_eq, compl_cInterior]

/-- The topological frontier $\mathrm{Fr}(K)$ is contained in $\mathrm{Fr}^C(K)$. -/
theorem frontier_subset_cFrontier {K : Set X} : frontier K ⊆ cFrontier K :=
  sdiff_subset_sdiff closure_subset_cClosure cInterior_subset_interior

/-- Decomposition $\mathrm{cl}^C(K) = \mathrm{int}^C(K) \cup \mathrm{Fr}^C(K)$. -/
theorem cInterior_union_cFrontier {K : Set X} : cInterior K ∪ cFrontier K = cClosure K :=
  union_sdiff_cancel (cInterior_subset.trans subset_cClosure)

/-- Disjointness of $\mathrm{int}^C(K)$ and $\mathrm{Fr}^C(K)$. -/
theorem disjoint_cInterior_cFrontier {K : Set X} : Disjoint (cInterior K) (cFrontier K) :=
  disjoint_sdiff_self_right

/-- The $C$-border is contained in the $C$-frontier. -/
theorem cBorder_subset_cFrontier {K : Set X} : cBorder K ⊆ cFrontier K := sdiff_subset_sdiff_left
  subset_cClosure

/-- Symmetric intersection form: $\mathrm{Fr}^C(K) = \mathrm{cl}^C(K) \cap \mathrm{cl}^C(K^c)$. -/
theorem cFrontier_eq_cClosure_inter_cClosure_compl {K : Set X} :
    cFrontier K = cClosure K ∩ cClosure Kᶜ := by rw [cFrontier_def, sdiff_eq, compl_cInterior]

/-- Complement invariance of the $C$-frontier: $\mathrm{Fr}^C(K^c) = \mathrm{Fr}^C(K)$. -/
theorem cFrontier_compl {K : Set X} : cFrontier Kᶜ = cFrontier K := by
  simp only [cFrontier_eq_cClosure_inter_cClosure_compl, compl_compl, inter_comm]

/-- Recovery of $C$-interior: $\mathrm{int}^C(K) = K \setminus \mathrm{Fr}^C(K)$. -/
theorem cInterior_eq_sdiff_cFrontier {K : Set X} : cInterior K = K \ cFrontier K := by
  rw [cFrontier_def, sdiff_sdiff_right, sdiff_eq_empty.mpr subset_cClosure, empty_union,
    inter_eq_self_of_subset_right cInterior_subset]

/-- Recovery of $C$-interior: $\mathrm{cl}^C(K) \setminus \mathrm{Fr}^C(K) = \mathrm{int}^C(K)$. -/
theorem cClosure_sdiff_cFrontier {K : Set X} : cClosure K \ cFrontier K = cInterior K := by
  rw [cFrontier_def, sdiff_sdiff_right_self,
    inter_eq_self_of_subset_right (cInterior_subset.trans subset_cClosure)]

/-- The $C$-exterior $\mathrm{Ext}^C(K)$ is contained in $\mathrm{int}(K^c)$. -/
theorem cExterior_subset_exterior {K : Set X} : cExterior K ⊆ interior Kᶜ :=
  cInterior_subset_interior

/-- The $C$-exterior $\mathrm{Ext}^C(K)$ is always open. -/
theorem isOpen_cExterior {K : Set X} : IsOpen (cExterior K) := isOpen_cInterior

/-- Complement formula for $C$-exterior: $\mathrm{Ext}^C(K) = (\mathrm{cl}^C(K))^c$. -/
theorem cExterior_eq_compl_cClosure {K : Set X} : cExterior K = (cClosure K)ᶜ := compl_cClosure.symm

/-- Iterated $C$-exterior:
$\mathrm{Ext}^C(\mathrm{Ext}^C(K)) = \mathrm{int}^C(\mathrm{cl}^C(K))$. -/
theorem cExterior_cExterior {K : Set X} : cExterior (cExterior K) = cInterior (cClosure K) := by
  rw [cExterior_def, cExterior_eq_compl_cClosure, compl_compl]

/-- Antimonotonicity of $\mathrm{Ext}^C$ with respect to set inclusion. -/
@[gcongr]
theorem cExterior_antimono {A B : Set X} (h : A ⊆ B) : cExterior B ⊆ cExterior A :=
  cInterior_mono (compl_subset_compl.mpr h)

/-- Complement-exterior idempotence: $\mathrm{Ext}^C((\mathrm{Ext}^C(K))^c) = \mathrm{Ext}^C(K)$. -/
theorem cExterior_compl_cExterior {K : Set X} : cExterior (cExterior K)ᶜ = cExterior K := by
  rw [cExterior_def, cExterior_def, compl_compl, cInterior_idem]

/-- Every $C$-interior lies inside $\mathrm{Ext}^C(\mathrm{Ext}^C(K))$. -/
theorem cInterior_subset_cExterior_cExterior {K : Set X} :
    cInterior K ⊆ cExterior (cExterior K) := by
  rw [cExterior_cExterior]; exact cInterior_mono subset_cClosure

/-- Binary union identity: $\mathrm{Ext}^C(A \cup B) = \mathrm{Ext}^C(A) \cap \mathrm{Ext}^C(B)$. -/
theorem cExterior_union {A B : Set X} : cExterior (A ∪ B) = cExterior A ∩ cExterior B := by
  rw [cExterior_def, compl_union, cInterior_inter, ← cExterior_def, ← cExterior_def]

/-- Binary union inclusion: $\mathrm{Ext}^C(A \cup B) \subseteq \mathrm{Ext}^C(A) \cap
\mathrm{Ext}^C(B)$. -/
theorem cExterior_union_subset {A B : Set X} : cExterior (A ∪ B) ⊆ cExterior A ∩ cExterior B :=
  cExterior_union.subset

/-- Union-to-intersection inclusion: $\mathrm{Ext}^C(A) \cup \mathrm{Ext}^C(B) \subseteq
\mathrm{Ext}^C(A \cap B)$. -/
theorem union_cExterior_subset_cExterior_inter {A B : Set X} :
    cExterior A ∪ cExterior B ⊆ cExterior (A ∩ B) := by
  rw [cExterior_def, cExterior_def, cExterior_def, compl_inter]; exact cInterior_union_subset

/-- Intersection inclusion: $\mathrm{Ext}^C(A) \cap \mathrm{Ext}^C(B) \subseteq
\mathrm{Ext}^C(A \cap B)$. -/
theorem inter_cExterior_subset_cExterior_inter {A B : Set X} :
    cExterior A ∩ cExterior B ⊆ cExterior (A ∩ B) :=
  inter_subset_left.trans (subset_union_left.trans union_cExterior_subset_cExterior_inter)

/-- Full space partition into $C$-interior, $C$-exterior, and $C$-frontier. -/
theorem cInterior_union_cExterior_union_cFrontier {K : Set X} :
    cInterior K ∪ cExterior K ∪ cFrontier K = Set.univ := by
  rw [union_right_comm, cInterior_union_cFrontier, cExterior_eq_compl_cClosure, union_compl_self]

end COperators

section FCContinuousAndMaps

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map $h \colon X \to Y$ is **$F$-continuous** if $h^{-1}(U)$ is $F$-open for every open $U$. -/
def FContinuous (h : X → Y) : Prop := ∀ U : Set Y, IsOpen U → IsFOpen (h ⁻¹' U)

/-- Explicit equational unfolding of `TopologicalSpace.FContinuous`. -/
lemma fContinuous_def (h : X → Y) :
    FContinuous h = (∀ U : Set Y, IsOpen U → IsFOpen (h ⁻¹' U)) := rfl

/-- Unfolding characterization of `TopologicalSpace.FContinuous`. -/
@[simp, grind =] lemma fContinuous_iff {h : X → Y} :
    FContinuous h ↔ ∀ U : Set Y, IsOpen U → IsFOpen (h ⁻¹' U) := Iff.rfl

/-- A map $h \colon X \to Y$ is **$C$-continuous** if $h^{-1}(U)$ is $C$-open for every open $U$. -/
def CContinuous (h : X → Y) : Prop := ∀ U : Set Y, IsOpen U → IsCOpen (h ⁻¹' U)

/-- Explicit equational unfolding of `TopologicalSpace.CContinuous`. -/
lemma cContinuous_def (h : X → Y) :
    CContinuous h = (∀ U : Set Y, IsOpen U → IsCOpen (h ⁻¹' U)) := rfl

/-- Unfolding characterization of `TopologicalSpace.CContinuous`. -/
@[simp, grind =] lemma cContinuous_iff {h : X → Y} :
    CContinuous h ↔ ∀ U : Set Y, IsOpen U → IsCOpen (h ⁻¹' U) := Iff.rfl

/-- A map $h \colon X \to Y$ is an **$F$-open map** if $h(U)$ is $F$-open for every open $U$. -/
def IsFOpenMap (h : X → Y) : Prop := ∀ U : Set X, IsOpen U → IsFOpen (h '' U)

/-- Explicit equational unfolding of `TopologicalSpace.IsFOpenMap`. -/
lemma isFOpenMap_def (h : X → Y) :
    IsFOpenMap h = (∀ U : Set X, IsOpen U → IsFOpen (h '' U)) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsFOpenMap`. -/
@[simp, grind =] lemma isFOpenMap_iff {h : X → Y} :
    IsFOpenMap h ↔ ∀ U : Set X, IsOpen U → IsFOpen (h '' U) := Iff.rfl

/-- A map $h \colon X \to Y$ is a **$C$-open map** if $h(U)$ is $C$-open for every open $U$. -/
def IsCOpenMap (h : X → Y) : Prop := ∀ U : Set X, IsOpen U → IsCOpen (h '' U)

/-- Explicit equational unfolding of `TopologicalSpace.IsCOpenMap`. -/
lemma isCOpenMap_def (h : X → Y) :
    IsCOpenMap h = (∀ U : Set X, IsOpen U → IsCOpen (h '' U)) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsCOpenMap`. -/
@[simp, grind =] lemma isCOpenMap_iff {h : X → Y} :
    IsCOpenMap h ↔ ∀ U : Set X, IsOpen U → IsCOpen (h '' U) := Iff.rfl

/-- A map $h \colon X \to Y$ is an **$F$-closed map** if $h(V)$ is $F$-closed for every closed
$V$. -/
def IsFClosedMap (h : X → Y) : Prop := ∀ V : Set X, IsClosed V → IsFClosed (h '' V)

/-- Explicit equational unfolding of `TopologicalSpace.IsFClosedMap`. -/
lemma isFClosedMap_def (h : X → Y) :
    IsFClosedMap h = (∀ V : Set X, IsClosed V → IsFClosed (h '' V)) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsFClosedMap`. -/
@[simp, grind =] lemma isFClosedMap_iff {h : X → Y} :
    IsFClosedMap h ↔ ∀ V : Set X, IsClosed V → IsFClosed (h '' V) := Iff.rfl

/-- A map $h \colon X \to Y$ is a **$C$-closed map** if $h(V)$ is $C$-closed for every closed
$V$. -/
def IsCClosedMap (h : X → Y) : Prop := ∀ V : Set X, IsClosed V → IsCClosed (h '' V)

/-- Explicit equational unfolding of `TopologicalSpace.IsCClosedMap`. -/
lemma isCClosedMap_def (h : X → Y) :
    IsCClosedMap h = (∀ V : Set X, IsClosed V → IsCClosed (h '' V)) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsCClosedMap`. -/
@[simp, grind =] lemma isCClosedMap_iff {h : X → Y} :
    IsCClosedMap h ↔ ∀ V : Set X, IsClosed V → IsCClosed (h '' V) := Iff.rfl

/-- Every $F$-continuous map is $C$-continuous. -/
theorem FContinuous.cContinuous {h : X → Y} (hh : FContinuous h) : CContinuous h := fun U hU ↦
  (hh U hU).isCOpen

/-- Every $F$-continuous map is continuous. -/
theorem FContinuous.continuous {h : X → Y} (hh : FContinuous h) : Continuous h :=
  continuous_def.mpr fun U hU ↦ (hh U hU).isOpen

/-- Every $C$-continuous map is continuous. -/
theorem CContinuous.continuous {h : X → Y} (hh : CContinuous h) : Continuous h :=
  continuous_def.mpr fun U hU ↦ (hh U hU).isOpen

/-- Composition of $C$-continuous maps is $C$-continuous. -/
theorem CContinuous.comp {g : Y → Z} {f : X → Y} (hg : CContinuous g) (hf : CContinuous f) :
    CContinuous (g ∘ f) := fun U hU ↦ hf (g ⁻¹' U) (hg U hU).isOpen

/-- Composition of $F$-continuous maps is $F$-continuous. -/
theorem FContinuous.comp {g : Y → Z} {f : X → Y} (hg : FContinuous g) (hf : FContinuous f) :
    FContinuous (g ∘ f) := fun U hU ↦ hf (g ⁻¹' U) (hg U hU).isOpen

/-- Preimages of closed sets under a $C$-continuous map are $C$-closed. -/
theorem CContinuous.isCClosed_preimage {h : X → Y} (hh : CContinuous h) {F : Set Y}
    (hF : IsClosed F) : IsCClosed (h ⁻¹' F) := by
  rw [← isCOpen_compl_iff_isCClosed, ← preimage_compl]; exact hh Fᶜ hF.isOpen_compl

/-- A map is $C$-continuous iff preimages of closed sets are $C$-closed. -/
theorem cContinuous_iff_isCClosed_preimage {h : X → Y} :
    CContinuous h ↔ ∀ F : Set Y, IsClosed F → IsCClosed (h ⁻¹' F) := by
  refine ⟨fun hh _ hF ↦ hh.isCClosed_preimage hF, fun hh U hU ↦ ?_⟩
  rw [← isCClosed_compl_iff_isCOpen, ← preimage_compl]; exact hh Uᶜ hU.isClosed_compl

/-- Preimages of closed sets under an $F$-continuous map are $F$-closed. -/
theorem FContinuous.isFClosed_preimage {h : X → Y} (hh : FContinuous h) {F : Set Y}
    (hF : IsClosed F) : IsFClosed (h ⁻¹' F) := by
  rw [← isFOpen_compl_iff_isFClosed, ← preimage_compl]; exact hh Fᶜ hF.isOpen_compl

/-- A map is $F$-continuous iff preimages of closed sets are $F$-closed. -/
theorem fContinuous_iff_isFClosed_preimage {h : X → Y} :
    FContinuous h ↔ ∀ F : Set Y, IsClosed F → IsFClosed (h ⁻¹' F) := by
  refine ⟨fun hh _ hF ↦ hh.isFClosed_preimage hF, fun hh U hU ↦ ?_⟩
  rw [← isFClosed_compl_iff_isFOpen, ← preimage_compl]; exact hh Uᶜ hU.isClosed_compl

/-- Characterization of $C$-continuity of the identity map on $X$. -/
theorem cContinuous_id_iff : CContinuous (id : X → X) ↔ ∀ U : Set X, IsOpen U → IsCOpen U := Iff.rfl

/-- On a discrete space, the identity map is $C$-continuous. -/
theorem cContinuous_id_of_discreteTopology [DiscreteTopology X] : CContinuous (id : X → X) :=
  fun U _ ↦ isCOpen_of_discreteTopology U

/-- On a countable topological space, the identity map is $C$-continuous. -/
theorem cContinuous_id_of_countable [Countable X] : CContinuous (id : X → X) :=
  fun _ hU ↦ isCOpen_of_countable hU

/-- Every $F$-open map is a $C$-open map. -/
theorem IsFOpenMap.isCOpenMap {h : X → Y} (hh : IsFOpenMap h) : IsCOpenMap h :=
  fun U hU ↦ (hh U hU).isCOpen

/-- Every $C$-open map is an open map. -/
theorem IsCOpenMap.isOpenMap {h : X → Y} (hh : IsCOpenMap h) : IsOpenMap h :=
  fun U hU ↦ (hh U hU).isOpen

/-- Every $F$-open map is an open map. -/
theorem IsFOpenMap.isOpenMap {h : X → Y} (hh : IsFOpenMap h) : IsOpenMap h :=
  hh.isCOpenMap.isOpenMap

/-- Every $F$-closed map is a $C$-closed map. -/
theorem IsFClosedMap.isCClosedMap {h : X → Y} (hh : IsFClosedMap h) : IsCClosedMap h :=
  fun V hV ↦ (hh V hV).isCClosed

/-- Every $C$-closed map is a closed map. -/
theorem IsCClosedMap.isClosedMap {h : X → Y} (hh : IsCClosedMap h) : IsClosedMap h :=
  fun V hV ↦ (hh V hV).isClosed

/-- Every $F$-closed map is a closed map. -/
theorem IsFClosedMap.isClosedMap {h : X → Y} (hh : IsFClosedMap h) : IsClosedMap h :=
  hh.isCClosedMap.isClosedMap

end FCContinuousAndMaps

/-- A **$C$-homeomorphism** from $X$ to $Y$ is a bijection with both directions $C$-continuous. -/
structure CHomeomorph (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] extends X ≃ Y where
  /-- The forward map is $C$-continuous. -/
  cContinuous_toFun : CContinuous toFun
  /-- The inverse map is $C$-continuous. -/
  cContinuous_invFun : CContinuous invFun

namespace CHomeomorph

section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Injectivity of `toEquiv` on `TopologicalSpace.CHomeomorph`. -/
theorem toEquiv_injective : Function.Injective (toEquiv : CHomeomorph X Y → X ≃ Y)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

@[macro_inline]
instance : EquivLike (CHomeomorph X Y) X Y where
  coe h := h.toEquiv
  inv h := h.toEquiv.symm
  left_inv h := h.left_inv
  right_inv h := h.right_inv
  coe_injective' _ _ H _ := toEquiv_injective <| DFunLike.ext' H

/-- Coercion to `X → Y` of a `CHomeomorph` built from `mk`. -/
@[simp] theorem coe_mk (e : X ≃ Y) (h₁ h₂) :
    ((CHomeomorph.mk e h₁ h₂ : CHomeomorph X Y) : X → Y) = e := rfl

/-- Inverse of a $C$-homeomorphism. -/
@[symm] protected def symm (h : CHomeomorph X Y) : CHomeomorph Y X where
  toEquiv := h.toEquiv.symm
  cContinuous_toFun := h.cContinuous_invFun
  cContinuous_invFun := h.cContinuous_toFun

/-- Double inversion of a $C$-homeomorphism returns the original map. -/
@[simp] theorem symm_symm (h : CHomeomorph X Y) : h.symm.symm = h := rfl

/-- Coercion of `toEquiv` agrees with coercion of `CHomeomorph`. -/
@[simp] theorem coe_toEquiv (h : CHomeomorph X Y) : ⇑h.toEquiv = h := rfl

/-- Coercion of `toEquiv.symm` agrees with `h.symm`. -/
@[simp] theorem coe_symm_toEquiv (h : CHomeomorph X Y) : ⇑h.toEquiv.symm = h.symm := rfl

/-- Extensionality for `TopologicalSpace.CHomeomorph`. -/
@[ext] theorem ext {h h' : CHomeomorph X Y} (H : ∀ x, h x = h' x) : h = h' := DFunLike.ext _ _ H

/-- Composition of two $C$-homeomorphisms. -/
@[trans] protected def trans (h₁ : CHomeomorph X Y) (h₂ : CHomeomorph Y Z) : CHomeomorph X Z where
  toEquiv := Equiv.trans h₁.toEquiv h₂.toEquiv
  cContinuous_toFun := h₂.cContinuous_toFun.comp h₁.cContinuous_toFun
  cContinuous_invFun := h₁.cContinuous_invFun.comp h₂.cContinuous_invFun

/-- Evaluation of a composite $C$-homeomorphism. -/
@[simp] theorem trans_apply (h₁ : CHomeomorph X Y) (h₂ : CHomeomorph Y Z) (x : X) :
    h₁.trans h₂ x = h₂ (h₁ x) := rfl

/-- Forgetful map from a $C$-homeomorphism to an ordinary `Homeomorph`. -/
def toHomeomorph (h : CHomeomorph X Y) : X ≃ₜ Y where
  toEquiv := h.toEquiv
  continuous_toFun := h.cContinuous_toFun.continuous
  continuous_invFun := h.cContinuous_invFun.continuous

/-- Coercion of `CHomeomorph.toHomeomorph` agrees with coercion of `CHomeomorph`. -/
@[simp] theorem coe_toHomeomorph (h : CHomeomorph X Y) : ⇑h.toHomeomorph = h := rfl

/-- Cancellation identity `h (h.symm y) = y`. -/
@[simp] theorem apply_symm_apply (h : CHomeomorph X Y) (y : Y) : h (h.symm y) = y :=
  h.toEquiv.apply_symm_apply y

/-- Cancellation identity `h.symm (h x) = x`. -/
@[simp] theorem symm_apply_apply (h : CHomeomorph X Y) (x : X) : h.symm (h x) = x :=
  h.toEquiv.symm_apply_apply x

end

/-- Identity $C$-homeomorphism on a space whose identity map is $C$-continuous. -/
protected def refl (X : Type*) [TopologicalSpace X] (hX : CContinuous (id : X → X)) :
    CHomeomorph X X where
  toEquiv := Equiv.refl X
  cContinuous_toFun := hX
  cContinuous_invFun := hX

/-- Coercion of `CHomeomorph.refl`. -/
@[simp] theorem coe_refl (X : Type*) [TopologicalSpace X] (hX : CContinuous (id : X → X)) :
    ⇑(CHomeomorph.refl X hX) = id := rfl

end CHomeomorph

/-- A space $X$ is **$F$-compact** if every open cover has a finite $F$-open subcover. -/
class FCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every open cover admits a finite $F$-open subcover. -/
  out : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → Set.univ ⊆ ⋃₀ 𝒰 →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ (∀ U ∈ ℱ, IsFOpen U) ∧ Set.univ ⊆ ⋃₀ ℱ

/-- A space $X$ is **$C$-compact** if every open cover has a finite $C$-open subcover. -/
class CCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every open cover admits a finite $C$-open subcover. -/
  out : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → Set.univ ⊆ ⋃₀ 𝒰 →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ (∀ U ∈ ℱ, IsCOpen U) ∧ Set.univ ⊆ ⋃₀ ℱ

/-- A space $X$ is **$F$-Lindelöf** if every open cover has a countable $F$-open subcover. -/
class FLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every open cover admits a countable $F$-open subcover. -/
  out : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → Set.univ ⊆ ⋃₀ 𝒰 →
    ∃ ℱ ⊆ 𝒰, ℱ.Countable ∧ (∀ U ∈ ℱ, IsFOpen U) ∧ Set.univ ⊆ ⋃₀ ℱ

/-- A space $X$ is **$C$-Lindelöf** if every open cover has a countable $C$-open subcover. -/
class CLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every open cover admits a countable $C$-open subcover. -/
  out : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → Set.univ ⊆ ⋃₀ 𝒰 →
    ∃ ℱ ⊆ 𝒰, ℱ.Countable ∧ (∀ U ∈ ℱ, IsCOpen U) ∧ Set.univ ⊆ ⋃₀ ℱ

/-- A space $X$ is **$F$-countably compact** if every countable open cover has a finite $F$-open
subcover. -/
class FCountablyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every countable open cover admits a finite $F$-open subcover. -/
  out : ∀ 𝒰 : Set (Set X), 𝒰.Countable → (∀ U ∈ 𝒰, IsOpen U) → Set.univ ⊆ ⋃₀ 𝒰 →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ (∀ U ∈ ℱ, IsFOpen U) ∧ Set.univ ⊆ ⋃₀ ℱ

/-- A space $X$ is **$C$-countably compact** if every countable open cover has a finite $C$-open
subcover. -/
class CCountablyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every countable open cover admits a finite $C$-open subcover. -/
  out : ∀ 𝒰 : Set (Set X), 𝒰.Countable → (∀ U ∈ 𝒰, IsOpen U) → Set.univ ⊆ ⋃₀ 𝒰 →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ (∀ U ∈ ℱ, IsCOpen U) ∧ Set.univ ⊆ ⋃₀ ℱ

section FCCovering

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $B \subseteq X$ is **$C$-compact** if $B$ with the subspace topology is $C$-compact. -/
def IsCCompact (B : Set X) : Prop := CCompactSpace B

/-- Explicit equational unfolding of `TopologicalSpace.IsCCompact`. -/
lemma isCCompact_def (B : Set X) : IsCCompact B = CCompactSpace B := rfl

/-- Unfolding characterization of `TopologicalSpace.IsCCompact`. -/
@[simp, grind =] lemma isCCompact_iff {B : Set X} : IsCCompact B ↔ CCompactSpace B := Iff.rfl

/-- Every $F$-compact space is $C$-compact. -/
theorem FCompactSpace.toCCompactSpace [FCompactSpace X] : CCompactSpace X :=
  ⟨fun 𝒰 hUo hcov ↦
    let ⟨ℱ, hℱ_sub, hℱ_fin, hℱ_F, hℱ_cov⟩ := FCompactSpace.out 𝒰 hUo hcov
    ⟨ℱ, hℱ_sub, hℱ_fin, fun U hU ↦ (hℱ_F U hU).isCOpen, hℱ_cov⟩⟩

omit [TopologicalSpace X] in
private lemma finset_subcover_of_range_sub {ι : Type*} {U : ι → Set X} {ℱ : Set (Set X)}
    (hℱ_sub : ℱ ⊆ Set.range U) (hℱ_fin : ℱ.Finite) (hℱ_cov : Set.univ ⊆ ⋃₀ ℱ) :
    ∃ t : Finset ι, Set.univ ⊆ ⋃ i ∈ t, U i := by
  classical
  let g : ℱ → ι := fun V ↦ Classical.choose (hℱ_sub V.property)
  have hfin : (Set.range g).Finite := have := hℱ_fin.to_subtype; Set.finite_range g
  refine ⟨hfin.toFinset, fun x hx ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := hℱ_cov hx
  refine mem_iUnion₂.mpr ⟨g ⟨V, hV⟩, hfin.mem_toFinset.mpr (mem_range_self _), ?_⟩
  simpa only [g, Classical.choose_spec (hℱ_sub hV)] using hxV

/-- Every $C$-compact space is compact. -/
theorem CCompactSpace.toCompactSpace [CCompactSpace X] : CompactSpace X := by
  refine isCompact_univ_iff.mp <| isCompact_of_finite_subcover fun {ι} U hUo hcov ↦ ?_
  obtain ⟨ℱ, hℱ_sub, hℱ_fin, _, hℱ_cov⟩ :=
    CCompactSpace.out (Set.range U) (forall_mem_range.mpr hUo) (by rwa [sUnion_range])
  exact finset_subcover_of_range_sub hℱ_sub hℱ_fin hℱ_cov

/-- Every $F$-compact space is compact. -/
theorem FCompactSpace.toCompactSpace [FCompactSpace X] : CompactSpace X :=
  have := FCompactSpace.toCCompactSpace (X := X); CCompactSpace.toCompactSpace

/-- Every $C$-compact subset is compact in $X$. -/
theorem IsCCompact.isCompact {B : Set X} (hB : IsCCompact B) : IsCompact B :=
  have := isCCompact_iff.mp hB
  isCompact_iff_isCompact_univ.mpr (isCompact_univ_iff.mpr CCompactSpace.toCompactSpace)

/-- Every $F$-Lindelöf space is $C$-Lindelöf. -/
theorem FLindelofSpace.toCLindelofSpace [FLindelofSpace X] : CLindelofSpace X :=
  ⟨fun 𝒰 hUo hcov ↦
    let ⟨ℱ, hℱ_sub, hℱ_cnt, hℱ_F, hℱ_cov⟩ := FLindelofSpace.out 𝒰 hUo hcov
    ⟨ℱ, hℱ_sub, hℱ_cnt, fun U hU ↦ (hℱ_F U hU).isCOpen, hℱ_cov⟩⟩

/-- Every $C$-Lindelöf space is Lindelöf. -/
theorem CLindelofSpace.toLindelofSpace [CLindelofSpace X] : LindelofSpace X := by
  classical
  refine isLindelof_univ_iff.mp <| isLindelof_iff_countable_subcover.mpr fun {ι} U hUo hcov ↦ ?_
  obtain ⟨ℱ, hℱ_sub, hℱ_cnt, _, hℱ_cov⟩ :=
    CLindelofSpace.out (Set.range U) (forall_mem_range.mpr hUo) (by rwa [sUnion_range])
  let g : ℱ → ι := fun V ↦ Classical.choose (hℱ_sub V.property)
  have hcnt : (Set.range g).Countable := have := hℱ_cnt.to_subtype; Set.countable_range g
  refine ⟨Set.range g, hcnt, fun x hx ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := hℱ_cov hx
  refine mem_iUnion₂.mpr ⟨g ⟨V, hV⟩, mem_range_self _, ?_⟩
  simpa only [g, Classical.choose_spec (hℱ_sub hV)] using hxV

/-- Every $F$-Lindelöf space is Lindelöf. -/
theorem FLindelofSpace.toLindelofSpace [FLindelofSpace X] : LindelofSpace X :=
  have := FLindelofSpace.toCLindelofSpace (X := X); CLindelofSpace.toLindelofSpace

/-- Every $F$-countably compact space is $C$-countably compact. -/
theorem FCountablyCompactSpace.toCCountablyCompactSpace [FCountablyCompactSpace X] :
    CCountablyCompactSpace X :=
  ⟨fun 𝒰 h𝒰_cnt hUo hcov ↦
    let ⟨ℱ, hℱ_sub, hℱ_fin, hℱ_F, hℱ_cov⟩ := FCountablyCompactSpace.out 𝒰 h𝒰_cnt hUo hcov
    ⟨ℱ, hℱ_sub, hℱ_fin, fun U hU ↦ (hℱ_F U hU).isCOpen, hℱ_cov⟩⟩

/-- Every $C$-countably compact space is countably compact. -/
theorem CCountablyCompactSpace.toCountablyCompactSpace [CCountablyCompactSpace X] :
    CountablyCompactSpace X := by
  refine isCountablyCompact_univ_iff.mp <|
    isCountablyCompact_iff_countable_open_cover.mpr fun U hUo hcov ↦ ?_
  obtain ⟨ℱ, hℱ_sub, hℱ_fin, _, hℱ_cov⟩ :=
    CCountablyCompactSpace.out (Set.range U) (Set.countable_range U)
      (forall_mem_range.mpr hUo) (by rwa [sUnion_range])
  exact finset_subcover_of_range_sub hℱ_sub hℱ_fin hℱ_cov

/-- Every $F$-countably compact space is countably compact. -/
theorem FCountablyCompactSpace.toCountablyCompactSpace [FCountablyCompactSpace X] :
    CountablyCompactSpace X :=
  have := FCountablyCompactSpace.toCCountablyCompactSpace (X := X)
  CCountablyCompactSpace.toCountablyCompactSpace

/-- Every $C$-compact space is $C$-countably compact. -/
theorem CCompactSpace.toCCountablyCompactSpace [CCompactSpace X] : CCountablyCompactSpace X :=
  ⟨fun 𝒰 _ hUo hcov ↦ CCompactSpace.out 𝒰 hUo hcov⟩

/-- Every $F$-compact space is $F$-countably compact. -/
theorem FCompactSpace.toFCountablyCompactSpace [FCompactSpace X] : FCountablyCompactSpace X :=
  ⟨fun 𝒰 _ hUo hcov ↦ FCompactSpace.out 𝒰 hUo hcov⟩

/-- Every $C$-compact space is $C$-Lindelöf. -/
theorem CCompactSpace.toCLindelofSpace [CCompactSpace X] : CLindelofSpace X :=
  ⟨fun 𝒰 hUo hcov ↦
    let ⟨ℱ, hℱ_sub, hℱ_fin, hℱ_C, hℱ_cov⟩ := CCompactSpace.out 𝒰 hUo hcov
    ⟨ℱ, hℱ_sub, hℱ_fin.countable, hℱ_C, hℱ_cov⟩⟩

/-- Every $F$-compact space is $F$-Lindelöf. -/
theorem FCompactSpace.toFLindelofSpace [FCompactSpace X] : FLindelofSpace X :=
  ⟨fun 𝒰 hUo hcov ↦
    let ⟨ℱ, hℱ_sub, hℱ_fin, hℱ_F, hℱ_cov⟩ := FCompactSpace.out 𝒰 hUo hcov
    ⟨ℱ, hℱ_sub, hℱ_fin.countable, hℱ_F, hℱ_cov⟩⟩

/-- $X$ is $C$-countably compact iff every $\mathbb{N}$-indexed open cover has a finite $C$-open
subcover. -/
theorem cCountablyCompactSpace_iff_nat :
    CCountablyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → Set.univ ⊆ ⋃ n, U n →
        ∃ t : Finset ℕ, (∀ n ∈ t, IsCOpen (U n)) ∧ Set.univ ⊆ ⋃ n ∈ t, U n := by
  classical
  refine ⟨fun hX U hUo hcov ↦ ?_, fun h ↦ ⟨fun 𝒰 h𝒰_cnt hUo hcov ↦ ?_⟩⟩
  · obtain ⟨ℱ, hℱ_sub, hℱ_fin, hℱ_C, hℱ_cov⟩ :=
      hX.out (Set.range U) (Set.countable_range U) (forall_mem_range.mpr hUo)
        (by rwa [sUnion_range])
    let g : ℱ → ℕ := fun V ↦ Classical.choose (hℱ_sub V.property)
    have hfin : (Set.range g).Finite := have := hℱ_fin.to_subtype; Set.finite_range g
    refine ⟨hfin.toFinset, fun n hn ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨V, rfl⟩ := hfin.mem_toFinset.mp hn
      exact Classical.choose_spec (hℱ_sub V.property) ▸ hℱ_C V.val V.property
    · obtain ⟨V, hV, hxV⟩ := hℱ_cov hx
      refine mem_iUnion₂.mpr ⟨g ⟨V, hV⟩, hfin.mem_toFinset.mpr (mem_range_self _), ?_⟩
      simpa only [g, Classical.choose_spec (hℱ_sub hV)] using hxV
  · rcases 𝒰.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅, Subset.rfl, finite_empty, fun _ hmem ↦ False.elim hmem, ?_⟩
      simpa only [sUnion_empty] using hcov
    · have : Nonempty 𝒰 := hne.to_subtype; have : Countable 𝒰 := h𝒰_cnt.to_subtype
      obtain ⟨e, he⟩ := exists_surjective_nat 𝒰
      let U : ℕ → Set X := fun n ↦ (e n).val
      have hU_cov : Set.univ ⊆ ⋃ n, U n := fun x hx ↦ by
        obtain ⟨V, hV, hxV⟩ := hcov hx; obtain ⟨n, hn⟩ := he ⟨V, hV⟩
        exact mem_iUnion.mpr ⟨n, by simp [U, hn, hxV]⟩
      obtain ⟨t, ht_C, ht_cov⟩ := h U (fun n ↦ hUo _ (e n).property) hU_cov
      refine ⟨U '' (t : Set ℕ), ?_, t.finite_toSet.image U, ?_, ?_⟩
      · rintro _ ⟨n, _, rfl⟩; exact (e n).property
      · rintro _ ⟨n, hn, rfl⟩; exact ht_C n hn
      · simpa only [sUnion_image, Finset.mem_coe] using ht_cov

/-- Every finite topological space is $F$-compact. -/
theorem fCompactSpace_of_finite [Finite X] : FCompactSpace X := by
  classical
  exact ⟨fun 𝒰 hUo hcov ↦ ⟨𝒰, Subset.rfl, Set.toFinite 𝒰, fun U hU ↦ ⟨hUo U hU, Set.toFinite _⟩,
    hcov⟩⟩

/-- Every countable compact space is $C$-compact. -/
theorem cCompactSpace_of_countable_of_compactSpace [Countable X] [CompactSpace X] :
    CCompactSpace X :=
  ⟨fun _ hUo hcov ↦
    let ⟨ℱ, hℱ_sub, hℱ_fin, hℱ_cov⟩ :=
      isCompact_univ.elim_finite_subcover_image hUo (sUnion_eq_biUnion ▸ hcov)
    ⟨ℱ, hℱ_sub, hℱ_fin, fun _ hU ↦ isCOpen_of_countable (hUo _ (hℱ_sub hU)),
      sUnion_eq_biUnion.symm ▸ hℱ_cov⟩⟩

/-- Every countable topological space is $C$-Lindelöf. -/
theorem cLindelofSpace_of_countable [Countable X] : CLindelofSpace X :=
  ⟨fun 𝒰 hUo hcov ↦ by
    have heq : ⋃₀ 𝒰 = ⋃ U : 𝒰, U.val := by ext x; simp
    obtain ⟨t, ht_cnt, ht_cov⟩ := isLindelof_univ.elim_countable_subcover (fun U : 𝒰 ↦ U.val)
      (fun U ↦ hUo U.val U.property) (heq ▸ hcov)
    refine ⟨Subtype.val '' t, Subtype.coe_image_subset 𝒰 t, ht_cnt.image _, ?_, ?_⟩
    · rintro _ ⟨U, _, rfl⟩; exact isCOpen_of_countable (hUo U.val U.property)
    · simpa only [sUnion_image] using ht_cov⟩

/-- Every countable countably compact space is $C$-countably compact. -/
theorem cCountablyCompactSpace_of_countable_of_countablyCompactSpace
    [Countable X] [CountablyCompactSpace X] : CCountablyCompactSpace X :=
  ⟨fun _ h𝒰_cnt hUo hcov ↦
    let ⟨ℱ, hℱ_sub, hℱ_fin, hℱ_cov⟩ :=
      CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover_image
        h𝒰_cnt hUo (sUnion_eq_biUnion ▸ hcov)
    ⟨ℱ, hℱ_sub, hℱ_fin, fun _ hU ↦ isCOpen_of_countable (hUo _ (hℱ_sub hU)),
      sUnion_eq_biUnion.symm ▸ hℱ_cov⟩⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma lift_subcover_of_surjective {h : X → Y} (hsurj : Function.Surjective h)
    {P : Set X → Prop} {Q : Set Y → Prop} (hPQ : ∀ V : Set X, P V → Q (h '' V))
    {𝒰 : Set (Set Y)} {ℱ' : Set (Set X)} (hℱ'_sub : ℱ' ⊆ (fun U ↦ h ⁻¹' U) '' 𝒰)
    (hℱ'_P : ∀ V ∈ ℱ', P V) (hℱ'_cov : Set.univ ⊆ ⋃₀ ℱ') :
    ∃ ℱ ⊆ 𝒰, (∀ U ∈ ℱ, Q U) ∧ (ℱ'.Finite → ℱ.Finite) ∧
      (ℱ'.Countable → ℱ.Countable) ∧ Set.univ ⊆ ⋃₀ ℱ := by
  classical
  let g : ℱ' → Set Y := fun V ↦ Classical.choose (hℱ'_sub V.property)
  refine ⟨Set.range g, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨V, rfl⟩; exact (Classical.choose_spec (hℱ'_sub V.property)).1
  · rintro _ ⟨V, rfl⟩
    have himg : h '' V.val = g V := by
      rw [← (Classical.choose_spec (hℱ'_sub V.property)).2, Set.image_preimage_eq _ hsurj]
    exact himg ▸ hPQ V.val (hℱ'_P V.val V.property)
  · intro hfin; have := hfin.to_subtype; exact Set.finite_range g
  · intro hcnt; have := hcnt.to_subtype; exact Set.countable_range g
  · intro y _
    obtain ⟨x, rfl⟩ := hsurj y; obtain ⟨V, hV, hxV⟩ := hℱ'_cov (mem_univ x)
    refine ⟨g ⟨V, hV⟩, mem_range_self _, ?_⟩
    have hpre : h ⁻¹' (g ⟨V, hV⟩) = V := (Classical.choose_spec (hℱ'_sub hV)).2
    change x ∈ h ⁻¹' (g ⟨V, hV⟩); rwa [hpre]

private lemma preimage_cover_of_open {h : X → Y} (hh : ∀ U : Set Y, IsOpen U → IsOpen (h ⁻¹' U))
    {𝒰 : Set (Set Y)} (hUo : ∀ U ∈ 𝒰, IsOpen U) (hcov : Set.univ ⊆ ⋃₀ 𝒰) :
    (∀ V ∈ (fun U ↦ h ⁻¹' U) '' 𝒰, IsOpen V) ∧ Set.univ ⊆ ⋃₀ ((fun U ↦ h ⁻¹' U) '' 𝒰) :=
  ⟨by rintro _ ⟨U, hU, rfl⟩; exact hh U (hUo U hU), fun x _ ↦ by
    obtain ⟨U, hU, hxU⟩ := hcov (mem_univ (h x)); exact ⟨h ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩⟩

private lemma transfer_cover_fin {h : X → Y} (hsurj : Function.Surjective h)
    {P : Set X → Prop} {Q : Set Y → Prop} (hh : ∀ U : Set Y, IsOpen U → IsOpen (h ⁻¹' U))
    (hopen : ∀ V : Set X, P V → Q (h '' V)) {𝒰 : Set (Set Y)}
    (hX : (∀ V ∈ (fun U ↦ h ⁻¹' U) '' 𝒰, IsOpen V) →
      Set.univ ⊆ ⋃₀ ((fun U ↦ h ⁻¹' U) '' 𝒰) →
      ∃ ℱ' ⊆ (fun U ↦ h ⁻¹' U) '' 𝒰, ℱ'.Finite ∧ (∀ V ∈ ℱ', P V) ∧ Set.univ ⊆ ⋃₀ ℱ')
    (hUo : ∀ U ∈ 𝒰, IsOpen U) (hcov : Set.univ ⊆ ⋃₀ 𝒰) :
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ (∀ U ∈ ℱ, Q U) ∧ Set.univ ⊆ ⋃₀ ℱ := by
  obtain ⟨hpo, hpc⟩ := preimage_cover_of_open hh hUo hcov
  obtain ⟨ℱ', hℱ'_sub, hℱ'_fin, hℱ'_P, hℱ'_cov⟩ := hX hpo hpc
  obtain ⟨ℱ, hℱ_sub, hℱ_Q, hℱ_fin, _, hℱ_cov⟩ :=
    lift_subcover_of_surjective hsurj hopen hℱ'_sub hℱ'_P hℱ'_cov
  exact ⟨ℱ, hℱ_sub, hℱ_fin hℱ'_fin, hℱ_Q, hℱ_cov⟩

private lemma transfer_cover_cnt {h : X → Y} (hsurj : Function.Surjective h)
    {P : Set X → Prop} {Q : Set Y → Prop} (hh : ∀ U : Set Y, IsOpen U → IsOpen (h ⁻¹' U))
    (hopen : ∀ V : Set X, P V → Q (h '' V)) {𝒰 : Set (Set Y)}
    (hX : (∀ V ∈ (fun U ↦ h ⁻¹' U) '' 𝒰, IsOpen V) →
      Set.univ ⊆ ⋃₀ ((fun U ↦ h ⁻¹' U) '' 𝒰) →
      ∃ ℱ' ⊆ (fun U ↦ h ⁻¹' U) '' 𝒰, ℱ'.Countable ∧ (∀ V ∈ ℱ', P V) ∧ Set.univ ⊆ ⋃₀ ℱ')
    (hUo : ∀ U ∈ 𝒰, IsOpen U) (hcov : Set.univ ⊆ ⋃₀ 𝒰) :
    ∃ ℱ ⊆ 𝒰, ℱ.Countable ∧ (∀ U ∈ ℱ, Q U) ∧ Set.univ ⊆ ⋃₀ ℱ := by
  obtain ⟨hpo, hpc⟩ := preimage_cover_of_open hh hUo hcov
  obtain ⟨ℱ', hℱ'_sub, hℱ'_cnt, hℱ'_P, hℱ'_cov⟩ := hX hpo hpc
  obtain ⟨ℱ, hℱ_sub, hℱ_Q, _, hℱ_cnt, hℱ_cov⟩ :=
    lift_subcover_of_surjective hsurj hopen hℱ'_sub hℱ'_P hℱ'_cov
  exact ⟨ℱ, hℱ_sub, hℱ_cnt hℱ'_cnt, hℱ_Q, hℱ_cov⟩

/-- Surjective $C$-continuous $C$-open maps preserve $C$-compactness. -/
theorem CContinuous.cCompactSpace {h : X → Y} (hh : CContinuous h) (hopen : IsCOpenMap h)
    (hsurj : Function.Surjective h) [CCompactSpace X] : CCompactSpace Y :=
  ⟨fun _ ↦ transfer_cover_fin hsurj (fun U hU ↦ (hh U hU).isOpen)
    (fun V hV ↦ hopen V hV.isOpen) (CCompactSpace.out _)⟩

/-- The image of a $C$-compact space under a $C$-continuous map is compact. -/
theorem CContinuous.isCompact_range {h : X → Y} (hh : CContinuous h) [CCompactSpace X] :
    IsCompact (Set.range h) :=
  have := CCompactSpace.toCompactSpace (X := X); _root_.isCompact_range hh.continuous

/-- Surjective $C$-continuous maps from $C$-compact spaces have compact codomains. -/
theorem CContinuous.compactSpace {h : X → Y} (hh : CContinuous h)
    (hsurj : Function.Surjective h) [CCompactSpace X] : CompactSpace Y :=
  isCompact_univ_iff.mp <| hsurj.range_eq ▸ hh.isCompact_range

/-- Surjective $F$-continuous $F$-open maps preserve $F$-compactness. -/
theorem FContinuous.fCompactSpace {h : X → Y} (hh : FContinuous h) (hopen : IsFOpenMap h)
    (hsurj : Function.Surjective h) [FCompactSpace X] : FCompactSpace Y :=
  ⟨fun _ ↦ transfer_cover_fin hsurj (fun U hU ↦ (hh U hU).isOpen)
    (fun V hV ↦ hopen V hV.isOpen) (FCompactSpace.out _)⟩

/-- Surjective $F$-continuous $F$-open images of $F$-compact spaces are $C$-compact. -/
theorem FContinuous.cCompactSpace {h : X → Y} (hh : FContinuous h) (hopen : IsFOpenMap h)
    (hsurj : Function.Surjective h) [FCompactSpace X] : CCompactSpace Y :=
  have := hh.fCompactSpace hopen hsurj; FCompactSpace.toCCompactSpace

/-- Surjective $C$-continuous $C$-open maps preserve the $C$-Lindelöf property. -/
theorem CContinuous.cLindelofSpace {h : X → Y} (hh : CContinuous h) (hopen : IsCOpenMap h)
    (hsurj : Function.Surjective h) [CLindelofSpace X] : CLindelofSpace Y :=
  ⟨fun _ ↦ transfer_cover_cnt hsurj (fun U hU ↦ (hh U hU).isOpen)
    (fun V hV ↦ hopen V hV.isOpen) (CLindelofSpace.out _)⟩

/-- Surjective $C$-continuous $C$-open maps preserve $C$-countable compactness. -/
theorem CContinuous.cCountablyCompactSpace {h : X → Y} (hh : CContinuous h) (hopen : IsCOpenMap h)
    (hsurj : Function.Surjective h) [CCountablyCompactSpace X] : CCountablyCompactSpace Y :=
  ⟨fun _ h𝒰_cnt ↦ transfer_cover_fin hsurj (fun U hU ↦ (hh U hU).isOpen)
    (fun V hV ↦ hopen V hV.isOpen) (CCountablyCompactSpace.out _ (h𝒰_cnt.image _))⟩

/-- Surjective $F$-continuous $F$-open maps preserve the $F$-Lindelöf property. -/
theorem FContinuous.fLindelofSpace {h : X → Y} (hh : FContinuous h) (hopen : IsFOpenMap h)
    (hsurj : Function.Surjective h) [FLindelofSpace X] : FLindelofSpace Y :=
  ⟨fun _ ↦ transfer_cover_cnt hsurj (fun U hU ↦ (hh U hU).isOpen)
    (fun V hV ↦ hopen V hV.isOpen) (FLindelofSpace.out _)⟩

/-- Surjective $F$-continuous $F$-open images of $F$-Lindelöf spaces are $C$-Lindelöf. -/
theorem FContinuous.cLindelofSpace {h : X → Y} (hh : FContinuous h) (hopen : IsFOpenMap h)
    (hsurj : Function.Surjective h) [FLindelofSpace X] : CLindelofSpace Y :=
  have := hh.fLindelofSpace hopen hsurj; FLindelofSpace.toCLindelofSpace

/-- Surjective $F$-continuous $F$-open maps preserve $F$-countable compactness. -/
theorem FContinuous.fCountablyCompactSpace {h : X → Y} (hh : FContinuous h) (hopen : IsFOpenMap h)
    (hsurj : Function.Surjective h) [FCountablyCompactSpace X] : FCountablyCompactSpace Y :=
  ⟨fun _ h𝒰_cnt ↦ transfer_cover_fin hsurj (fun U hU ↦ (hh U hU).isOpen)
    (fun V hV ↦ hopen V hV.isOpen) (FCountablyCompactSpace.out _ (h𝒰_cnt.image _))⟩

/-- Surjective $F$-continuous $F$-open images of $F$-countably compact spaces are $C$-countably
compact. -/
theorem FContinuous.cCountablyCompactSpace {h : X → Y} (hh : FContinuous h) (hopen : IsFOpenMap h)
    (hsurj : Function.Surjective h) [FCountablyCompactSpace X] : CCountablyCompactSpace Y :=
  have := hh.fCountablyCompactSpace hopen hsurj; FCountablyCompactSpace.toCCountablyCompactSpace

/-- Surjective $C$-continuous images of $C$-Lindelöf spaces are Lindelöf. -/
theorem CContinuous.lindelofSpace {h : X → Y} (hh : CContinuous h)
    (hsurj : Function.Surjective h) [CLindelofSpace X] : LindelofSpace Y :=
  have := CLindelofSpace.toLindelofSpace (X := X)
  LindelofSpace.of_continuous_surjective hh.continuous hsurj

/-- Surjective $C$-continuous images of $C$-countably compact spaces are countably compact. -/
theorem CContinuous.countablyCompactSpace {h : X → Y} (hh : CContinuous h)
    (hsurj : Function.Surjective h) [CCountablyCompactSpace X] : CountablyCompactSpace Y := by
  have := CCountablyCompactSpace.toCountablyCompactSpace (X := X)
  refine isCountablyCompact_univ_iff.mp ?_
  rw [← Set.image_univ_of_surjective hsurj]
  exact CountablyCompactSpace.isCountablyCompact_univ.image hh.continuous

end FCCovering

section Witnesses

/-- On Euclidean $\mathbb{R}$, the open interval $(0, 1)$ is $F$-open. -/
theorem isFOpen_Ioo_zero_one_real : IsFOpen (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨isOpen_Ioo, ?_⟩; rw [closure_Ioo zero_ne_one]
  refine ((Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)).subset fun x hx ↦ ?_
  rcases hx with ⟨⟨hx0, hx1⟩, hnot⟩
  simp only [mem_Ioo, not_and, not_lt] at hnot
  rcases eq_or_lt_of_le hx0 with rfl | h0
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (le_antisymm hx1 (hnot h0)))

/-- On Euclidean $\mathbb{R}$, the open interval $(0, 1)$ is $C$-open. -/
theorem isCOpen_Ioo_zero_one_real : IsCOpen (Set.Ioo (0 : ℝ) 1) := isFOpen_Ioo_zero_one_real.isCOpen

private lemma closure_compl_range_intCast_real :
    closure (Set.range ((↑) : ℤ → ℝ))ᶜ = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ Real.mem_closure_iff.mpr fun ε hε ↦ ?_
  by_cases hx : x ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨k, rfl⟩ := hx
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨(k : ℝ) + δ, fun ⟨m, hm⟩ ↦ ?_, ?_⟩
    · have hk : k < m := (Int.cast_lt (R := ℝ)).mp (by linarith)
      have hm1 : m < k + 1 :=
        (Int.cast_lt (R := ℝ)).mp (by rw [Int.cast_add, Int.cast_one]; linarith)
      omega
    · rw [add_sub_cancel_left, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  · exact ⟨x, hx, by simpa only [sub_self, abs_zero] using hε⟩

/-- On Euclidean $\mathbb{R}$, $\mathbb{R} \setminus \mathbb{Z}$ is $C$-open. -/
theorem isCOpen_compl_range_intCast_real : IsCOpen (Set.range ((↑) : ℤ → ℝ))ᶜ := by
  refine ⟨Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl, ?_⟩
  rw [closure_compl_range_intCast_real, sdiff_compl, univ_inter]; exact Set.countable_range _

/-- On Euclidean $\mathbb{R}$, $\mathbb{R} \setminus \mathbb{Z}$ is not $F$-open. -/
theorem not_isFOpen_compl_range_intCast_real : ¬ IsFOpen (Set.range ((↑) : ℤ → ℝ))ᶜ := by
  intro h
  have hfin : (Set.range ((↑) : ℤ → ℝ)).Finite := by
    simpa only [closure_compl_range_intCast_real, sdiff_compl, univ_inter] using h.2
  exact (Set.infinite_range_of_injective Int.cast_injective) hfin

/-- The Fortissimo-type topology on $\mathbb{N} \oplus \mathbb{R}$ in which $U$ is open iff
whenever $\mathrm{inr}\,x \in U$, only finitely many $\mathrm{inl}\,n$ are omitted from $U$. -/
@[instance_reducible]
def fortissimoSumTopology : TopologicalSpace (ℕ ⊕ ℝ) where
  IsOpen U := ∀ x : ℝ, Sum.inr x ∈ U → ({n : ℕ | Sum.inl n ∉ U}).Finite
  isOpen_univ _ _ := by
    have heq : ({n : ℕ | Sum.inl n ∉ (Set.univ : Set (ℕ ⊕ ℝ))}) = ∅ := by ext n; simp
    rw [heq]; exact finite_empty
  isOpen_inter U V hU hV x hx := ((hU x hx.1).union (hV x hx.2)).subset fun n hn ↦ by
    by_cases hUn : Sum.inl n ∈ U
    · exact Or.inr fun hVn ↦ hn ⟨hUn, hVn⟩
    · exact Or.inl hUn
  isOpen_sUnion S hS x hx :=
    let ⟨U, hUS, hxU⟩ := hx; (hS U hUS x hxU).subset fun _ hn hUn ↦ hn (mem_sUnion_of_mem hUn hUS)

/-- Explicit equational unfolding of `IsOpen` for `TopologicalSpace.fortissimoSumTopology`. -/
lemma fortissimoSumTopology_def (U : Set (ℕ ⊕ ℝ)) :
    fortissimoSumTopology.IsOpen U =
      (∀ x : ℝ, Sum.inr x ∈ U → ({n : ℕ | Sum.inl n ∉ U}).Finite) := rfl

/-- Characterization of open sets in `TopologicalSpace.fortissimoSumTopology`. -/
@[grind =]
lemma isOpen_fortissimoSumTopology_iff {U : Set (ℕ ⊕ ℝ)} :
    @IsOpen (ℕ ⊕ ℝ) fortissimoSumTopology U ↔
      ∀ x : ℝ, Sum.inr x ∈ U → ({n : ℕ | Sum.inl n ∉ U}).Finite := Iff.rfl

private lemma isClopen_singleton_inl_fortissimoSum (n : ℕ) :
    IsClopen[fortissimoSumTopology] ({Sum.inl n} : Set (ℕ ⊕ ℝ)) := by
  refine ⟨@IsClosed.mk (ℕ ⊕ ℝ) fortissimoSumTopology {Sum.inl n}
    (isOpen_fortissimoSumTopology_iff.mpr fun _ _ ↦ (Set.finite_singleton n).subset fun m hm ↦ by
      simpa only [mem_ofPred_eq, mem_compl_iff, not_not, mem_singleton_iff, Sum.inl.injEq]
        using hm), ?_⟩
  rw [isOpen_fortissimoSumTopology_iff]
  intro _ hx; simp only [mem_singleton_iff, reduceCtorEq] at hx

private lemma closure_range_inl_fortissimoSum :
    closure[fortissimoSumTopology] (Set.range Sum.inl) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ ?_
  rcases z with n | x
  · exact @subset_closure (ℕ ⊕ ℝ) fortissimoSumTopology (Set.range Sum.inl) (Sum.inl n)
      (mem_range_self n)
  · rw [@mem_closure_iff (ℕ ⊕ ℝ) fortissimoSumTopology]
    intro V hV hxV
    obtain ⟨n, hn⟩ :=
      (Set.infinite_univ.sdiff (isOpen_fortissimoSumTopology_iff.mp hV x hxV)).nonempty
    exact ⟨Sum.inl n, not_not.mp hn.2, mem_range_self n⟩

/-- On $(\mathbb{N} \oplus \mathbb{R}, \mathrm{fortissimoSumTopology})$, the $C$-border of
$\mathrm{range}(\mathrm{inl})$ is empty. -/
theorem cBorder_range_inl_fortissimoSum :
    @cBorder (ℕ ⊕ ℝ) fortissimoSumTopology (Set.range Sum.inl) = ∅ := by
  rw [@cBorder_eq_empty_iff (ℕ ⊕ ℝ) fortissimoSumTopology]
  refine Subset.antisymm (@cInterior_subset (ℕ ⊕ ℝ) fortissimoSumTopology _) ?_
  rintro _ ⟨n, rfl⟩
  exact (@cInterior_maximal (ℕ ⊕ ℝ) fortissimoSumTopology {Sum.inl n} (Set.range Sum.inl)
    (singleton_subset_iff.mpr (mem_range_self n))
    (@IsClopen.isCOpen (ℕ ⊕ ℝ) fortissimoSumTopology _ (isClopen_singleton_inl_fortissimoSum n)))
    rfl

/-- On $(\mathbb{N} \oplus \mathbb{R}, \mathrm{fortissimoSumTopology})$,
$\mathrm{range}(\mathrm{inl})$ is not $C$-open. -/
theorem not_isCOpen_range_inl_fortissimoSum :
    ¬ @IsCOpen (ℕ ⊕ ℝ) fortissimoSumTopology (Set.range Sum.inl) := by
  intro h
  have hcnt : (Set.range (Sum.inr : ℝ → ℕ ⊕ ℝ)).Countable := by
    have heq : closure[fortissimoSumTopology] (Set.range Sum.inl) \
        Set.range (Sum.inl : ℕ → ℕ ⊕ ℝ) = Set.range (Sum.inr : ℝ → ℕ ⊕ ℝ) := by
      rw [closure_range_inl_fortissimoSum]; ext z; rcases z with n | x <;> simp
    exact heq ▸ h.2
  exact not_countable_univ
    (by simpa only [Set.preimage_range] using hcnt.preimage Sum.inr_injective)

private lemma closure_range_inl_withTopology_fortissimoSum :
    closure (Set.range (fun n : ℕ ↦
      WithTopology.toTopology fortissimoSumTopology (Sum.inl n))) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ ?_
  obtain ⟨w, rfl⟩ := WithTopology.toTopology_surjective fortissimoSumTopology z
  rcases w with n | x
  · exact subset_closure (mem_range_self n)
  · rw [mem_closure_iff]; intro V hV hxV
    obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff ((WithTopology.isOpen_iff _).mp hV x hxV)).nonempty
    exact ⟨_, not_not.mp hn.2, mem_range_self n⟩

/-- On `WithTopology (ℕ ⊕ ℝ) fortissimoSumTopology`, the $C$-border of
$\mathrm{range}(\mathrm{inl})$ is empty. -/
theorem cBorder_range_inl_withTopology_fortissimoSum :
    cBorder (Set.range (fun n : ℕ ↦
      WithTopology.toTopology fortissimoSumTopology (Sum.inl n))) = ∅ := by
  rw [cBorder_eq_empty_iff]
  refine Subset.antisymm cInterior_subset ?_
  rintro _ ⟨n, rfl⟩
  refine mem_cInterior_iff.mpr ⟨{WithTopology.toTopology fortissimoSumTopology (Sum.inl n)}, ?_,
    rfl, singleton_subset_iff.mpr (mem_range_self n)⟩
  refine IsClopen.isCOpen ⟨?_, ?_⟩
  · rw [WithTopology.isClosed_iff]
    exact @IsClosed.mk (ℕ ⊕ ℝ) fortissimoSumTopology _ (isOpen_fortissimoSumTopology_iff.mpr
      fun _ _ ↦ (Set.finite_singleton n).subset fun m hm ↦ by
        simpa only [mem_ofPred_eq, mem_preimage, mem_compl_iff, not_not, mem_singleton_iff,
          WithTopology.toTopology_inj, Sum.inl.injEq] using hm)
  · rw [WithTopology.isOpen_iff]; intro _ hx
    simp only [mem_preimage, mem_singleton_iff, WithTopology.toTopology_inj, reduceCtorEq] at hx

/-- On `WithTopology (ℕ ⊕ ℝ) fortissimoSumTopology`, $\mathrm{range}(\mathrm{inl})$ is not
$C$-open. -/
theorem not_isCOpen_range_inl_withTopology_fortissimoSum :
    ¬ IsCOpen (Set.range (fun n : ℕ ↦
      WithTopology.toTopology fortissimoSumTopology (Sum.inl n))) := by
  intro h
  have hdiff : closure (Set.range (fun n : ℕ ↦
      WithTopology.toTopology fortissimoSumTopology (Sum.inl n))) \
      Set.range (fun n : ℕ ↦ WithTopology.toTopology fortissimoSumTopology (Sum.inl n)) =
      Set.range (fun x : ℝ ↦ WithTopology.toTopology fortissimoSumTopology (Sum.inr x)) := by
    rw [closure_range_inl_withTopology_fortissimoSum]; ext z
    rcases (WithTopology.toTopology_surjective fortissimoSumTopology) z with ⟨w, rfl⟩
    rcases w with n | x <;> simp
  have hinj : Function.Injective (fun x : ℝ ↦
      WithTopology.toTopology fortissimoSumTopology (Sum.inr x)) :=
    (WithTopology.toTopology_injective fortissimoSumTopology).comp Sum.inr_injective
  have hpre := (hdiff ▸ h.2).preimage hinj
  exact not_countable_univ (by simpa only [Set.preimage_range] using hpre)

/-- Nontrivial witness of a `CHomeomorph` on `Bool`. -/
def cHomeomorphSwapBool : CHomeomorph Bool Bool where
  toEquiv := Equiv.swap false true
  cContinuous_toFun _ _ := isCOpen_of_discreteTopology _
  cContinuous_invFun _ _ := isCOpen_of_discreteTopology _

/-- Nontrivial witness of an `FCompactSpace` on `Bool`. -/
theorem fCompactSpace_bool : FCompactSpace Bool := fCompactSpace_of_finite

end Witnesses

end TopologicalSpace

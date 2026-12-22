module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Relational Alexandroff Topologies, Reachability Closures, and the $wR_0$ Axiom

This module develops general-topological infrastructure for relational Alexandroff topologies
induced by arbitrary binary transition relations $R : X \to X \to \mathrm{Prop}$, reachability
closures under `Relation.ReflTransGen R`, global singleton-closure cores
$\bigcap_{x \in X} \overline{\{x\}}$, and Di Maio's $wR_0$ separation axiom, together with concrete
nontrivial separation and connectedness witnesses.

## Main declarations

- `PaperLib.TopologicalSpace.relPreimage`, `PaperLib.TopologicalSpace.IsForwardInvariant`,
  `PaperLib.TopologicalSpace.IsBackwardInvariant`: relational predecessor operator
  $R^{-1}(A) = \{x \in X \mid \exists y \in A,\, R\,x\,y\}$ and forward/backward $R$-invariance
  predicates on subsets of $X$, with complete-lattice stability and `Relation.ReflTransGen`
  extension.
- `PaperLib.Topology.relational`, `PaperLib.Topology.IsRelationalTopology`,
  `PaperLib.Topology.WithRelational`: the relational Alexandroff topology constructor, Prop-valued
  mixin class, and type synonym equipping a carrier with `PaperLib.Topology.relational R`, with
  `AlexandrovDiscrete`, reachability closure, specialization, singleton open/closed/clopen, and
  continuity characterizations.
- `PaperLib.TopologicalSpace.singletonClosureCore`: the global singleton-closure core
  $\bigcap_{x \in X} \overline{\{x\}}$ of an arbitrary topological space, characterized as the set
  of points belonging to every nonempty closed subset.
- `PaperLib.TopologicalSpace.WR0Space`: Di Maio's $wR_0$ separation axiom requiring
  $\bigcap_{x \in X} \overline{\{x\}} = \emptyset$, with homeomorphism invariance, nontrivial $T_1$
  inclusion, nonempty subsingleton refutation, connectedness of non-$wR_0$ spaces
  (`PaperLib.TopologicalSpace.connectedSpace_of_singletonClosureCore_nonempty`,
  `PaperLib.TopologicalSpace.connectedSpace_of_not_wr0Space`), and relational global-reachability
  `List.TFAE` characterization
  (`PaperLib.Topology.IsRelationalTopology.singletonClosureCore_nonempty_tfae`).
- `PaperLib.TopologicalSpace.absorbingFin3Rel`, `PaperLib.TopologicalSpace.branchingFin3Rel`:
  concrete 3-state absorbing and branching transition systems on `Fin 3`, alongside indiscrete and
  discrete `Bool` relational spaces witnessing sharpness of the separation and connectedness
  implications.

## References

* Lourival Lima, Jorge Vielma, *Goldbach and Alexandroff Shake Hands*, arXiv:2610.25573 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

/-! ### Relational predecessor operators and forward/backward invariance -/

namespace PaperLib.TopologicalSpace

section RelPreimage

variable {X : Type*}

/-- The relational preimage (one-step predecessor set) of a subset `A ⊆ X` along a binary relation
`R : X → X → Prop`, consisting of all `x : X` admitting some `y ∈ A` with `R x y`. -/
@[expose]
def relPreimage (R : X → X → Prop) (A : Set X) : Set X :=
  {x : X | ∃ y ∈ A, R x y}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.relPreimage`. -/
theorem relPreimage_def (R : X → X → Prop) (A : Set X) :
    relPreimage R A = {x : X | ∃ y ∈ A, R x y} :=
  rfl

/-- Membership in `PaperLib.TopologicalSpace.relPreimage R A` holds if and only if some
`R`-successor lies in `A`. -/
@[grind =]
theorem mem_relPreimage_iff {R : X → X → Prop} {A : Set X} {x : X} :
    x ∈ relPreimage R A ↔ ∃ y ∈ A, R x y :=
  Iff.rfl

/-- The relational preimage of the empty set is empty. -/
@[simp]
theorem relPreimage_empty (R : X → X → Prop) :
    relPreimage R (∅ : Set X) = ∅ := by
  ext x
  simp [mem_relPreimage_iff]

/-- The relational preimage of a singleton `{y}` is the set of one-step `R`-predecessors of `y`. -/
@[simp]
theorem relPreimage_singleton (R : X → X → Prop) (y : X) :
    relPreimage R ({y} : Set X) = {x : X | R x y} := by
  ext x
  simp [mem_relPreimage_iff]

/-- `PaperLib.TopologicalSpace.relPreimage R` is monotone with respect to set inclusion. -/
theorem relPreimage_mono {R : X → X → Prop} {A B : Set X} (hAB : A ⊆ B) :
    relPreimage R A ⊆ relPreimage R B :=
  fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, hAB hy, hxy⟩

/-- `PaperLib.TopologicalSpace.relPreimage R` distributes over binary unions. -/
@[simp]
theorem relPreimage_union (R : X → X → Prop) (A B : Set X) :
    relPreimage R (A ∪ B) = relPreimage R A ∪ relPreimage R B := by
  ext x
  simp [mem_relPreimage_iff, or_and_right, exists_or]

/-- `TopologicalSpace.relPreimage R` distributes over arbitrary indexed unions. -/
@[simp]
theorem relPreimage_iUnion {ι : Sort*} (R : X → X → Prop) (f : ι → Set X) :
    relPreimage R (⋃ i, f i) = ⋃ i, relPreimage R (f i) := by
  ext x
  simp only [mem_relPreimage_iff, mem_iUnion]
  exact ⟨fun ⟨y, ⟨i, hy⟩, hxy⟩ ↦ ⟨i, y, hy, hxy⟩, fun ⟨i, y, hy, hxy⟩ ↦ ⟨y, ⟨i, hy⟩, hxy⟩⟩

/-- `TopologicalSpace.relPreimage R` distributes over bounded indexed unions. -/
theorem relPreimage_biUnion {ι : Type*} (R : X → X → Prop) (I : Set ι) (f : ι → Set X) :
    relPreimage R (⋃ i ∈ I, f i) = ⋃ i ∈ I, relPreimage R (f i) := by
  simp only [relPreimage_iUnion]

/-- `TopologicalSpace.relPreimage R` distributes over unions of families of sets. -/
@[simp]
theorem relPreimage_sUnion (R : X → X → Prop) (S : Set (Set X)) :
    relPreimage R (⋃₀ S) = ⋃ A ∈ S, relPreimage R A := by
  simp only [sUnion_eq_biUnion, relPreimage_iUnion]

/-- `TopologicalSpace.relPreimage R` is sub-distributive over binary intersections. -/
theorem relPreimage_inter_subset (R : X → X → Prop) (A B : Set X) :
    relPreimage R (A ∩ B) ⊆ relPreimage R A ∩ relPreimage R B :=
  subset_inter (relPreimage_mono inter_subset_left) (relPreimage_mono inter_subset_right)

/-- `TopologicalSpace.relPreimage R` is sub-distributive over arbitrary indexed intersections. -/
theorem relPreimage_iInter_subset {ι : Sort*} (R : X → X → Prop) (f : ι → Set X) :
    relPreimage R (⋂ i, f i) ⊆ ⋂ i, relPreimage R (f i) :=
  subset_iInter fun i ↦ relPreimage_mono (iInter_subset f i)

/-- `TopologicalSpace.relPreimage R` is sub-distributive over intersections of set families. -/
theorem relPreimage_sInter_subset (R : X → X → Prop) (S : Set (Set X)) :
    relPreimage R (⋂₀ S) ⊆ ⋂ A ∈ S, relPreimage R A :=
  subset_iInter₂ fun _ hA ↦ relPreimage_mono (sInter_subset_of_mem hA)

/-- A subset `C ⊆ X` is forward-invariant under a binary relation `R` if every `R`-transition from a
point of `C` remains in `C`. -/
@[expose]
def IsForwardInvariant (R : X → X → Prop) (C : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ C → R x y → y ∈ C

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsForwardInvariant`. -/
theorem isForwardInvariant_def (R : X → X → Prop) (C : Set X) :
    IsForwardInvariant R C = (∀ ⦃x y : X⦄, x ∈ C → R x y → y ∈ C) :=
  rfl

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsForwardInvariant`. -/
@[grind =]
theorem isForwardInvariant_iff {R : X → X → Prop} {C : Set X} :
    IsForwardInvariant R C ↔ ∀ ⦃x y : X⦄, x ∈ C → R x y → y ∈ C :=
  Iff.rfl

/-- The empty set is forward-invariant under every relation. -/
@[simp]
theorem isForwardInvariant_empty (R : X → X → Prop) :
    IsForwardInvariant R (∅ : Set X) :=
  fun _ _ hx _ ↦ False.elim hx

/-- The whole space `Set.univ` is forward-invariant under every relation. -/
@[simp]
theorem isForwardInvariant_univ (R : X → X → Prop) :
    IsForwardInvariant R (univ : Set X) :=
  fun _ _ _ _ ↦ trivial

/-- The intersection of two forward-invariant subsets is forward-invariant. -/
theorem IsForwardInvariant.inter {R : X → X → Prop} {A B : Set X}
    (hA : IsForwardInvariant R A) (hB : IsForwardInvariant R B) :
    IsForwardInvariant R (A ∩ B) :=
  fun _ _ hx hxy ↦ ⟨hA hx.1 hxy, hB hx.2 hxy⟩

/-- The union of two forward-invariant subsets is forward-invariant. -/
theorem IsForwardInvariant.union {R : X → X → Prop} {A B : Set X}
    (hA : IsForwardInvariant R A) (hB : IsForwardInvariant R B) :
    IsForwardInvariant R (A ∪ B) :=
  fun _ _ hx hxy ↦ hx.elim (fun hxA ↦ Or.inl (hA hxA hxy)) (fun hxB ↦ Or.inr (hB hxB hxy))

/-- The intersection of any family of forward-invariant subsets is forward-invariant. -/
theorem IsForwardInvariant.sInter {R : X → X → Prop} {S : Set (Set X)}
    (hS : ∀ C ∈ S, IsForwardInvariant R C) :
    IsForwardInvariant R (⋂₀ S) :=
  fun _ _ hx hxy C hCS ↦ hS C hCS (hx C hCS) hxy

/-- The union of any family of forward-invariant subsets is forward-invariant. -/
theorem IsForwardInvariant.sUnion {R : X → X → Prop} {S : Set (Set X)}
    (hS : ∀ C ∈ S, IsForwardInvariant R C) :
    IsForwardInvariant R (⋃₀ S) :=
  fun _ _ ⟨C, hCS, hxC⟩ hxy ↦ ⟨C, hCS, hS C hCS hxC hxy⟩

/-- An arbitrary indexed intersection of forward-invariant subsets is forward-invariant. -/
theorem IsForwardInvariant.iInter {ι : Sort*} {R : X → X → Prop} {f : ι → Set X}
    (hf : ∀ i, IsForwardInvariant R (f i)) :
    IsForwardInvariant R (⋂ i, f i) :=
  IsForwardInvariant.sInter (forall_mem_range.mpr hf)

/-- An arbitrary indexed union of forward-invariant subsets is forward-invariant. -/
theorem IsForwardInvariant.iUnion {ι : Sort*} {R : X → X → Prop} {f : ι → Set X}
    (hf : ∀ i, IsForwardInvariant R (f i)) :
    IsForwardInvariant R (⋃ i, f i) :=
  IsForwardInvariant.sUnion (forall_mem_range.mpr hf)

/-- A forward-invariant subset is closed under finite multi-step reachability
`Relation.ReflTransGen R`. -/
theorem IsForwardInvariant.reflTransGen {R : X → X → Prop} {C : Set X}
    (hC : IsForwardInvariant R C) {x y : X} (hx : x ∈ C) (hxy : Relation.ReflTransGen R x y) :
    y ∈ C := by
  induction hxy with
  | refl => exact hx
  | tail _ hbc ih => exact hC ih hbc

/-- A subset `U ⊆ X` is backward-invariant under a binary relation `R` if every `R`-predecessor of a
point of `U` also belongs to `U`. -/
@[expose]
def IsBackwardInvariant (R : X → X → Prop) (U : Set X) : Prop :=
  ∀ ⦃x y : X⦄, y ∈ U → R x y → x ∈ U

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsBackwardInvariant`. -/
theorem isBackwardInvariant_def (R : X → X → Prop) (U : Set X) :
    IsBackwardInvariant R U = (∀ ⦃x y : X⦄, y ∈ U → R x y → x ∈ U) :=
  rfl

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsBackwardInvariant`. -/
@[grind =]
theorem isBackwardInvariant_iff {R : X → X → Prop} {U : Set X} :
    IsBackwardInvariant R U ↔ ∀ ⦃x y : X⦄, y ∈ U → R x y → x ∈ U :=
  Iff.rfl

/-- The empty set is backward-invariant under every relation. -/
@[simp]
theorem isBackwardInvariant_empty (R : X → X → Prop) :
    IsBackwardInvariant R (∅ : Set X) :=
  fun _ _ hy _ ↦ False.elim hy

/-- The whole space `Set.univ` is backward-invariant under every relation. -/
@[simp]
theorem isBackwardInvariant_univ (R : X → X → Prop) :
    IsBackwardInvariant R (univ : Set X) :=
  fun _ _ _ _ ↦ trivial

/-- The intersection of two backward-invariant subsets is backward-invariant. -/
theorem IsBackwardInvariant.inter {R : X → X → Prop} {A B : Set X}
    (hA : IsBackwardInvariant R A) (hB : IsBackwardInvariant R B) :
    IsBackwardInvariant R (A ∩ B) :=
  fun _ _ hy hxy ↦ ⟨hA hy.1 hxy, hB hy.2 hxy⟩

/-- The union of two backward-invariant subsets is backward-invariant. -/
theorem IsBackwardInvariant.union {R : X → X → Prop} {A B : Set X}
    (hA : IsBackwardInvariant R A) (hB : IsBackwardInvariant R B) :
    IsBackwardInvariant R (A ∪ B) :=
  fun _ _ hy hxy ↦ hy.elim (fun hyA ↦ Or.inl (hA hyA hxy)) (fun hyB ↦ Or.inr (hB hyB hxy))

/-- The intersection of any family of backward-invariant subsets is backward-invariant. -/
theorem IsBackwardInvariant.sInter {R : X → X → Prop} {S : Set (Set X)}
    (hS : ∀ U ∈ S, IsBackwardInvariant R U) :
    IsBackwardInvariant R (⋂₀ S) :=
  fun _ _ hy hxy U hUS ↦ hS U hUS (hy U hUS) hxy

/-- The union of any family of backward-invariant subsets is backward-invariant. -/
theorem IsBackwardInvariant.sUnion {R : X → X → Prop} {S : Set (Set X)}
    (hS : ∀ U ∈ S, IsBackwardInvariant R U) :
    IsBackwardInvariant R (⋃₀ S) :=
  fun _ _ ⟨U, hUS, hyU⟩ hxy ↦ ⟨U, hUS, hS U hUS hyU hxy⟩

/-- An arbitrary indexed intersection of backward-invariant subsets is backward-invariant. -/
theorem IsBackwardInvariant.iInter {ι : Sort*} {R : X → X → Prop} {f : ι → Set X}
    (hf : ∀ i, IsBackwardInvariant R (f i)) :
    IsBackwardInvariant R (⋂ i, f i) :=
  IsBackwardInvariant.sInter (forall_mem_range.mpr hf)

/-- An arbitrary indexed union of backward-invariant subsets is backward-invariant. -/
theorem IsBackwardInvariant.iUnion {ι : Sort*} {R : X → X → Prop} {f : ι → Set X}
    (hf : ∀ i, IsBackwardInvariant R (f i)) :
    IsBackwardInvariant R (⋃ i, f i) :=
  IsBackwardInvariant.sUnion (forall_mem_range.mpr hf)

/-- The complement `Cᶜ` of a subset `C ⊆ X` is backward-invariant under `R` if and only if `C` is
forward-invariant under `R`. -/
theorem isBackwardInvariant_compl_iff {R : X → X → Prop} {C : Set X} :
    IsBackwardInvariant R Cᶜ ↔ IsForwardInvariant R C := by
  constructor
  · intro h x y hx hxy
    by_contra hy
    exact h hy hxy hx
  · intro h x y hy hxy hx
    exact hy (h hx hxy)

/-- The complement `Uᶜ` of a subset `U ⊆ X` is forward-invariant under `R` if and only if `U` is
backward-invariant under `R`. -/
theorem isForwardInvariant_compl_iff {R : X → X → Prop} {U : Set X} :
    IsForwardInvariant R Uᶜ ↔ IsBackwardInvariant R U := by
  rw [← isBackwardInvariant_compl_iff, compl_compl]

/-- A subset `U ⊆ X` contains its relational preimage `relPreimage R U` if and only if `U` is
backward-invariant under `R`. -/
theorem relPreimage_subset_iff_isBackwardInvariant {R : X → X → Prop} {U : Set X} :
    relPreimage R U ⊆ U ↔ IsBackwardInvariant R U := by
  constructor
  · exact fun h x y hy hxy ↦ h ⟨y, hy, hxy⟩
  · rintro h x ⟨y, hy, hxy⟩
    exact h hy hxy

/-- A backward-invariant subset is closed under backward multi-step reachability
`Relation.ReflTransGen R`. -/
theorem IsBackwardInvariant.reflTransGen {R : X → X → Prop} {U : Set X}
    (hU : IsBackwardInvariant R U) {x y : X} (hy : y ∈ U) (hxy : Relation.ReflTransGen R x y) :
    x ∈ U := by
  induction hxy with
  | refl => exact hy
  | tail _ hbc ih => exact ih (hU hy hbc)

end RelPreimage

end PaperLib.TopologicalSpace

/-! ### Relational Alexandroff topology -/

namespace PaperLib.Topology

section RelationalTopology

variable {X Y : Type*}

/-- The relational Alexandroff topology on `X` induced by a binary relation `R : X → X → Prop`,
whose open sets are precisely the subsets `U ⊆ X` satisfying
`PaperLib.TopologicalSpace.relPreimage R U ⊆ U` (equivalently, backward `R`-invariant subsets). -/
@[expose, instance_reducible]
def relational {X : Type*} (R : X → X → Prop) : _root_.TopologicalSpace X where
  IsOpen U := TopologicalSpace.relPreimage R U ⊆ U
  isOpen_univ := subset_univ _
  isOpen_inter U V hU hV :=
    (TopologicalSpace.relPreimage_inter_subset R U V).trans (inter_subset_inter hU hV)
  isOpen_sUnion S hS := by
    rw [TopologicalSpace.relPreimage_sUnion]
    exact iUnion₂_subset fun U hUS ↦ (hS U hUS).trans (subset_sUnion_of_mem hUS)

/-- Prop-valued mixin class stating that the ambient topology on `X` coincides with the relational
Alexandroff topology `PaperLib.Topology.relational R`. -/
class IsRelationalTopology {X : Type*} [t : _root_.TopologicalSpace X] (R : X → X → Prop) :
    Prop where
  /-- The ambient topology on `X` equals `PaperLib.Topology.relational R`. -/
  topology_eq : t = relational R

/-- `PaperLib.Topology.relational R` tautologically satisfies
`PaperLib.Topology.IsRelationalTopology R`. -/
instance instIsRelationalTopologyRelational (R : X → X → Prop) :
    @IsRelationalTopology X (relational R) R := by
  let _ := relational R
  exact ⟨rfl⟩

/-- Type synonym for `X` equipped with the relational Alexandroff topology
`PaperLib.Topology.relational R`. -/
@[expose]
def WithRelational {X : Type*} (_R : X → X → Prop) : Type _ := X

namespace WithRelational

variable {R : X → X → Prop}

/-- Identity equivalence from `X` to `PaperLib.Topology.WithRelational R`. -/
@[expose, match_pattern]
def toRelational : X ≃ WithRelational R := Equiv.refl X

/-- Identity equivalence from `PaperLib.Topology.WithRelational R` to `X`. -/
@[expose, match_pattern]
def ofRelational : WithRelational R ≃ X := Equiv.refl X

@[simp]
theorem toRelational_symm : (@toRelational X R).symm = ofRelational := rfl

@[simp]
theorem ofRelational_symm : (@ofRelational X R).symm = toRelational := rfl

@[simp]
theorem toRelational_ofRelational (a : WithRelational R) :
    toRelational (ofRelational a) = a := rfl

@[simp]
theorem ofRelational_toRelational (a : X) :
    ofRelational (toRelational (R := R) a) = a := rfl

theorem toRelational_inj {a b : X} :
    toRelational (R := R) a = toRelational (R := R) b ↔ a = b := Iff.rfl

theorem ofRelational_inj {a b : WithRelational R} :
    ofRelational a = ofRelational b ↔ a = b := Iff.rfl

/-- Recursor for `PaperLib.Topology.WithRelational`. -/
@[expose, elab_as_elim, cases_eliminator, induction_eliminator]
protected def rec {motive : WithRelational R → Sort*}
    (h : ∀ a, motive (toRelational a)) : ∀ a, motive a :=
  fun a ↦ h (ofRelational a)

/-- Lift a binary relation `R : X → X → Prop` to `PaperLib.Topology.WithRelational R`. -/
abbrev rel (R : X → X → Prop) : WithRelational R → WithRelational R → Prop :=
  fun x y ↦ R (ofRelational x) (ofRelational y)

@[simp]
theorem reflTransGen_rel_iff {x y : X} :
    Relation.ReflTransGen (rel R) (toRelational x) (toRelational y) ↔
      Relation.ReflTransGen R x y :=
  Iff.rfl

/-- Transfer `Nonempty` from `X` to `PaperLib.Topology.WithRelational R`. -/
instance instNonempty [Nonempty X] : Nonempty (WithRelational R) := ‹Nonempty X›

/-- Transfer `Inhabited` from `X` to `PaperLib.Topology.WithRelational R`. -/
instance instInhabited [Inhabited X] : Inhabited (WithRelational R) := ‹Inhabited X›

/-- Transfer `Nontrivial` from `X` to `PaperLib.Topology.WithRelational R`. -/
instance instNontrivial [Nontrivial X] : Nontrivial (WithRelational R) := ‹Nontrivial X›

/-- Transfer `Subsingleton` from `X` to `PaperLib.Topology.WithRelational R`. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (WithRelational R) := ‹Subsingleton X›

/-- Transfer `Unique` from `X` to `PaperLib.Topology.WithRelational R`. -/
instance instUnique [Unique X] : Unique (WithRelational R) := ‹Unique X›

/-- Transfer `Finite` from `X` to `PaperLib.Topology.WithRelational R`. -/
instance instFinite [Finite X] : Finite (WithRelational R) := ‹Finite X›

/-- Transfer `Fintype` from `X` to `PaperLib.Topology.WithRelational R`. -/
instance instFintype [Fintype X] : Fintype (WithRelational R) := ‹Fintype X›

/-- Transfer `DecidableEq` from `X` to `PaperLib.Topology.WithRelational R`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (WithRelational R) := ‹DecidableEq X›

end WithRelational

/-- Equip `PaperLib.Topology.WithRelational R` with `PaperLib.Topology.relational R`. -/
instance instTopologicalSpaceWithRelational (R : X → X → Prop) :
    _root_.TopologicalSpace (WithRelational R) :=
  relational R

/-- `PaperLib.Topology.WithRelational R` satisfies `PaperLib.Topology.IsRelationalTopology R`. -/
instance instIsRelationalTopologyWithRelational (R : X → X → Prop) :
    IsRelationalTopology (X := WithRelational R) R :=
  ⟨rfl⟩

/-- `PaperLib.Topology.WithRelational R` satisfies
`PaperLib.Topology.IsRelationalTopology (WithRelational.rel R)`. -/
instance instIsRelationalTopologyWithRelationalRel (R : X → X → Prop) :
    IsRelationalTopology (WithRelational.rel R) :=
  ⟨rfl⟩

namespace IsRelationalTopology

/-- If `X` carries the relational topology of `R`, then `WithRelational R` is canonically
homeomorphic to `X`. -/
@[expose]
def withRelationalHomeomorph (R : X → X → Prop) [_root_.TopologicalSpace X]
    [IsRelationalTopology R] :
    WithRelational R ≃ₜ X :=
  WithRelational.ofRelational.toHomeomorphOfIsInducing
    ⟨IsRelationalTopology.topology_eq (R := R) ▸ induced_id.symm⟩

/-- In a relational topology `Topology.IsRelationalTopology R`, a set `U` is open if and only if
`TopologicalSpace.relPreimage R U ⊆ U`. -/
theorem isOpen_iff (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R] {U : Set X} :
    IsOpen U ↔ TopologicalSpace.relPreimage R U ⊆ U := by
  rw [IsRelationalTopology.topology_eq (R := R)]
  rfl

/-- In a relational topology `Topology.IsRelationalTopology R`, a set `U` is open if and only if it
is backward-invariant under `R`. -/
theorem isOpen_iff_isBackwardInvariant (R : X → X → Prop) [TopologicalSpace X]
    [IsRelationalTopology R] {U : Set X} :
    IsOpen U ↔ TopologicalSpace.IsBackwardInvariant R U :=
  (isOpen_iff R).trans TopologicalSpace.relPreimage_subset_iff_isBackwardInvariant

/-- Every relational topological space is Alexandrov-discrete: arbitrary intersections of open sets
are open. -/
theorem alexandrovDiscrete (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R] :
    AlexandrovDiscrete X where
  isOpen_sInter _ hS :=
    (isOpen_iff_isBackwardInvariant R).mpr
      (TopologicalSpace.IsBackwardInvariant.sInter fun U hUS ↦
        (isOpen_iff_isBackwardInvariant R).mp (hS U hUS))

/-- In a relational topology `Topology.IsRelationalTopology R`, a set `U` is open if and only if it
is backward-invariant under the reflexive-transitive closure `Relation.ReflTransGen R`. -/
theorem isOpen_iff_reflTransGen (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    {U : Set X} :
    IsOpen U ↔ ∀ ⦃x y : X⦄, y ∈ U → Relation.ReflTransGen R x y → x ∈ U :=
  ⟨fun hU _ _ hy hxy ↦ ((isOpen_iff_isBackwardInvariant R).mp hU).reflTransGen hy hxy,
    fun h ↦ (isOpen_iff_isBackwardInvariant R).mpr fun _ _ hy hxy ↦ h hy (.single hxy)⟩

/-- In a relational topology `Topology.IsRelationalTopology R`, a set `C` is closed if and only if
it is forward-invariant under `R`. -/
theorem isClosed_iff_isForwardInvariant (R : X → X → Prop) [TopologicalSpace X]
    [IsRelationalTopology R] {C : Set X} :
    IsClosed C ↔ TopologicalSpace.IsForwardInvariant R C := by
  rw [← isOpen_compl_iff, isOpen_iff_isBackwardInvariant R,
    TopologicalSpace.isBackwardInvariant_compl_iff]

/-- In a relational topology `Topology.IsRelationalTopology R`, a set `C` is closed if and only if
it is forward-invariant under `Relation.ReflTransGen R`. -/
theorem isClosed_iff_reflTransGen (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    {C : Set X} :
    IsClosed C ↔ ∀ ⦃x y : X⦄, x ∈ C → Relation.ReflTransGen R x y → y ∈ C :=
  ⟨fun hC _ _ hx hxy ↦ ((isClosed_iff_isForwardInvariant R).mp hC).reflTransGen hx hxy,
    fun h ↦ (isClosed_iff_isForwardInvariant R).mpr fun _ _ hx hxy ↦ h hx (.single hxy)⟩

/-- In a relational topology `Topology.IsRelationalTopology R`, the topological closure of any
subset `s ⊆ X` is the set of points reachable from `s` via `Relation.ReflTransGen R`. -/
theorem closure_eq (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R] (s : Set X) :
    closure s = {y : X | ∃ x ∈ s, Relation.ReflTransGen R x y} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx ↦ ⟨x, hx, .refl⟩) ?_
    rw [isClosed_iff_isForwardInvariant R]
    exact fun _ _ ⟨x, hx, hxy⟩ hyz ↦ ⟨x, hx, hxy.tail hyz⟩
  · rintro y ⟨x, hx, hxy⟩
    exact ((isClosed_iff_reflTransGen R).mp isClosed_closure) (subset_closure hx) hxy

/-- In a relational topology `Topology.IsRelationalTopology R`, the closure of a singleton `{x}` is
the forward reachability cone `{y : X | Relation.ReflTransGen R x y}`. -/
theorem closure_singleton_eq (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    (x : X) :
    closure ({x} : Set X) = {y : X | Relation.ReflTransGen R x y} := by
  ext y
  simp [closure_eq R]

/-- A point `y` lies in `closure {x}` in `Topology.IsRelationalTopology R` if and only if `y` is
reachable from `x` via `Relation.ReflTransGen R`. -/
theorem mem_closure_singleton_iff (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    {x y : X} :
    y ∈ closure ({x} : Set X) ↔ Relation.ReflTransGen R x y := by
  simp [closure_singleton_eq R]

/-- Specialization `x ⤳ y` in `Topology.IsRelationalTopology R` coincides with multi-step
reachability `Relation.ReflTransGen R x y`. -/
theorem specializes_iff (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    {x y : X} :
    x ⤳ y ↔ Relation.ReflTransGen R x y :=
  specializes_iff_mem_closure.trans (mem_closure_singleton_iff R)

/-- The neighborhood kernel of `{y}` in `Topology.IsRelationalTopology R` is the backward
reachability cone `{x : X | Relation.ReflTransGen R x y}`. -/
theorem nhdsKer_singleton_eq (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    (y : X) :
    nhdsKer ({y} : Set X) = {x : X | Relation.ReflTransGen R x y} := by
  ext x
  simp [mem_nhdsKer_singleton, specializes_iff R]

/-- In `Topology.IsRelationalTopology R`, the neighborhood filter `𝓝 y` is the principal filter
generated by the backward reachability cone `{x : X | Relation.ReflTransGen R x y}`. -/
theorem nhds_eq_principal (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    (y : X) :
    𝓝 y = 𝓟 {x : X | Relation.ReflTransGen R x y} := by
  let _ : AlexandrovDiscrete X := alexandrovDiscrete R
  rw [← principal_nhdsKer_singleton, nhdsKer_singleton_eq R]

/-- A singleton `{x}` is closed in `Topology.IsRelationalTopology R` if and only if `x` has no
outgoing `R`-transitions to points distinct from `x`. -/
theorem isClosed_singleton_iff (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    {x : X} :
    IsClosed ({x} : Set X) ↔ ∀ y, R x y → y = x :=
  (isClosed_iff_isForwardInvariant R).trans
    ⟨fun h _ hxy ↦ mem_singleton_iff.mp (h (mem_singleton x) hxy),
      fun h _ y hz hxy ↦ mem_singleton_iff.mpr (h y (mem_singleton_iff.mp hz ▸ hxy))⟩

/-- The closure of `{x}` equals `{x}` in `Topology.IsRelationalTopology R` if and only if `x` has no
outgoing `R`-transitions to points distinct from `x`. -/
theorem closure_singleton_eq_self_iff (R : X → X → Prop) [TopologicalSpace X]
    [IsRelationalTopology R] {x : X} :
    closure ({x} : Set X) = {x} ↔ ∀ y, R x y → y = x :=
  closure_eq_iff_isClosed.trans (isClosed_singleton_iff R)

/-- Any absorbing state `x` with no outgoing `R`-transitions satisfies `closure {x} = {x}`. -/
theorem closure_singleton_eq_self_of_forall_not_rel (R : X → X → Prop) [TopologicalSpace X]
    [IsRelationalTopology R] {x : X} (hx : ∀ y, ¬ R x y) :
    closure ({x} : Set X) = {x} :=
  (closure_singleton_eq_self_iff R).mpr fun y hxy ↦ False.elim (hx y hxy)

/-- A singleton `{x}` is open in `Topology.IsRelationalTopology R` if and only if `x` has no
incoming `R`-transitions from points distinct from `x`. -/
theorem isOpen_singleton_iff (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    {x : X} :
    IsOpen ({x} : Set X) ↔ ∀ y, R y x → y = x :=
  (isOpen_iff_isBackwardInvariant R).trans
    ⟨fun h _ hyx ↦ mem_singleton_iff.mp (h (mem_singleton x) hyx),
      fun h y _ hz hyx ↦ mem_singleton_iff.mpr (h y (mem_singleton_iff.mp hz ▸ hyx))⟩

/-- Any source state `x` with no incoming `R`-transitions defines an open singleton `{x}`. -/
theorem isOpen_singleton_of_forall_not_rel (R : X → X → Prop) [TopologicalSpace X]
    [IsRelationalTopology R] {x : X} (hx : ∀ y, ¬ R y x) :
    IsOpen ({x} : Set X) :=
  (isOpen_singleton_iff R).mpr fun y hyx ↦ False.elim (hx y hyx)

/-- A singleton `{x}` is clopen in `Topology.IsRelationalTopology R` if and only if every outgoing
or incoming `R`-transition incident to `x` is a self-loop. -/
theorem isClopen_singleton_iff (R : X → X → Prop) [TopologicalSpace X] [IsRelationalTopology R]
    {x : X} :
    IsClopen ({x} : Set X) ↔ (∀ y, R x y → y = x) ∧ (∀ y, R y x → y = x) :=
  ⟨fun h ↦ ⟨(isClosed_singleton_iff R).mp h.1, (isOpen_singleton_iff R).mp h.2⟩,
    fun h ↦ ⟨(isClosed_singleton_iff R).mpr h.1, (isOpen_singleton_iff R).mpr h.2⟩⟩

/-- Any `R`-isolated point `x` with neither outgoing nor incoming `R`-transitions defines a clopen
singleton `{x}`. -/
theorem isClopen_singleton_of_isolated (R : X → X → Prop) [TopologicalSpace X]
    [IsRelationalTopology R] {x : X} (hout : ∀ y, ¬ R x y) (hin : ∀ y, ¬ R y x) :
    IsClopen ({x} : Set X) :=
  ⟨(isClosed_singleton_iff R).mpr fun y hxy ↦ False.elim (hout y hxy),
    isOpen_singleton_of_forall_not_rel R hin⟩

/-- A map `f : X → Y` between relational topological spaces `(X, R)` and `(Y, S)` is continuous if
and only if it sends every one-step `R`-transition to a multi-step `Relation.ReflTransGen S` path.
-/
theorem continuous_iff (R : X → X → Prop) (S : Y → Y → Prop)
    [TopologicalSpace X] [IsRelationalTopology R]
    [TopologicalSpace Y] [IsRelationalTopology S] {f : X → Y} :
    Continuous f ↔ ∀ x y, R x y → Relation.ReflTransGen S (f x) (f y) := by
  constructor
  · intro hf x y hxy
    exact (specializes_iff S).mp (((specializes_iff R).mpr (.single hxy)).map hf)
  · intro h
    rw [continuous_def]
    intro V hV
    rw [isOpen_iff_isBackwardInvariant R]
    intro x y hy hxy
    exact (isOpen_iff_reflTransGen S).mp hV hy (h x y hxy)

/-- Every relation homomorphism (`R x y → S (f x) (f y)`) between relational topological spaces is
continuous. -/
theorem continuous_of_rel (R : X → X → Prop) (S : Y → Y → Prop)
    [TopologicalSpace X] [IsRelationalTopology R]
    [TopologicalSpace Y] [IsRelationalTopology S] {f : X → Y}
    (hf : ∀ x y, R x y → S (f x) (f y)) :
    Continuous f :=
  (continuous_iff R S).mpr fun x y hxy ↦ .single (hf x y hxy)

end IsRelationalTopology

/-- `Topology.WithRelational R` is Alexandrov-discrete for every binary relation `R`. -/
instance instAlexandrovDiscreteWithRelational (R : X → X → Prop) :
    AlexandrovDiscrete (WithRelational R) :=
  IsRelationalTopology.alexandrovDiscrete (WithRelational.rel R)

/-- Two binary relations `R₁` and `R₂` on `X` induce the same relational topology if and only if
they have identical reflexive-transitive closures. -/
theorem relational_eq_iff_reflTransGen_eq {R₁ R₂ : X → X → Prop} :
    relational R₁ = relational R₂ ↔ Relation.ReflTransGen R₁ = Relation.ReflTransGen R₂ := by
  constructor
  · intro h
    ext x y
    have hmem : y ∈ @closure X (relational R₁) {x} ↔ y ∈ @closure X (relational R₂) {x} := by
      rw [h]
    have h₁ := @IsRelationalTopology.mem_closure_singleton_iff X R₁ (relational R₁)
      (@IsRelationalTopology.mk X (relational R₁) R₁ rfl) x y
    have h₂ := @IsRelationalTopology.mem_closure_singleton_iff X R₂ (relational R₂)
      (@IsRelationalTopology.mk X (relational R₂) R₂ rfl) x y
    exact h₁.symm.trans (hmem.trans h₂)
  · intro h
    refine _root_.TopologicalSpace.ext ?_
    ext U
    have h₁ := @IsRelationalTopology.isOpen_iff_reflTransGen X R₁ (relational R₁)
      (@IsRelationalTopology.mk X (relational R₁) R₁ rfl) U
    have h₂ := @IsRelationalTopology.isOpen_iff_reflTransGen X R₂ (relational R₂)
      (@IsRelationalTopology.mk X (relational R₂) R₂ rfl) U
    have hrw : (∀ ⦃x y : X⦄, y ∈ U → Relation.ReflTransGen R₁ x y → x ∈ U) ↔
        (∀ ⦃x y : X⦄, y ∈ U → Relation.ReflTransGen R₂ x y → x ∈ U) := by
      rw [h]
    exact h₁.trans (hrw.trans h₂.symm)

/-- On a preorder `X`, the relational topology of `(· ≤ ·)` coincides with the lower-set topology
`Topology.lowerSet X`. -/
theorem relational_le_eq_lowerSet (X : Type*) [Preorder X] :
    relational ((· ≤ ·) : X → X → Prop) = _root_.Topology.lowerSet X := by
  refine _root_.TopologicalSpace.ext ?_
  ext U
  have h := @IsRelationalTopology.isOpen_iff_isBackwardInvariant X (· ≤ ·) (relational (· ≤ ·))
    (@IsRelationalTopology.mk X (relational (· ≤ ·)) (· ≤ ·) rfl) U
  exact h.trans ⟨fun hU _ _ hxy hy ↦ hU hy hxy, fun hU _ _ hy hxy ↦ hU hxy hy⟩

/-- On a preorder `X`, the relational topology of `(· ≥ ·)` coincides with the upper-set topology
`Topology.upperSet X`. -/
theorem relational_ge_eq_upperSet (X : Type*) [Preorder X] :
    relational ((· ≥ ·) : X → X → Prop) = _root_.Topology.upperSet X := by
  refine _root_.TopologicalSpace.ext ?_
  ext U
  have h := @IsRelationalTopology.isOpen_iff_isBackwardInvariant X (· ≥ ·) (relational (· ≥ ·))
    (@IsRelationalTopology.mk X (relational (· ≥ ·)) (· ≥ ·) rfl) U
  exact h.trans ⟨fun hU _ _ hxy hx ↦ hU hx hxy, fun hU _ _ hy hxy ↦ hU hxy hy⟩

end RelationalTopology

end PaperLib.Topology

/-! ### Global singleton-closure core and Di Maio's $wR_0$ separation axiom -/

namespace PaperLib.TopologicalSpace

/-- The global singleton-closure core $\bigcap_{x \in X} \overline{\{x\}}$ of a topological space
`X`, consisting of all points lying in the closure of every singleton of `X`. -/
@[expose]
def singletonClosureCore (X : Type*) [_root_.TopologicalSpace X] : Set X :=
  ⋂ x : X, closure ({x} : Set X)

/-- Definitional unfolding of `PaperLib.TopologicalSpace.singletonClosureCore`. -/
theorem singletonClosureCore_def (X : Type*) [_root_.TopologicalSpace X] :
    singletonClosureCore X = ⋂ x : X, closure ({x} : Set X) :=
  rfl

/-- Di Maio's $wR_0$ separation axiom (G. Di Maio, "A separation axiom weaker than $R_0$",
*Indian J. Pure Appl. Math.* 16 (1985), no. 4, 373–375): a topological space `X` is a $wR_0$
space if the global intersection of all singleton closures is empty,
$\bigcap_{x \in X} \overline{\{x\}} = \emptyset$. -/
class WR0Space (X : Type*) [_root_.TopologicalSpace X] : Prop where
  /-- In a $wR_0$ space, the intersection of all singleton closures is empty. -/
  iInter_closure_singleton_eq_empty : (⋂ x : X, closure ({x} : Set X)) = ∅

section SingletonClosureCore

variable {X Y : Type*} [_root_.TopologicalSpace X] [_root_.TopologicalSpace Y]

/-- A point `a : X` belongs to `PaperLib.TopologicalSpace.singletonClosureCore X` if and only if
`a` belongs to `closure {x}` for every `x : X`. -/
@[grind =]
theorem mem_singletonClosureCore_iff {a : X} :
    a ∈ singletonClosureCore X ↔ ∀ x : X, a ∈ closure ({x} : Set X) :=
  mem_iInter

/-- A point `a : X` belongs to `TopologicalSpace.singletonClosureCore X` if and only if every point
`x : X` specializes to `a`. -/
theorem mem_singletonClosureCore_iff_forall_specializes {a : X} :
    a ∈ singletonClosureCore X ↔ ∀ x : X, x ⤳ a := by
  simp [mem_singletonClosureCore_iff, ← specializes_iff_mem_closure]

/-- The global singleton-closure core `TopologicalSpace.singletonClosureCore X` is closed in `X`. -/
@[simp]
theorem isClosed_singletonClosureCore : IsClosed (singletonClosureCore X) :=
  isClosed_iInter fun _ ↦ isClosed_closure

/-- A point `a : X` lies in `TopologicalSpace.singletonClosureCore X` if and only if `a` belongs to
every nonempty closed subset of `X`. -/
theorem mem_singletonClosureCore_iff_forall_isClosed_nonempty {a : X} :
    a ∈ singletonClosureCore X ↔ ∀ C : Set X, IsClosed C → C.Nonempty → a ∈ C := by
  rw [mem_singletonClosureCore_iff]
  constructor
  · rintro ha C hC ⟨x, hx⟩
    exact closure_minimal (singleton_subset_iff.mpr hx) hC (ha x)
  · exact fun h x ↦ h (closure {x}) isClosed_closure ⟨x, subset_closure rfl⟩

/-- Eliminator for `TopologicalSpace.singletonClosureCore`: every nonempty closed subset `C ⊆ X`
contains every point of `singletonClosureCore X`. -/
theorem mem_of_isClosed_nonempty_of_mem_singletonClosureCore {a : X} {C : Set X}
    (hC : IsClosed C) (hne : C.Nonempty) (ha : a ∈ singletonClosureCore X) :
    a ∈ C :=
  mem_singletonClosureCore_iff_forall_isClosed_nonempty.mp ha C hC hne

/-- Any two points in `TopologicalSpace.singletonClosureCore X` are topologically inseparable. -/
theorem inseparable_of_mem_singletonClosureCore {a b : X}
    (ha : a ∈ singletonClosureCore X) (hb : b ∈ singletonClosureCore X) :
    Inseparable a b :=
  inseparable_iff_specializes_and.mpr
    ⟨mem_singletonClosureCore_iff_forall_specializes.mp hb a,
      mem_singletonClosureCore_iff_forall_specializes.mp ha b⟩

/-- In a $T_0$ space, `TopologicalSpace.singletonClosureCore X` contains at most one point. -/
theorem subsingleton_singletonClosureCore_of_t0Space [T0Space X] :
    (singletonClosureCore X).Subsingleton :=
  fun _ ha _ hb ↦ (inseparable_of_mem_singletonClosureCore ha hb).eq

/-- Characterization of `TopologicalSpace.WR0Space X` as emptiness of
`TopologicalSpace.singletonClosureCore X`. -/
theorem wr0Space_iff : WR0Space X ↔ singletonClosureCore X = ∅ :=
  ⟨fun h ↦ h.iInter_closure_singleton_eq_empty, fun h ↦ ⟨h⟩⟩

/-- A topological space fails `TopologicalSpace.WR0Space` if and only if
`TopologicalSpace.singletonClosureCore X` is nonempty. -/
theorem not_wr0Space_iff : ¬ WR0Space X ↔ (singletonClosureCore X).Nonempty :=
  wr0Space_iff.not.trans ne_empty_iff_nonempty

end SingletonClosureCore

end PaperLib.TopologicalSpace

namespace PaperLib.Homeomorph

section SingletonClosureCore

variable {X Y : Type*} [_root_.TopologicalSpace X] [_root_.TopologicalSpace Y]

/-- A homeomorphism maps `PaperLib.TopologicalSpace.singletonClosureCore` onto
`PaperLib.TopologicalSpace.singletonClosureCore`. -/
@[simp]
theorem image_singletonClosureCore (e : X ≃ₜ Y) :
    e '' TopologicalSpace.singletonClosureCore X = TopologicalSpace.singletonClosureCore Y := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [TopologicalSpace.mem_singletonClosureCore_iff]
    intro b
    have ha_symm : a ∈ closure ({e.symm b} : Set X) :=
      TopologicalSpace.mem_singletonClosureCore_iff.mp ha (e.symm b)
    have himg : e a ∈ e '' closure ({e.symm b} : Set X) := mem_image_of_mem e ha_symm
    rwa [e.image_closure, image_singleton, e.apply_symm_apply] at himg
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [TopologicalSpace.mem_singletonClosureCore_iff]
    intro x
    have hy_x : y ∈ closure ({e x} : Set Y) :=
      TopologicalSpace.mem_singletonClosureCore_iff.mp hy (e x)
    have himg : e.symm y ∈ e.symm '' closure ({e x} : Set Y) := mem_image_of_mem e.symm hy_x
    rwa [e.symm.image_closure, image_singleton, e.symm_apply_apply] at himg

/-- Membership in `PaperLib.TopologicalSpace.singletonClosureCore` is preserved and reflected by
any homeomorphism. -/
theorem mem_singletonClosureCore_iff (e : X ≃ₜ Y) {a : X} :
    e a ∈ TopologicalSpace.singletonClosureCore Y ↔
      a ∈ TopologicalSpace.singletonClosureCore X := by
  rw [← image_singletonClosureCore e, e.injective.mem_set_image]

/-- Di Maio's $wR_0$ separation axiom is invariant under homeomorphisms. -/
theorem wr0Space_iff (e : X ≃ₜ Y) :
    TopologicalSpace.WR0Space X ↔ TopologicalSpace.WR0Space Y := by
  rw [← not_iff_not, TopologicalSpace.not_wr0Space_iff, TopologicalSpace.not_wr0Space_iff,
    ← image_singletonClosureCore e, image_nonempty]

end SingletonClosureCore

end PaperLib.Homeomorph

namespace PaperLib.TopologicalSpace

section SingletonClosureCore

variable {X Y : Type*} [_root_.TopologicalSpace X] [_root_.TopologicalSpace Y]

/-- Every empty topological space vacuously satisfies `PaperLib.TopologicalSpace.WR0Space`. -/
instance instWR0SpaceOfIsEmpty [IsEmpty X] : WR0Space X :=
  ⟨eq_empty_of_isEmpty _⟩

/-- Every nontrivial $T_1$ topological space satisfies `PaperLib.TopologicalSpace.WR0Space`. -/
theorem wr0Space_of_t1Space_nontrivial [T1Space X] [Nontrivial X] : WR0Space X := by
  rw [wr0Space_iff, eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hax : a = x := by simpa [closure_singleton] using mem_singletonClosureCore_iff.mp ha x
  have hay : a = y := by simpa [closure_singleton] using mem_singletonClosureCore_iff.mp ha y
  exact hxy (hax.symm.trans hay)

/-- Automatic instance deriving `PaperLib.TopologicalSpace.WR0Space` for nontrivial $T_1$ spaces.
-/
instance instWR0SpaceOfT1SpaceNontrivial [T1Space X] [Nontrivial X] : WR0Space X :=
  wr0Space_of_t1Space_nontrivial

/-- Every nonempty subsingleton topological space fails `PaperLib.TopologicalSpace.WR0Space`. -/
theorem not_wr0Space_of_subsingleton [Nonempty X] [Subsingleton X] : ¬ WR0Space X := by
  rw [not_wr0Space_iff]
  obtain ⟨a⟩ := ‹Nonempty X›
  exact ⟨a, mem_singletonClosureCore_iff.mpr fun x ↦ Subsingleton.elim x a ▸ subset_closure rfl⟩

/-- Any topological space with nonempty `PaperLib.TopologicalSpace.singletonClosureCore` is
connected. -/
theorem connectedSpace_of_singletonClosureCore_nonempty (h : (singletonClosureCore X).Nonempty) :
    ConnectedSpace X := by
  obtain ⟨a, ha⟩ := h
  have hpre : PreconnectedSpace X :=
    ⟨isPreconnected_of_forall a fun y _ ↦
      ⟨closure {y}, subset_univ _, mem_singletonClosureCore_iff.mp ha y, subset_closure rfl,
        isPreconnected_singleton.closure⟩⟩
  exact { toPreconnectedSpace := hpre, toNonempty := ⟨a⟩ }

/-- Any topological space that fails `PaperLib.TopologicalSpace.WR0Space` is connected (and in
particular nonempty). -/
theorem connectedSpace_of_not_wr0Space (h : ¬ WR0Space X) : ConnectedSpace X :=
  connectedSpace_of_singletonClosureCore_nonempty (not_wr0Space_iff.mp h)

end SingletonClosureCore

end PaperLib.TopologicalSpace

/-! ### Relational characterization of the singleton-closure core and $wR_0$ -/

namespace PaperLib.Topology.IsRelationalTopology

section RelationalCore

variable {X : Type*}

/-- In a relational topology `PaperLib.Topology.IsRelationalTopology R`, the global
singleton-closure core equals the set of globally `R`-reachable states
`{a : X | ∀ x : X, Relation.ReflTransGen R x a}`. -/
theorem singletonClosureCore_eq (R : X → X → Prop) [_root_.TopologicalSpace X]
    [IsRelationalTopology R] :
    TopologicalSpace.singletonClosureCore X =
      {a : X | ∀ x : X, Relation.ReflTransGen R x a} := by
  ext a
  simp [TopologicalSpace.mem_singletonClosureCore_iff, mem_closure_singleton_iff R]

/-- A point `a : X` belongs to `PaperLib.TopologicalSpace.singletonClosureCore X` in
`PaperLib.Topology.IsRelationalTopology R` if and only if `a` is reachable from every `x : X` via
`Relation.ReflTransGen R`. -/
theorem mem_singletonClosureCore_iff (R : X → X → Prop) [_root_.TopologicalSpace X]
    [IsRelationalTopology R] {a : X} :
    a ∈ TopologicalSpace.singletonClosureCore X ↔ ∀ x : X, Relation.ReflTransGen R x a := by
  simp [singletonClosureCore_eq R]

/-- For a relational topological space `(X, R)`, nonemptiness of `singletonClosureCore X`,
existence of a globally `R`-reachable state, and failure of `PaperLib.TopologicalSpace.WR0Space X`
are equivalent. -/
theorem singletonClosureCore_nonempty_tfae (R : X → X → Prop) [_root_.TopologicalSpace X]
    [IsRelationalTopology R] :
    List.TFAE
      [(TopologicalSpace.singletonClosureCore X).Nonempty,
        ∃ a : X, ∀ x : X, Relation.ReflTransGen R x a,
        ¬ TopologicalSpace.WR0Space X] := by
  tfae_have 1 ↔ 2 := by simp [Set.Nonempty, mem_singletonClosureCore_iff R]
  tfae_have 1 ↔ 3 := TopologicalSpace.not_wr0Space_iff.symm
  tfae_finish

/-- Any two points in `PaperLib.TopologicalSpace.singletonClosureCore X` are mutually reachable via
`Relation.ReflTransGen R`. -/
theorem mutual_reflTransGen_of_mem_singletonClosureCore (R : X → X → Prop)
    [_root_.TopologicalSpace X] [IsRelationalTopology R] {a b : X}
    (ha : a ∈ TopologicalSpace.singletonClosureCore X)
    (hb : b ∈ TopologicalSpace.singletonClosureCore X) :
    Relation.ReflTransGen R a b ∧ Relation.ReflTransGen R b a :=
  ⟨(mem_singletonClosureCore_iff R).mp hb a, (mem_singletonClosureCore_iff R).mp ha b⟩

/-- `PaperLib.TopologicalSpace.singletonClosureCore X` is closed under forward multi-step
reachability `Relation.ReflTransGen R`. -/
theorem mem_singletonClosureCore_of_reflTransGen (R : X → X → Prop) [_root_.TopologicalSpace X]
    [IsRelationalTopology R] {a z : X}
    (ha : a ∈ TopologicalSpace.singletonClosureCore X) (haz : Relation.ReflTransGen R a z) :
    z ∈ TopologicalSpace.singletonClosureCore X :=
  (mem_singletonClosureCore_iff R).mpr fun x ↦
    ((mem_singletonClosureCore_iff R).mp ha x).trans haz

end RelationalCore

end PaperLib.Topology.IsRelationalTopology

/-! ### Concrete nontrivial separation and connectedness witnesses -/

namespace PaperLib.TopologicalSpace

section Witnesses

/-- Equipping `Bool` with the universal relation `fun _ _ ↦ True` yields the indiscrete topology. -/
theorem indiscreteTopology_withRelational_bool_true :
    IndiscreteTopology (Topology.WithRelational (fun (_ _ : Bool) ↦ True)) where
  eq_top := by
    refine _root_.TopologicalSpace.ext ?_
    ext U
    have hopen := Topology.IsRelationalTopology.isOpen_iff_isBackwardInvariant
      (Topology.WithRelational.rel (fun (_ _ : Bool) ↦ True)) (U := U)
    have htop := @IndiscreteTopology.isOpen_iff
      (Topology.WithRelational (fun (_ _ : Bool) ↦ True)) ⊤ (@IndiscreteTopology.mk _ ⊤ rfl) U
    refine hopen.trans (Iff.trans ?_ htop.symm)
    constructor
    · intro hU
      by_cases hne : U.Nonempty
      · obtain ⟨y, hy⟩ := hne
        exact Or.inr (eq_univ_of_forall fun x ↦ hU hy trivial)
      · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
    · rintro (rfl | rfl)
      · exact isBackwardInvariant_empty _
      · exact isBackwardInvariant_univ _

/-- `WithRelational (fun (_ _ : Bool) ↦ True)` satisfies Davis's symmetric-specialization `R0Space`
axiom. -/
theorem r0Space_withRelational_bool_true :
    R0Space (Topology.WithRelational (fun (_ _ : Bool) ↦ True)) where
  specializes_symm :=
    ⟨fun _ _ _ ↦
      (Topology.IsRelationalTopology.specializes_iff
        (Topology.WithRelational.rel (fun (_ _ : Bool) ↦ True))).mpr (.single trivial)⟩

/-- Every point of `WithRelational (fun (_ _ : Bool) ↦ True)` lies in `singletonClosureCore`. -/
theorem singletonClosureCore_withRelational_bool_true :
    singletonClosureCore (Topology.WithRelational (fun (_ _ : Bool) ↦ True)) = univ := by
  ext a
  rw [Topology.IsRelationalTopology.mem_singletonClosureCore_iff
    (Topology.WithRelational.rel (fun (_ _ : Bool) ↦ True))]
  exact ⟨fun _ ↦ trivial, fun _ _ ↦ .single trivial⟩

/-- `WithRelational (fun (_ _ : Bool) ↦ True)` fails `WR0Space`, showing that `R0Space` +
`Nontrivial` does not imply `WR0Space` without `T0Space`. -/
theorem not_wr0Space_withRelational_bool_true :
    ¬ WR0Space (Topology.WithRelational (fun (_ _ : Bool) ↦ True)) := by
  rw [not_wr0Space_iff, singletonClosureCore_withRelational_bool_true]
  exact univ_nonempty

/-- `WithRelational (fun (_ _ : Bool) ↦ True)` is connected. -/
theorem connectedSpace_withRelational_bool_true :
    ConnectedSpace (Topology.WithRelational (fun (_ _ : Bool) ↦ True)) :=
  connectedSpace_of_not_wr0Space not_wr0Space_withRelational_bool_true

/-- There exists a nontrivial `R0Space` that fails `WR0Space`. -/
theorem exists_nontrivial_r0Space_and_not_wr0Space :
    ∃ (X : Type) (t : _root_.TopologicalSpace X),
      Nontrivial X ∧ @R0Space X t ∧ ¬ @WR0Space X t :=
  ⟨Topology.WithRelational (fun (_ _ : Bool) ↦ True), inferInstance, inferInstance,
    r0Space_withRelational_bool_true, not_wr0Space_withRelational_bool_true⟩

/-- Equipping `Bool` with the empty relation `fun _ _ ↦ False` yields the discrete topology. -/
theorem discreteTopology_withRelational_bool_false :
    DiscreteTopology (Topology.WithRelational (fun (_ _ : Bool) ↦ False)) := by
  rw [discreteTopology_iff_forall_isOpen]
  intro U
  rw [Topology.IsRelationalTopology.isOpen_iff_isBackwardInvariant
    (Topology.WithRelational.rel (fun (_ _ : Bool) ↦ False))]
  exact fun _ _ _ h ↦ False.elim h

/-- `WithRelational (fun (_ _ : Bool) ↦ False)` has empty `singletonClosureCore`. -/
theorem singletonClosureCore_withRelational_bool_false :
    singletonClosureCore (Topology.WithRelational (fun (_ _ : Bool) ↦ False)) = ∅ := by
  let _ : DiscreteTopology (Topology.WithRelational (fun (_ _ : Bool) ↦ False)) :=
    discreteTopology_withRelational_bool_false
  exact wr0Space_iff.mp inferInstance

/-- `WithRelational (fun (_ _ : Bool) ↦ False)` satisfies `WR0Space`. -/
theorem wr0Space_withRelational_bool_false :
    WR0Space (Topology.WithRelational (fun (_ _ : Bool) ↦ False)) := by
  let _ : DiscreteTopology (Topology.WithRelational (fun (_ _ : Bool) ↦ False)) :=
    discreteTopology_withRelational_bool_false
  exact inferInstance

/-- `WithRelational (fun (_ _ : Bool) ↦ False)` is disconnected. -/
theorem not_connectedSpace_withRelational_bool_false :
    ¬ ConnectedSpace (Topology.WithRelational (fun (_ _ : Bool) ↦ False)) := by
  let _ : DiscreteTopology (Topology.WithRelational (fun (_ _ : Bool) ↦ False)) :=
    discreteTopology_withRelational_bool_false
  intro hconn
  let t : Topology.WithRelational (fun (_ _ : Bool) ↦ False) :=
    Topology.WithRelational.toRelational true
  let f : Topology.WithRelational (fun (_ _ : Bool) ↦ False) :=
    Topology.WithRelational.toRelational false
  have hcover : (univ : Set (Topology.WithRelational (fun (_ _ : Bool) ↦ False))) ⊆ {t} ∪ {f} := by
    intro x _
    induction x with | h b =>
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨x, -, hxt, hxf⟩ :=
    hconn.isPreconnected_univ {t} {f} (isOpen_discrete _) (isOpen_discrete _) hcover
      ⟨t, trivial, rfl⟩ ⟨f, trivial, rfl⟩
  have htf : t = f := (mem_singleton_iff.mp hxt).symm.trans (mem_singleton_iff.mp hxf)
  exact (by decide : true ≠ false) (Topology.WithRelational.toRelational_inj.mp htf)

/-- Absorbing 3-state relation on `Fin 3` in which every nonzero state `i ≠ 0` transitions directly
to the unique absorbing state `0` (`R i j ↔ i ≠ 0 ∧ j = 0`). -/
@[expose]
def absorbingFin3Rel (i j : Fin 3) : Prop :=
  i ≠ 0 ∧ j = 0

private lemma reflTransGen_absorbingFin3Rel_zero_right (i : Fin 3) :
    Relation.ReflTransGen absorbingFin3Rel i 0 := by
  by_cases hi : i = 0
  · subst hi
    exact .refl
  · exact .single ⟨hi, rfl⟩

private lemma reflTransGen_absorbingFin3Rel_zero_left_iff {a : Fin 3} :
    Relation.ReflTransGen absorbingFin3Rel 0 a ↔ a = 0 := by
  constructor
  · intro h
    have hinv : IsForwardInvariant absorbingFin3Rel ({0} : Set (Fin 3)) := by
      rintro x _ hx ⟨hne, -⟩
      exact False.elim (hne (mem_singleton_iff.mp hx))
    exact mem_singleton_iff.mp (hinv.reflTransGen (mem_singleton 0) h)
  · rintro rfl
    exact .refl

/-- For `absorbingFin3Rel` on `Fin 3`, the global singleton-closure core is `{toRelational 0}`. -/
theorem singletonClosureCore_absorbingFin3 :
    singletonClosureCore (Topology.WithRelational absorbingFin3Rel) =
      {Topology.WithRelational.toRelational 0} := by
  ext a
  induction a with | h a =>
  rw [Topology.IsRelationalTopology.mem_singletonClosureCore_iff
      (Topology.WithRelational.rel absorbingFin3Rel),
    mem_singleton_iff, Topology.WithRelational.toRelational_inj]
  constructor
  · intro h
    have h0 := h (Topology.WithRelational.toRelational 0)
    rw [Topology.WithRelational.reflTransGen_rel_iff] at h0
    exact reflTransGen_absorbingFin3Rel_zero_left_iff.mp h0
  · rintro rfl x
    induction x with | h x =>
    rw [Topology.WithRelational.reflTransGen_rel_iff]
    exact reflTransGen_absorbingFin3Rel_zero_right x

/-- `WithRelational absorbingFin3Rel` fails `WR0Space`. -/
theorem not_wr0Space_absorbingFin3 :
    ¬ WR0Space (Topology.WithRelational absorbingFin3Rel) := by
  rw [not_wr0Space_iff, singletonClosureCore_absorbingFin3]
  exact singleton_nonempty _

/-- `WithRelational absorbingFin3Rel` is connected because its singleton-closure core `{0}` is
nonempty. -/
theorem connectedSpace_absorbingFin3 :
    ConnectedSpace (Topology.WithRelational absorbingFin3Rel) :=
  connectedSpace_of_not_wr0Space not_wr0Space_absorbingFin3

/-- `WithRelational absorbingFin3Rel` is a $T_0$ space. -/
theorem t0Space_absorbingFin3 :
    T0Space (Topology.WithRelational absorbingFin3Rel) := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  induction x with | h x =>
  induction y with | h y =>
  rw [inseparable_iff_specializes_and,
    Topology.IsRelationalTopology.specializes_iff (Topology.WithRelational.rel absorbingFin3Rel),
    Topology.IsRelationalTopology.specializes_iff (Topology.WithRelational.rel absorbingFin3Rel),
    Topology.WithRelational.reflTransGen_rel_iff,
    Topology.WithRelational.reflTransGen_rel_iff] at hxy
  rcases hxy with ⟨h₁, h₂⟩
  have hstep : ∀ {u v : Fin 3}, Relation.ReflTransGen absorbingFin3Rel u v → v = u ∨ v = 0 := by
    intro u v huv
    induction huv with
    | refl => exact Or.inl rfl
    | tail _ hbc _ => exact Or.inr hbc.2
  rcases hstep h₁ with rfl | hy0
  · rfl
  · subst hy0
    have hx0 : x = 0 := reflTransGen_absorbingFin3Rel_zero_left_iff.mp h₂
    rw [hx0]

/-- `WithRelational absorbingFin3Rel` is not an `R0Space` because `1 ⤳ 0` whereas `¬ (0 ⤳ 1)`. -/
theorem not_r0Space_absorbingFin3 :
    ¬ R0Space (Topology.WithRelational absorbingFin3Rel) := by
  intro hr0
  have h10 :
      (Topology.WithRelational.toRelational (R := absorbingFin3Rel) 1) ⤳
        Topology.WithRelational.toRelational 0 :=
    (Topology.IsRelationalTopology.specializes_iff
      (Topology.WithRelational.rel absorbingFin3Rel)).mpr
      (Topology.WithRelational.reflTransGen_rel_iff.mpr (.single ⟨by decide, rfl⟩))
  have h01 : Relation.ReflTransGen absorbingFin3Rel 0 1 :=
    Topology.WithRelational.reflTransGen_rel_iff.mp
      ((Topology.IsRelationalTopology.specializes_iff
        (Topology.WithRelational.rel absorbingFin3Rel)).mp h10.symm)
  have h1eq0 : (1 : Fin 3) = 0 := reflTransGen_absorbingFin3Rel_zero_left_iff.mp h01
  exact (by decide : (1 : Fin 3) ≠ 0) h1eq0

/-- Branching 3-state relation on `Fin 3` in which state `0` transitions to two distinct absorbing
sinks `1` and `2` (`R i j ↔ i = 0 ∧ j ≠ 0`). -/
@[expose]
def branchingFin3Rel (i j : Fin 3) : Prop :=
  i = 0 ∧ j ≠ 0

private lemma closure_singleton_branchingFin3_of_ne_zero {k : Fin 3} (hk : k ≠ 0) :
    closure ({Topology.WithRelational.toRelational (R := branchingFin3Rel) k} :
        Set (Topology.WithRelational branchingFin3Rel)) =
      {Topology.WithRelational.toRelational k} :=
  Topology.IsRelationalTopology.closure_singleton_eq_self_of_forall_not_rel
    (Topology.WithRelational.rel branchingFin3Rel)
    fun _ ⟨h0, _⟩ ↦ hk (by simpa using h0)

/-- `WithRelational branchingFin3Rel` has empty `singletonClosureCore` because `1` and `2` are
distinct absorbing sinks. -/
theorem singletonClosureCore_branchingFin3 :
    singletonClosureCore (Topology.WithRelational branchingFin3Rel) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro a ha
  have ha1 : a = Topology.WithRelational.toRelational 1 := by
    have hmem := mem_singletonClosureCore_iff.mp ha (Topology.WithRelational.toRelational 1)
    rwa [closure_singleton_branchingFin3_of_ne_zero (k := 1) (by decide),
      mem_singleton_iff] at hmem
  have ha2 : a = Topology.WithRelational.toRelational 2 := by
    have hmem := mem_singletonClosureCore_iff.mp ha (Topology.WithRelational.toRelational 2)
    rwa [closure_singleton_branchingFin3_of_ne_zero (k := 2) (by decide),
      mem_singleton_iff] at hmem
  have h12 : (1 : Fin 3) = 2 :=
    Topology.WithRelational.toRelational_inj.mp (ha1.symm.trans ha2)
  exact (by decide : (1 : Fin 3) ≠ 2) h12

/-- `WithRelational branchingFin3Rel` satisfies `WR0Space`. -/
theorem wr0Space_branchingFin3 :
    WR0Space (Topology.WithRelational branchingFin3Rel) :=
  wr0Space_iff.mpr singletonClosureCore_branchingFin3

/-- `WithRelational branchingFin3Rel` is connected despite satisfying `WR0Space`, showing that the
converse of `connectedSpace_of_not_wr0Space` does not hold. -/
theorem connectedSpace_branchingFin3 :
    ConnectedSpace (Topology.WithRelational branchingFin3Rel) := by
  have h0_closure :
      closure ({Topology.WithRelational.toRelational (R := branchingFin3Rel) 0} :
          Set (Topology.WithRelational branchingFin3Rel)) = univ := by
    ext y
    induction y with | h y =>
    simp only [Topology.IsRelationalTopology.mem_closure_singleton_iff
        (Topology.WithRelational.rel branchingFin3Rel),
      Topology.WithRelational.reflTransGen_rel_iff, mem_univ, iff_true]
    by_cases hy : y = 0
    · subst hy
      exact .refl
    · exact Relation.ReflTransGen.single ⟨rfl, hy⟩
  have hpre : PreconnectedSpace (Topology.WithRelational branchingFin3Rel) :=
    ⟨by rw [← h0_closure]; exact isPreconnected_singleton.closure⟩
  exact { toPreconnectedSpace := hpre, toNonempty := inferInstance }

/-- `WithRelational branchingFin3Rel` is a $T_0$ space. -/
theorem t0Space_branchingFin3 :
    T0Space (Topology.WithRelational branchingFin3Rel) := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  induction x with | h x =>
  induction y with | h y =>
  rw [inseparable_iff_specializes_and,
    Topology.IsRelationalTopology.specializes_iff (Topology.WithRelational.rel branchingFin3Rel),
    Topology.IsRelationalTopology.specializes_iff (Topology.WithRelational.rel branchingFin3Rel),
    Topology.WithRelational.reflTransGen_rel_iff,
    Topology.WithRelational.reflTransGen_rel_iff] at hxy
  rcases hxy with ⟨h₁, h₂⟩
  have hstep : ∀ {u v : Fin 3}, Relation.ReflTransGen branchingFin3Rel u v → u = v ∨ u = 0 := by
    intro u v huv
    induction huv with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rcases ih with rfl | hu0
      · exact Or.inr hbc.1
      · exact Or.inr hu0
  rcases hstep h₁ with hxy_eq | hx0
  · exact congrArg Topology.WithRelational.toRelational hxy_eq
  · rcases hstep h₂ with hyx_eq | hy0
    · exact congrArg Topology.WithRelational.toRelational hyx_eq.symm
    · exact congrArg Topology.WithRelational.toRelational (hx0.trans hy0.symm)

/-- `WithRelational branchingFin3Rel` is not a $T_1$ space because `0 ⤳ 1` with `0 ≠ 1`. -/
theorem not_t1Space_branchingFin3 :
    ¬ T1Space (Topology.WithRelational branchingFin3Rel) := by
  intro ht1
  have hclosed : IsClosed ({Topology.WithRelational.toRelational (R := branchingFin3Rel) 0} :
      Set (Topology.WithRelational branchingFin3Rel)) := isClosed_singleton
  have h1eq0 :
      Topology.WithRelational.toRelational (R := branchingFin3Rel) 1 =
        Topology.WithRelational.toRelational 0 :=
    (Topology.IsRelationalTopology.isClosed_singleton_iff
      (Topology.WithRelational.rel branchingFin3Rel)).mp hclosed
      (Topology.WithRelational.toRelational 1) ⟨rfl, by decide⟩
  exact (by decide : (1 : Fin 3) ≠ 0) (Topology.WithRelational.toRelational_inj.mp h1eq0)

end Witnesses

end PaperLib.TopologicalSpace

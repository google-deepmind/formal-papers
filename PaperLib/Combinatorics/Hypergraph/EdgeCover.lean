module

public import Mathlib.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Set.Finite.Powerset
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Edge Covers, Minimal Edge Covers, and Strong Minimality for Hypergraphs

This module develops finite-edge hypergraphs (`Hypergraph.HasFiniteEdges`), the hypergraph of
finite subsets on a vertex set (`Hypergraph.finiteSubsetsOn`), edge covers
(`Hypergraph.IsEdgeCover`), inclusion-minimal edge covers (`Hypergraph.IsMinimalEdgeCover`),
strongly minimal edge covers (`Hypergraph.IsStronglyMinimalEdgeCover`), and concrete non-vacuity
and strict-separation witnesses on `Fin 3` and `Fin 2`.

## Main declarations

- `Hypergraph.HasFiniteEdges`, `Hypergraph.hasFiniteEdges_def`, `Hypergraph.hasFiniteEdges_iff`,
  `Hypergraph.HasFiniteEdges.finite_of_mem`, `Hypergraph.bot_hasFiniteEdges`,
  `Hypergraph.trivialOn_hasFiniteEdges`, `Hypergraph.HasFiniteEdges.of_finite_vertexSet`,
  `Hypergraph.hasFiniteEdges_of_finite`, `Hypergraph.HasFiniteEdges.mono_edgeSet`,
  `Hypergraph.HasFiniteEdges.image`: finite-edge hypergraphs and closure properties.
- `Hypergraph.finiteSubsetsOn`, `Hypergraph.finiteSubsetsOn_vertexSet`,
  `Hypergraph.finiteSubsetsOn_edgeSet`, `Hypergraph.mem_finiteSubsetsOn_edgeSet_iff`,
  `Hypergraph.mem_finiteSubsetsOn_univ_edgeSet_iff`, `Hypergraph.hasFiniteEdges_finiteSubsetsOn`,
  `Hypergraph.sUnion_edgeSet_finiteSubsetsOn`, `Hypergraph.isEdgeCover_singletons_finiteSubsetsOn`:
  the hypergraph of finite subsets of a given vertex set.
- `Hypergraph.IsEdgeCover`, `Hypergraph.isEdgeCover_def`, `Hypergraph.isEdgeCover_iff`,
  `Hypergraph.isEdgeCover_iff_subset_sUnion`, `Hypergraph.isEdgeCover_iff_forall_mem`,
  `Hypergraph.IsEdgeCover.subset_edgeSet`, `Hypergraph.IsEdgeCover.sUnion_eq`,
  `Hypergraph.IsEdgeCover.exists_mem`, `Hypergraph.IsEdgeCover.mono`,
  `Hypergraph.isEdgeCover_edgeSet_iff`, `Hypergraph.exists_isEdgeCover_iff`,
  `Hypergraph.bot_isEdgeCover_iff`, `Hypergraph.trivialOn_isEdgeCover_iff`,
  `Hypergraph.completeOn_isEdgeCover_univ`, `Hypergraph.IsEdgeCover.sdiff_singleton_empty`,
  `Hypergraph.IsEdgeCover.insert_empty`, `Hypergraph.IsEdgeCover.image`,
  `Hypergraph.equiv_image_isEdgeCover_iff`: edge covers and their basic API.
- `Hypergraph.IsMinimalEdgeCover`, `Hypergraph.isMinimalEdgeCover_def`,
  `Hypergraph.isMinimalEdgeCover_iff`, `Hypergraph.IsMinimalEdgeCover.isEdgeCover`,
  `Hypergraph.IsMinimalEdgeCover.eq_of_subset`, `Hypergraph.IsMinimalEdgeCover.not_ssubset`,
  `Hypergraph.IsMinimalEdgeCover.empty_notMem`, `Hypergraph.IsMinimalEdgeCover.nonempty_of_mem`,
  `Hypergraph.IsMinimalEdgeCover.isAntichain`, `Hypergraph.IsMinimalEdgeCover.not_subset_of_ne`,
  `Hypergraph.IsMinimalEdgeCover.union_notMem`,
  `Hypergraph.isMinimalEdgeCover_iff_not_subset_sUnion_erase`,
  `Hypergraph.isMinimalEdgeCover_iff_forall_private_vertex`,
  `Hypergraph.bot_isMinimalEdgeCover_iff`,
  `Hypergraph.IsEdgeCover.exists_isMinimalEdgeCover_subset`,
  `Hypergraph.exists_isMinimalEdgeCover_of_finite`,
  `Hypergraph.equiv_image_isMinimalEdgeCover_iff`: inclusion-minimal edge covers, antichain
  properties, private-vertex characterizations, and finite existence.
- `Hypergraph.IsStronglyMinimalEdgeCover`, `Hypergraph.isStronglyMinimalEdgeCover_def`,
  `Hypergraph.isStronglyMinimalEdgeCover_iff`,
  `Hypergraph.IsStronglyMinimalEdgeCover.isEdgeCover`,
  `Hypergraph.IsStronglyMinimalEdgeCover.card_sdiff_le`,
  `Hypergraph.IsStronglyMinimalEdgeCover.isMinimalEdgeCover`,
  `Hypergraph.bot_isStronglyMinimalEdgeCover_iff`,
  `Hypergraph.IsEdgeCover.isStronglyMinimalEdgeCover_of_finite_le`,
  `Hypergraph.exists_isStronglyMinimalEdgeCover_of_finite`,
  `Hypergraph.exists_isStronglyMinimalEdgeCover_of_finite_vertexSet`,
  `Hypergraph.equiv_image_isStronglyMinimalEdgeCover_iff`: strongly minimal edge covers and
  existence in finite hypergraphs.
- `Hypergraph.starSplitHypergraphFinThree`, `Hypergraph.isStronglyMinimalEdgeCover_univ_fin_three`,
  `Hypergraph.isMinimalEdgeCover_singletons_fin_three`,
  `Hypergraph.not_isStronglyMinimalEdgeCover_singletons_fin_three`,
  `Hypergraph.isolatedHypergraphFinTwo`,
  `Hypergraph.not_exists_isEdgeCover_isolatedHypergraphFinTwo`: non-vacuity and strict-separation
  witnesses on `Fin 3` and `Fin 2`.

## References

* Dominic van der Zypen, *Counterexample to a conjecture of Aharoni and Korman*,
  arXiv:2205.02296 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal

namespace Hypergraph

/-! ### Finite-edge hypergraphs -/

section HasFiniteEdges

variable {V W : Type*}

/-- A hypergraph `H` *has finite edges* if every hyperedge `e ∈ E(H)` is finite. -/
def HasFiniteEdges (H : Hypergraph V) : Prop :=
  ∀ e ∈ E(H), e.Finite

/-- Definitional unfolding of `Hypergraph.HasFiniteEdges`. -/
lemma hasFiniteEdges_def (H : Hypergraph V) :
    H.HasFiniteEdges ↔ ∀ e ∈ E(H), e.Finite := Iff.rfl

/-- Characterization of `Hypergraph.HasFiniteEdges`. -/
@[grind =]
theorem hasFiniteEdges_iff {H : Hypergraph V} :
    H.HasFiniteEdges ↔ ∀ e ∈ E(H), e.Finite := Iff.rfl

/-- Every hyperedge of a finite-edge hypergraph is finite. -/
theorem HasFiniteEdges.finite_of_mem {H : Hypergraph V} (hH : H.HasFiniteEdges) {e : Set V}
    (he : e ∈ E(H)) : e.Finite :=
  hH e he

/-- The empty hypergraph `⊥` has finite edges. -/
@[simp]
theorem bot_hasFiniteEdges : (⊥ : Hypergraph V).HasFiniteEdges := by
  simp [hasFiniteEdges_def]

/-- The edgeless hypergraph `trivialOn s` has finite edges. -/
@[simp]
theorem trivialOn_hasFiniteEdges (s : Set V) : (trivialOn s).HasFiniteEdges := by
  simp [hasFiniteEdges_def]

/-- Every hypergraph with a finite vertex set has finite edges. -/
theorem HasFiniteEdges.of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) :
    H.HasFiniteEdges :=
  fun _ he ↦ hV.subset he.subset_vertexSet

/-- Every hypergraph on a finite vertex type has finite edges. -/
theorem hasFiniteEdges_of_finite [Finite V] (H : Hypergraph V) : H.HasFiniteEdges :=
  HasFiniteEdges.of_finite_vertexSet (Set.toFinite _)

/-- Finite-edge property is downward-closed with respect to inclusion of hyperedge sets. -/
theorem HasFiniteEdges.mono_edgeSet {H H' : Hypergraph V} (hsub : E(H') ⊆ E(H))
    (hH : H.HasFiniteEdges) : H'.HasFiniteEdges :=
  fun _ he ↦ hH.finite_of_mem (hsub he)

/-- Pushing forward a finite-edge hypergraph along any vertex map yields a finite-edge
hypergraph. -/
theorem HasFiniteEdges.image {H : Hypergraph V} (hH : H.HasFiniteEdges) (f : V → W) :
    (H.image f).HasFiniteEdges := by
  rintro _ ⟨e, he, rfl⟩
  exact (hH.finite_of_mem he).image f

end HasFiniteEdges

/-! ### Hypergraph of finite subsets -/

section FiniteSubsetsOn

variable {V : Type*}

/-- The hypergraph on vertex set `s` whose hyperedges are all finite subsets of `s`. -/
def finiteSubsetsOn (s : Set V) : Hypergraph V where
  vertexSet := s
  edgeSet := {e : Set V | e ⊆ s ∧ e.Finite}
  subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ he.1

/-- The vertex set of `finiteSubsetsOn s` is `s`. -/
@[simp]
theorem finiteSubsetsOn_vertexSet (s : Set V) : V(finiteSubsetsOn s) = s := rfl

/-- The hyperedge set of `finiteSubsetsOn s` consists of all finite subsets of `s`. -/
theorem finiteSubsetsOn_edgeSet (s : Set V) :
    E(finiteSubsetsOn s) = {e : Set V | e ⊆ s ∧ e.Finite} := rfl

/-- Membership characterization for `E(finiteSubsetsOn s)`. -/
@[simp, grind =]
theorem mem_finiteSubsetsOn_edgeSet_iff {s e : Set V} :
    e ∈ E(finiteSubsetsOn s) ↔ e ⊆ s ∧ e.Finite := Iff.rfl

/-- Membership characterization for `E(finiteSubsetsOn Set.univ)`. -/
theorem mem_finiteSubsetsOn_univ_edgeSet_iff {e : Set V} :
    e ∈ E(finiteSubsetsOn (Set.univ : Set V)) ↔ e.Finite := by
  simp

/-- Every hypergraph `finiteSubsetsOn s` has finite edges. -/
theorem hasFiniteEdges_finiteSubsetsOn (s : Set V) : (finiteSubsetsOn s).HasFiniteEdges :=
  fun _ he ↦ (mem_finiteSubsetsOn_edgeSet_iff.mp he).2

/-- The union of all hyperedges of `finiteSubsetsOn s` equals `s`. -/
theorem sUnion_edgeSet_finiteSubsetsOn (s : Set V) : ⋃₀ E(finiteSubsetsOn s) = s := by
  refine Set.Subset.antisymm (finiteSubsetsOn s).sUnion_edgeSet_subset_vertexSet ?_
  intro x hx
  exact Set.mem_sUnion_of_mem (Set.mem_singleton x)
    (mem_finiteSubsetsOn_edgeSet_iff.mpr ⟨Set.singleton_subset_iff.mpr hx, Set.finite_singleton x⟩)

end FiniteSubsetsOn

/-! ### Edge covers -/

section IsEdgeCover

variable {V W : Type*}

/-- A collection `K : Set (Set V)` is an *edge cover* of `H` if `K ⊆ E(H)` and every vertex of `H`
is covered by the union of `K` (i.e. `⋃₀ K = V(H)`). -/
def IsEdgeCover (H : Hypergraph V) (K : Set (Set V)) : Prop :=
  K ⊆ E(H) ∧ ⋃₀ K = V(H)

/-- Definitional unfolding of `Hypergraph.IsEdgeCover`. -/
lemma isEdgeCover_def (H : Hypergraph V) (K : Set (Set V)) :
    H.IsEdgeCover K ↔ K ⊆ E(H) ∧ ⋃₀ K = V(H) := Iff.rfl

/-- Characterization of `Hypergraph.IsEdgeCover`. -/
@[grind =]
theorem isEdgeCover_iff {H : Hypergraph V} {K : Set (Set V)} :
    H.IsEdgeCover K ↔ K ⊆ E(H) ∧ ⋃₀ K = V(H) := Iff.rfl

/-- Characterization of `Hypergraph.IsEdgeCover` via `V(H) ⊆ ⋃₀ K`. -/
theorem isEdgeCover_iff_subset_sUnion {H : Hypergraph V} {K : Set (Set V)} :
    H.IsEdgeCover K ↔ K ⊆ E(H) ∧ V(H) ⊆ ⋃₀ K := by
  rw [isEdgeCover_iff]
  refine and_congr_right fun hK ↦ ⟨fun h ↦ h.symm.subset, fun h ↦ Set.Subset.antisymm ?_ h⟩
  exact (Set.sUnion_subset_sUnion hK).trans H.sUnion_edgeSet_subset_vertexSet

/-- Characterization of `Hypergraph.IsEdgeCover` via vertexwise edge containment. -/
theorem isEdgeCover_iff_forall_mem {H : Hypergraph V} {K : Set (Set V)} :
    H.IsEdgeCover K ↔ K ⊆ E(H) ∧ ∀ v ∈ V(H), ∃ e ∈ K, v ∈ e := by
  rw [isEdgeCover_iff_subset_sUnion]
  simp only [Set.subset_def, Set.mem_sUnion]

/-- Every edge cover of `H` is a subset of `E(H)`. -/
theorem IsEdgeCover.subset_edgeSet {H : Hypergraph V} {K : Set (Set V)} (hK : H.IsEdgeCover K) :
    K ⊆ E(H) :=
  hK.1

/-- The union of all hyperedges in an edge cover of `H` equals `V(H)`. -/
theorem IsEdgeCover.sUnion_eq {H : Hypergraph V} {K : Set (Set V)} (hK : H.IsEdgeCover K) :
    ⋃₀ K = V(H) :=
  hK.2

/-- Every vertex of `H` belongs to at least one hyperedge of any edge cover `K`. -/
theorem IsEdgeCover.exists_mem {H : Hypergraph V} {K : Set (Set V)} (hK : H.IsEdgeCover K)
    {v : V} (hv : v ∈ V(H)) : ∃ e ∈ K, v ∈ e :=
  (isEdgeCover_iff_forall_mem.mp hK).2 v hv

/-- Any hyperedge family `K₂ ⊆ E(H)` containing an edge cover `K₁` of `H` is also an edge cover
of `H`. -/
theorem IsEdgeCover.mono {H : Hypergraph V} {K₁ K₂ : Set (Set V)} (hK₁ : H.IsEdgeCover K₁)
    (hsub : K₁ ⊆ K₂) (hE : K₂ ⊆ E(H)) : H.IsEdgeCover K₂ :=
  isEdgeCover_iff_subset_sUnion.mpr
    ⟨hE, (isEdgeCover_iff_subset_sUnion.mp hK₁).2.trans (Set.sUnion_subset_sUnion hsub)⟩

/-- The full hyperedge set `E(H)` is an edge cover of `H` if and only if `⋃₀ E(H) = V(H)`. -/
theorem isEdgeCover_edgeSet_iff (H : Hypergraph V) :
    H.IsEdgeCover E(H) ↔ ⋃₀ E(H) = V(H) := by
  simp [isEdgeCover_def]

/-- A hypergraph `H` admits an edge cover if and only if `⋃₀ E(H) = V(H)`. -/
theorem exists_isEdgeCover_iff (H : Hypergraph V) :
    (∃ K, H.IsEdgeCover K) ↔ ⋃₀ E(H) = V(H) := by
  refine ⟨?_, fun hcov ↦ ⟨E(H), (H.isEdgeCover_edgeSet_iff).mpr hcov⟩⟩
  rintro ⟨K, hK⟩
  exact Set.Subset.antisymm H.sUnion_edgeSet_subset_vertexSet
    (hK.sUnion_eq ▸ Set.sUnion_subset_sUnion hK.subset_edgeSet)

/-- The unique edge cover of `⊥` is `∅`. -/
@[simp]
theorem bot_isEdgeCover_iff {K : Set (Set V)} :
    (⊥ : Hypergraph V).IsEdgeCover K ↔ K = ∅ := by
  rw [isEdgeCover_def, bot_vertexSet, bot_edgeSet, Set.subset_empty_iff]
  exact ⟨fun ⟨rfl, _⟩ ↦ rfl, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- `K` is an edge cover of `trivialOn s` if and only if `s = ∅` and `K = ∅`. -/
@[simp]
theorem trivialOn_isEdgeCover_iff {s : Set V} {K : Set (Set V)} :
    (trivialOn s).IsEdgeCover K ↔ s = ∅ ∧ K = ∅ := by
  rw [isEdgeCover_def, trivialOn_vertexSet, trivialOn_edgeSet, Set.subset_empty_iff]
  constructor
  · rintro ⟨rfl, hs⟩
    rw [Set.sUnion_empty] at hs
    exact ⟨hs.symm, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, Set.sUnion_empty⟩

/-- The singleton family `{s}` is an edge cover of `completeOn s`. -/
theorem completeOn_isEdgeCover_univ (s : Set V) : (completeOn s).IsEdgeCover {s} := by
  refine isEdgeCover_iff.mpr ⟨Set.singleton_subset_iff.mpr ?_, Set.sUnion_singleton s⟩
  simp

/-- Removing the empty set from an edge cover preserves the edge-cover property. -/
theorem IsEdgeCover.sdiff_singleton_empty {H : Hypergraph V} {K : Set (Set V)}
    (hK : H.IsEdgeCover K) : H.IsEdgeCover (K \ {∅}) := by
  refine isEdgeCover_iff.mpr ⟨Set.sdiff_subset.trans hK.subset_edgeSet, ?_⟩
  rw [← hK.sUnion_eq]
  ext x
  simp only [Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨e, ⟨he, _⟩, hxe⟩ ↦ ⟨e, he, hxe⟩,
    fun ⟨e, he, hxe⟩ ↦ ⟨e, ⟨he, fun hemp ↦ by subst hemp; exact hxe⟩, hxe⟩⟩

/-- Inserting the empty set into an edge cover yields an edge cover provided `∅ ∈ E(H)`. -/
theorem IsEdgeCover.insert_empty {H : Hypergraph V} {K : Set (Set V)} (hK : H.IsEdgeCover K)
    (hemp : ∅ ∈ E(H)) : H.IsEdgeCover (insert ∅ K) := by
  refine isEdgeCover_iff.mpr ⟨Set.insert_subset hemp hK.subset_edgeSet, ?_⟩
  rw [Set.sUnion_insert, Set.empty_union, hK.sUnion_eq]

/-- Pushing forward an edge cover `K` of `H` along `f : V → W` yields an edge cover of
`H.image f`. -/
theorem IsEdgeCover.image {H : Hypergraph V} {K : Set (Set V)} (hK : H.IsEdgeCover K)
    (f : V → W) : (H.image f).IsEdgeCover ((Set.image f) '' K) := by
  refine isEdgeCover_iff.mpr ⟨Set.image_mono hK.subset_edgeSet, ?_⟩
  rw [← Set.image_sUnion, hK.sUnion_eq, image_vertexSet]

/-- Equivalence invariance for edge covers. -/
theorem equiv_image_isEdgeCover_iff {H : Hypergraph V} {K : Set (Set V)} (e : V ≃ W) :
    (H.image e).IsEdgeCover ((Set.image e) '' K) ↔ H.IsEdgeCover K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e⟩
  refine isEdgeCover_iff.mpr ⟨?_, ?_⟩
  · have himg : (Set.image e) '' K ⊆ (Set.image e) '' E(H) := h.subset_edgeSet
    exact (Set.image_subset_image_iff (Set.image_injective.mpr e.injective)).mp himg
  · have hs : e '' (⋃₀ K) = e '' V(H) := by
      rw [Set.image_sUnion, h.sUnion_eq, image_vertexSet]
    exact (Set.image_injective.mpr e.injective) hs

private lemma image_image_symm_eq {V W : Type*} (e : V ≃ W) (N : Set (Set W)) :
    (Set.image e) '' ((Set.image e.symm) '' N) = N := by
  ext y
  simp only [Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [Set.image_image] using hx,
    fun hy ↦ ⟨y, hy, by simp [Set.image_image]⟩⟩

/-- The singleton edges on `s` form an edge cover of `finiteSubsetsOn s`. -/
theorem isEdgeCover_singletons_finiteSubsetsOn (s : Set V) :
    (finiteSubsetsOn s).IsEdgeCover (Set.range (fun x : s ↦ ({(x : V)} : Set V))) := by
  refine isEdgeCover_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_finiteSubsetsOn_edgeSet_iff.mpr
      ⟨Set.singleton_subset_iff.mpr x.property, Set.finite_singleton _⟩
  · ext v
    simp only [Set.mem_sUnion, Set.mem_range, finiteSubsetsOn_vertexSet]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hv⟩ ↦ (Set.mem_singleton_iff.mp hv) ▸ x.property,
      fun hv ↦ ⟨{v}, ⟨⟨v, hv⟩, rfl⟩, Set.mem_singleton v⟩⟩

end IsEdgeCover

/-! ### Inclusion-minimal edge covers -/

section IsMinimalEdgeCover

variable {V W : Type*}

/-- A collection `M : Set (Set V)` is an *inclusion-minimal edge cover* of `H` if `M` is minimal
among edge covers of `H` with respect to set inclusion. -/
def IsMinimalEdgeCover (H : Hypergraph V) (M : Set (Set V)) : Prop :=
  Minimal H.IsEdgeCover M

/-- Definitional unfolding of `Hypergraph.IsMinimalEdgeCover`. -/
lemma isMinimalEdgeCover_def (H : Hypergraph V) (M : Set (Set V)) :
    H.IsMinimalEdgeCover M ↔ Minimal H.IsEdgeCover M := Iff.rfl

/-- Characterization of `Hypergraph.IsMinimalEdgeCover` via inclusion minimality among edge covers
of `H`. -/
theorem isMinimalEdgeCover_iff {H : Hypergraph V} {M : Set (Set V)} :
    H.IsMinimalEdgeCover M ↔
      H.IsEdgeCover M ∧ ∀ ⦃M'⦄, H.IsEdgeCover M' → M' ⊆ M → M = M' :=
  minimal_subset_iff

/-- Every inclusion-minimal edge cover of `H` is an edge cover of `H`. -/
theorem IsMinimalEdgeCover.isEdgeCover {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMinimalEdgeCover M) : H.IsEdgeCover M :=
  hM.prop

/-- Any edge cover `M'` contained in an inclusion-minimal edge cover `M` equals `M`. -/
theorem IsMinimalEdgeCover.eq_of_subset {H : Hypergraph V} {M M' : Set (Set V)}
    (hM : H.IsMinimalEdgeCover M) (hM' : H.IsEdgeCover M') (hsub : M' ⊆ M) : M' = M :=
  Minimal.eq_of_subset hM hM' hsub

/-- No edge cover `M'` is a strict subset of an inclusion-minimal edge cover `M`. -/
theorem IsMinimalEdgeCover.not_ssubset {H : Hypergraph V} {M M' : Set (Set V)}
    (hM : H.IsMinimalEdgeCover M) (hM' : H.IsEdgeCover M') : ¬ M' ⊂ M :=
  Minimal.not_ssubset hM hM'

/-- An inclusion-minimal edge cover cannot contain the empty hyperedge `∅`. -/
theorem IsMinimalEdgeCover.empty_notMem {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMinimalEdgeCover M) : ∅ ∉ M :=
  hM.notMem_of_prop_sdiff_singleton hM.isEdgeCover.sdiff_singleton_empty

/-- Every member of an inclusion-minimal edge cover is nonempty. -/
theorem IsMinimalEdgeCover.nonempty_of_mem {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMinimalEdgeCover M) {e : Set V} (he : e ∈ M) : e.Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun h0 ↦ hM.empty_notMem (h0 ▸ he)

/-- Every inclusion-minimal edge cover is an antichain under set inclusion. -/
theorem IsMinimalEdgeCover.isAntichain {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMinimalEdgeCover M) : IsAntichain (· ⊆ ·) M := by
  intro a ha b hb hne hsub
  have hcov : H.IsEdgeCover (M \ {a}) := by
    refine isEdgeCover_iff.mpr ⟨Set.sdiff_subset.trans hM.isEdgeCover.subset_edgeSet, ?_⟩
    rw [← hM.isEdgeCover.sUnion_eq]
    refine Set.Subset.antisymm (Set.sUnion_subset_sUnion Set.sdiff_subset) ?_
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_sUnion.mp hx
    by_cases hea : e = a
    · subst hea
      exact Set.mem_sUnion_of_mem (hsub hxe) ⟨hb, fun hba ↦ hne hba.symm⟩
    · exact Set.mem_sUnion_of_mem hxe ⟨he, hea⟩
  exact hM.notMem_of_prop_sdiff_singleton hcov ha

/-- No two distinct members of an inclusion-minimal edge cover are comparable under `⊆`. -/
theorem IsMinimalEdgeCover.not_subset_of_ne {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMinimalEdgeCover M) {a b : Set V} (ha : a ∈ M) (hb : b ∈ M) (hne : a ≠ b) :
    ¬ a ⊆ b :=
  hM.isAntichain ha hb hne

/-- The union of two distinct members of an inclusion-minimal edge cover never belongs to the
cover. -/
theorem IsMinimalEdgeCover.union_notMem {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMinimalEdgeCover M) {a b : Set V} (ha : a ∈ M) (hb : b ∈ M) (hne : a ≠ b) :
    a ∪ b ∉ M := by
  intro hab
  by_cases ha_eq : a = a ∪ b
  · have hba : b ⊆ a := ha_eq ▸ Set.subset_union_right
    exact hM.not_subset_of_ne hb ha hne.symm hba
  · exact hM.not_subset_of_ne ha hab ha_eq Set.subset_union_left

/-- **Irredundancy characterization of inclusion-minimal edge covers.** `M` is an
inclusion-minimal edge cover of `H` if and only if `M` is an edge cover of `H` and no member
`e ∈ M` is covered by the union of the remaining edges `M \ {e}`. -/
theorem isMinimalEdgeCover_iff_not_subset_sUnion_erase {H : Hypergraph V} {M : Set (Set V)} :
    H.IsMinimalEdgeCover M ↔ H.IsEdgeCover M ∧ ∀ e ∈ M, ¬ e ⊆ ⋃₀ (M \ {e}) := by
  constructor
  · intro hM
    refine ⟨hM.isEdgeCover, fun e he hsub ↦ ?_⟩
    have hcov : H.IsEdgeCover (M \ {e}) := by
      refine isEdgeCover_iff.mpr ⟨Set.sdiff_subset.trans hM.isEdgeCover.subset_edgeSet, ?_⟩
      rw [← hM.isEdgeCover.sUnion_eq]
      refine Set.Subset.antisymm (Set.sUnion_subset_sUnion Set.sdiff_subset) ?_
      intro x hx
      obtain ⟨f, hf, hxf⟩ := Set.mem_sUnion.mp hx
      by_cases hfe : f = e
      · exact hsub (hfe ▸ hxf)
      · exact Set.mem_sUnion_of_mem hxf ⟨hf, hfe⟩
    exact hM.notMem_of_prop_sdiff_singleton hcov he
  · rintro ⟨hcov, hirr⟩
    rw [isMinimalEdgeCover_iff]
    refine ⟨hcov, fun M' hM' hsub ↦ Set.Subset.antisymm ?_ hsub⟩
    intro e he
    by_contra heM'
    have hsub_diff : M' ⊆ M \ {e} := Set.subset_sdiff_singleton hsub heM'
    have hes : e ⊆ ⋃₀ (M \ {e}) := by
      calc e ⊆ ⋃₀ M := Set.subset_sUnion_of_mem he
        _ = V(H) := hcov.sUnion_eq
        _ = ⋃₀ M' := hM'.sUnion_eq.symm
        _ ⊆ ⋃₀ (M \ {e}) := Set.sUnion_subset_sUnion hsub_diff
    exact hirr e he hes

/-- **Private-vertex characterization of inclusion-minimal edge covers.** `M` is an
inclusion-minimal edge cover of `H` if and only if `M` is an edge cover of `H` and every hyperedge
`e ∈ M` contains a private vertex `v ∈ e` belonging to no other hyperedge in `M`. -/
theorem isMinimalEdgeCover_iff_forall_private_vertex {H : Hypergraph V} {M : Set (Set V)} :
    H.IsMinimalEdgeCover M ↔ H.IsEdgeCover M ∧ ∀ e ∈ M, ∃ v ∈ e, ∀ f ∈ M, v ∈ f → f = e := by
  rw [isMinimalEdgeCover_iff_not_subset_sUnion_erase]
  refine and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  simp only [Set.not_subset, Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff, not_exists,
    not_and]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h f hf hvf ↦ by_contra fun hne ↦ h f ⟨hf, hne⟩ hvf,
    fun h f ⟨hf, hne⟩ hvf ↦ hne (h f hf hvf)⟩

/-- The unique inclusion-minimal edge cover of `⊥` is `∅`. -/
@[simp]
theorem bot_isMinimalEdgeCover_iff {M : Set (Set V)} :
    (⊥ : Hypergraph V).IsMinimalEdgeCover M ↔ M = ∅ := by
  refine ⟨fun hM ↦ bot_isEdgeCover_iff.mp hM.isEdgeCover, ?_⟩
  rintro rfl
  rw [isMinimalEdgeCover_iff]
  exact ⟨bot_isEdgeCover_iff.mpr rfl, fun M' _ hsub ↦ (Set.subset_empty_iff.mp hsub).symm⟩

/-- **Finite shrinking to an inclusion-minimal edge cover.** Every finite edge cover `K` of `H`
contains an inclusion-minimal edge cover `M ⊆ K`. -/
theorem IsEdgeCover.exists_isMinimalEdgeCover_subset {H : Hypergraph V} {K : Set (Set V)}
    (hK : H.IsEdgeCover K) (hfin : K.Finite) : ∃ M ⊆ K, H.IsMinimalEdgeCover M := by
  let S : Set (Set (Set V)) := {X : Set (Set V) | X ⊆ K ∧ H.IsEdgeCover X}
  have hSfin : S.Finite := hfin.powerset.subset fun _ hX ↦ hX.1
  have hSne : S.Nonempty := ⟨K, Set.Subset.rfl, hK⟩
  obtain ⟨M, hM⟩ := hSfin.exists_minimal hSne
  refine ⟨M, hM.prop.1, isMinimalEdgeCover_iff.mpr ⟨hM.prop.2, fun M' hM' hsub ↦ ?_⟩⟩
  exact hM.eq_of_superset ⟨hsub.trans hM.prop.1, hM'⟩ hsub

/-- Every hypergraph with finitely many hyperedges and no isolated vertices (`⋃₀ E(H) = V(H)`)
admits an inclusion-minimal edge cover. -/
theorem exists_isMinimalEdgeCover_of_finite {H : Hypergraph V} (hE : E(H).Finite)
    (hcov : ⋃₀ E(H) = V(H)) : ∃ M, H.IsMinimalEdgeCover M :=
  let ⟨M, _, hM⟩ := ((H.isEdgeCover_edgeSet_iff).mpr hcov).exists_isMinimalEdgeCover_subset hE
  ⟨M, hM⟩

/-- Equivalence invariance for inclusion-minimal edge covers. -/
theorem equiv_image_isMinimalEdgeCover_iff {H : Hypergraph V} {M : Set (Set V)} (e : V ≃ W) :
    (H.image e).IsMinimalEdgeCover ((Set.image e) '' M) ↔ H.IsMinimalEdgeCover M := by
  rw [isMinimalEdgeCover_iff, isMinimalEdgeCover_iff, equiv_image_isEdgeCover_iff e]
  refine and_congr_right fun _ ↦ ⟨fun hmin M' hM' hsub ↦ ?_, fun hmin N hN hsub ↦ ?_⟩
  · have himg : (Set.image e) '' M' = (Set.image e) '' M :=
      (hmin (hM'.image e) (Set.image_mono hsub)).symm
    exact ((Set.image_injective.mpr (Set.image_injective.mpr e.injective)) himg).symm
  · let M' : Set (Set V) := (Set.image e.symm) '' N
    have hcomp : (Set.image e) '' M' = N := image_image_symm_eq e N
    have hM'sub : M' ⊆ M := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz, rfl⟩ := hsub hy
      simpa [Set.image_image] using hz
    have hM'cov : H.IsEdgeCover M' :=
      (equiv_image_isEdgeCover_iff e).mp (hcomp.symm ▸ hN)
    have heq : M = M' := hmin hM'cov hM'sub
    rw [heq, hcomp]

end IsMinimalEdgeCover

/-! ### Strongly minimal edge covers -/

section IsStronglyMinimalEdgeCover

variable {V W : Type*}

/-- A collection `M : Set (Set V)` is a *strongly minimal edge cover* of `H` if `M` is an edge
cover of `H` and for every edge cover `K` of `H`, `#(M \ K : Set (Set V)) ≤ #(K \ M : Set (Set V))`.
-/
def IsStronglyMinimalEdgeCover (H : Hypergraph V) (M : Set (Set V)) : Prop :=
  H.IsEdgeCover M ∧ ∀ K : Set (Set V), H.IsEdgeCover K →
    #(M \ K : Set (Set V)) ≤ #(K \ M : Set (Set V))

/-- Definitional unfolding of `Hypergraph.IsStronglyMinimalEdgeCover`. -/
lemma isStronglyMinimalEdgeCover_def (H : Hypergraph V) (M : Set (Set V)) :
    H.IsStronglyMinimalEdgeCover M ↔
      H.IsEdgeCover M ∧ ∀ K : Set (Set V), H.IsEdgeCover K →
        #(M \ K : Set (Set V)) ≤ #(K \ M : Set (Set V)) := Iff.rfl

/-- Characterization of `Hypergraph.IsStronglyMinimalEdgeCover`. -/
@[grind =]
theorem isStronglyMinimalEdgeCover_iff {H : Hypergraph V} {M : Set (Set V)} :
    H.IsStronglyMinimalEdgeCover M ↔
      H.IsEdgeCover M ∧ ∀ K : Set (Set V), H.IsEdgeCover K →
        #(M \ K : Set (Set V)) ≤ #(K \ M : Set (Set V)) := Iff.rfl

/-- Every strongly minimal edge cover of `H` is an edge cover of `H`. -/
theorem IsStronglyMinimalEdgeCover.isEdgeCover {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsStronglyMinimalEdgeCover M) : H.IsEdgeCover M :=
  hM.1

/-- The difference-cardinality comparison property of a strongly minimal edge cover. -/
theorem IsStronglyMinimalEdgeCover.card_sdiff_le {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsStronglyMinimalEdgeCover M) {K : Set (Set V)} (hK : H.IsEdgeCover K) :
    #(M \ K : Set (Set V)) ≤ #(K \ M : Set (Set V)) :=
  hM.2 K hK

/-- Every strongly minimal edge cover of `H` is an inclusion-minimal edge cover of `H`. -/
theorem IsStronglyMinimalEdgeCover.isMinimalEdgeCover {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsStronglyMinimalEdgeCover M) : H.IsMinimalEdgeCover M := by
  rw [isMinimalEdgeCover_iff]
  refine ⟨hM.isEdgeCover, fun K hK hsub ↦ ?_⟩
  have hle := hM.card_sdiff_le hK
  have hKM : K \ M = ∅ := Set.sdiff_eq_empty.mpr hsub
  rw [hKM, Cardinal.mk_set_eq_zero_iff.mpr rfl] at hle
  have hMK : M \ K = ∅ := Cardinal.mk_set_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle)
  exact Set.Subset.antisymm (Set.sdiff_eq_empty.mp hMK) hsub

/-- The unique strongly minimal edge cover of `⊥` is `∅`. -/
@[simp]
theorem bot_isStronglyMinimalEdgeCover_iff {M : Set (Set V)} :
    (⊥ : Hypergraph V).IsStronglyMinimalEdgeCover M ↔ M = ∅ := by
  refine ⟨fun hM ↦ bot_isEdgeCover_iff.mp hM.isEdgeCover, ?_⟩
  rintro rfl
  refine isStronglyMinimalEdgeCover_iff.mpr ⟨bot_isEdgeCover_iff.mpr rfl, fun K _ ↦ ?_⟩
  simp

/-- A finite edge cover of minimum cardinality is strongly minimal. -/
theorem IsEdgeCover.isStronglyMinimalEdgeCover_of_finite_le {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsEdgeCover M) (hfin : M.Finite)
    (hle : ∀ K : Set (Set V), H.IsEdgeCover K → #M ≤ #K) :
    H.IsStronglyMinimalEdgeCover M := by
  refine isStronglyMinimalEdgeCover_iff.mpr ⟨hM, fun K hK ↦ ?_⟩
  have hadd : #(M \ K : Set (Set V)) + #(M ∩ K : Set (Set V)) ≤
      #(K \ M : Set (Set V)) + #(M ∩ K : Set (Set V)) := by
    calc #(M \ K : Set (Set V)) + #(M ∩ K : Set (Set V))
        = #(M \ (M ∩ K) : Set (Set V)) + #(M ∩ K : Set (Set V)) := by
          rw [Set.inter_comm M K, Set.sdiff_inter_self_eq_sdiff]
      _ = #M := Cardinal.mk_sdiff_add_mk Set.inter_subset_left
      _ ≤ #K := hle K hK
      _ = #(K \ (M ∩ K) : Set (Set V)) + #(M ∩ K : Set (Set V)) :=
          (Cardinal.mk_sdiff_add_mk Set.inter_subset_right).symm
      _ = #(K \ M : Set (Set V)) + #(M ∩ K : Set (Set V)) := by
          rw [Set.sdiff_inter_self_eq_sdiff]
  exact (Cardinal.add_le_add_iff_of_lt_aleph0 (hfin.inter_of_left K).mk_lt_aleph0).mp hadd

/-- Every hypergraph with finitely many hyperedges and no isolated vertices (`⋃₀ E(H) = V(H)`)
admits a strongly minimal edge cover. -/
theorem exists_isStronglyMinimalEdgeCover_of_finite {H : Hypergraph V} (hE : E(H).Finite)
    (hcov : ⋃₀ E(H) = V(H)) : ∃ M, H.IsStronglyMinimalEdgeCover M := by
  let S : Set (Set (Set V)) := {K : Set (Set V) | H.IsEdgeCover K}
  have hSfin : S.Finite := hE.powerset.subset fun _ hK ↦ hK.subset_edgeSet
  have hSne : S.Nonempty := ⟨E(H), (H.isEdgeCover_edgeSet_iff).mpr hcov⟩
  obtain ⟨M, hM⟩ := hSfin.exists_minimalFor (fun K : Set (Set V) ↦ #K) S hSne
  exact ⟨M, hM.prop.isStronglyMinimalEdgeCover_of_finite_le (hE.subset hM.prop.subset_edgeSet)
    fun K hK ↦ hM.le hK⟩

/-- Every hypergraph with a finite vertex set and no isolated vertices (`⋃₀ E(H) = V(H)`) admits a
strongly minimal edge cover. -/
theorem exists_isStronglyMinimalEdgeCover_of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite)
    (hcov : ⋃₀ E(H) = V(H)) : ∃ M, H.IsStronglyMinimalEdgeCover M :=
  exists_isStronglyMinimalEdgeCover_of_finite
    (hV.powerset.subset H.edgeSet_subset_powerset_vertexSet) hcov

private lemma lift_mk_image_sdiff_le_iff.{u, v} {V : Type u} {W : Type v} (e : V ≃ W)
    (A B : Set (Set V)) :
    #((Set.image e) '' A \ (Set.image e) '' B : Set (Set W)) ≤
      #((Set.image e) '' B \ (Set.image e) '' A : Set (Set W)) ↔
        #(A \ B : Set (Set V)) ≤ #(B \ A : Set (Set V)) := by
  have hinj : Function.Injective (Set.image e) := Set.image_injective.mpr e.injective
  rw [← Set.image_sdiff hinj, ← Set.image_sdiff hinj]
  rw [← Cardinal.lift_le.{u}, Cardinal.mk_image_eq_lift _ _ hinj,
    Cardinal.mk_image_eq_lift _ _ hinj, Cardinal.lift_le]

/-- Equivalence invariance for strongly minimal edge covers. -/
theorem equiv_image_isStronglyMinimalEdgeCover_iff {H : Hypergraph V} {M : Set (Set V)}
    (e : V ≃ W) :
    (H.image e).IsStronglyMinimalEdgeCover ((Set.image e) '' M) ↔
      H.IsStronglyMinimalEdgeCover M := by
  rw [isStronglyMinimalEdgeCover_iff, isStronglyMinimalEdgeCover_iff,
    equiv_image_isEdgeCover_iff e]
  refine and_congr_right fun _ ↦ ⟨fun hmin K hK ↦ ?_, fun hmin N hN ↦ ?_⟩
  · exact (lift_mk_image_sdiff_le_iff e M K).mp (hmin ((Set.image e) '' K) (hK.image e))
  · let K : Set (Set V) := (Set.image e.symm) '' N
    have hcomp : (Set.image e) '' K = N := image_image_symm_eq e N
    have hK : H.IsEdgeCover K := (equiv_image_isEdgeCover_iff e).mp (hcomp.symm ▸ hN)
    rw [← hcomp]
    exact (lift_mk_image_sdiff_le_iff e M K).mpr (hmin K hK)

end IsStronglyMinimalEdgeCover

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The hypergraph on `Fin 3` with vertex set `Set.univ` and hyperedges
`{{0, 1, 2}, {0}, {1}, {2}}`, witnessing the strict separation between inclusion-minimal and
strongly minimal edge covers. -/
def starSplitHypergraphFinThree : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0}, {1}, {2}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `starSplitHypergraphFinThree` is `Set.univ`. -/
@[simp]
theorem starSplitHypergraphFinThree_vertexSet :
    V(starSplitHypergraphFinThree) = Set.univ := rfl

/-- The hyperedge set of `starSplitHypergraphFinThree` is `{{0, 1, 2}, {0}, {1}, {2}}`. -/
@[simp]
theorem starSplitHypergraphFinThree_edgeSet :
    E(starSplitHypergraphFinThree) = {{0, 1, 2}, {0}, {1}, {2}} := rfl

/-- In `starSplitHypergraphFinThree`, the singleton family `{{0, 1, 2}}` is a strongly minimal
edge cover. -/
theorem isStronglyMinimalEdgeCover_univ_fin_three :
    starSplitHypergraphFinThree.IsStronglyMinimalEdgeCover ({{0, 1, 2}} : Set (Set (Fin 3))) := by
  have hcov : starSplitHypergraphFinThree.IsEdgeCover ({{0, 1, 2}} : Set (Set (Fin 3))) := by
    refine isEdgeCover_iff.mpr ⟨Set.singleton_subset_iff.mpr (Or.inl rfl), ?_⟩
    rw [Set.sUnion_singleton, starSplitHypergraphFinThree_vertexSet]
    ext x
    fin_cases x <;> simp
  refine hcov.isStronglyMinimalEdgeCover_of_finite_le (Set.finite_singleton _) fun K hK ↦ ?_
  rw [Cardinal.mk_singleton]
  obtain ⟨e, heK, -⟩ := hK.exists_mem (Set.mem_univ (0 : Fin 3))
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨e, heK⟩⟩)

/-- In `starSplitHypergraphFinThree`, the three-singleton family `{{0}, {1}, {2}}` is an
inclusion-minimal edge cover. -/
theorem isMinimalEdgeCover_singletons_fin_three :
    starSplitHypergraphFinThree.IsMinimalEdgeCover ({{0}, {1}, {2}} : Set (Set (Fin 3))) := by
  rw [isMinimalEdgeCover_iff_forall_private_vertex]
  refine ⟨isEdgeCover_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · refine Set.insert_subset (Or.inr (Or.inl rfl)) ?_
    refine Set.insert_subset (Or.inr (Or.inr (Or.inl rfl))) ?_
    exact Set.singleton_subset_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  · rw [starSplitHypergraphFinThree_vertexSet]
    ext x
    fin_cases x <;> simp
  · rintro e (rfl | rfl | rfl)
    · refine ⟨0, Set.mem_singleton 0, ?_⟩
      rintro f (rfl | rfl | rfl) h0
      · rfl
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
    · refine ⟨1, Set.mem_singleton 1, ?_⟩
      rintro f (rfl | rfl | rfl) h1
      · exact absurd h1 (by decide)
      · rfl
      · exact absurd h1 (by decide)
    · refine ⟨2, Set.mem_singleton 2, ?_⟩
      rintro f (rfl | rfl | rfl) h2
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · rfl

/-- In `starSplitHypergraphFinThree`, the inclusion-minimal edge cover `{{0}, {1}, {2}}` is not
strongly minimal. -/
theorem not_isStronglyMinimalEdgeCover_singletons_fin_three :
    ¬ starSplitHypergraphFinThree.IsStronglyMinimalEdgeCover
      ({{0}, {1}, {2}} : Set (Set (Fin 3))) := by
  intro hsm
  have hle := hsm.card_sdiff_le isStronglyMinimalEdgeCover_univ_fin_three.isEdgeCover
  have h0_mem : ({0} : Set (Fin 3)) ∈ ({{0}, {1}, {2}} : Set (Set (Fin 3))) \ {{0, 1, 2}} := by
    refine ⟨Or.inl rfl, ?_⟩
    intro heq
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) :=
      heq ▸ (by simp : (1 : Fin 3) ∈ ({0, 1, 2} : Set _))
    simp at h1
  have h1_mem : ({1} : Set (Fin 3)) ∈ ({{0}, {1}, {2}} : Set (Set (Fin 3))) \ {{0, 1, 2}} := by
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    intro heq
    have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) :=
      heq ▸ (by simp : (0 : Fin 3) ∈ ({0, 1, 2} : Set _))
    simp at h0
  have hne : ({0} : Set (Fin 3)) ≠ {1} := by
    intro heq
    have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := heq ▸ Set.mem_singleton 0
    simp at h0
  have htwo : (2 : Cardinal) ≤
      #((({{0}, {1}, {2}} : Set (Set (Fin 3))) \ {{0, 1, 2}}) : Set (Set (Fin 3))) :=
    Cardinal.two_le_iff.mpr ⟨⟨{0}, h0_mem⟩, ⟨{1}, h1_mem⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
  have hone : #((({{0, 1, 2}} : Set (Set (Fin 3))) \ {{0}, {1}, {2}}) : Set (Set (Fin 3))) ≤ 1 := by
    calc #((({{0, 1, 2}} : Set (Set (Fin 3))) \ {{0}, {1}, {2}}) : Set (Set (Fin 3)))
        ≤ #({{0, 1, 2}} : Set (Set (Fin 3))) := Cardinal.mk_le_mk_of_subset Set.sdiff_subset
      _ = 1 := Cardinal.mk_singleton _
  exact Cardinal.one_lt_two.not_ge (htwo.trans (hle.trans hone))

/-- The hypergraph on `Fin 2` with vertex set `Set.univ` and single hyperedge `{{0}}`, leaving
vertex `1` isolated. -/
def isolatedHypergraphFinTwo : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {{0}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `isolatedHypergraphFinTwo` is `Set.univ`. -/
@[simp]
theorem isolatedHypergraphFinTwo_vertexSet :
    V(isolatedHypergraphFinTwo) = Set.univ := rfl

/-- The hyperedge set of `isolatedHypergraphFinTwo` is `{{0}}`. -/
@[simp]
theorem isolatedHypergraphFinTwo_edgeSet :
    E(isolatedHypergraphFinTwo) = {{0}} := rfl

/-- The hypergraph `isolatedHypergraphFinTwo` admits no edge cover. -/
theorem not_exists_isEdgeCover_isolatedHypergraphFinTwo :
    ¬ ∃ K, isolatedHypergraphFinTwo.IsEdgeCover K := by
  rintro ⟨K, hK⟩
  obtain ⟨e, heK, h1e⟩ := hK.exists_mem (Set.mem_univ (1 : Fin 2))
  have he0 : e = {0} := Set.mem_singleton_iff.mp (hK.subset_edgeSet heK)
  rw [he0] at h1e
  simp at h1e

end Witnesses

end Hypergraph

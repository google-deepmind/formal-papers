module

public import PaperLib.Topology.Compactness.Pseudocompact
public import PaperLib.Topology.Instances.ArithmeticTopology

import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Separation-Free Subspace Feeble Compactness, Open-Closure Stability, and Pseudocompact Witnesses

This module develops separation-free subspace theory for feeble compactness
(`TopologicalSpace.IsFeeblyCompact` and `FeeblyCompactSpace`) and pseudocompactness
(`TopologicalSpace.IsPseudocompact`), establishes stability under finite unions, homeomorphisms,
topological embeddings, continuous images, product singleton slices, and closures of open subsets
without any separation axioms, upgrades feeble compactness into pseudometrizable spaces to
compactness of ranges and images, and provides both positive witnesses on `unitInterval` and a
Hausdorff second-countable pseudocompact sharpness witness built from `unitInterval` and
`GolombSpace` whose open-set closure fails to be pseudocompact.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

- `TopologicalSpace.IsFeeblyCompact`, `TopologicalSpace.isFeeblyCompact_def`,
  `TopologicalSpace.isFeeblyCompact_iff`, `TopologicalSpace.isFeeblyCompact_univ_iff`,
  `TopologicalSpace.isFeeblyCompact_univ`, `TopologicalSpace.IsFeeblyCompact.feeblyCompactSpace`,
  `TopologicalSpace.IsFeeblyCompact.isPseudocompact`, `TopologicalSpace.isFeeblyCompact_empty`:
  subspace feeble compactness predicate and foundational API.
- `IsCompact.isFeeblyCompact`, `IsCountablyCompact.isFeeblyCompact`, `FeeblyCompactSpace.union`,
  `TopologicalSpace.IsFeeblyCompact.union`, `TopologicalSpace.IsFeeblyCompact.biUnion_finset`,
  `TopologicalSpace.IsFeeblyCompact.of_homeomorph`, `Homeomorph.isFeeblyCompact_image`,
  `Topology.IsEmbedding.isFeeblyCompact_iff`, `FeeblyCompactSpace.isFeeblyCompact_range`,
  `TopologicalSpace.IsFeeblyCompact.image`,
  `TopologicalSpace.feeblyCompactSpace_prod_singleton_left`,
  `TopologicalSpace.feeblyCompactSpace_prod_singleton_right`,
  `TopologicalSpace.IsPseudocompact.union`: separation-free subspace permanence.
- `FeeblyCompactSpace.closure_of_isOpen`, `TopologicalSpace.IsFeeblyCompact.closure_of_isOpen`,
  `FeeblyCompactSpace.closure_inter_of_isOpen`,
  `TopologicalSpace.IsFeeblyCompact.closure_inter_of_isOpen`: open-closure stability.
- `FeeblyCompactSpace.isCompact_range_of_metrizable`,
  `FeeblyCompactSpace.isCompact_image_of_metrizable`,
  `TopologicalSpace.IsFeeblyCompact.isCompact_image_of_metrizable`: compact images in
  pseudometrizable targets.
- `TopologicalSpace.isFeeblyCompact_univ_unitInterval`,
  `TopologicalSpace.feeblyCompactSpace_prod_singleton_unitInterval`,
  `TopologicalSpace.golombIntervalWitnessSet` and its witness theorems: positive and sharpness
  witnesses on `unitInterval` and `GolombSpace`.

## References

* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped unitInterval

namespace TopologicalSpace

section SubspaceDefs

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is *feebly compact* if $s$, equipped with the
subspace topology, is a feebly compact topological space. -/
@[expose] def IsFeeblyCompact (s : Set X) : Prop := FeeblyCompactSpace s

/-- Definitional unfolding of `TopologicalSpace.IsFeeblyCompact`. -/
lemma isFeeblyCompact_def (s : Set X) : IsFeeblyCompact s = FeeblyCompactSpace s := rfl

/-- Logical equivalence characterizing `TopologicalSpace.IsFeeblyCompact`. -/
@[simp, grind =]
theorem isFeeblyCompact_iff {s : Set X} : IsFeeblyCompact s ↔ FeeblyCompactSpace s := Iff.rfl

/-- Extract the `FeeblyCompactSpace s` typeclass witness from `IsFeeblyCompact s`. -/
theorem IsFeeblyCompact.feeblyCompactSpace {s : Set X} (hs : IsFeeblyCompact s) :
    FeeblyCompactSpace s := hs

/-- Every feebly compact subspace is pseudocompact in the subspace topology. -/
theorem IsFeeblyCompact.isPseudocompact {s : Set X} (hs : IsFeeblyCompact s) :
    IsPseudocompact s := @FeeblyCompactSpace.toIsPseudocompact s _ hs

/-- The whole space `Set.univ : Set X` is feebly compact iff `X` is a feebly compact space. -/
theorem isFeeblyCompact_univ_iff :
    IsFeeblyCompact (Set.univ : Set X) ↔ FeeblyCompactSpace X :=
  isFeeblyCompact_iff.trans (Homeomorph.Set.univ X).feeblyCompactSpace_iff

/-- In any feebly compact space $X$, `Set.univ` is feebly compact. -/
theorem isFeeblyCompact_univ [h : FeeblyCompactSpace X] : IsFeeblyCompact (Set.univ : Set X) :=
  isFeeblyCompact_univ_iff.mpr h

/-- The empty subset of any topological space is feebly compact. -/
theorem isFeeblyCompact_empty : IsFeeblyCompact (∅ : Set X) :=
  isFeeblyCompact_iff.mpr inferInstance

end SubspaceDefs

end TopologicalSpace

open TopologicalSpace

section SubspacePermanence

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every compact subset of a topological space is feebly compact (with no separation axioms). -/
theorem IsCompact.isFeeblyCompact {s : Set X} (hs : IsCompact s) : IsFeeblyCompact s := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  exact isFeeblyCompact_iff.mpr inferInstance

/-- Every countably compact subset of a topological space is feebly compact (with no separation
axioms). -/
theorem IsCountablyCompact.isFeeblyCompact {s : Set X} (hs : IsCountablyCompact s) :
    IsFeeblyCompact s := by
  have : CountablyCompactSpace s := isCountablyCompact_iff_countablyCompactSpace.mp hs
  exact isFeeblyCompact_iff.mpr inferInstance

/-- Separation-free binary union of feebly compact subspaces: if $A$ and $B$ are feebly compact
subspaces of $X$, then $A \cup B$ is feebly compact in the subspace topology. -/
theorem FeeblyCompactSpace.union {A B : Set X} [FeeblyCompactSpace A] [FeeblyCompactSpace B] :
    FeeblyCompactSpace ↥(A ∪ B) := by
  rw [feeblyCompactSpace_iff]
  intro U hUo hUlf
  let iA : A → ↥(A ∪ B) := Set.inclusion subset_union_left
  let iB : B → ↥(A ∪ B) := Set.inclusion subset_union_right
  have hiA : Continuous iA := continuous_inclusion subset_union_left
  have hiB : Continuous iB := continuous_inclusion subset_union_right
  have hfinA : {n : ℕ | (iA ⁻¹' U n).Nonempty}.Finite :=
    FeeblyCompactSpace.finite_nonempty_of_locallyFinite_nat (fun n ↦ iA ⁻¹' U n)
      (fun n ↦ (hUo n).preimage hiA) (hUlf.preimage_continuous hiA)
  have hfinB : {n : ℕ | (iB ⁻¹' U n).Nonempty}.Finite :=
    FeeblyCompactSpace.finite_nonempty_of_locallyFinite_nat (fun n ↦ iB ⁻¹' U n)
      (fun n ↦ (hUo n).preimage hiB) (hUlf.preimage_continuous hiB)
  refine (hfinA.union hfinB).subset fun n ⟨x, hx⟩ ↦ ?_
  rcases x.property with hxA | hxB
  · exact Or.inl ⟨⟨x.val, hxA⟩, hx⟩
  · exact Or.inr ⟨⟨x.val, hxB⟩, hx⟩

/-- Homeomorphisms preserve feeble compactness of subsets. -/
theorem Homeomorph.isFeeblyCompact_image (e : X ≃ₜ Y) {s : Set X} :
    IsFeeblyCompact (e '' s) ↔ IsFeeblyCompact s := by
  rw [TopologicalSpace.isFeeblyCompact_iff, TopologicalSpace.isFeeblyCompact_iff]
  exact (e.image s).feeblyCompactSpace_iff.symm

/-- Topological embeddings preserve and reflect feeble compactness of subsets. -/
theorem Topology.IsEmbedding.isFeeblyCompact_iff {f : X → Y} (hf : Topology.IsEmbedding f)
    {s : Set X} : IsFeeblyCompact (f '' s) ↔ IsFeeblyCompact s := by
  rw [TopologicalSpace.isFeeblyCompact_iff, TopologicalSpace.isFeeblyCompact_iff]
  exact (hf.homeomorphImage s).feeblyCompactSpace_iff.symm

/-- The range of a continuous map from a feebly compact space is feebly compact. -/
theorem FeeblyCompactSpace.isFeeblyCompact_range [FeeblyCompactSpace X] {f : X → Y}
    (hf : Continuous f) : IsFeeblyCompact (Set.range f) :=
  isFeeblyCompact_iff.mpr
    (Set.rangeFactorization_surjective.feeblyCompactSpace hf.rangeFactorization)

/-- **Separation-free open-closure stability of feeble compactness**: if $C$ is a feebly compact
topological space and $G \subseteq C$ is open in $C$, then $\overline{G}$ is feebly compact in
the subspace topology (with zero separation axioms on $C$). -/
theorem FeeblyCompactSpace.closure_of_isOpen {C : Type*} [TopologicalSpace C]
    [FeeblyCompactSpace C] {G : Set C} (hG : IsOpen G) : FeeblyCompactSpace ↥(closure G) := by
  rw [feeblyCompactSpace_iff]
  intro U hUo hUlf
  choose Utilde hUtilde_o hUtilde_eq using fun n ↦ isOpen_induced_iff.mp (hUo n)
  let V : ℕ → Set C := fun n ↦ Utilde n ∩ G
  have hVo : ∀ n, IsOpen (V n) := fun n ↦ (hUtilde_o n).inter hG
  have hVlf : LocallyFinite V := fun c ↦ by
    by_cases hc : c ∈ closure G
    · obtain ⟨W, hWc, hWfin⟩ := hUlf ⟨c, hc⟩
      obtain ⟨W₀, hW₀W, hW₀o, hcW₀⟩ := mem_nhds_iff.mp hWc
      obtain ⟨Wtilde, hWtilde_o, hWtilde_eq⟩ := isOpen_induced_iff.mp hW₀o
      have hcWtilde : c ∈ Wtilde := by
        have hcW₀' : (⟨c, hc⟩ : closure G) ∈ (Subtype.val ⁻¹' Wtilde : Set (closure G)) :=
          hWtilde_eq.symm ▸ hcW₀
        exact hcW₀'
      refine ⟨Wtilde, hWtilde_o.mem_nhds hcWtilde, hWfin.subset fun n ⟨y, hyV, hyWtilde⟩ ↦ ?_⟩
      have hyG : y ∈ G := hyV.2
      have hycl : y ∈ closure G := subset_closure hyG
      refine ⟨⟨y, hycl⟩, ?_, hW₀W ?_⟩
      · have hyUtilde : (⟨y, hycl⟩ : closure G) ∈ Subtype.val ⁻¹' Utilde n := hyV.1
        exact hUtilde_eq n ▸ hyUtilde
      · have hyW₀' : (⟨y, hycl⟩ : closure G) ∈ Subtype.val ⁻¹' Wtilde := hyWtilde
        exact hWtilde_eq ▸ hyW₀'
    · refine ⟨(closure G)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hc,
        finite_empty.subset fun n ⟨y, hyV, hycompl⟩ ↦ False.elim (hycompl (subset_closure hyV.2))⟩
  have hVfin : {n : ℕ | (V n).Nonempty}.Finite :=
    FeeblyCompactSpace.finite_nonempty_of_locallyFinite_nat V hVo hVlf
  refine hVfin.subset fun n ⟨x, hx⟩ ↦ ?_
  have hxUtilde : x.val ∈ Utilde n := by
    have hpre : x ∈ (Subtype.val ⁻¹' Utilde n : Set (closure G)) := hUtilde_eq n ▸ hx
    exact hpre
  exact mem_closure_iff.mp x.property (Utilde n) (hUtilde_o n) hxUtilde

/-- Ambient subspace variant of `FeeblyCompactSpace.closure_of_isOpen`: if $C \subseteq X$ is
feebly compact and $G \subseteq C$ is relatively open in $C$, then $\overline{G} \cap C$ is feebly
compact in $X$ (with zero separation axioms on $X$). -/
theorem FeeblyCompactSpace.closure_inter_of_isOpen {C : Set X} [FeeblyCompactSpace C]
    {G : Set X} (hGC : G ⊆ C) (hG : IsOpen ((↑) ⁻¹' G : Set C)) :
    FeeblyCompactSpace ↥(closure G ∩ C) := by
  let Gc : Set C := (↑) ⁻¹' G
  have hfeeb : FeeblyCompactSpace ↥(closure Gc) := FeeblyCompactSpace.closure_of_isOpen hG
  have himg_Gc : ((↑) : C → X) '' Gc = G := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right, Gc]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hGC hx, hx⟩⟩
  have hmem_amb : ∀ {c : C}, c ∈ closure Gc → c.val ∈ closure G ∩ C := fun {c} hc ↦
    ⟨himg_Gc ▸ (image_closure_subset_closure_image continuous_subtypeVal) (mem_image_of_mem _ hc),
      c.property⟩
  have hmem_cl : ∀ {x : X} (hx : x ∈ closure G ∩ C), (⟨x, hx.2⟩ : C) ∈ closure Gc := by
    intro x ⟨hxG, hxC⟩
    refine mem_closure_iff.mpr fun U hUo hxU ↦ ?_
    obtain ⟨U', hU'o, hU'eq⟩ := isOpen_induced_iff.mp hUo
    have hxU' : x ∈ U' := by
      have hx' : (⟨x, hxC⟩ : C) ∈ Subtype.val ⁻¹' U' := hU'eq ▸ hxU
      exact hx'
    obtain ⟨y, hyU', hyG⟩ := mem_closure_iff.mp hxG U' hU'o hxU'
    exact ⟨⟨y, hGC hyG⟩, hU'eq ▸ hyU', hyG⟩
  let e : ↥(closure Gc) ≃ₜ ↥(closure G ∩ C) :=
    { toFun := fun p ↦ ⟨p.val.val, hmem_amb p.property⟩
      invFun := fun q ↦ ⟨⟨q.val, q.property.2⟩, hmem_cl q.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk fun p ↦ hmem_amb p.property
      continuous_invFun :=
        (continuous_subtypeVal.subtype_mk fun q ↦ q.property.2).subtype_mk fun q ↦ hmem_cl
            q.property }
  exact e.feeblyCompactSpace_iff.mp hfeeb

/-- Continuous maps from a feebly compact space into a pseudometrizable space have compact
range. -/
theorem FeeblyCompactSpace.isCompact_range_of_metrizable [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] [FeeblyCompactSpace X] {f : X → Z} (hf : Continuous f) :
    IsCompact (Set.range f) := by
  have hfeeb : FeeblyCompactSpace (Set.range f) := FeeblyCompactSpace.isFeeblyCompact_range hf
  let _ : PseudoMetricSpace (Set.range f) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Set.range f)
  have : CompactSpace (Set.range f) := CompactSpace.of_paracompactSpace_feeblyCompactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- Continuous maps on a feebly compact subspace into a pseudometrizable space have compact
image. -/
theorem FeeblyCompactSpace.isCompact_image_of_metrizable [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] {s : Set X} [FeeblyCompactSpace s] {f : X → Z}
    (hf : ContinuousOn f s) : IsCompact (f '' s) := by
  have hfeeb : FeeblyCompactSpace ↥(f '' s) := by
    let g : s → f '' s := fun x ↦ ⟨f x.val, mem_image_of_mem f x.property⟩
    have hg_cont : Continuous g := hf.domRestrict.subtype_mk _
    have hg_surj : Surjective g := fun ⟨_, x, hxs, hy⟩ ↦ ⟨⟨x, hxs⟩, Subtype.ext hy⟩
    exact hg_surj.feeblyCompactSpace hg_cont
  let _ : PseudoMetricSpace ↥(f '' s) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric ↥(f '' s)
  have : CompactSpace ↥(f '' s) := CompactSpace.of_paracompactSpace_feeblyCompactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

end SubspacePermanence

namespace TopologicalSpace

section SubspaceAPI

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Separation-free binary union of feebly compact subsets (`IsFeeblyCompact` form). -/
theorem IsFeeblyCompact.union {A B : Set X} (hA : IsFeeblyCompact A) (hB : IsFeeblyCompact B) :
    IsFeeblyCompact (A ∪ B) :=
  @FeeblyCompactSpace.union X _ A B hA hB

/-- Separation-free finite indexed union of feebly compact subsets. -/
theorem IsFeeblyCompact.biUnion_finset {ι : Type*} {s : Finset ι} {A : ι → Set X}
    (hA : ∀ i ∈ s, IsFeeblyCompact (A i)) : IsFeeblyCompact (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using
      (isFeeblyCompact_empty : IsFeeblyCompact (∅ : Set X))
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Any subspace homeomorphic to a feebly compact space is feebly compact. -/
theorem IsFeeblyCompact.of_homeomorph {K : Type*} [TopologicalSpace K] [FeeblyCompactSpace K]
    {s : Set X} (e : K ≃ₜ s) : IsFeeblyCompact s :=
  isFeeblyCompact_iff.mpr (e.feeblyCompactSpace_iff.mp inferInstance)

/-- The image of a feebly compact subset under a map continuous on that subset is feebly compact
(with no separation axioms). -/
theorem IsFeeblyCompact.image {s : Set X} (hs : IsFeeblyCompact s) {f : X → Y}
    (hf : ContinuousOn f s) : IsFeeblyCompact (f '' s) := by
  have : FeeblyCompactSpace s := hs
  let g : s → f '' s := fun x ↦ ⟨f x.val, mem_image_of_mem f x.property⟩
  have hg_cont : Continuous g := hf.domRestrict.subtype_mk _
  have hg_surj : Surjective g := by
    rintro ⟨y, x, hxs, rfl⟩
    exact ⟨⟨x, hxs⟩, rfl⟩
  exact isFeeblyCompact_iff.mpr (hg_surj.feeblyCompactSpace hg_cont)

/-- For any feebly compact space $Y$ and point $a \in X$, the vertical slice $\{a\} \times Y$ is
feebly compact in $X \times Y$ (with no separation axioms on $X$ or $Y$). -/
theorem feeblyCompactSpace_prod_singleton_left [FeeblyCompactSpace Y] (a : X) :
    FeeblyCompactSpace ↥(({a} : Set X) ×ˢ (Set.univ : Set Y)) := by
  let e : Y ≃ₜ ↥(({a} : Set X) ×ˢ (Set.univ : Set Y)) :=
    { toFun := fun y ↦ ⟨(a, y), rfl, trivial⟩
      invFun := fun p ↦ p.val.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext (mem_singleton_iff.mp p.property.1).symm rfl)
      continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_snd.comp continuous_subtypeVal }
  exact e.feeblyCompactSpace_iff.mp inferInstance

/-- For any feebly compact space $X$ and point $b \in Y$, the horizontal slice $X \times \{b\}$ is
feebly compact in $X \times Y$ (with no separation axioms on $X$ or $Y$). -/
theorem feeblyCompactSpace_prod_singleton_right [FeeblyCompactSpace X] (b : Y) :
    FeeblyCompactSpace ↥((Set.univ : Set X) ×ˢ ({b} : Set Y)) := by
  let e : X ≃ₜ ↥((Set.univ : Set X) ×ˢ ({b} : Set Y)) :=
    { toFun := fun x ↦ ⟨(x, b), trivial, rfl⟩
      invFun := fun p ↦ p.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (mem_singleton_iff.mp p.property.2).symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtypeVal }
  exact e.feeblyCompactSpace_iff.mp inferInstance

/-- `IsFeeblyCompact` formulation of `FeeblyCompactSpace.closure_of_isOpen`. -/
theorem IsFeeblyCompact.closure_of_isOpen {C : Type*} [TopologicalSpace C]
    [FeeblyCompactSpace C] {G : Set C} (hG : IsOpen G) : IsFeeblyCompact (closure G) :=
  FeeblyCompactSpace.closure_of_isOpen hG

/-- `IsFeeblyCompact` ambient subspace variant of `FeeblyCompactSpace.closure_inter_of_isOpen`. -/
theorem IsFeeblyCompact.closure_inter_of_isOpen {C : Set X} (hC : IsFeeblyCompact C)
    {G : Set X} (hGC : G ⊆ C) (hG : IsOpen ((↑) ⁻¹' G : Set C)) :
    IsFeeblyCompact (closure G ∩ C) :=
  @FeeblyCompactSpace.closure_inter_of_isOpen X _ C hC G hGC hG

/-- `IsFeeblyCompact` formulation of `FeeblyCompactSpace.isCompact_image_of_metrizable`. -/
theorem IsFeeblyCompact.isCompact_image_of_metrizable [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] {s : Set X} (hs : IsFeeblyCompact s) {f : X → Z}
    (hf : ContinuousOn f s) : IsCompact (f '' s) :=
  @FeeblyCompactSpace.isCompact_image_of_metrizable X Z _ _ _ s hs f hf

/-- Separation-free binary union of pseudocompact subspaces: if $A$ and $B$ are pseudocompact
subspaces of $X$, then $A \cup B$ is pseudocompact in the subspace topology. -/
theorem IsPseudocompact.union {A B : Set X} [IsPseudocompact A] [IsPseudocompact B] :
    IsPseudocompact ↥(A ∪ B) := by
  rw [isPseudocompact_iff]
  intro f
  let iA : C(A, ↥(A ∪ B)) := ⟨Set.inclusion subset_union_left, continuous_inclusion _⟩
  let iB : C(B, ↥(A ∪ B)) := ⟨Set.inclusion subset_union_right, continuous_inclusion _⟩
  have hrange : Set.range f = Set.range (f.comp iA) ∪ Set.range (f.comp iB) := by
    ext r
    simp only [Set.mem_range, ContinuousMap.comp_apply, Set.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hxA | hxB⟩, rfl⟩
      · exact Or.inl ⟨⟨x, hxA⟩, rfl⟩
      · exact Or.inr ⟨⟨x, hxB⟩, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨iA x, rfl⟩
      · exact ⟨iB x, rfl⟩
  rw [hrange]
  exact (IsPseudocompact.isBounded_range (f.comp iA)).union
    (IsPseudocompact.isBounded_range (f.comp iB))

end SubspaceAPI

section Witnesses

private lemma continuous_golombSpace_real_const (f : C(GolombSpace, ℝ)) (y₁ y₂ : GolombSpace) :
    f y₁ = f y₂ := by
  by_contra hne
  let d : ℝ := dist (f y₁) (f y₂)
  have hd : 0 < d := dist_pos.mpr hne
  let U₁ : Set GolombSpace := f ⁻¹' Metric.ball (f y₁) (d / 3)
  let U₂ : Set GolombSpace := f ⁻¹' Metric.ball (f y₂) (d / 3)
  have hU₁o : IsOpen U₁ := Metric.isOpen_ball.preimage f.continuous
  have hU₂o : IsOpen U₂ := Metric.isOpen_ball.preimage f.continuous
  have hU₁ne : U₁.Nonempty := ⟨y₁, Metric.mem_ball_self (by positivity)⟩
  have hU₂ne : U₂.Nonempty := ⟨y₂, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨z, hz⟩ := GolombSpace.inter_closure_nonempty_of_isOpen {true, false}
    (fun b ↦ if b then U₁ else U₂) (fun b _ ↦ by cases b <;> assumption)
    (fun b _ ↦ by cases b <;> assumption)
  have hz₁ : z ∈ closure U₁ := by simpa using mem_iInter₂.mp hz true (by simp)
  have hz₂ : z ∈ closure U₂ := by simpa using mem_iInter₂.mp hz false (by simp)
  have hcl₁ : f z ∈ Metric.closedBall (f y₁) (d / 3) := by
    have hsub : f '' closure U₁ ⊆ Metric.closedBall (f y₁) (d / 3) :=
      (image_closure_subset_closure_image f.continuous).trans
        (closure_minimal ((image_preimage_subset _ _).trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall)
    exact hsub (mem_image_of_mem f hz₁)
  have hcl₂ : f z ∈ Metric.closedBall (f y₂) (d / 3) := by
    have hsub : f '' closure U₂ ⊆ Metric.closedBall (f y₂) (d / 3) :=
      (image_closure_subset_closure_image f.continuous).trans
        (closure_minimal ((image_preimage_subset _ _).trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall)
    exact hsub (mem_image_of_mem f hz₂)
  have h1 : dist (f y₁) (f z) ≤ d / 3 := by
    simpa [Metric.mem_closedBall, dist_comm] using hcl₁
  have h2 : dist (f z) (f y₂) ≤ d / 3 := Metric.mem_closedBall.mp hcl₂
  linarith [dist_triangle (f y₁) (f z) (f y₂)]

private lemma secondCountableTopology_golombSpace : SecondCountableTopology GolombSpace := by
  have hcnt : GolombSpace.golombBasis.Countable := by
    have himg : GolombSpace.golombBasis ⊆
        Set.range (fun p : ℕ+ × ℕ+ ↦ GolombSpace.arithProg p.1 p.2) := by
      rintro U hU
      rw [GolombSpace.mem_golombBasis_iff] at hU
      rcases hU with ⟨a, b, _, rfl⟩
      exact ⟨(a, b), rfl⟩
    exact (countable_range _).mono himg
  exact ⟨⟨GolombSpace.golombBasis, hcnt,
    GolombSpace.isTopologicalBasis_golombBasis.eq_generateFrom⟩⟩

/-- Positive witness: `Set.univ` in `unitInterval` is feebly compact. -/
theorem isFeeblyCompact_univ_unitInterval : IsFeeblyCompact (Set.univ : Set unitInterval) :=
  isFeeblyCompact_univ

/-- Positive witness: for any point $a \in [0, 1]$, the vertical slice $\{a\} \times [0, 1]$ is
feebly compact in $[0, 1] \times [0, 1]$ in the subspace topology. -/
theorem feeblyCompactSpace_prod_singleton_unitInterval (a : unitInterval) :
    FeeblyCompactSpace ↥(({a} : Set unitInterval) ×ˢ (Set.univ : Set unitInterval)) :=
  feeblyCompactSpace_prod_singleton_left a

/-- The subspace $X = \{(0, p_0)\} \cup ((0, 1] \times \mathrm{GolombSpace})$ inside
`unitInterval × GolombSpace`, where $p_0 = \mathrm{GolombSpace.ofNat}\ 1$. -/
def golombIntervalWitnessSet : Set (unitInterval × GolombSpace) :=
  {((0 : unitInterval), GolombSpace.ofNat 1)} ∪ (Set.Ioc (0 : unitInterval) 1 ×ˢ Set.univ)

/-- Definitional unfolding of `TopologicalSpace.golombIntervalWitnessSet`. -/
lemma golombIntervalWitnessSet_def : golombIntervalWitnessSet =
    {((0 : unitInterval), GolombSpace.ofNat 1)} ∪ (Set.Ioc (0 : unitInterval) 1 ×ˢ Set.univ) := by
  rfl

/-- Membership characterization for `TopologicalSpace.golombIntervalWitnessSet`. -/
@[simp, grind =] theorem mem_golombIntervalWitnessSet_iff {p : unitInterval × GolombSpace} :
    p ∈ golombIntervalWitnessSet ↔
      (p.1 = 0 ∧ p.2 = GolombSpace.ofNat 1) ∨ (0 : unitInterval) < p.1 := by
  simp only [golombIntervalWitnessSet_def, Set.mem_union, Set.mem_singleton_iff,
    Prod.ext_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
  exact or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, p.1.property.2⟩⟩

/-- For every $t \in [0, 1]$, $(t, \mathrm{GolombSpace.ofNat}\ 1)$ lies in
`TopologicalSpace.golombIntervalWitnessSet`. -/
theorem mem_golombIntervalWitnessSet_ofNat_one (t : unitInterval) :
    (t, GolombSpace.ofNat 1) ∈ golombIntervalWitnessSet := by
  rw [mem_golombIntervalWitnessSet_iff]
  rcases eq_or_ne t 0 with rfl | ht
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (lt_of_le_of_ne t.property.1 (by simpa [Subtype.ext_iff] using ht.symm))

/-- `TopologicalSpace.golombIntervalWitnessSet` is nontrivial. -/
theorem nontrivial_golombIntervalWitnessSet : Nontrivial golombIntervalWitnessSet :=
  ⟨⟨((0 : unitInterval), GolombSpace.ofNat 1), mem_golombIntervalWitnessSet_ofNat_one 0⟩,
    ⟨((1 : unitInterval), GolombSpace.ofNat 1), mem_golombIntervalWitnessSet_ofNat_one 1⟩,
    fun h ↦ zero_ne_one (congrArg (fun p : golombIntervalWitnessSet ↦ p.val.1) h)⟩

/-- `TopologicalSpace.golombIntervalWitnessSet` is Hausdorff (`T2Space`). -/
theorem t2Space_golombIntervalWitnessSet : T2Space golombIntervalWitnessSet := inferInstance

/-- `TopologicalSpace.golombIntervalWitnessSet` is second-countable. -/
theorem secondCountableTopology_golombIntervalWitnessSet :
    SecondCountableTopology golombIntervalWitnessSet := by
  let _ : SecondCountableTopology GolombSpace := secondCountableTopology_golombSpace
  exact inferInstance

/-- `TopologicalSpace.golombIntervalWitnessSet` is pseudocompact: every continuous real-valued
function is constant on each vertical slice $\{t\} \times \mathrm{GolombSpace}$ ($t > 0$) by
superconnectedness of `GolombSpace`, and hence has the same range as its restriction to
`unitInterval × {p₀}`. -/
theorem isPseudocompact_golombIntervalWitnessSet : IsPseudocompact golombIntervalWitnessSet := by
  rw [isPseudocompact_iff]
  intro f
  let ι : C(unitInterval, golombIntervalWitnessSet) :=
    ⟨fun t ↦ ⟨(t, GolombSpace.ofNat 1), mem_golombIntervalWitnessSet_ofNat_one t⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hrange : Set.range f = Set.range (f.comp ι) := by
    ext r; simp only [Set.mem_range, ContinuousMap.comp_apply]
    refine ⟨?_, fun ⟨t, ht⟩ ↦ ⟨ι t, ht⟩⟩
    rintro ⟨⟨⟨t, y⟩, hty⟩, rfl⟩
    refine ⟨t, ?_⟩
    rcases mem_golombIntervalWitnessSet_iff.mp hty with ⟨rfl, rfl⟩ | htpos
    · rfl
    · let slice : C(GolombSpace, golombIntervalWitnessSet) :=
        ⟨fun w ↦ ⟨(t, w), mem_golombIntervalWitnessSet_iff.mpr (Or.inr htpos)⟩,
          (continuous_const.prodMk continuous_id).subtype_mk _⟩
      exact (continuous_golombSpace_real_const (f.comp slice) y (GolombSpace.ofNat 1)).symm
  rw [hrange]
  exact (isCompact_range (f.comp ι).continuous).isBounded

/-- Inside `TopologicalSpace.golombIntervalWitnessSet`, there exists a nonempty open subset $G$
whose closure $\overline{G}$ fails to be pseudocompact. -/
theorem exists_isOpen_not_isPseudocompact_closure_golombIntervalWitnessSet :
    ∃ G : Set golombIntervalWitnessSet,
      IsOpen G ∧ G.Nonempty ∧ ¬ IsPseudocompact ↥(closure G) := by
  let p₀ : GolombSpace := GolombSpace.ofNat 1
  let q₀ : GolombSpace := GolombSpace.ofNat 2
  have hpq : p₀ ≠ q₀ := by decide
  obtain ⟨V₀, U, hV₀o, hUo, hp₀, hq₀, hVU⟩ := t2_separation hpq
  let G : Set golombIntervalWitnessSet :=
    {x | (0 : unitInterval) < x.val.1 ∧ x.val.2 ∈ U}
  have hGo : IsOpen G := by
    have hpre : G = Subtype.val ⁻¹' (Set.Ioi (0 : unitInterval) ×ˢ U) := by
      ext x; simp [G]
    rw [hpre]
    exact (isOpen_Ioi.prod hUo).preimage continuous_subtypeVal
  have hGne : G.Nonempty :=
    ⟨⟨((1 : unitInterval), q₀), mem_golombIntervalWitnessSet_iff.mpr (Or.inr zero_lt_one)⟩,
      zero_lt_one, hq₀⟩
  refine ⟨G, hGo, hGne, fun hps ↦ ?_⟩
  have hpos : ∀ x : closure G, (0 : ℝ) < (x.val.val.1 : ℝ) := by
    intro ⟨x, hx⟩
    by_contra! hle
    have hx0 : x.val.1 = 0 := Subtype.ext (le_antisymm hle x.val.1.property.1)
    have hxp₀ : x.val.2 = p₀ := by
      rcases mem_golombIntervalWitnessSet_iff.mp x.property with ⟨_, h⟩ | hlt
      · exact h
      · exact False.elim ((lt_irrefl (0 : unitInterval)) (hx0 ▸ hlt))
    let W : Set golombIntervalWitnessSet := {y | y.val.2 ∈ V₀}
    have hWo : IsOpen W := by
      have hpre : W = Subtype.val ⁻¹' (Set.univ ×ˢ V₀) := by ext y; simp [W]
      rw [hpre]
      exact (isOpen_univ.prod hV₀o).preimage continuous_subtypeVal
    have hxW : x ∈ W := by simpa [W, hxp₀] using hp₀
    obtain ⟨y, hyW, hyG⟩ := mem_closure_iff.mp hx W hWo hxW
    exact Set.disjoint_left.mp hVU hyW hyG.2
  let invF : C(↥(closure G), ℝ) :=
    ⟨fun x ↦ ((x.val.val.1 : ℝ))⁻¹,
      (continuous_subtypeVal.comp (continuous_fst.comp
        (continuous_subtypeVal.comp continuous_subtypeVal))).inv₀
        fun x ↦ (hpos x).ne'⟩
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (hps.isBounded_range invF)
  let m : ℕ := ⌈max M 0⌉₊ + 1
  let tm : unitInterval :=
    ⟨((m : ℝ) + 1)⁻¹, inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith)⟩
  have htm_pos : (0 : unitInterval) < tm := by
    change (0 : ℝ) < ((m : ℝ) + 1)⁻¹
    positivity
  let xm : golombIntervalWitnessSet :=
    ⟨(tm, q₀), mem_golombIntervalWitnessSet_iff.mpr (Or.inr htm_pos)⟩
  have hxm_cl : xm ∈ closure G := subset_closure ⟨htm_pos, hq₀⟩
  have hval : invF ⟨xm, hxm_cl⟩ = (m : ℝ) + 1 := by
    change ((((m : ℝ) + 1)⁻¹)⁻¹) = (m : ℝ) + 1
    exact inv_inv _
  have habs : |invF ⟨xm, hxm_cl⟩| ≤ M := by
    simpa [dist_zero_right, Real.norm_eq_abs] using
      Metric.mem_closedBall.mp (hM (Set.mem_range_self ⟨xm, hxm_cl⟩))
  have hm_le : (m : ℝ) + 1 ≤ M := hval ▸ (le_abs_self _).trans habs
  push_cast [m] at hm_le
  linarith [le_max_left M 0, Nat.le_ceil (max M 0)]

/-- `TopologicalSpace.golombIntervalWitnessSet` is not feebly compact (since feebly compact spaces
inherit feeble compactness and hence pseudocompactness on closures of open subsets). -/
theorem not_feeblyCompactSpace_golombIntervalWitnessSet :
    ¬ FeeblyCompactSpace golombIntervalWitnessSet := by
  intro hfc
  obtain ⟨G, hGo, -, hnot⟩ := exists_isOpen_not_isPseudocompact_closure_golombIntervalWitnessSet
  have hfc_cl : FeeblyCompactSpace ↥(closure G) := FeeblyCompactSpace.closure_of_isOpen hGo
  exact hnot (@FeeblyCompactSpace.toIsPseudocompact _ _ hfc_cl)

/-- Sharpness witness: there exists a nontrivial Hausdorff second-countable pseudocompact space
that is not feebly compact and possesses a nonempty open subset whose closure is not
pseudocompact. -/
theorem exists_t2Space_secondCountable_isPseudocompact_not_feeblyCompactSpace :
    ∃ (X : Type) (tX : TopologicalSpace X),
      Nontrivial X ∧ @T2Space X tX ∧ @SecondCountableTopology X tX ∧ @IsPseudocompact X tX ∧
      ¬ @FeeblyCompactSpace X tX ∧
      ∃ G : Set X, @IsOpen X tX G ∧ G.Nonempty ∧
        ¬ @IsPseudocompact ↥(@closure X tX G) inferInstance :=
  ⟨golombIntervalWitnessSet, inferInstance, nontrivial_golombIntervalWitnessSet,
    t2Space_golombIntervalWitnessSet, secondCountableTopology_golombIntervalWitnessSet,
    isPseudocompact_golombIntervalWitnessSet, not_feeblyCompactSpace_golombIntervalWitnessSet,
    exists_isOpen_not_isPseudocompact_closure_golombIntervalWitnessSet⟩

end Witnesses

end TopologicalSpace

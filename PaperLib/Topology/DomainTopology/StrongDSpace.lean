module

public import PaperLib.Topology.DomainTopology.Rudin
public import PaperLib.Topology.Order.LowerSpectral

import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Strong $d$-Spaces, Property R, and Scott-Topology Criteria

This module develops strong $d$-spaces (`TopologicalSpace.IsStrongDSpace`), Property R
(`TopologicalSpace.HasPropertyR`), compact coherence (`TopologicalSpace.IsCompactCoherent`),
Lawson upper semicompactness (`Topology.IsLawson.IsUpperSemicompact`), the implication
hierarchy relating well-filtered spaces, Property R spaces, strong $d$-spaces, and $d$-spaces,
the Lawson--Xu criteria for Property R and strong $d$-spaces in the Scott topology, and explicit
separating examples.

## Main declarations

- `TopologicalSpace.IsStrongDSpace`, `TopologicalSpace.isStrongDSpace_iff`,
  `TopologicalSpace.IsDirectedSet.exists_nhdsKer_inter_subset`,
  `TopologicalSpace.IsStrongDSpace.isDSpace`: strong $d$-spaces, their unfolding equivalence,
  and the implication from strong $d$-spaces to $d$-spaces.
- `TopologicalSpace.HasPropertyR`, `TopologicalSpace.hasPropertyR_iff`,
  `TopologicalSpace.HasPropertyR.exists_finset_nhdsKer_subset`,
  `TopologicalSpace.HasPropertyR.isStrongDSpace`: Property R, its unfolding equivalence, and the
  implication from Property R to strong $d$-spaces.
- `TopologicalSpace.IsCompactCoherent`, `TopologicalSpace.isCompactCoherent_iff`,
  `TopologicalSpace.IsCompactCoherent.isCompactSaturated_inter`,
  `TopologicalSpace.IsCompactCoherent.isCompactSaturated_biInter_finset`,
  `TopologicalSpace.IsWellFilteredSpace.hasPropertyR`,
  `TopologicalSpace.IsDSpace.hasPropertyR_of_finite_inter`: compact coherence, the well-filtered
  and compact-coherent sufficiency criterion for Property R, and the ultrafilter
  finite-intersection sufficiency criterion for Property R on $d$-spaces.
- `TopologicalSpace.HasPropertyR.of_finite`, `TopologicalSpace.HasPropertyR.of_t1Space`,
  `TopologicalSpace.IsStrongDSpace.of_t1Space`, `TopologicalSpace.IsCompactCoherent.of_t2Space`:
  general criteria on finite, $T_1$, and Hausdorff spaces, together with homeomorphism invariance
  lemmas in `Homeomorph`.
- `Topology.IsScott.specializes_iff_le`, `Topology.IsScott.nhdsKer_singleton`,
  `Topology.IsScott.isDSpace_of_isDirectedComplete`,
  `Topology.IsLawson.IsUpperSemicompact`, `Topology.IsLawson.isUpperSemicompact_iff`,
  `Topology.IsLawson.isUpperSemicompact_withLawson_iff`,
  `Topology.IsLawson.isUpperSemicompact_of_completeLattice`,
  `Topology.IsScott.hasPropertyR_of_isUpperSemicompact`, `Topology.IsScott.hasPropertyR`,
  `Topology.IsScott.isStrongDSpace_of_isUpperSemicompact`, `Topology.IsScott.isStrongDSpace`,
  `Topology.IsScott.hasPropertyR_of_completeLattice`,
  `Topology.IsScott.isStrongDSpace_of_completeLattice`,
  `Topology.IsScott.isStrongDSpace_iff_dirSupClosed`: Scott-topology specialization and
  directed-completeness $d$-space criterion, Lawson upper semicompactness and upper
  semicompactness sufficiency criteria for Property R and strong $d$-spaces, and the
  order-theoretic characterization of Scott strong $d$-spaces via directed-supremum closure of
  lower closures of upper traces.
- `TopologicalSpace.hasPropertyR_prop`, `TopologicalSpace.isStrongDSpace_prop`,
  `TopologicalSpace.hasPropertyR_real`, `TopologicalSpace.isStrongDSpace_real`,
  `TopologicalSpace.hasPropertyR_cofinite_nat`, `TopologicalSpace.isStrongDSpace_cofinite_nat`,
  `TopologicalSpace.hasPropertyR_withScott_set_nat`,
  `TopologicalSpace.isStrongDSpace_withScott_set_nat`,
  `TopologicalSpace.not_isStrongDSpace_withScott_nat`,
  `TopologicalSpace.not_hasPropertyR_withScott_nat`: positive and negative separating examples.

## References

* Xiaoquan Xu, *Scott topologies on meet-continuous domains*, arXiv:2609.21274 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set Filter Topology

namespace TopologicalSpace

/-! ### Strong $d$-spaces, Property R, and compact coherence -/

section StrongDSpace

/-- A topological space $X$ is a *strong $d$-space* if whenever $D \subseteq X$ is directed,
$x \in X$, and $U \subseteq X$ is an open set containing
$\bigcap_{d \in D} (\mathord{\uparrow} d \cap \mathord{\uparrow} x)$, there exists $d \in D$ such
that $\mathord{\uparrow} d \cap \mathord{\uparrow} x \subseteq U$. -/
class IsStrongDSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Strong $d$-space condition for intersections `nhdsKer {d} ∩ nhdsKer {x}` along a directed
  set `D`. -/
  exists_subset_of_iInter_nhdsKer_subset :
    ∀ ⦃D : Set X⦄, IsDirectedSet D → ∀ (x : X) ⦃U : Set X⦄, IsOpen U →
      (⋂ d ∈ D, nhdsKer ({d} : Set X) ∩ nhdsKer ({x} : Set X)) ⊆ U →
      ∃ d ∈ D, nhdsKer ({d} : Set X) ∩ nhdsKer ({x} : Set X) ⊆ U

/-- Unfolding equivalence for `TopologicalSpace.IsStrongDSpace`. -/
theorem isStrongDSpace_iff (X : Type*) [TopologicalSpace X] :
    IsStrongDSpace X ↔
      ∀ ⦃D : Set X⦄, IsDirectedSet D → ∀ (x : X) ⦃U : Set X⦄, IsOpen U →
        (⋂ d ∈ D, nhdsKer ({d} : Set X) ∩ nhdsKer ({x} : Set X)) ⊆ U →
        ∃ d ∈ D, nhdsKer ({d} : Set X) ∩ nhdsKer ({x} : Set X) ⊆ U :=
  ⟨fun h ↦ h.exists_subset_of_iInter_nhdsKer_subset, fun h ↦ ⟨h⟩⟩

/-- In a strong $d$-space, an open set containing `⋂ d ∈ D, nhdsKer {d} ∩ nhdsKer {x}` for a
directed set `D` already contains `nhdsKer {d} ∩ nhdsKer {x}` for some `d ∈ D`. -/
theorem IsDirectedSet.exists_nhdsKer_inter_subset (X : Type*) [TopologicalSpace X]
    [IsStrongDSpace X] {D : Set X} (hD : IsDirectedSet D) (x : X) {U : Set X} (hU : IsOpen U)
    (hsub : (⋂ d ∈ D, nhdsKer ({d} : Set X) ∩ nhdsKer ({x} : Set X)) ⊆ U) :
    ∃ d ∈ D, nhdsKer ({d} : Set X) ∩ nhdsKer ({x} : Set X) ⊆ U :=
  IsStrongDSpace.exists_subset_of_iInter_nhdsKer_subset hD x hU hsub

/-- Every finite subset of a directed set `D` admits a common specialization upper bound
in `D`. -/
theorem IsDirectedSet.exists_specializes_of_finset_subset {X : Type*} [TopologicalSpace X]
    {D : Set X} (hD : IsDirectedSet D) {F : Finset X} (hFD : (↑F : Set X) ⊆ D) :
    ∃ d ∈ D, ∀ a ∈ F, d ⤳ a := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨d₀, hd₀⟩ := hD.nonempty
    exact ⟨d₀, hd₀, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | @insert a F _ ih =>
    have haD : a ∈ D := hFD (Finset.mem_coe.mpr (Finset.mem_insert_self a F))
    have hF' : (↑F : Set X) ⊆ D :=
      (Finset.coe_subset.mpr (Finset.subset_insert a F)).trans hFD
    obtain ⟨d₁, hd₁D, hd₁⟩ := ih hF'
    obtain ⟨d, hdD, hda, hdd₁⟩ := hD.directedOn a haD d₁ hd₁D
    refine ⟨d, hdD, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbF
    · exact hda
    · exact hdd₁.trans (hd₁ b hbF)

/-- Every strong $d$-space is a $d$-space. -/
theorem IsStrongDSpace.isDSpace (X : Type*) [TopologicalSpace X] [IsStrongDSpace X] :
    IsDSpace X := by
  refine ⟨fun D hD ↦ ?_⟩
  by_contra hno
  obtain ⟨d₀, hd₀⟩ := hD.nonempty
  have hsub : (⋂ d ∈ D, nhdsKer ({d} : Set X) ∩ nhdsKer ({d₀} : Set X)) ⊆ (closure D)ᶜ := by
    intro c hc hcmem
    have hDsub : D ⊆ closure ({c} : Set X) := by
      intro d hd
      have hcd : c ∈ nhdsKer ({d} : Set X) := (mem_iInter₂.mp hc d hd).1
      exact specializes_iff_mem_closure.mp (mem_nhdsKer_singleton.mp hcd)
    have hcl_sub : closure D ⊆ closure ({c} : Set X) :=
      closure_minimal hDsub isClosed_closure
    have hc_sub : closure ({c} : Set X) ⊆ closure D :=
      closure_minimal (singleton_subset_iff.mpr hcmem) isClosed_closure
    exact hno ⟨c, Subset.antisymm hc_sub hcl_sub⟩
  obtain ⟨d, hd, hdU⟩ := IsStrongDSpace.exists_subset_of_iInter_nhdsKer_subset hD d₀
    isClosed_closure.isOpen_compl hsub
  obtain ⟨d', hd'D, hd'd, hd'd₀⟩ := hD.directedOn d hd d₀ hd₀
  have hd'_mem : d' ∈ nhdsKer ({d} : Set X) ∩ nhdsKer ({d₀} : Set X) :=
    ⟨mem_nhdsKer_singleton.mpr hd'd, mem_nhdsKer_singleton.mpr hd'd₀⟩
  exact hdU hd'_mem (subset_closure hd'D)

end StrongDSpace

section PropertyR

/-- A topological space $X$ has *Property R* if whenever a nonempty subset $A \subseteq X$ and
an open set $U \subseteq X$ satisfy $\bigcap_{a \in A} \mathord{\uparrow} a \subseteq U$, there
exists a nonempty finite subset $F \subseteq A$ such that
$\bigcap_{a \in F} \mathord{\uparrow} a \subseteq U$. -/
class HasPropertyR (X : Type*) [TopologicalSpace X] : Prop where
  /-- Property R for intersections of principal upward saturations `nhdsKer {a}`. -/
  exists_finset_subset_of_iInter_nhdsKer_subset :
    ∀ ⦃A : Set X⦄, A.Nonempty → ∀ ⦃U : Set X⦄, IsOpen U →
      (⋂ a ∈ A, nhdsKer ({a} : Set X)) ⊆ U →
      ∃ F : Finset X, F.Nonempty ∧ (↑F : Set X) ⊆ A ∧ (⋂ a ∈ F, nhdsKer ({a} : Set X)) ⊆ U

/-- Unfolding equivalence for `TopologicalSpace.HasPropertyR`. -/
theorem hasPropertyR_iff (X : Type*) [TopologicalSpace X] :
    HasPropertyR X ↔
      ∀ ⦃A : Set X⦄, A.Nonempty → ∀ ⦃U : Set X⦄, IsOpen U →
        (⋂ a ∈ A, nhdsKer ({a} : Set X)) ⊆ U →
        ∃ F : Finset X, F.Nonempty ∧ (↑F : Set X) ⊆ A ∧ (⋂ a ∈ F, nhdsKer ({a} : Set X)) ⊆ U :=
  ⟨fun h ↦ h.exists_finset_subset_of_iInter_nhdsKer_subset, fun h ↦ ⟨h⟩⟩

/-- Convenience projection for `TopologicalSpace.HasPropertyR`. -/
theorem HasPropertyR.exists_finset_nhdsKer_subset (X : Type*) [TopologicalSpace X]
    [HasPropertyR X] {A : Set X} (hA : A.Nonempty) {U : Set X} (hU : IsOpen U)
    (hsub : (⋂ a ∈ A, nhdsKer ({a} : Set X)) ⊆ U) :
    ∃ F : Finset X, F.Nonempty ∧ (↑F : Set X) ⊆ A ∧ (⋂ a ∈ F, nhdsKer ({a} : Set X)) ⊆ U :=
  HasPropertyR.exists_finset_subset_of_iInter_nhdsKer_subset hA hU hsub

/-- Every space satisfying Property R is a strong $d$-space. -/
theorem HasPropertyR.isStrongDSpace (X : Type*) [TopologicalSpace X] [HasPropertyR X] :
    IsStrongDSpace X := by
  classical
  refine ⟨fun D hD x U hU hsub ↦ ?_⟩
  have hAne : (insert x D).Nonempty := insert_nonempty x D
  have hAsub : (⋂ a ∈ insert x D, nhdsKer ({a} : Set X)) ⊆ U := by
    intro y hy
    refine hsub (mem_iInter₂.mpr fun d hd ↦ ?_)
    rw [mem_iInter₂] at hy
    exact ⟨hy d (mem_insert_of_mem x hd), hy x (mem_insert x D)⟩
  obtain ⟨F, _, hFA, hFU⟩ :=
    HasPropertyR.exists_finset_subset_of_iInter_nhdsKer_subset hAne hU hAsub
  have hF₀D : (↑(F.erase x) : Set X) ⊆ D := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_erase] at ha
    rcases hFA ha.2 with rfl | haD
    · exact False.elim (ha.1 rfl)
    · exact haD
  obtain ⟨d, hdD, hds⟩ := hD.exists_specializes_of_finset_subset hF₀D
  refine ⟨d, hdD, fun y hy ↦ hFU (mem_iInter₂.mpr fun a haF ↦ ?_)⟩
  by_cases hax : a = x
  · subst hax; exact hy.2
  · have haF₀ : a ∈ F.erase x := Finset.mem_erase.mpr ⟨hax, haF⟩
    exact mem_nhdsKer_singleton.mpr ((mem_nhdsKer_singleton.mp hy.1).trans (hds a haF₀))

end PropertyR

section CompactCoherent

/-- A topological space $X$ is *compactly coherent* if the intersection of any two compact
saturated subsets of $X$ is compact (and hence compact saturated). -/
class IsCompactCoherent (X : Type*) [TopologicalSpace X] : Prop where
  /-- Binary intersections of compact saturated subsets are compact. -/
  isCompact_inter :
    ∀ ⦃K₁ K₂ : Set X⦄, IsCompactSaturated K₁ → IsCompactSaturated K₂ → IsCompact (K₁ ∩ K₂)

/-- Unfolding equivalence for `TopologicalSpace.IsCompactCoherent`. -/
theorem isCompactCoherent_iff (X : Type*) [TopologicalSpace X] :
    IsCompactCoherent X ↔
      ∀ ⦃K₁ K₂ : Set X⦄, IsCompactSaturated K₁ → IsCompactSaturated K₂ → IsCompact (K₁ ∩ K₂) :=
  ⟨fun h ↦ h.isCompact_inter, fun h ↦ ⟨h⟩⟩

/-- In a compactly coherent space, the intersection of two compact saturated sets is compact
saturated. -/
theorem IsCompactCoherent.isCompactSaturated_inter (X : Type*) [TopologicalSpace X]
    [IsCompactCoherent X] {K₁ K₂ : Set X} (h₁ : IsCompactSaturated K₁)
    (h₂ : IsCompactSaturated K₂) :
    IsCompactSaturated (K₁ ∩ K₂) :=
  ⟨IsCompactCoherent.isCompact_inter h₁ h₂,
    PaperLib.TopologicalSpace.StableUnderGeneralization.inter
      h₁.stableUnderGeneralization h₂.stableUnderGeneralization⟩

/-- In a compactly coherent space, any nonempty finite intersection of compact saturated sets is
compact saturated. -/
theorem IsCompactCoherent.isCompactSaturated_biInter_finset (X : Type*) [TopologicalSpace X]
    [IsCompactCoherent X] {ι : Type*} {F : Finset ι} (hF : F.Nonempty) {K : ι → Set X}
    (hK : ∀ i ∈ F, IsCompactSaturated (K i)) :
    IsCompactSaturated (⋂ i ∈ F, K i) := by
  classical
  revert hF hK
  induction F using Finset.induction_on with
  | empty => intro hF; exact False.elim (Finset.not_nonempty_empty hF)
  | @insert a F _ ih =>
    intro _ hK
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simpa using hK a (Finset.mem_insert_self a ∅)
    · have heq : (⋂ i ∈ insert a F, K i) = K a ∩ ⋂ i ∈ F, K i := by
        ext x; simp [Finset.mem_insert]
      rw [heq]
      exact IsCompactCoherent.isCompactSaturated_inter X
        (hK a (Finset.mem_insert_self a F))
        (ih hFne fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

/-- Every well-filtered compactly coherent space satisfies Property R. -/
theorem IsWellFilteredSpace.hasPropertyR (X : Type*) [TopologicalSpace X]
    [IsWellFilteredSpace X] [IsCompactCoherent X] : HasPropertyR X := by
  classical
  refine ⟨fun A hAne U hU hsub ↦ ?_⟩
  let ℱ : Set (Set X) :=
    {K : Set X | ∃ F : Finset X, F.Nonempty ∧ (↑F : Set X) ⊆ A ∧
      K = ⋂ a ∈ F, nhdsKer ({a} : Set X)}
  have hℱ : IsFilteredFamily ℱ := by
    obtain ⟨a₀, ha₀⟩ := hAne
    refine ⟨⟨⋂ a ∈ ({a₀} : Finset X), nhdsKer ({a} : Set X),
      ⟨{a₀}, Finset.singleton_nonempty a₀,
        by simpa only [Finset.coe_singleton, singleton_subset_iff] using ha₀, rfl⟩⟩, ?_⟩
    rintro _ ⟨F₁, hF₁ne, hF₁A, rfl⟩ _ ⟨F₂, hF₂ne, hF₂A, rfl⟩
    refine ⟨⋂ a ∈ F₁ ∪ F₂, nhdsKer ({a} : Set X),
      ⟨F₁ ∪ F₂, hF₁ne.mono Finset.subset_union_left,
        by simpa only [Finset.coe_union, union_subset_iff] using ⟨hF₁A, hF₂A⟩, rfl⟩,
      ?_, ?_⟩
    · intro x hx
      rw [mem_iInter₂] at hx ⊢
      exact fun a ha ↦ hx a (Finset.mem_union_left F₂ ha)
    · intro x hx
      rw [mem_iInter₂] at hx ⊢
      exact fun a ha ↦ hx a (Finset.mem_union_right F₁ ha)
  have hK : ∀ K ∈ ℱ, IsCompactSaturated K := by
    rintro _ ⟨F, hFne, _, rfl⟩
    exact IsCompactCoherent.isCompactSaturated_biInter_finset X hFne
      fun a _ ↦ isCompactSaturated_nhdsKer_singleton a
  have hℱU : ⋂₀ ℱ ⊆ U := by
    intro x hx
    refine hsub (mem_iInter₂.mpr fun a ha ↦ ?_)
    have hmem : (⋂ b ∈ ({a} : Finset X), nhdsKer ({b} : Set X)) ∈ ℱ :=
      ⟨{a}, Finset.singleton_nonempty a, by simpa, rfl⟩
    have hx' := hx _ hmem
    simpa only [Finset.mem_singleton, iInter_iInter_eq_left] using hx'
  obtain ⟨_, ⟨F, hFne, hFA, rfl⟩, hFU⟩ :=
    IsWellFilteredSpace.exists_subset_of_sInter_subset hℱ hK hU hℱU
  exact ⟨F, hFne, hFA, hFU⟩

/-- **Finite-Intersection Criterion for Property R**: a $d$-space in which every binary
intersection `nhdsKer {x} ∩ nhdsKer {y}` of principal upper cones is a finite union of principal
upper cones satisfies Property R. -/
theorem IsDSpace.hasPropertyR_of_finite_inter (X : Type*) [TopologicalSpace X] [IsDSpace X]
    (hfin : ∀ x y : X, ∃ F : Finset X,
      nhdsKer ({x} : Set X) ∩ nhdsKer ({y} : Set X) = ⋃ z ∈ F, nhdsKer ({z} : Set X)) :
    HasPropertyR X := by
  classical
  refine ⟨fun A hAne U hU hsub ↦ ?_⟩
  by_contra! hnot
  have hFne_inter : ∀ F : Finset X, F.Nonempty → (↑F : Set X) ⊆ A →
      ((⋂ a ∈ F, nhdsKer ({a} : Set X)) ∩ Uᶜ).Nonempty :=
    fun F hFne hFA ↦ inter_compl_nonempty_iff.mpr (hnot F hFne hFA)
  obtain ⟨a₀, ha₀⟩ := hAne
  have hUcn : Uᶜ.Nonempty := by
    obtain ⟨x, _, hxUc⟩ := hFne_inter {a₀} (Finset.singleton_nonempty a₀) (by simpa using ha₀)
    exact ⟨x, hxUc⟩
  let S : Set (Set X) := insert Uᶜ ((fun a : X ↦ nhdsKer ({a} : Set X)) '' A)
  have hFIP : ∀ T : Finset (Set X), (↑T : Set (Set X)) ⊆ S →
      (⋂₀ (↑T : Set (Set X))).Nonempty := by
    intro T hTS
    let T' : Finset (Set X) := T.erase Uᶜ
    have hT'sub : ∀ K ∈ T', ∃ a ∈ A, nhdsKer ({a} : Set X) = K := by
      intro K hK
      have hKmem := Finset.mem_erase.mp hK
      rcases hTS hKmem.2 with rfl | hKimg
      · exact False.elim (hKmem.1 rfl)
      · exact hKimg
    rcases T'.eq_empty_or_nonempty with hT'e | hT'ne
    · obtain ⟨x, hx⟩ := hUcn
      refine ⟨x, fun K hKT ↦ ?_⟩
      by_cases hKUc : K = Uᶜ
      · exact hKUc ▸ hx
      · have hmemT' : K ∈ T' := Finset.mem_erase.mpr ⟨hKUc, hKT⟩
        rw [hT'e] at hmemT'
        exact False.elim (Finset.notMem_empty K hmemT')
    · choose φ hφA hφeq using fun K : T' ↦ hT'sub K.val K.property
      let F : Finset X := T'.attach.image φ
      have hFne : F.Nonempty := hT'ne.attach.image φ
      have hFA : (↑F : Set X) ⊆ A := by
        intro a ha
        rw [Finset.mem_coe, Finset.mem_image] at ha
        obtain ⟨K, _, rfl⟩ := ha
        exact hφA K
      obtain ⟨x, hxF, hxUc⟩ := hFne_inter F hFne hFA
      refine ⟨x, fun K hKT ↦ ?_⟩
      by_cases hKUc : K = Uᶜ
      · exact hKUc ▸ hxUc
      · have hKT' : K ∈ T' := Finset.mem_erase.mpr ⟨hKUc, hKT⟩
        have hxK : x ∈ nhdsKer ({φ ⟨K, hKT'⟩} : Set X) :=
          mem_iInter₂.mp hxF (φ ⟨K, hKT'⟩) (Finset.mem_image_of_mem φ (Finset.mem_attach _ _))
        rwa [hφeq ⟨K, hKT'⟩] at hxK
  obtain ⟨𝒰, hS𝒰⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hFIP
  have hUc𝒰 : Uᶜ ∈ 𝒰 := hS𝒰 (mem_insert _ _)
  have hA𝒰 : ∀ a ∈ A, nhdsKer ({a} : Set X) ∈ 𝒰 :=
    fun a ha ↦ hS𝒰 (mem_insert_of_mem _ ⟨a, ha, rfl⟩)
  let C : Set X := {z : X | nhdsKer ({z} : Set X) ∈ 𝒰}
  have hAC : A ⊆ C := fun a ha ↦ hA𝒰 a ha
  have hCdir : IsDirectedSet C := by
    refine ⟨⟨a₀, hAC ha₀⟩, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have hinter : nhdsKer ({z₁} : Set X) ∩ nhdsKer ({z₂} : Set X) ∈ 𝒰 :=
      Filter.inter_mem hz₁ hz₂
    obtain ⟨F, hFeq⟩ := hfin z₁ z₂
    rw [hFeq] at hinter
    obtain ⟨w, hwF, hw𝒰⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff (s := fun w ↦ nhdsKer ({w} : Set X))
        F.finite_toSet).mp hinter
    have hw_sub :
        nhdsKer ({w} : Set X) ⊆ nhdsKer ({z₁} : Set X) ∩ nhdsKer ({z₂} : Set X) := by
      rw [hFeq]
      exact subset_biUnion_of_mem (u := fun z ↦ nhdsKer ({z} : Set X)) (Finset.mem_coe.mpr hwF)
    have hw_mem : w ∈ nhdsKer ({z₁} : Set X) ∩ nhdsKer ({z₂} : Set X) :=
      hw_sub (subset_nhdsKer (mem_singleton w))
    exact ⟨w, hw𝒰, mem_nhdsKer_singleton.mp hw_mem.1, mem_nhdsKer_singleton.mp hw_mem.2⟩
  obtain ⟨c, hc⟩ := hCdir.exists_isGenericPoint_closure
  have hcU : c ∈ U := by
    refine hsub (mem_iInter₂.mpr fun a ha ↦ ?_)
    have ha_cl : a ∈ closure ({c} : Set X) := hc.def ▸ subset_closure (hAC ha)
    exact mem_nhdsKer_singleton.mpr (specializes_iff_mem_closure.mpr ha_cl)
  obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.mp hc.mem U hU hcU
  have hkerU : nhdsKer ({z} : Set X) ⊆ U :=
    hU.nhdsKer_subset.mpr (singleton_subset_iff.mpr hzU)
  have hU𝒰 : U ∈ 𝒰 := Filter.mem_of_superset hzC hkerU
  exact (Ultrafilter.compl_mem_iff_notMem.mp hUc𝒰) hU𝒰

section SeparationExamples

variable {X : Type*} [TopologicalSpace X]

/-- Every finite topological space satisfies Property R. -/
theorem HasPropertyR.of_finite [Finite X] : HasPropertyR X := by
  classical
  refine ⟨fun A hAne _ _ hsub ↦ ?_⟩
  refine ⟨A.toFinite.toFinset, ?_, ?_, ?_⟩
  · simpa only [Set.Finite.toFinset_nonempty] using hAne
  · simp
  · simpa only [Set.Finite.mem_toFinset] using hsub

/-- Every $T_1$ topological space satisfies Property R. -/
theorem HasPropertyR.of_t1Space [T1Space X] : HasPropertyR X := by
  classical
  refine ⟨fun A hAne _ _ hsub ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := hAne
  by_cases hsing : A = {a₀}
  · refine ⟨{a₀}, Finset.singleton_nonempty a₀, by simpa using ha₀, ?_⟩
    subst hsing
    simpa using hsub
  · have hex : ∃ a₁ ∈ A, a₁ ≠ a₀ := by
      by_contra! hall
      exact hsing (Subset.antisymm (fun a ha ↦ mem_singleton_iff.mpr (hall a ha))
        (singleton_subset_iff.mpr ha₀))
    obtain ⟨a₁, ha₁, hne⟩ := hex
    refine ⟨{a₀, a₁}, ⟨a₀, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
      · exact ha₀
      · rwa [Finset.mem_singleton.mp ha']
    · intro x hx
      rw [mem_iInter₂] at hx
      have hx0 : x = a₀ :=
        (mem_nhdsKer_singleton.mp (hx a₀ (Finset.mem_insert_self _ _))).eq
      have hx1 : x = a₁ :=
        (mem_nhdsKer_singleton.mp
          (hx a₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).eq
      exact False.elim (hne (hx1.symm.trans hx0))

/-- Every $T_1$ topological space is a strong $d$-space. -/
theorem IsStrongDSpace.of_t1Space [T1Space X] : IsStrongDSpace X :=
  @HasPropertyR.isStrongDSpace X _ HasPropertyR.of_t1Space

/-- Every Hausdorff ($T_2$) topological space is compactly coherent. -/
theorem IsCompactCoherent.of_t2Space [T2Space X] : IsCompactCoherent X :=
  ⟨fun _ _ h₁ h₂ ↦ h₁.isCompact.inter h₂.isCompact⟩

end SeparationExamples

end CompactCoherent

end TopologicalSpace

/-! ### Homeomorphism invariance -/

namespace Homeomorph

section Transfer

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem isStrongDSpace_of_homeomorph (e : X ≃ₜ Y)
    [TopologicalSpace.IsStrongDSpace X] : TopologicalSpace.IsStrongDSpace Y := by
  refine ⟨fun D hD y U hU hsub ↦ ?_⟩
  have hD' : TopologicalSpace.IsDirectedSet (e.symm '' D) := hD.image e.symm.continuous
  have hsub' :
      (⋂ x ∈ e.symm '' D, nhdsKer ({x} : Set X) ∩ nhdsKer ({e.symm y} : Set X)) ⊆
        e ⁻¹' U := by
    intro z hz
    refine hsub (mem_iInter₂.mpr fun d hd ↦ ?_)
    rw [mem_iInter₂] at hz
    have hzd := hz (e.symm d) ⟨d, hd, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_nhdsKer_singleton]
      simpa using (mem_nhdsKer_singleton.mp hzd.1).map e.continuous
    · rw [mem_nhdsKer_singleton]
      simpa using (mem_nhdsKer_singleton.mp hzd.2).map e.continuous
  obtain ⟨x, ⟨d, hdD, rfl⟩, hdU⟩ :=
    TopologicalSpace.IsStrongDSpace.exists_subset_of_iInter_nhdsKer_subset hD' (e.symm y)
      (hU.preimage e.continuous) hsub'
  refine ⟨d, hdD, fun w hw ↦ ?_⟩
  have hsymm : e.symm w ∈ nhdsKer ({e.symm d} : Set X) ∩ nhdsKer ({e.symm y} : Set X) :=
    ⟨mem_nhdsKer_singleton.mpr ((mem_nhdsKer_singleton.mp hw.1).map e.symm.continuous),
      mem_nhdsKer_singleton.mpr ((mem_nhdsKer_singleton.mp hw.2).map e.symm.continuous)⟩
  simpa using hdU hsymm

/-- Being a strong $d$-space is invariant under homeomorphisms. -/
theorem isStrongDSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsStrongDSpace X ↔ TopologicalSpace.IsStrongDSpace Y :=
  ⟨fun h ↦ @isStrongDSpace_of_homeomorph X Y _ _ e h,
    fun h ↦ @isStrongDSpace_of_homeomorph Y X _ _ e.symm h⟩

private theorem hasPropertyR_of_homeomorph (e : X ≃ₜ Y) [TopologicalSpace.HasPropertyR X] :
    TopologicalSpace.HasPropertyR Y := by
  classical
  refine ⟨fun A hAne U hU hsub ↦ ?_⟩
  have hA' : (e ⁻¹' A).Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    exact ⟨e.symm a, by simpa using ha⟩
  have hsub' : (⋂ x ∈ e ⁻¹' A, nhdsKer ({x} : Set X)) ⊆ e ⁻¹' U := by
    intro z hz
    refine hsub (mem_iInter₂.mpr fun a ha ↦ ?_)
    rw [mem_iInter₂] at hz
    have hza := hz (e.symm a) (by simpa using ha)
    exact mem_nhdsKer_singleton.mpr
      (by simpa using (mem_nhdsKer_singleton.mp hza).map e.continuous)
  obtain ⟨F, hFne, hFA, hFU⟩ :=
    TopologicalSpace.HasPropertyR.exists_finset_subset_of_iInter_nhdsKer_subset hA'
      (hU.preimage e.continuous) hsub'
  refine ⟨F.image e, hFne.image e, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_image] at ha
    obtain ⟨x, hxF, rfl⟩ := ha
    exact hFA hxF
  · intro y hy
    have hys : e.symm y ∈ e ⁻¹' U := hFU (mem_iInter₂.mpr fun x hxF ↦ ?_)
    · simpa using hys
    · rw [mem_iInter₂] at hy
      have hyex := hy (e x) (Finset.mem_image_of_mem e hxF)
      exact mem_nhdsKer_singleton.mpr
        (by simpa using (mem_nhdsKer_singleton.mp hyex).map e.symm.continuous)

/-- Property R is invariant under homeomorphisms. -/
theorem hasPropertyR_iff (e : X ≃ₜ Y) :
    TopologicalSpace.HasPropertyR X ↔ TopologicalSpace.HasPropertyR Y :=
  ⟨fun h ↦ @hasPropertyR_of_homeomorph X Y _ _ e h,
    fun h ↦ @hasPropertyR_of_homeomorph Y X _ _ e.symm h⟩

private theorem isCompactCoherent_of_homeomorph (e : X ≃ₜ Y)
    [TopologicalSpace.IsCompactCoherent X] : TopologicalSpace.IsCompactCoherent Y := by
  refine ⟨fun K₁ K₂ h₁ h₂ ↦ ?_⟩
  have hpre : ∀ K : Set Y, TopologicalSpace.IsCompactSaturated K →
      TopologicalSpace.IsCompactSaturated (e ⁻¹' K) := fun K hK ↦
    ⟨e.isCompact_preimage.mpr hK.isCompact, hK.stableUnderGeneralization.preimage e.continuous⟩
  have hc : IsCompact (e ⁻¹' (K₁ ∩ K₂)) :=
    TopologicalSpace.IsCompactCoherent.isCompact_inter (hpre K₁ h₁) (hpre K₂ h₂)
  exact e.isCompact_preimage.mp hc

/-- Compact coherence is invariant under homeomorphisms. -/
theorem isCompactCoherent_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsCompactCoherent X ↔ TopologicalSpace.IsCompactCoherent Y :=
  ⟨fun h ↦ @isCompactCoherent_of_homeomorph X Y _ _ e h,
    fun h ↦ @isCompactCoherent_of_homeomorph Y X _ _ e.symm h⟩

end Transfer

end Homeomorph

/-! ### Scott and Lawson topology criteria -/

namespace Topology

open TopologicalSpace (IsDirectedSet IsDSpace IsStrongDSpace HasPropertyR)

namespace IsScott

section PreorderHelpers

variable {P : Type*} [Preorder P] [TopologicalSpace P] [IsScott P univ]

/-- In the Scott topology on a preorder, `x` specializes to `y` if and only if `y ≤ x`. -/
theorem specializes_iff_le {x y : P} : x ⤳ y ↔ y ≤ x := by
  rw [specializes_iff_mem_closure, closure_singleton, mem_Iic]

/-- In the Scott topology on a preorder, the neighborhoods kernel `nhdsKer {a}` coincides with the
principal upper set `Set.Ici a`. -/
theorem nhdsKer_singleton (a : P) : nhdsKer ({a} : Set P) = Ici a := by
  ext x
  rw [mem_nhdsKer_singleton, IsScott.specializes_iff_le, mem_Ici]

end PreorderHelpers

/-- Every directed-complete preorder equipped with the Scott topology is a $d$-space. -/
theorem isDSpace_of_isDirectedComplete (P : Type*) [Preorder P] [Order.IsDirectedComplete P]
    [TopologicalSpace P] [IsScott P univ] : IsDSpace P := by
  refine ⟨fun D hD ↦ ?_⟩
  have hDdir : DirectedOn (· ≤ ·) D := fun x hx y hy ↦ by
    obtain ⟨z, hz, hzx, hzy⟩ := hD.directedOn x hx y hy
    exact ⟨z, hz, IsScott.specializes_iff_le.mp hzx, IsScott.specializes_iff_le.mp hzy⟩
  obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hD.nonempty hDdir
  refine ⟨u, Subset.antisymm ?_ ?_⟩
  · refine closure_minimal (singleton_subset_iff.mpr (mem_closure_iff.mpr fun U hU huU ↦ ?_))
      isClosed_closure
    have hUscott := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hU
    obtain ⟨d, hdD, hdU⟩ := (dirSupInaccOn_univ.mp hUscott.2) hD.nonempty hDdir hu huU
    exact ⟨d, hdU, hdD⟩
  · refine closure_minimal (fun d hdD ↦ ?_) isClosed_closure
    rw [IsScott.closure_singleton]
    exact hu.1 hdD

end IsScott

namespace IsLawson

/-- A preorder equipped with a topology (typically the Lawson topology) is *upper semicompact* if
every principal upper cone `Set.Ici x` is compact. -/
class IsUpperSemicompact (P : Type*) [Preorder P] [TopologicalSpace P] : Prop where
  /-- Every principal upper cone `Set.Ici x` is compact. -/
  isCompact_Ici : ∀ x : P, IsCompact (Ici x)

/-- Unfolding equivalence for `Topology.IsLawson.IsUpperSemicompact`. -/
theorem isUpperSemicompact_iff (P : Type*) [Preorder P] [TopologicalSpace P] :
    IsUpperSemicompact P ↔ ∀ x : P, IsCompact (Ici x) :=
  ⟨fun h ↦ h.isCompact_Ici, fun h ↦ ⟨h⟩⟩

/-- Upper semicompactness transfers between `WithLawson P` and any Lawson-topologized
`[IsLawson P]` space `P`. -/
theorem isUpperSemicompact_withLawson_iff (P : Type*) [Preorder P] [TopologicalSpace P]
    [IsLawson P] :
    IsUpperSemicompact (WithLawson P) ↔ IsUpperSemicompact P := by
  let e : WithLawson P ≃ₜ P := WithLawson.homeomorph
  simp only [isUpperSemicompact_iff]
  constructor
  · intro h x
    have heq : e '' Ici (WithLawson.toLawson x) = Ici x :=
      Subset.antisymm (fun _ ⟨_, hy, hyx⟩ ↦ hyx ▸ hy)
        fun y hy ↦ ⟨WithLawson.toLawson y, hy, rfl⟩
    exact heq ▸ (h (WithLawson.toLawson x)).image e.continuous
  · intro h x
    have heq : e ⁻¹' Ici (WithLawson.ofLawson x) = Ici x := rfl
    exact heq ▸ e.isCompact_preimage.mpr (h (WithLawson.ofLawson x))

/-- Every complete lattice equipped with the Lawson topology is upper semicompact (since the whole
space is compact and every principal upper cone `Set.Ici x` is Lawson-closed). -/
theorem isUpperSemicompact_of_completeLattice (L : Type*) [CompleteLattice L]
    [TopologicalSpace L] [IsLawson L] : IsUpperSemicompact L := by
  have : CompactSpace L := IsLawson.compactSpace L
  refine ⟨fun x ↦ ?_⟩
  have hcl_lower : IsClosed (WithLower.ofLower ⁻¹' Ici x) :=
    @_root_.isClosed_Ici (WithLower L) _ _ _ (WithLower.toLower x)
  have hcl_wl : IsClosed (WithLawson.ofLawson ⁻¹' Ici x) :=
    lawsonClosed_of_lowerClosed (Ici x) hcl_lower
  have hcl : IsClosed (Ici x) := by
    rw [WithLawson.isClosed_preimage_ofLawson, ← IsLawson.topology_eq_lawson (α := L)] at hcl_wl
    exact hcl_wl
  exact hcl.isCompact

end IsLawson

namespace IsScott

/-- **Lawson--Xu Upper Semicompactness Criterion (Property R)**: if `WithLawson P` is upper
semicompact, then `WithScott P` satisfies Property R. -/
theorem hasPropertyR_of_isUpperSemicompact (P : Type*) [Preorder P]
    [IsLawson.IsUpperSemicompact (WithLawson P)] :
    HasPropertyR (WithScott P) := by
  classical
  refine ⟨fun A hAne U hU hsub ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := hAne
  let a₀ : P := WithScott.ofScott s₀
  let A' : Set P := WithScott.toScott ⁻¹' A
  let U' : Set P := WithScott.toScott ⁻¹' U
  let V : Set (WithLawson P) := WithLawson.ofLawson ⁻¹' U'
  have hVopen : IsOpen V := by
    rw [← isClosed_compl_iff]
    change IsClosed (WithLawson.ofLawson ⁻¹' (U')ᶜ)
    exact lawsonClosed_of_scottClosed _ hU.isClosed_compl
  have hK₀ : IsCompact (Ici (WithLawson.toLawson a₀)) :=
    IsLawson.IsUpperSemicompact.isCompact_Ici (WithLawson.toLawson a₀)
  let W : A' → Set (WithLawson P) := fun a ↦ (Ici (WithLawson.toLawson a.val))ᶜ ∪ V
  have hWopen : ∀ a : A', IsOpen (W a) := fun a ↦ by
    refine IsOpen.union ?_ hVopen
    rw [isOpen_compl_iff]
    change IsClosed (WithLawson.ofLawson ⁻¹' Ici a.val)
    exact lawsonClosed_of_lowerClosed _
      (@_root_.isClosed_Ici (WithLower P) _ _ _ (WithLower.toLower a.val))
  have hcov : Ici (WithLawson.toLawson a₀) ⊆ ⋃ a : A', W a := by
    intro x _
    by_cases hxV : x ∈ V
    · exact mem_iUnion.mpr ⟨⟨a₀, hs₀⟩, Or.inr hxV⟩
    · have hnot : WithScott.toScott (WithLawson.ofLawson x) ∉ U := hxV
      have hnot_inter :
          WithScott.toScott (WithLawson.ofLawson x) ∉
            ⋂ s ∈ A, nhdsKer ({s} : Set (WithScott P)) :=
        fun hm ↦ hnot (hsub hm)
      simp only [mem_iInter, not_forall] at hnot_inter
      obtain ⟨s, hsA, hnot_ker⟩ := hnot_inter
      rw [IsScott.nhdsKer_singleton, mem_Ici] at hnot_ker
      exact mem_iUnion.mpr ⟨⟨WithScott.ofScott s, hsA⟩, Or.inl hnot_ker⟩
  obtain ⟨t, ht⟩ := hK₀.elim_finite_subcover W hWopen hcov
  let F₀ : Finset (WithScott P) := t.image (fun a : A' ↦ WithScott.toScott a.val)
  refine ⟨insert s₀ F₀, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hsF₀
    · exact hs₀
    · rw [Finset.mem_image] at hsF₀
      obtain ⟨a, _, rfl⟩ := hsF₀
      exact a.property
  · intro y hy
    rw [mem_iInter₂] at hy
    have hy0 : a₀ ≤ WithScott.ofScott y := by
      have hyker := hy s₀ (Finset.mem_insert_self s₀ F₀)
      rwa [IsScott.nhdsKer_singleton, mem_Ici] at hyker
    have hmemK₀ : WithLawson.toLawson (WithScott.ofScott y) ∈ Ici (WithLawson.toLawson a₀) := hy0
    obtain ⟨a, hat, haW⟩ := mem_iUnion₂.mp (ht hmemK₀)
    rcases haW with hnot_le | hyV
    · exfalso
      apply hnot_le
      have hya := hy (WithScott.toScott a.val)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hat))
      rwa [IsScott.nhdsKer_singleton, mem_Ici] at hya
    · exact hyV

/-- **Lawson--Xu Upper Semicompactness Criterion (Property R, mixin form)**: any Scott-topologized
preorder whose Lawson topology is upper semicompact satisfies Property R. -/
theorem hasPropertyR (P : Type*) [Preorder P] [TopologicalSpace P] [IsScott P univ]
    [IsLawson.IsUpperSemicompact (WithLawson P)] : HasPropertyR P :=
  (Homeomorph.hasPropertyR_iff (IsScott.withScottHomeomorph (α := P))).mp
    (hasPropertyR_of_isUpperSemicompact P)

/-- **Lawson--Xu Upper Semicompactness Criterion (strong $d$-space)**: if `WithLawson P` is
upper semicompact, then `WithScott P` is a strong $d$-space. -/
theorem isStrongDSpace_of_isUpperSemicompact (P : Type*) [Preorder P]
    [IsLawson.IsUpperSemicompact (WithLawson P)] :
    IsStrongDSpace (WithScott P) :=
  @HasPropertyR.isStrongDSpace (WithScott P) _ (hasPropertyR_of_isUpperSemicompact P)

/-- **Lawson--Xu Upper Semicompactness Criterion (strong $d$-space, mixin form)**: any
Scott-topologized preorder whose Lawson topology is upper semicompact is a strong $d$-space. -/
theorem isStrongDSpace (P : Type*) [Preorder P] [TopologicalSpace P] [IsScott P univ]
    [IsLawson.IsUpperSemicompact (WithLawson P)] : IsStrongDSpace P :=
  @HasPropertyR.isStrongDSpace P _ (hasPropertyR P)

/-- Every complete lattice equipped with the Scott topology satisfies Property R. -/
theorem hasPropertyR_of_completeLattice (L : Type*) [CompleteLattice L] [TopologicalSpace L]
    [IsScott L univ] : HasPropertyR L :=
  let _ : IsLawson.IsUpperSemicompact (WithLawson L) :=
    IsLawson.isUpperSemicompact_of_completeLattice (WithLawson L)
  hasPropertyR L

/-- Every complete lattice equipped with the Scott topology is a strong $d$-space. -/
theorem isStrongDSpace_of_completeLattice (L : Type*) [CompleteLattice L] [TopologicalSpace L]
    [IsScott L univ] : IsStrongDSpace L :=
  @HasPropertyR.isStrongDSpace L _ (hasPropertyR_of_completeLattice L)

private lemma mem_iInter_nhdsKer_inter_iff_scott {P : Type*} [Preorder P] [TopologicalSpace P]
    [IsScott P univ] {D : Set P} (hDne : D.Nonempty) {u x : P} (hDlub : IsLUB D u) {z : P} :
    z ∈ (⋂ d ∈ D, nhdsKer ({d} : Set P) ∩ nhdsKer ({x} : Set P)) ↔
      z ∈ nhdsKer ({u} : Set P) ∩ nhdsKer ({x} : Set P) := by
  simp only [mem_iInter₂, mem_inter_iff, IsScott.nhdsKer_singleton, mem_Ici]
  constructor
  · intro hz
    obtain ⟨d₀, hd₀⟩ := hDne
    exact ⟨hDlub.2 (fun d hd ↦ (hz d hd).1), (hz d₀ hd₀).2⟩
  · rintro ⟨huz, hxz⟩ d hd
    exact ⟨(hDlub.1 hd).trans huz, hxz⟩

private lemma notMem_lowerClosure_Ici_inter_iff_scott {P : Type*} [Preorder P]
    [TopologicalSpace P] [IsScott P univ] {A : Set P} {x y : P} :
    y ∉ (lowerClosure (Ici x ∩ A) : Set P) ↔
      nhdsKer ({y} : Set P) ∩ nhdsKer ({x} : Set P) ⊆ Aᶜ := by
  simp only [SetLike.mem_coe, mem_lowerClosure, mem_inter_iff, mem_Ici, not_exists, not_and,
    subset_def, mem_compl_iff, IsScott.nhdsKer_singleton]
  constructor
  · intro h z ⟨hyz, hxz⟩ hzA
    exact h z ⟨hxz, hzA⟩ hyz
  · intro h a ⟨hxa, haA⟩ hya
    exact h a ⟨hya, hxa⟩ haA

/-- **Lawson--Xu Strong $d$-Space Characterization**: a directed-complete poset equipped with the
Scott topology is a strong $d$-space if and only if for every Scott-closed subset `A` and every
`x : P`, the lower closure `lowerClosure (Set.Ici x ∩ A)` is Scott-closed. -/
theorem isStrongDSpace_iff_dirSupClosed {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [TopologicalSpace P] [IsScott P univ] :
    IsStrongDSpace P ↔
      ∀ ⦃A : Set P⦄, IsClosed A → ∀ x : P, IsClosed (lowerClosure (Ici x ∩ A) : Set P) := by
  constructor
  · intro hS A hA x
    rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
    refine ⟨(lowerClosure (Ici x ∩ A)).lower, fun D hDsub hDne hDdir u hDlub ↦ ?_⟩
    by_contra hu_not
    have hU_sub :
        (⋂ d ∈ D, nhdsKer ({d} : Set P) ∩ nhdsKer ({x} : Set P)) ⊆ Aᶜ := by
      intro z hz
      rw [mem_iInter_nhdsKer_inter_iff_scott hDne hDlub] at hz
      exact (notMem_lowerClosure_Ici_inter_iff_scott.mp hu_not) hz
    have hD_dir : IsDirectedSet D := ⟨hDne, fun a ha b hb ↦ by
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨c, hc, IsScott.specializes_iff_le.mpr hac, IsScott.specializes_iff_le.mpr hbc⟩⟩
    obtain ⟨d, hdD, hdsub⟩ :=
      hS.exists_subset_of_iInter_nhdsKer_subset hD_dir x hA.isOpen_compl hU_sub
    exact (notMem_lowerClosure_Ici_inter_iff_scott.mpr hdsub) (hDsub hdD)
  · intro hcl
    refine ⟨fun D hD x U hU hsub ↦ ?_⟩
    have hDdir : DirectedOn (· ≤ ·) D := fun a ha b hb ↦ by
      obtain ⟨c, hc, hca, hcb⟩ := hD.directedOn a ha b hb
      exact ⟨c, hc, IsScott.specializes_iff_le.mp hca, IsScott.specializes_iff_le.mp hcb⟩
    obtain ⟨u, hDlub⟩ := Order.IsDirectedComplete.exists_isLUB hD.nonempty hDdir
    have hu_sub : nhdsKer ({u} : Set P) ∩ nhdsKer ({x} : Set P) ⊆ U :=
      fun z hz ↦ hsub ((mem_iInter_nhdsKer_inter_iff_scott hD.nonempty hDlub).mpr hz)
    have hAcl : IsClosed (Uᶜ) := hU.isClosed_compl
    have hu_not : u ∉ (lowerClosure (Ici x ∩ Uᶜ) : Set P) :=
      notMem_lowerClosure_Ici_inter_iff_scott.mpr (by simpa only [compl_compl] using hu_sub)
    have hdsc : DirSupClosed (lowerClosure (Ici x ∩ Uᶜ) : Set P) :=
      IsScott.dirSupClosed_of_isClosed (hcl hAcl x)
    have hnot_sub : ¬ (D ⊆ (lowerClosure (Ici x ∩ Uᶜ) : Set P)) :=
      fun hDsub ↦ hu_not (hdsc hDsub hD.nonempty hDdir hDlub)
    rw [not_subset] at hnot_sub
    obtain ⟨d, hdD, hdnot⟩ := hnot_sub
    refine ⟨d, hdD, ?_⟩
    have hdsub := notMem_lowerClosure_Ici_inter_iff_scott.mp hdnot
    simpa only [compl_compl] using hdsub

end IsScott

end Topology

/-! ### Separating examples -/

namespace TopologicalSpace

section Witnesses

/-- The Sierpiński space `Prop` satisfies Property R. -/
theorem hasPropertyR_prop : HasPropertyR Prop :=
  HasPropertyR.of_finite

/-- The Sierpiński space `Prop` is a strong $d$-space. -/
theorem isStrongDSpace_prop : IsStrongDSpace Prop :=
  @HasPropertyR.isStrongDSpace Prop _ hasPropertyR_prop

/-- `ℝ` with the Euclidean topology satisfies Property R. -/
theorem hasPropertyR_real : HasPropertyR ℝ :=
  @IsWellFilteredSpace.hasPropertyR ℝ _ isWellFilteredSpace_real IsCompactCoherent.of_t2Space

/-- `ℝ` with the Euclidean topology is a strong $d$-space. -/
theorem isStrongDSpace_real : IsStrongDSpace ℝ :=
  @HasPropertyR.isStrongDSpace ℝ _ hasPropertyR_real

/-- `CofiniteTopology ℕ` satisfies Property R (even though it is not well-filtered), separating
Property R from well-filteredness. -/
theorem hasPropertyR_cofinite_nat : HasPropertyR (CofiniteTopology ℕ) :=
  HasPropertyR.of_t1Space

/-- `CofiniteTopology ℕ` is a strong $d$-space (even though it is not well-filtered). -/
theorem isStrongDSpace_cofinite_nat : IsStrongDSpace (CofiniteTopology ℕ) :=
  @HasPropertyR.isStrongDSpace (CofiniteTopology ℕ) _ hasPropertyR_cofinite_nat

/-- `Topology.WithScott (Set ℕ)` is a non-$T_1$ space satisfying Property R. -/
theorem hasPropertyR_withScott_set_nat : HasPropertyR (Topology.WithScott (Set ℕ)) :=
  let _ : Topology.IsLawson.IsUpperSemicompact (Topology.WithLawson (Set ℕ)) :=
    Topology.IsLawson.isUpperSemicompact_of_completeLattice (Topology.WithLawson (Set ℕ))
  Topology.IsScott.hasPropertyR_of_isUpperSemicompact (Set ℕ)

/-- `Topology.WithScott (Set ℕ)` is a non-$T_1$ strong $d$-space. -/
theorem isStrongDSpace_withScott_set_nat : IsStrongDSpace (Topology.WithScott (Set ℕ)) :=
  @HasPropertyR.isStrongDSpace (Topology.WithScott (Set ℕ)) _ hasPropertyR_withScott_set_nat

/-- `Topology.WithScott ℕ` is not a strong $d$-space (because it is not even a $d$-space). -/
theorem not_isStrongDSpace_withScott_nat : ¬ IsStrongDSpace (Topology.WithScott ℕ) :=
  fun h ↦ not_isDSpace_withScott_nat (@IsStrongDSpace.isDSpace (Topology.WithScott ℕ) _ h)

/-- `Topology.WithScott ℕ` does not satisfy Property R. -/
theorem not_hasPropertyR_withScott_nat : ¬ HasPropertyR (Topology.WithScott ℕ) :=
  fun h ↦
    not_isStrongDSpace_withScott_nat (@HasPropertyR.isStrongDSpace (Topology.WithScott ℕ) _ h)

end Witnesses

end TopologicalSpace

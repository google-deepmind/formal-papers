module

public import Mathlib.Topology.Order.UpperLowerSetTopology
public import TauCeti.Topology.Spectral.ProConstructible

/-!
# Thomason Subsets of Topological Spaces

A subset $W \subseteq X$ of a topological space is a **Thomason subset** if it can be written as a
union of closed subsets whose complements are quasi-compact, equivalently if its complement $W^c$
is an intersection of quasi-compact open subsets. Every Thomason subset is stable under
specialization and open for the constructible topology (so its complement is pro-constructible).

On a compact, quasi-sober, quasi-separated prespectral space (in particular on any spectral space),
a subset is Thomason if and only if it is open in the constructible topology and stable under
specialization, and any directed cover of a pro-constructible subset by Thomason subsets admits a
single dominating member. On a Noetherian space, Thomason subsets coincide with subsets stable
under specialization.

## Main definitions

- `PaperLib.TopologicalSpace.IsThomasonSubset`: predicate for unions of closed subsets with
  quasi-compact complements.

## Main results

- `PaperLib.TopologicalSpace.isThomasonSubset_def`,
  `PaperLib.TopologicalSpace.isThomasonSubset_iff`,
  `PaperLib.TopologicalSpace.isThomasonSubset_iff_forall_mem`,
  `PaperLib.TopologicalSpace.isThomasonSubset_iff_compl_sInter_isOpen_isCompact`:
  characterizations of Thomason subsets.
- `PaperLib.TopologicalSpace.IsClosed.isThomasonSubset_of_isCompact_compl`,
  `PaperLib.TopologicalSpace.IsThomasonSubset.stableUnderSpecialization`,
  `PaperLib.TopologicalSpace.IsThomasonSubset.stableUnderGeneralization_compl`: basic bridges
  from closed subsets with quasi-compact complements and to specialization and generalization
  stability.
- `PaperLib.TopologicalSpace.isThomasonSubset_empty`,
  `PaperLib.TopologicalSpace.isThomasonSubset_univ`,
  `PaperLib.TopologicalSpace.IsThomasonSubset.union`,
  `PaperLib.TopologicalSpace.IsThomasonSubset.inter`,
  `PaperLib.TopologicalSpace.isThomasonSubset_sUnion`,
  `PaperLib.TopologicalSpace.isThomasonSubset_iUnion`,
  `PaperLib.TopologicalSpace.isThomasonSubset_biUnion`,
  `PaperLib.TopologicalSpace.Finset.isThomasonSubset_biInter`,
  `PaperLib.TopologicalSpace.Set.Finite.isThomasonSubset_biInter`: lattice closure in arbitrary
  topological spaces.
- `PaperLib.TopologicalSpace.IsThomasonSubset.preimage_of_isSpectralMap`,
  `PaperLib.TopologicalSpace.Homeomorph.isThomasonSubset_preimage_iff`,
  `PaperLib.TopologicalSpace.Homeomorph.isThomasonSubset_image_iff`: spectral preimage
  functoriality and homeomorphism invariance.
- `PaperLib.TopologicalSpace.IsThomasonSubset.isOpen_constructibleTopology`,
  `PaperLib.TopologicalSpace.IsThomasonSubset.isProConstructible_compl`,
  `PaperLib.TopologicalSpace.IsCompact.isThomasonSubset_of_stableUnderSpecialization`,
  `isThomasonSubset_iff_isProConstructible_compl_and_stableUnderSpecialization`,
  `isThomasonSubset_iff_isProConstructible_compl_and_stableUnderGeneralization_compl`, and
  `isThomasonSubset_iff_isOpen_constructibleTopology_and_stableUnderSpecialization`
  (constructible duality and spectral characterizations, in `PaperLib.TopologicalSpace`).
- `PaperLib.TopologicalSpace.IsThomasonSubset.nonempty_closed_isCompact_compl_subset`,
  `PaperLib.TopologicalSpace.IsThomasonSubset.directedOn_closed_isCompact_compl_subset`,
  `PaperLib.TopologicalSpace.IsThomasonSubset.eq_sUnion_closed_isCompact_compl_subset`,
  `TauCeti.IsProConstructible.exists_subset_of_subset_iUnion_isThomasonSubset`,
  `IsClosed.exists_subset_of_subset_iUnion_isThomasonSubset`,
  `TauCeti.IsProConstructible.exists_mem_subset_of_subset_biUnion_isThomasonSubset`,
  `IsClosed.exists_mem_subset_of_subset_biUnion_isThomasonSubset`,
  `TauCeti.IsProConstructible.exists_isClosed_isCompact_compl_subset_of_isThomasonSubset`,
  `IsClosed.exists_isClosed_isCompact_compl_subset_of_isThomasonSubset`
  (in `PaperLib.TopologicalSpace`): canonical directed presentations and directed Thomason covers of
  pro-constructible and closed subsets.
- `PaperLib.TopologicalSpace.isThomasonSubset_iff_stableUnderSpecialization`: Noetherian
  equivalence with stability under specialization.
- `PaperLib.TopologicalSpace.isThomasonSubset_singleton_zero_withUpperSetNat`,
  `PaperLib.TopologicalSpace.not_isThomasonSubset_singleton_one_withUpperSetNat`,
  `PaperLib.TopologicalSpace.exists_nontrivial_isThomasonSubset`,
  `PaperLib.TopologicalSpace.exists_nontrivial_not_isThomasonSubset`,
  `PaperLib.TopologicalSpace.not_isThomasonSubset_singleton_zero_nat`,
  `PaperLib.TopologicalSpace.exists_nontrivial_stableUnderSpecialization_and_not_isThomasonSubset`:
  nontrivial positive, negative, and separation witnesses.

## References

- R. W. Thomason, *The classification of triangulated subcategories*, Compositio Math. **105**
  (1997), 1–27, doi:10.1023/a:1017932514274.
- M. Hochster, *Prime ideal structure in commutative rings*, Trans. Amer. Math. Soc. **142**
  (1969), 43–60, doi:10.1090/s0002-9947-1969-0251026-x.
- M. Dickmann, N. Schwartz, and M. Tressl, *Spectral Spaces*, Cambridge University Press, 2019,
  doi:10.1017/9781316543870.
-/

public section

open Set Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

section General

variable {X : Type*} [TopologicalSpace X]

/-! ### Definition and characterizations -/

/-- A subset $W \subseteq X$ of a topological space is a **Thomason subset** if there exists a
collection $S$ of closed subsets of $X$ with quasi-compact complements whose union is $W$. -/
def IsThomasonSubset (W : Set X) : Prop :=
  ∃ S : Set (Set X), (∀ V ∈ S, IsClosed V ∧ IsCompact Vᶜ) ∧ W = ⋃₀ S

/-- Definitional equality for `PaperLib.TopologicalSpace.IsThomasonSubset`. -/
theorem isThomasonSubset_def (W : Set X) :
    IsThomasonSubset W =
      (∃ S : Set (Set X), (∀ V ∈ S, IsClosed V ∧ IsCompact Vᶜ) ∧ W = ⋃₀ S) := by
  rfl

/-- Unfolding iff characterization of `PaperLib.TopologicalSpace.IsThomasonSubset`. -/
@[grind =]
theorem isThomasonSubset_iff {W : Set X} :
    IsThomasonSubset W ↔ ∃ S : Set (Set X), (∀ V ∈ S, IsClosed V ∧ IsCompact Vᶜ) ∧ W = ⋃₀ S :=
  Iff.rfl

/-- A subset $W \subseteq X$ is a Thomason subset if and only if every point $x \in W$ belongs to
some closed subset $V \subseteq W$ whose complement $V^c$ is quasi-compact. -/
theorem isThomasonSubset_iff_forall_mem {W : Set X} :
    IsThomasonSubset W ↔ ∀ x ∈ W, ∃ V, (IsClosed V ∧ IsCompact Vᶜ) ∧ x ∈ V ∧ V ⊆ W := by
  rw [isThomasonSubset_def]
  constructor
  · rintro ⟨S, hS, rfl⟩ x ⟨V, hVS, hxV⟩
    exact ⟨V, hS V hVS, hxV, subset_sUnion_of_mem hVS⟩
  · intro h
    refine ⟨{V : Set X | (IsClosed V ∧ IsCompact Vᶜ) ∧ V ⊆ W}, fun V hV ↦ hV.1, ?_⟩
    refine Subset.antisymm (fun x hxW ↦ ?_) (sUnion_subset fun V hV ↦ hV.2)
    rcases h x hxW with ⟨V, hV, hxV, hVW⟩
    exact mem_sUnion.mpr ⟨V, ⟨hV, hVW⟩, hxV⟩

/-- A subset $W \subseteq X$ is a Thomason subset if and only if its complement $W^c$ is an
intersection of quasi-compact open subsets of $X$. -/
theorem isThomasonSubset_iff_compl_sInter_isOpen_isCompact {W : Set X} :
    IsThomasonSubset W ↔ ∃ U : Set (Set X), (∀ O ∈ U, IsOpen O ∧ IsCompact O) ∧ Wᶜ = ⋂₀ U := by
  rw [isThomasonSubset_def]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨compl '' S, ?_, compl_sUnion S⟩
    rintro O ⟨V, hVS, rfl⟩
    exact ⟨(hS V hVS).1.isOpen_compl, (hS V hVS).2⟩
  · rintro ⟨U, hU, hWc⟩
    refine ⟨compl '' U, ?_, ?_⟩
    · rintro V ⟨O, hOU, rfl⟩
      exact ⟨(hU O hOU).1.isClosed_compl, by simpa only [compl_compl] using (hU O hOU).2⟩
    · apply compl_injective
      rw [hWc, compl_sUnion, image_image]
      simp only [compl_compl, image_id']

/-- Every closed subset $V \subseteq X$ whose complement $V^c$ is quasi-compact is a Thomason
subset. -/
theorem IsClosed.isThomasonSubset_of_isCompact_compl {V : Set X}
    (hV : IsClosed V) (hk : IsCompact Vᶜ) : IsThomasonSubset V :=
  ⟨{V}, fun _ hW ↦ mem_singleton_iff.mp hW ▸ ⟨hV, hk⟩, (sUnion_singleton V).symm⟩

/-- Every Thomason subset of a topological space is stable under specialization. -/
theorem IsThomasonSubset.stableUnderSpecialization {W : Set X} (hW : IsThomasonSubset W) :
    StableUnderSpecialization W := by
  rcases hW with ⟨S, hS, rfl⟩
  exact stableUnderSpecialization_sUnion S fun V hVS ↦ (hS V hVS).1.stableUnderSpecialization

/-- The complement of every Thomason subset of a topological space is stable under
generalization. -/
theorem IsThomasonSubset.stableUnderGeneralization_compl {W : Set X} (hW : IsThomasonSubset W) :
    StableUnderGeneralization Wᶜ :=
  hW.stableUnderSpecialization.compl

/-! ### Lattice closure and spectral functoriality -/

/-- The empty subset of any topological space is a Thomason subset. -/
@[simp]
theorem isThomasonSubset_empty : IsThomasonSubset (∅ : Set X) :=
  ⟨∅, fun _ h ↦ False.elim h, sUnion_empty.symm⟩

/-- The whole space `Set.univ` of any topological space is a Thomason subset. -/
@[simp]
theorem isThomasonSubset_univ : IsThomasonSubset (Set.univ : Set X) :=
  IsClosed.isThomasonSubset_of_isCompact_compl isClosed_univ
    (by simpa only [compl_univ] using isCompact_empty)

/-- The binary union of two Thomason subsets is a Thomason subset. -/
theorem IsThomasonSubset.union {W₁ W₂ : Set X}
    (h₁ : IsThomasonSubset W₁) (h₂ : IsThomasonSubset W₂) :
    IsThomasonSubset (W₁ ∪ W₂) := by
  rcases h₁ with ⟨S₁, hS₁, rfl⟩
  rcases h₂ with ⟨S₂, hS₂, rfl⟩
  exact ⟨S₁ ∪ S₂, fun V hV ↦ hV.elim (hS₁ V) (hS₂ V), (sUnion_union S₁ S₂).symm⟩

/-- The binary intersection of two Thomason subsets is a Thomason subset. -/
theorem IsThomasonSubset.inter {W₁ W₂ : Set X}
    (h₁ : IsThomasonSubset W₁) (h₂ : IsThomasonSubset W₂) :
    IsThomasonSubset (W₁ ∩ W₂) := by
  rw [isThomasonSubset_iff_forall_mem]
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨V₁, ⟨hc₁, hk₁⟩, hxV₁, hV₁⟩ := isThomasonSubset_iff_forall_mem.mp h₁ x hx₁
  obtain ⟨V₂, ⟨hc₂, hk₂⟩, hxV₂, hV₂⟩ := isThomasonSubset_iff_forall_mem.mp h₂ x hx₂
  refine ⟨V₁ ∩ V₂, ⟨hc₁.inter hc₂, ?_⟩, ⟨hxV₁, hxV₂⟩, inter_subset_inter hV₁ hV₂⟩
  rw [compl_inter]
  exact hk₁.union hk₂

/-- Any set-indexed union of Thomason subsets is a Thomason subset. -/
theorem isThomasonSubset_sUnion {S : Set (Set X)}
    (hS : ∀ W ∈ S, IsThomasonSubset W) : IsThomasonSubset (⋃₀ S) := by
  rw [isThomasonSubset_iff_forall_mem]
  rintro x ⟨W, hWS, hxW⟩
  obtain ⟨V, hV, hxV, hVW⟩ := isThomasonSubset_iff_forall_mem.mp (hS W hWS) x hxW
  exact ⟨V, hV, hxV, hVW.trans (subset_sUnion_of_mem hWS)⟩

/-- Any indexed union of Thomason subsets is a Thomason subset. -/
theorem isThomasonSubset_iUnion {ι : Sort*} {W : ι → Set X}
    (hW : ∀ i, IsThomasonSubset (W i)) : IsThomasonSubset (⋃ i, W i) := by
  rw [← sUnion_range]
  exact isThomasonSubset_sUnion (forall_mem_range.mpr hW)

/-- Any bounded union of Thomason subsets is a Thomason subset. -/
theorem isThomasonSubset_biUnion {ι : Type*} {I : Set ι} {W : ι → Set X}
    (hW : ∀ i ∈ I, IsThomasonSubset (W i)) : IsThomasonSubset (⋃ i ∈ I, W i) :=
  isThomasonSubset_iUnion fun i ↦ isThomasonSubset_iUnion (hW i)

/-- A finite intersection of Thomason subsets indexed by a `Finset` is a Thomason subset in any
topological space. -/
theorem Finset.isThomasonSubset_biInter {ι : Type*} (F : Finset ι) {W : ι → Set X}
    (hW : ∀ i ∈ F, IsThomasonSubset (W i)) : IsThomasonSubset (⋂ i ∈ F, W i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, iInter_of_empty, iInter_univ] using isThomasonSubset_univ
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hW a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))

/-- A finite intersection of Thomason subsets indexed by a finite set is a Thomason subset in any
topological space. -/
theorem Set.Finite.isThomasonSubset_biInter {ι : Type*} {I : Set ι} (hI : I.Finite)
    {W : ι → Set X} (hW : ∀ i ∈ I, IsThomasonSubset (W i)) :
    IsThomasonSubset (⋂ i ∈ I, W i) := by
  simpa only [Set.Finite.mem_toFinset] using
    Finset.isThomasonSubset_biInter hI.toFinset fun i hi ↦ hW i (hI.mem_toFinset.mp hi)

/-- Preimages of Thomason subsets along spectral maps are Thomason subsets. -/
theorem IsThomasonSubset.preimage_of_isSpectralMap {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) {W : Set Y} (hW : IsThomasonSubset W) :
    IsThomasonSubset (f ⁻¹' W) := by
  rw [isThomasonSubset_iff_forall_mem] at hW ⊢
  intro x hx
  obtain ⟨V, ⟨hVc, hVk⟩, hfxV, hVW⟩ := hW (f x) hx
  refine ⟨f ⁻¹' V, ⟨hVc.preimage hf.continuous, ?_⟩, hfxV, preimage_mono hVW⟩
  rw [← preimage_compl]
  exact hf.isCompact_preimage_of_isOpen hVc.isOpen_compl hVk

/-- Homeomorphisms preserve and reflect Thomason subsets under preimage. -/
theorem Homeomorph.isThomasonSubset_preimage_iff {Y : Type*} [TopologicalSpace Y]
    (e : X ≃ₜ Y) {W : Set Y} :
    IsThomasonSubset (e ⁻¹' W) ↔ IsThomasonSubset W :=
  ⟨fun h ↦ by
    simpa only [preimage_preimage, e.apply_symm_apply, preimage_id'] using
      h.preimage_of_isSpectralMap e.symm.isProperMap.isSpectralMap,
    fun h ↦ h.preimage_of_isSpectralMap e.isProperMap.isSpectralMap⟩

/-- Homeomorphisms preserve and reflect Thomason subsets under direct image. -/
theorem Homeomorph.isThomasonSubset_image_iff {Y : Type*} [TopologicalSpace Y]
    (e : X ≃ₜ Y) {W : Set X} :
    IsThomasonSubset (e '' W) ↔ IsThomasonSubset W := by
  rw [← Homeomorph.isThomasonSubset_preimage_iff e, preimage_image_eq W e.injective]

/-! ### Constructible duality and canonical directed presentations -/

/-- Every Thomason subset is open in the constructible topology. -/
theorem IsThomasonSubset.isOpen_constructibleTopology {W : Set X} (hW : IsThomasonSubset W) :
    IsOpen[constructibleTopology X] W := by
  rcases hW with ⟨S, hS, rfl⟩
  exact @isOpen_sUnion X (constructibleTopology X) S fun V hVS ↦
    (hS V hVS).2.isOpen_constructibleTopology_of_isClosed (hS V hVS).1

/-- The complement of every Thomason subset is pro-constructible. -/
theorem IsThomasonSubset.isProConstructible_compl {W : Set X} (hW : IsThomasonSubset W) :
    _root_.TauCeti.IsProConstructible Wᶜ :=
  _root_.TauCeti.isProConstructible_iff_isClosed.mpr
    ((@isClosed_compl_iff X (constructibleTopology X) W).mpr hW.isOpen_constructibleTopology)

/-- Every Thomason subset is equal to the union of all closed subsets with quasi-compact complement
contained in it. -/
theorem IsThomasonSubset.eq_sUnion_closed_isCompact_compl_subset {W : Set X}
    (hW : IsThomasonSubset W) :
    W = ⋃₀ {V : Set X | (IsClosed V ∧ IsCompact Vᶜ) ∧ V ⊆ W} := by
  refine Subset.antisymm (fun x hxW ↦ ?_) (sUnion_subset fun V hV ↦ hV.2)
  obtain ⟨V, hV, hxV, hVW⟩ := isThomasonSubset_iff_forall_mem.mp hW x hxW
  exact mem_sUnion.mpr ⟨V, ⟨hV, hVW⟩, hxV⟩

/-- In a quasi-compact space, the family of closed subsets with quasi-compact complement contained
in $W$ is nonempty (witnessed by $\emptyset$). -/
theorem IsThomasonSubset.nonempty_closed_isCompact_compl_subset [CompactSpace X] (W : Set X) :
    {V : Set X | (IsClosed V ∧ IsCompact Vᶜ) ∧ V ⊆ W}.Nonempty :=
  ⟨∅, ⟨⟨isClosed_empty, by simpa only [compl_empty] using isCompact_univ⟩, empty_subset W⟩⟩

/-- In a quasi-separated space, the family of closed subsets with quasi-compact complement
contained in $W$ is directed under inclusion. -/
theorem IsThomasonSubset.directedOn_closed_isCompact_compl_subset [QuasiSeparatedSpace X]
    (W : Set X) :
    DirectedOn (· ⊆ ·) {V : Set X | (IsClosed V ∧ IsCompact Vᶜ) ∧ V ⊆ W} := by
  rintro V₁ ⟨⟨hc₁, hk₁⟩, hsub₁⟩ V₂ ⟨⟨hc₂, hk₂⟩, hsub₂⟩
  refine ⟨V₁ ∪ V₂, ⟨⟨hc₁.union hc₂, ?_⟩, union_subset hsub₁ hsub₂⟩,
    subset_union_left, subset_union_right⟩
  rw [compl_union]
  exact QuasiSeparatedSpace.inter_isCompact V₁ᶜ V₂ᶜ hc₁.isOpen_compl hk₁ hc₂.isOpen_compl hk₂

/-- In a prespectral space, any subset $W \subseteq X$ that is stable under specialization and has
quasi-compact complement $W^c$ is a Thomason subset. -/
theorem IsCompact.isThomasonSubset_of_stableUnderSpecialization [PrespectralSpace X]
    {W : Set X} (hk : IsCompact Wᶜ) (hs : StableUnderSpecialization W) :
    IsThomasonSubset W :=
  isThomasonSubset_iff_compl_sInter_isOpen_isCompact.mpr
    ⟨{O : Set X | IsOpen O ∧ IsCompact O ∧ Wᶜ ⊆ O}, fun _ hO ↦ ⟨hO.1, hO.2.1⟩,
      hk.eq_sInter_of_stableUnderGeneralization hs.compl⟩

end General

/-! ### Spectral characterizations and directed Thomason covers -/

section Spectral

variable {X : Type*} [TopologicalSpace X]
  [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]

/-- In a compact, quasi-sober, quasi-separated prespectral space (in particular in any spectral
space), a subset $W \subseteq X$ is a Thomason subset if and only if its complement $W^c$ is
pro-constructible and $W$ is stable under specialization. -/
theorem isThomasonSubset_iff_isProConstructible_compl_and_stableUnderSpecialization {W : Set X} :
    IsThomasonSubset W ↔ _root_.TauCeti.IsProConstructible Wᶜ ∧ StableUnderSpecialization W :=
  ⟨fun hW ↦ ⟨hW.isProConstructible_compl, hW.stableUnderSpecialization⟩,
    fun ⟨hpc, hs⟩ ↦
      IsCompact.isThomasonSubset_of_stableUnderSpecialization hpc.isCompact hs⟩

/-- In a compact, quasi-sober, quasi-separated prespectral space (in particular in any spectral
space), a subset $W \subseteq X$ is a Thomason subset if and only if its complement $W^c$ is
pro-constructible and stable under generalization. -/
theorem isThomasonSubset_iff_isProConstructible_compl_and_stableUnderGeneralization_compl
    {W : Set X} :
    IsThomasonSubset W ↔ _root_.TauCeti.IsProConstructible Wᶜ ∧ StableUnderGeneralization Wᶜ := by
  rw [isThomasonSubset_iff_isProConstructible_compl_and_stableUnderSpecialization,
    stableUnderGeneralization_compl_iff]

/-- In a compact, quasi-sober, quasi-separated prespectral space (in particular in any spectral
space), a subset $W \subseteq X$ is a Thomason subset if and only if $W$ is open in the
constructible topology and stable under specialization. -/
theorem isThomasonSubset_iff_isOpen_constructibleTopology_and_stableUnderSpecialization
    {W : Set X} :
    IsThomasonSubset W ↔ IsOpen[constructibleTopology X] W ∧ StableUnderSpecialization W := by
  rw [isThomasonSubset_iff_isProConstructible_compl_and_stableUnderSpecialization,
    _root_.TauCeti.isProConstructible_iff_isClosed,
    @isClosed_compl_iff X (constructibleTopology X) W]

/-- In a compact, quasi-sober, quasi-separated prespectral space, if a pro-constructible subset
$Z \subseteq X$ is covered by the union of a nonempty directed family $(W_i)_{i \in \iota}$ of
Thomason subsets, then $Z \subseteq W_j$ for some single index $j \in \iota$. -/
theorem TauCeti.IsProConstructible.exists_subset_of_subset_iUnion_isThomasonSubset
    {Z : Set X} (hZ : _root_.TauCeti.IsProConstructible Z) {ι : Type*} [Nonempty ι] {W : ι → Set X}
    (hdir : Directed (· ⊆ ·) W) (hW : ∀ i, IsThomasonSubset (W i)) (hcov : Z ⊆ ⋃ i, W i) :
    ∃ j : ι, Z ⊆ W j := by
  have hZc : IsClosed (WithTopology.ofTopology ⁻¹' Z : Set (WithConstructibleTopology X)) :=
    WithConstructibleTopology.isClosed_iff.mpr
      (_root_.TauCeti.isProConstructible_iff_isClosed.mp hZ)
  have hWo (i : ι) :
      IsOpen (WithTopology.ofTopology ⁻¹' W i : Set (WithConstructibleTopology X)) :=
    WithConstructibleTopology.isOpen_iff.mpr (hW i).isOpen_constructibleTopology
  have hcov' :
      (WithTopology.ofTopology ⁻¹' Z : Set (WithConstructibleTopology X)) ⊆
        ⋃ i, WithTopology.ofTopology ⁻¹' W i := by
    rw [← preimage_iUnion]
    exact preimage_mono hcov
  obtain ⟨F, hF⟩ := hZc.isCompact.elim_finite_subcover
    (fun i ↦ (WithTopology.ofTopology ⁻¹' W i : Set (WithConstructibleTopology X))) hWo hcov'
  rw [← preimage_iUnion₂] at hF
  replace hF : Z ⊆ ⋃ i ∈ F, W i :=
    (WithTopology.equiv X (constructibleTopology X)).surjective.preimage_subset_preimage_iff.mp hF
  obtain ⟨j, hj⟩ := (show Directed (· ≤ ·) W from hdir).finset_le F
  exact ⟨j, hF.trans (iUnion₂_subset hj)⟩

/-- In a compact, quasi-sober, quasi-separated prespectral space, if a closed subset
$Z \subseteq X$ is covered by the union of a nonempty directed family $(W_i)_{i \in \iota}$ of
Thomason subsets, then $Z \subseteq W_j$ for some single index $j \in \iota$. -/
theorem IsClosed.exists_subset_of_subset_iUnion_isThomasonSubset
    {Z : Set X} (hZ : IsClosed Z) {ι : Type*} [Nonempty ι] {W : ι → Set X}
    (hdir : Directed (· ⊆ ·) W) (hW : ∀ i, IsThomasonSubset (W i)) (hcov : Z ⊆ ⋃ i, W i) :
    ∃ j : ι, Z ⊆ W j :=
  TauCeti.IsProConstructible.exists_subset_of_subset_iUnion_isThomasonSubset
    hZ.isProConstructible hdir hW hcov

/-- In a compact, quasi-sober, quasi-separated prespectral space, if a pro-constructible subset
$Z \subseteq X$ is covered by the union of a family $(W_i)_{i \in c}$ of Thomason subsets directed
on a nonempty index set $c \subseteq \iota$, then $Z \subseteq W_j$ for some $j \in c$. -/
theorem TauCeti.IsProConstructible.exists_mem_subset_of_subset_biUnion_isThomasonSubset
    {Z : Set X} (hZ : _root_.TauCeti.IsProConstructible Z) {ι : Type*} {c : Set ι} {W : ι → Set X}
    (hc : c.Nonempty) (hdir : DirectedOn (fun i j ↦ W i ⊆ W j) c)
    (hW : ∀ i ∈ c, IsThomasonSubset (W i)) (hcov : Z ⊆ ⋃ i ∈ c, W i) :
    ∃ j ∈ c, Z ⊆ W j := by
  have : Nonempty c := hc.to_subtype
  have hcov' : Z ⊆ ⋃ i : c, W i.val := by simpa only [biUnion_eq_iUnion] using hcov
  obtain ⟨⟨j, hjc⟩, hZW⟩ :=
    TauCeti.IsProConstructible.exists_subset_of_subset_iUnion_isThomasonSubset
      hZ hdir.directed_val (fun i ↦ hW i.val i.property) hcov'
  exact ⟨j, hjc, hZW⟩

/-- In a compact, quasi-sober, quasi-separated prespectral space, if a closed subset
$Z \subseteq X$ is covered by the union of a family $(W_i)_{i \in c}$ of Thomason subsets directed
on a nonempty index set $c \subseteq \iota$, then $Z \subseteq W_j$ for some $j \in c$. -/
theorem IsClosed.exists_mem_subset_of_subset_biUnion_isThomasonSubset
    {Z : Set X} (hZ : IsClosed Z) {ι : Type*} {c : Set ι} {W : ι → Set X}
    (hc : c.Nonempty) (hdir : DirectedOn (fun i j ↦ W i ⊆ W j) c)
    (hW : ∀ i ∈ c, IsThomasonSubset (W i)) (hcov : Z ⊆ ⋃ i ∈ c, W i) :
    ∃ j ∈ c, Z ⊆ W j :=
  TauCeti.IsProConstructible.exists_mem_subset_of_subset_biUnion_isThomasonSubset
    hZ.isProConstructible hc hdir hW hcov

/-- In a compact, quasi-sober, quasi-separated prespectral space, if a pro-constructible subset
$Z \subseteq X$ is contained in a Thomason subset $W \subseteq X$, then there exists a closed
subset $V \subseteq X$ with quasi-compact complement $V^c$ such that $Z \subseteq V \subseteq W$.
-/
theorem TauCeti.IsProConstructible.exists_isClosed_isCompact_compl_subset_of_isThomasonSubset
    {Z W : Set X} (hZ : _root_.TauCeti.IsProConstructible Z) (hW : IsThomasonSubset W)
    (hZW : Z ⊆ W) :
    ∃ V : Set X, IsClosed V ∧ IsCompact Vᶜ ∧ Z ⊆ V ∧ V ⊆ W := by
  let S : Set (Set X) := {V : Set X | (IsClosed V ∧ IsCompact Vᶜ) ∧ V ⊆ W}
  have hne : Nonempty S := (IsThomasonSubset.nonempty_closed_isCompact_compl_subset W).to_subtype
  have hdir : Directed (· ⊆ ·) ((↑) : S → Set X) :=
    (IsThomasonSubset.directedOn_closed_isCompact_compl_subset W).directed_val
  have hS : ∀ V : S, IsThomasonSubset (V : Set X) :=
    fun V ↦ IsClosed.isThomasonSubset_of_isCompact_compl V.property.1.1 V.property.1.2
  have hcov : Z ⊆ ⋃ V : S, (V : Set X) := by
    rw [← sUnion_eq_iUnion, ← hW.eq_sUnion_closed_isCompact_compl_subset]
    exact hZW
  obtain ⟨⟨V, ⟨⟨hVc, hVk⟩, hVW⟩⟩, hZV⟩ :=
    TauCeti.IsProConstructible.exists_subset_of_subset_iUnion_isThomasonSubset hZ hdir hS hcov
  exact ⟨V, hVc, hVk, hZV, hVW⟩

/-- In a compact, quasi-sober, quasi-separated prespectral space, if a closed subset
$Z \subseteq X$ is contained in a Thomason subset $W \subseteq X$, then there exists a closed
subset $V \subseteq X$ with quasi-compact complement $V^c$ such that $Z \subseteq V \subseteq W$.
-/
theorem IsClosed.exists_isClosed_isCompact_compl_subset_of_isThomasonSubset
    {Z W : Set X} (hZ : IsClosed Z) (hW : IsThomasonSubset W) (hZW : Z ⊆ W) :
    ∃ V : Set X, IsClosed V ∧ IsCompact Vᶜ ∧ Z ⊆ V ∧ V ⊆ W :=
  TauCeti.IsProConstructible.exists_isClosed_isCompact_compl_subset_of_isThomasonSubset
    hZ.isProConstructible hW hZW

end Spectral

/-! ### Noetherian spaces -/

section Noetherian

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X]

/-- In a Noetherian topological space, a subset $W \subseteq X$ is a Thomason subset if and only if
it is stable under specialization. -/
theorem isThomasonSubset_iff_stableUnderSpecialization {W : Set X} :
    IsThomasonSubset W ↔ StableUnderSpecialization W := by
  refine ⟨IsThomasonSubset.stableUnderSpecialization, fun hW ↦ ?_⟩
  rcases stableUnderSpecialization_iff_exists_sUnion_eq.mp hW with ⟨S, hS, hSU⟩
  exact ⟨S, fun V hVS ↦ ⟨hS V hVS, NoetherianSpace.isCompact Vᶜ⟩, hSU.symm⟩

end Noetherian

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma toUpperSet_zero_ne_toUpperSet_one :
    (WithUpperSet.toUpperSet (0 : ℕ) : WithUpperSet ℕ) ≠ WithUpperSet.toUpperSet 1 :=
  mt WithUpperSet.toUpperSet_inj.mp (by decide)

private lemma nontrivial_withUpperSet_nat : Nontrivial (WithUpperSet ℕ) :=
  WithUpperSet.ofUpperSet.nontrivial

private lemma isClosed_singleton_zero_withUpperSetNat :
    IsClosed ({WithUpperSet.toUpperSet (0 : ℕ)} : Set (WithUpperSet ℕ)) := by
  rw [Topology.IsUpperSet.isClosed_iff_isLower]
  intro a b hab ha
  rw [mem_singleton_iff] at ha ⊢
  subst ha
  induction b using WithUpperSet.rec with
  | toUpperSet n =>
    have hn : n ≤ 0 := WithUpperSet.toUpperSet_le_iff.mp hab
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    rfl

private lemma isCompact_compl_singleton_zero_withUpperSetNat :
    IsCompact ({WithUpperSet.toUpperSet (0 : ℕ)} : Set (WithUpperSet ℕ))ᶜ := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have h1_mem : WithUpperSet.toUpperSet 1 ∈
      ({WithUpperSet.toUpperSet (0 : ℕ)} : Set (WithUpperSet ℕ))ᶜ :=
    fun h ↦ toUpperSet_zero_ne_toUpperSet_one (mem_singleton_iff.mp h).symm
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov h1_mem)
  refine ⟨{i₀}, fun x hx ↦ ?_⟩
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
  induction x using WithUpperSet.rec with
  | toUpperSet n =>
    have hn0 : n ≠ 0 := fun h ↦ hx (mem_singleton_iff.mpr (congr_arg _ h))
    have h1n : WithUpperSet.toUpperSet 1 ≤ WithUpperSet.toUpperSet n :=
      WithUpperSet.toUpperSet_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
    exact (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp (hU i₀)) h1n hi₀

private lemma specializes_one_zero_withUpperSetNat :
    (WithUpperSet.toUpperSet 1 : WithUpperSet ℕ) ⤳ WithUpperSet.toUpperSet 0 := by
  rw [specializes_iff_forall_open]
  intro U hU hzero
  rw [Topology.IsUpperSet.isOpen_iff_isUpperSet] at hU
  exact hU (WithUpperSet.toUpperSet_le_iff.mpr (Nat.zero_le 1)) hzero

private lemma singleton_zero_ne_univ_withUpperSetNat :
    ({WithUpperSet.toUpperSet (0 : ℕ)} : Set (WithUpperSet ℕ)) ≠ Set.univ := by
  intro h
  have hmem : WithUpperSet.toUpperSet 1 ∈
      ({WithUpperSet.toUpperSet (0 : ℕ)} : Set (WithUpperSet ℕ)) := h ▸ mem_univ _
  exact toUpperSet_zero_ne_toUpperSet_one (mem_singleton_iff.mp hmem).symm

/-- On `Topology.WithUpperSet` over $\mathbb{N}$, the singleton $\{0\}$ is a Thomason subset. -/
theorem isThomasonSubset_singleton_zero_withUpperSetNat :
    IsThomasonSubset ({WithUpperSet.toUpperSet (0 : ℕ)} : Set (WithUpperSet ℕ)) :=
  IsClosed.isThomasonSubset_of_isCompact_compl isClosed_singleton_zero_withUpperSetNat
    isCompact_compl_singleton_zero_withUpperSetNat

/-- On `Topology.WithUpperSet` over $\mathbb{N}$, $\{1\}$ is not a Thomason subset. -/
theorem not_isThomasonSubset_singleton_one_withUpperSetNat :
    ¬ IsThomasonSubset ({WithUpperSet.toUpperSet (1 : ℕ)} : Set (WithUpperSet ℕ)) := by
  intro h
  have hmem : WithUpperSet.toUpperSet 0 ∈
      ({WithUpperSet.toUpperSet 1} : Set (WithUpperSet ℕ)) :=
    h.stableUnderSpecialization specializes_one_zero_withUpperSetNat (mem_singleton _)
  exact toUpperSet_zero_ne_toUpperSet_one (mem_singleton_iff.mp hmem)

/-- Non-vacuity witness for `PaperLib.TopologicalSpace.IsThomasonSubset`: there exists a
nontrivial topological space carrying a nonempty proper Thomason subset. -/
theorem exists_nontrivial_isThomasonSubset :
    ∃ (X : Type) (_ : _root_.TopologicalSpace X) (_ : Nontrivial X) (W : Set X),
      W.Nonempty ∧ W ≠ Set.univ ∧ IsThomasonSubset W :=
  ⟨WithUpperSet ℕ, inferInstance, nontrivial_withUpperSet_nat, {WithUpperSet.toUpperSet 0},
    singleton_nonempty _, singleton_zero_ne_univ_withUpperSetNat,
    isThomasonSubset_singleton_zero_withUpperSetNat⟩

/-- Non-tautology witness for `PaperLib.TopologicalSpace.IsThomasonSubset`: there exists a
nontrivial topological space carrying a subset that is not a Thomason subset. -/
theorem exists_nontrivial_not_isThomasonSubset :
    ∃ (X : Type) (_ : _root_.TopologicalSpace X) (_ : Nontrivial X) (W : Set X),
      ¬ IsThomasonSubset W :=
  ⟨WithUpperSet ℕ, inferInstance, nontrivial_withUpperSet_nat, {WithUpperSet.toUpperSet 1},
    not_isThomasonSubset_singleton_one_withUpperSetNat⟩

/-- On discrete $\mathbb{N}$, the singleton $\{0\}$ is closed and hence stable under
specialization, yet not a Thomason subset because its complement is infinite and discrete. -/
theorem not_isThomasonSubset_singleton_zero_nat :
    ¬ IsThomasonSubset ({0} : Set ℕ) := by
  intro h
  obtain ⟨V, ⟨_, hk⟩, h0V, hV0⟩ := isThomasonSubset_iff_forall_mem.mp h 0 (mem_singleton 0)
  have hVeq : V = {0} := Subset.antisymm hV0 (singleton_subset_iff.mpr h0V)
  subst hVeq
  have huniv : (Set.univ : Set ℕ).Finite := by
    simpa only [union_compl_self] using (finite_singleton 0).union hk.finite_of_discrete
  exact infinite_univ huniv

/-- Separation witness between `StableUnderSpecialization` and
`PaperLib.TopologicalSpace.IsThomasonSubset` on a nontrivial space: on discrete $\mathbb{N}$,
$\{0\}$ is stable under specialization but not a Thomason subset. -/
theorem exists_nontrivial_stableUnderSpecialization_and_not_isThomasonSubset :
    ∃ (X : Type) (_ : _root_.TopologicalSpace X) (_ : Nontrivial X) (W : Set X),
      StableUnderSpecialization W ∧ ¬ IsThomasonSubset W :=
  ⟨ℕ, inferInstance, inferInstance, {0}, isClosed_singleton.stableUnderSpecialization,
    not_isThomasonSubset_singleton_zero_nat⟩

end Witnesses

end PaperLib.TopologicalSpace

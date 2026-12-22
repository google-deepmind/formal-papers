module

public import PaperLib.Topology.DomainTopology.RelCompact

/-!
# $\omega$-Well-Filtered, Saturated Well-Filtered, and Open Well-Filtered Spaces

This module develops the $\omega$-well-filtered, saturated well-filtered, saturated
$\omega$-well-filtered, open well-filtered, and open $\omega$-well-filtered separation properties
on arbitrary topological spaces, establishes their chain and $\ll$-chain equivalences, compact
saturated intersection theorems (both guardless compactness and nonemptiness under nonemptiness of
members), the Shen--Xi--Xu--Zhao equivalence between (saturated) well-filteredness and its countable
counterpart, the sobriety theorem for core-compact open well-filtered spaces, local compactness of
core-compact open $\omega$-well-filtered spaces, Kou's countable directed least-upper-bound
theorem for $\omega$-well-filtered spaces, and `[Nontrivial]` separating witnesses.

## Main declarations

- `TopologicalSpace.IsOmegaWellFilteredSpace`, `TopologicalSpace.IsSaturatedWellFilteredSpace`,
  `TopologicalSpace.IsSaturatedOmegaWellFilteredSpace`, `TopologicalSpace.IsOpenWellFilteredSpace`,
  `TopologicalSpace.IsOpenOmegaWellFilteredSpace`: countable, saturated, and open well-filteredness
  classes with `is*Space_iff`, `_iff_range`, `_iff_antitone`, and `_iff_isRelCompactChain`
  characterizations.
- `TopologicalSpace.IsSaturatedWellFilteredSpace.isCompactSaturated_sInter`,
  `TopologicalSpace.IsSaturatedWellFilteredSpace.nonempty_and_isCompactSaturated_sInter`,
  `TopologicalSpace.IsOpenWellFilteredSpace.isCompactSaturated_sInter`,
  `TopologicalSpace.IsOpenOmegaWellFilteredSpace.isCompactSaturated_iInter` (and counterparts):
  guardless compactness, saturation, and nonemptiness of intersections of $\ll$-filtered families
  and descending $\ll$-chains.
- `TopologicalSpace.isSaturatedOmegaWellFilteredSpace_iff_isOmegaWellFilteredSpace`,
  `TopologicalSpace.isSaturatedWellFilteredSpace_iff_isWellFilteredSpace`: Shen--Xi--Xu--Zhao
  equivalences and hierarchy implications among sober, well-filtered, saturated, and open
  well-filtered spaces.
- `TopologicalSpace.quasiSober_of_coreCompactSpace_of_isOpenWellFilteredSpace`,
  `TopologicalSpace.quasiSober_of_coreCompactSpace_of_isWellFilteredSpace`,
  `TopologicalSpace.locallyCompactSpace_of_coreCompactSpace_of_isOpenOmegaWellFilteredSpace`,
  `TopologicalSpace.coreCompactSpace_iff_locallyCompactSpace_of_isWellFilteredSpace`,
  `TopologicalSpace.IsDirectedSet.exists_isGenericPoint_closure_of_countable`,
  `TopologicalSpace.IsDirectedSet.exists_isLUB_specialization_of_cardinal_le`: core-compact
  sobriety and local compactness theorems, and Kou's countable directed join theorems.
- `TopologicalSpace.isOpenWellFilteredSpace_prop`, `TopologicalSpace.sInter_singleton_empty_prop`,
  `TopologicalSpace.isOpenWellFilteredSpace_real`,
  `TopologicalSpace.isOpenWellFilteredSpace_cocountableSetNat`,
  `TopologicalSpace.not_coreCompactSpace_cocountableSetNat`,
  `TopologicalSpace.not_isOpenOmegaWellFilteredSpace_cofinite_nat`: `[Nontrivial]` positive,
  negative, and sharpness witnesses.

## References

* Chong Shen, Xiaoyong Xi, Xiaoquan Xu, Dongsheng Zhao, *On open well-filtered spaces*,
  arXiv:2001.07397 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Cardinal

namespace TopologicalSpace

/-! ### Classes and chain/filtered characterizations -/

section Classes

/-- A topological space $X$ is *$\omega$-well-filtered* if whenever the intersection of a
countable filtered family $\mathcal{F}$ of compact saturated subsets is contained in an open set
$U$, some member $K \in \mathcal{F}$ is already contained in $U$. -/
class IsOmegaWellFilteredSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Well-filteredness for countable filtered families of compact saturated sets. -/
  exists_subset_of_sInter_subset :
    ∀ ⦃ℱ : Set (Set X)⦄, IsFilteredFamily ℱ → ℱ.Countable →
      (∀ K ∈ ℱ, IsCompactSaturated K) →
      ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ ℱ ⊆ U → ∃ K ∈ ℱ, K ⊆ U

/-- Unfolding equivalence for `TopologicalSpace.IsOmegaWellFilteredSpace`. -/
@[simp, grind =]
theorem isOmegaWellFilteredSpace_iff (X : Type*) [TopologicalSpace X] :
    IsOmegaWellFilteredSpace X ↔
      ∀ ⦃ℱ : Set (Set X)⦄, IsFilteredFamily ℱ → ℱ.Countable →
        (∀ K ∈ ℱ, IsCompactSaturated K) →
        ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ ℱ ⊆ U → ∃ K ∈ ℱ, K ⊆ U :=
  ⟨fun h ↦ h.exists_subset_of_sInter_subset, fun h ↦ ⟨h⟩⟩

/-- Sequence-range characterization of `TopologicalSpace.IsOmegaWellFilteredSpace`. -/
theorem isOmegaWellFilteredSpace_iff_range {X : Type*} [TopologicalSpace X] :
    IsOmegaWellFilteredSpace X ↔
      ∀ ⦃K : ℕ → Set X⦄, IsFilteredFamily (Set.range K) →
        (∀ n : ℕ, IsCompactSaturated (K n)) →
        ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, K n) ⊆ U → ∃ n : ℕ, K n ⊆ U := by
  rw [isOmegaWellFilteredSpace_iff]
  constructor
  · intro h K hKfilt hKcs U hU hsub
    obtain ⟨_, ⟨n, rfl⟩, hKnU⟩ := h hKfilt (countable_range K) (forall_mem_range.mpr hKcs) hU
      (by rwa [sInter_range])
    exact ⟨n, hKnU⟩
  · intro h ℱ hℱ hcnt hKcs U hU hsub
    obtain ⟨K, rfl⟩ := hcnt.exists_eq_range hℱ.nonempty
    obtain ⟨n, hKnU⟩ := h hℱ (fun n ↦ hKcs (K n) (mem_range_self n)) hU (sInter_range K ▸ hsub)
    exact ⟨K n, mem_range_self n, hKnU⟩

/-- Descending-chain characterization of `TopologicalSpace.IsOmegaWellFilteredSpace`. -/
theorem isOmegaWellFilteredSpace_iff_antitone {X : Type*} [TopologicalSpace X] :
    IsOmegaWellFilteredSpace X ↔
      ∀ ⦃K : ℕ → Set X⦄, Antitone K → (∀ n : ℕ, IsCompactSaturated (K n)) →
        ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, K n) ⊆ U → ∃ n : ℕ, K n ⊆ U := by
  rw [isOmegaWellFilteredSpace_iff]
  constructor
  · intro h K hanti hKcs U hU hsub
    have hfilt : IsFilteredFamily (Set.range K) := by
      refine isFilteredFamily_iff.mpr ⟨⟨K 0, 0, rfl⟩, ?_⟩
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨K (max m n), ⟨max m n, rfl⟩,
        hanti (le_max_left m n), hanti (le_max_right m n)⟩
    obtain ⟨_, ⟨n, rfl⟩, hKnU⟩ := h hfilt (countable_range K) (forall_mem_range.mpr hKcs) hU
      (by rwa [sInter_range])
    exact ⟨n, hKnU⟩
  · intro h ℱ hℱ hcnt hKcs U hU hsub
    obtain ⟨K, hKmem, hanti, hInter⟩ := hℱ.exists_antitone_sInter_eq hcnt
    obtain ⟨n, hKnU⟩ := h hanti (fun n ↦ hKcs (K n) (hKmem n)) hU (hInter ▸ hsub)
    exact ⟨K n, hKmem n, hKnU⟩

/-- A topological space $X$ is *saturated well-filtered* if whenever the intersection of a
$\ll$-filtered family $\mathcal{A}$ of saturated subsets is contained in an open set $U$, some
member $A \in \mathcal{A}$ is already contained in $U$. -/
class IsSaturatedWellFilteredSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Well-filteredness for $\ll$-filtered families of saturated sets. -/
  exists_subset_of_sInter_subset :
    ∀ ⦃𝒜 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒜 →
      (∀ A ∈ 𝒜, StableUnderGeneralization A) →
      ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ 𝒜 ⊆ U → ∃ A ∈ 𝒜, A ⊆ U

/-- Unfolding equivalence for `TopologicalSpace.IsSaturatedWellFilteredSpace`. -/
@[simp, grind =]
theorem isSaturatedWellFilteredSpace_iff (X : Type*) [TopologicalSpace X] :
    IsSaturatedWellFilteredSpace X ↔
      ∀ ⦃𝒜 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒜 →
        (∀ A ∈ 𝒜, StableUnderGeneralization A) →
        ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ 𝒜 ⊆ U → ∃ A ∈ 𝒜, A ⊆ U :=
  ⟨fun h ↦ h.exists_subset_of_sInter_subset, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is *saturated $\omega$-well-filtered* if whenever the intersection of a
countable $\ll$-filtered family $\mathcal{A}$ of saturated subsets is contained in an open set $U$,
some member $A \in \mathcal{A}$ is already contained in $U$. -/
class IsSaturatedOmegaWellFilteredSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Well-filteredness for countable $\ll$-filtered families of saturated sets. -/
  exists_subset_of_sInter_subset :
    ∀ ⦃𝒜 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒜 → 𝒜.Countable →
      (∀ A ∈ 𝒜, StableUnderGeneralization A) →
      ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ 𝒜 ⊆ U → ∃ A ∈ 𝒜, A ⊆ U

/-- Unfolding equivalence for `TopologicalSpace.IsSaturatedOmegaWellFilteredSpace`. -/
@[simp, grind =]
theorem isSaturatedOmegaWellFilteredSpace_iff (X : Type*) [TopologicalSpace X] :
    IsSaturatedOmegaWellFilteredSpace X ↔
      ∀ ⦃𝒜 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒜 → 𝒜.Countable →
        (∀ A ∈ 𝒜, StableUnderGeneralization A) →
        ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ 𝒜 ⊆ U → ∃ A ∈ 𝒜, A ⊆ U :=
  ⟨fun h ↦ h.exists_subset_of_sInter_subset, fun h ↦ ⟨h⟩⟩

private lemma relCompact_sInter_iff_range {X : Type*} [TopologicalSpace X] {P : Set X → Prop} :
    (∀ ⦃𝒜 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒜 → 𝒜.Countable →
      (∀ A ∈ 𝒜, P A) → ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ 𝒜 ⊆ U → ∃ A ∈ 𝒜, A ⊆ U) ↔
    (∀ ⦃A : ℕ → Set X⦄, IsRelCompactFilteredFamily (Set.range A) → (∀ n : ℕ, P (A n)) →
      ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, A n) ⊆ U → ∃ n : ℕ, A n ⊆ U) := by
  refine ⟨fun h1 A hA hPA U hU hsub ↦ ?_, fun h2 𝒜 h𝒜 hcnt hPA U hU hsub ↦ ?_⟩
  · obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
      h1 hA (countable_range A) (forall_mem_range.mpr hPA) hU (by rwa [sInter_range])
    exact ⟨n, hn⟩
  · obtain ⟨A, rfl⟩ := hcnt.exists_eq_range h𝒜.nonempty
    obtain ⟨n, hn⟩ := h2 h𝒜 (fun n ↦ hPA (A n) (mem_range_self n)) hU (sInter_range A ▸ hsub)
    exact ⟨A n, mem_range_self n, hn⟩

private lemma relCompact_sInter_iff_isRelCompactChain {X : Type*} [TopologicalSpace X]
    {P : Set X → Prop} :
    (∀ ⦃𝒜 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒜 → 𝒜.Countable →
      (∀ A ∈ 𝒜, P A) → ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ 𝒜 ⊆ U → ∃ A ∈ 𝒜, A ⊆ U) ↔
    (∀ ⦃A : ℕ → Set X⦄, IsRelCompactChain A → (∀ n : ℕ, P (A n)) →
      ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, A n) ⊆ U → ∃ n : ℕ, A n ⊆ U) := by
  refine ⟨fun h1 A hA hPA U hU hsub ↦ relCompact_sInter_iff_range.mp h1
      hA.isRelCompactFilteredFamily_range hPA hU hsub,
    fun h2 𝒜 h𝒜 hcnt hPA U hU hsub ↦ ?_⟩
  obtain ⟨C, hCmem, hCchain, hInter⟩ := h𝒜.exists_isRelCompactChain_sInter_eq hcnt
  obtain ⟨n, hn⟩ := h2 hCchain (fun n ↦ hPA (C n) (hCmem n)) hU (hInter ▸ hsub)
  exact ⟨C n, hCmem n, hn⟩

/-- Sequence-range characterization of `TopologicalSpace.IsSaturatedOmegaWellFilteredSpace`. -/
theorem isSaturatedOmegaWellFilteredSpace_iff_range {X : Type*} [TopologicalSpace X] :
    IsSaturatedOmegaWellFilteredSpace X ↔
      ∀ ⦃A : ℕ → Set X⦄, IsRelCompactFilteredFamily (Set.range A) →
        (∀ n : ℕ, StableUnderGeneralization (A n)) →
        ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, A n) ⊆ U → ∃ n : ℕ, A n ⊆ U :=
  (isSaturatedOmegaWellFilteredSpace_iff X).trans relCompact_sInter_iff_range

/-- Descending $\ll$-chain characterization of
`TopologicalSpace.IsSaturatedOmegaWellFilteredSpace`. -/
theorem isSaturatedOmegaWellFilteredSpace_iff_isRelCompactChain {X : Type*} [TopologicalSpace X] :
    IsSaturatedOmegaWellFilteredSpace X ↔
      ∀ ⦃A : ℕ → Set X⦄, IsRelCompactChain A →
        (∀ n : ℕ, StableUnderGeneralization (A n)) →
        ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, A n) ⊆ U → ∃ n : ℕ, A n ⊆ U :=
  (isSaturatedOmegaWellFilteredSpace_iff X).trans relCompact_sInter_iff_isRelCompactChain

/-- A topological space $X$ is *open well-filtered* if whenever the intersection of a
$\ll$-filtered family $\mathcal{U}$ of open subsets is contained in an open set $V$, some member
$U \in \mathcal{U}$ is already contained in $V$. -/
class IsOpenWellFilteredSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Well-filteredness for $\ll$-filtered families of open sets. -/
  exists_subset_of_sInter_subset :
    ∀ ⦃𝒰 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒰 → (∀ U ∈ 𝒰, IsOpen U) →
      ∀ ⦃V : Set X⦄, IsOpen V → ⋂₀ 𝒰 ⊆ V → ∃ U ∈ 𝒰, U ⊆ V

/-- Unfolding equivalence for `TopologicalSpace.IsOpenWellFilteredSpace`. -/
@[simp, grind =]
theorem isOpenWellFilteredSpace_iff (X : Type*) [TopologicalSpace X] :
    IsOpenWellFilteredSpace X ↔
      ∀ ⦃𝒰 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒰 → (∀ U ∈ 𝒰, IsOpen U) →
        ∀ ⦃V : Set X⦄, IsOpen V → ⋂₀ 𝒰 ⊆ V → ∃ U ∈ 𝒰, U ⊆ V :=
  ⟨fun h ↦ h.exists_subset_of_sInter_subset, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is *open $\omega$-well-filtered* if whenever the intersection of a
countable $\ll$-filtered family $\mathcal{U}$ of open subsets is contained in an open set $V$, some
member $U \in \mathcal{U}$ is already contained in $V$. -/
class IsOpenOmegaWellFilteredSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Well-filteredness for countable $\ll$-filtered families of open sets. -/
  exists_subset_of_sInter_subset :
    ∀ ⦃𝒰 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒰 → 𝒰.Countable → (∀ U ∈ 𝒰, IsOpen U) →
      ∀ ⦃V : Set X⦄, IsOpen V → ⋂₀ 𝒰 ⊆ V → ∃ U ∈ 𝒰, U ⊆ V

/-- Unfolding equivalence for `TopologicalSpace.IsOpenOmegaWellFilteredSpace`. -/
@[simp, grind =]
theorem isOpenOmegaWellFilteredSpace_iff (X : Type*) [TopologicalSpace X] :
    IsOpenOmegaWellFilteredSpace X ↔
      ∀ ⦃𝒰 : Set (Set X)⦄, IsRelCompactFilteredFamily 𝒰 → 𝒰.Countable → (∀ U ∈ 𝒰, IsOpen U) →
        ∀ ⦃V : Set X⦄, IsOpen V → ⋂₀ 𝒰 ⊆ V → ∃ U ∈ 𝒰, U ⊆ V :=
  ⟨fun h ↦ h.exists_subset_of_sInter_subset, fun h ↦ ⟨h⟩⟩

/-- Sequence-range characterization of `TopologicalSpace.IsOpenOmegaWellFilteredSpace`. -/
theorem isOpenOmegaWellFilteredSpace_iff_range {X : Type*} [TopologicalSpace X] :
    IsOpenOmegaWellFilteredSpace X ↔
      ∀ ⦃U : ℕ → Set X⦄, IsRelCompactFilteredFamily (Set.range U) → (∀ n : ℕ, IsOpen (U n)) →
        ∀ ⦃V : Set X⦄, IsOpen V → (⋂ n, U n) ⊆ V → ∃ n : ℕ, U n ⊆ V :=
  (isOpenOmegaWellFilteredSpace_iff X).trans relCompact_sInter_iff_range

/-- Descending $\ll$-chain characterization of
`TopologicalSpace.IsOpenOmegaWellFilteredSpace`. -/
theorem isOpenOmegaWellFilteredSpace_iff_isRelCompactChain {X : Type*} [TopologicalSpace X] :
    IsOpenOmegaWellFilteredSpace X ↔
      ∀ ⦃U : ℕ → Set X⦄, IsRelCompactChain U → (∀ n : ℕ, IsOpen (U n)) →
        ∀ ⦃V : Set X⦄, IsOpen V → (⋂ n, U n) ⊆ V → ∃ n : ℕ, U n ⊆ V :=
  (isOpenOmegaWellFilteredSpace_iff X).trans relCompact_sInter_iff_isRelCompactChain

end Classes

/-! ### Compact saturated intersections -/

section CompactSaturatedIntersections

variable {X : Type*} [TopologicalSpace X]

private lemma isCompactSaturated_sInter_of_exists_subset {𝒜 : Set (Set X)}
    (h𝒜 : IsRelCompactFilteredFamily 𝒜) (hsat : ∀ A ∈ 𝒜, StableUnderGeneralization A)
    (hstep : ∀ ⦃V : Set X⦄, IsOpen V → ⋂₀ 𝒜 ⊆ V → ∃ A ∈ 𝒜, A ⊆ V) :
    IsCompactSaturated (⋂₀ 𝒜) := by
  refine ⟨isCompact_of_finite_subcover fun W hW hcov ↦ ?_, fun _ _ hxy hx A hA ↦ ?_⟩
  · obtain ⟨A₀, hA₀, hA₀cov⟩ := hstep (isOpen_iUnion hW) hcov
    obtain ⟨A₁, hA₁, hrel⟩ := h𝒜.exists_relCompact hA₀
    obtain ⟨F, hAF⟩ := hrel.exists_finite_subcover_iUnion W hW hA₀cov
    exact ⟨F, (sInter_subset_of_mem hA₁).trans hAF⟩
  · exact hsat A hA hxy (hx A hA)

private lemma nonempty_sInter_of_exists_subset {𝒜 : Set (Set X)} (hne : ∀ A ∈ 𝒜, A.Nonempty)
    (hstep : ∀ ⦃V : Set X⦄, IsOpen V → ⋂₀ 𝒜 ⊆ V → ∃ A ∈ 𝒜, A ⊆ V) :
    (⋂₀ 𝒜).Nonempty := by
  by_contra hnot
  rw [not_nonempty_iff_eq_empty] at hnot
  obtain ⟨A, hA, hAsub⟩ := hstep isOpen_empty hnot.subset
  obtain ⟨x, hx⟩ := hne A hA
  exact hAsub hx

/-- In a saturated well-filtered space, the intersection `⋂₀ 𝒜` of any $\ll$-filtered family of
saturated sets is compact saturated. -/
theorem IsSaturatedWellFilteredSpace.isCompactSaturated_sInter [IsSaturatedWellFilteredSpace X]
    {𝒜 : Set (Set X)} (h𝒜 : IsRelCompactFilteredFamily 𝒜)
    (hsat : ∀ A ∈ 𝒜, StableUnderGeneralization A) :
    IsCompactSaturated (⋂₀ 𝒜) :=
  isCompactSaturated_sInter_of_exists_subset h𝒜 hsat fun _ hV hsub ↦
    IsSaturatedWellFilteredSpace.exists_subset_of_sInter_subset h𝒜 hsat hV hsub

/-- In a saturated well-filtered space, the intersection `⋂₀ 𝒜` of any $\ll$-filtered family of
nonempty saturated sets is nonempty and compact saturated. -/
theorem IsSaturatedWellFilteredSpace.nonempty_and_isCompactSaturated_sInter
    [IsSaturatedWellFilteredSpace X] {𝒜 : Set (Set X)} (h𝒜 : IsRelCompactFilteredFamily 𝒜)
    (hsat : ∀ A ∈ 𝒜, StableUnderGeneralization A) (hne : ∀ A ∈ 𝒜, A.Nonempty) :
    (⋂₀ 𝒜).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒜) :=
  ⟨nonempty_sInter_of_exists_subset hne fun _ hV hsub ↦
      IsSaturatedWellFilteredSpace.exists_subset_of_sInter_subset h𝒜 hsat hV hsub,
   IsSaturatedWellFilteredSpace.isCompactSaturated_sInter h𝒜 hsat⟩

/-- In a saturated $\omega$-well-filtered space, the intersection `⋂₀ 𝒜` of any countable
$\ll$-filtered family of saturated sets is compact saturated. -/
theorem IsSaturatedOmegaWellFilteredSpace.isCompactSaturated_sInter
    [IsSaturatedOmegaWellFilteredSpace X] {𝒜 : Set (Set X)} (h𝒜 : IsRelCompactFilteredFamily 𝒜)
    (hcnt : 𝒜.Countable) (hsat : ∀ A ∈ 𝒜, StableUnderGeneralization A) :
    IsCompactSaturated (⋂₀ 𝒜) :=
  isCompactSaturated_sInter_of_exists_subset h𝒜 hsat fun _ hV hsub ↦
    IsSaturatedOmegaWellFilteredSpace.exists_subset_of_sInter_subset h𝒜 hcnt hsat hV hsub

/-- In a saturated $\omega$-well-filtered space, the intersection `⋂₀ 𝒜` of any countable
$\ll$-filtered family of nonempty saturated sets is nonempty and compact saturated. -/
theorem IsSaturatedOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_sInter
    [IsSaturatedOmegaWellFilteredSpace X] {𝒜 : Set (Set X)} (h𝒜 : IsRelCompactFilteredFamily 𝒜)
    (hcnt : 𝒜.Countable) (hsat : ∀ A ∈ 𝒜, StableUnderGeneralization A)
    (hne : ∀ A ∈ 𝒜, A.Nonempty) :
    (⋂₀ 𝒜).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒜) :=
  ⟨nonempty_sInter_of_exists_subset hne fun _ hV hsub ↦
      IsSaturatedOmegaWellFilteredSpace.exists_subset_of_sInter_subset h𝒜 hcnt hsat hV hsub,
   IsSaturatedOmegaWellFilteredSpace.isCompactSaturated_sInter h𝒜 hcnt hsat⟩

/-- In a saturated $\omega$-well-filtered space, the intersection `⋂ n, A n` of any descending
$\ll$-chain of saturated sets is compact saturated. -/
theorem IsSaturatedOmegaWellFilteredSpace.isCompactSaturated_iInter
    [IsSaturatedOmegaWellFilteredSpace X] {A : ℕ → Set X} (hA : IsRelCompactChain A)
    (hsat : ∀ n : ℕ, StableUnderGeneralization (A n)) :
    IsCompactSaturated (⋂ n, A n) :=
  sInter_range A ▸ IsSaturatedOmegaWellFilteredSpace.isCompactSaturated_sInter
    hA.isRelCompactFilteredFamily_range (countable_range A) (forall_mem_range.mpr hsat)

/-- In a saturated $\omega$-well-filtered space, the intersection `⋂ n, A n` of any descending
$\ll$-chain of nonempty saturated sets is nonempty and compact saturated. -/
theorem IsSaturatedOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_iInter
    [IsSaturatedOmegaWellFilteredSpace X] {A : ℕ → Set X} (hA : IsRelCompactChain A)
    (hsat : ∀ n : ℕ, StableUnderGeneralization (A n)) (hne : ∀ n : ℕ, (A n).Nonempty) :
    (⋂ n, A n).Nonempty ∧ IsCompactSaturated (⋂ n, A n) :=
  sInter_range A ▸ IsSaturatedOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_sInter
    hA.isRelCompactFilteredFamily_range (countable_range A) (forall_mem_range.mpr hsat)
    (forall_mem_range.mpr hne)

/-- In an open well-filtered space, the intersection `⋂₀ 𝒰` of any $\ll$-filtered family of open
sets is compact saturated. -/
theorem IsOpenWellFilteredSpace.isCompactSaturated_sInter [IsOpenWellFilteredSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : IsRelCompactFilteredFamily 𝒰) (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    IsCompactSaturated (⋂₀ 𝒰) :=
  isCompactSaturated_sInter_of_exists_subset h𝒰
    (fun U hU ↦ (hopen U hU).stableUnderGeneralization) fun _ hV hsub ↦
      IsOpenWellFilteredSpace.exists_subset_of_sInter_subset h𝒰 hopen hV hsub

/-- In an open well-filtered space, the intersection `⋂₀ 𝒰` of any $\ll$-filtered family of
nonempty open sets is nonempty and compact saturated. -/
theorem IsOpenWellFilteredSpace.nonempty_and_isCompactSaturated_sInter [IsOpenWellFilteredSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : IsRelCompactFilteredFamily 𝒰) (hopen : ∀ U ∈ 𝒰, IsOpen U)
    (hne : ∀ U ∈ 𝒰, U.Nonempty) :
    (⋂₀ 𝒰).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒰) :=
  ⟨nonempty_sInter_of_exists_subset hne fun _ hV hsub ↦
      IsOpenWellFilteredSpace.exists_subset_of_sInter_subset h𝒰 hopen hV hsub,
   IsOpenWellFilteredSpace.isCompactSaturated_sInter h𝒰 hopen⟩

/-- In an open $\omega$-well-filtered space, the intersection `⋂₀ 𝒰` of any countable
$\ll$-filtered family of open sets is compact saturated. -/
theorem IsOpenOmegaWellFilteredSpace.isCompactSaturated_sInter [IsOpenOmegaWellFilteredSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : IsRelCompactFilteredFamily 𝒰) (hcnt : 𝒰.Countable)
    (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    IsCompactSaturated (⋂₀ 𝒰) :=
  isCompactSaturated_sInter_of_exists_subset h𝒰
    (fun U hU ↦ (hopen U hU).stableUnderGeneralization) fun _ hV hsub ↦
      IsOpenOmegaWellFilteredSpace.exists_subset_of_sInter_subset h𝒰 hcnt hopen hV hsub

/-- In an open $\omega$-well-filtered space, the intersection `⋂₀ 𝒰` of any countable
$\ll$-filtered family of nonempty open sets is nonempty and compact saturated. -/
theorem IsOpenOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_sInter
    [IsOpenOmegaWellFilteredSpace X] {𝒰 : Set (Set X)} (h𝒰 : IsRelCompactFilteredFamily 𝒰)
    (hcnt : 𝒰.Countable) (hopen : ∀ U ∈ 𝒰, IsOpen U) (hne : ∀ U ∈ 𝒰, U.Nonempty) :
    (⋂₀ 𝒰).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒰) :=
  ⟨nonempty_sInter_of_exists_subset hne fun _ hV hsub ↦
      IsOpenOmegaWellFilteredSpace.exists_subset_of_sInter_subset h𝒰 hcnt hopen hV hsub,
   IsOpenOmegaWellFilteredSpace.isCompactSaturated_sInter h𝒰 hcnt hopen⟩

/-- In an open $\omega$-well-filtered space, the intersection `⋂ n, U n` of any descending
$\ll$-chain of open sets is compact saturated. -/
theorem IsOpenOmegaWellFilteredSpace.isCompactSaturated_iInter [IsOpenOmegaWellFilteredSpace X]
    {U : ℕ → Set X} (hU : IsRelCompactChain U) (hopen : ∀ n : ℕ, IsOpen (U n)) :
    IsCompactSaturated (⋂ n, U n) :=
  sInter_range U ▸ IsOpenOmegaWellFilteredSpace.isCompactSaturated_sInter
    hU.isRelCompactFilteredFamily_range (countable_range U) (forall_mem_range.mpr hopen)

/-- In an open $\omega$-well-filtered space, the intersection `⋂ n, U n` of any descending
$\ll$-chain of nonempty open sets is nonempty and compact saturated. -/
theorem IsOpenOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_iInter
    [IsOpenOmegaWellFilteredSpace X] {U : ℕ → Set X} (hU : IsRelCompactChain U)
    (hopen : ∀ n : ℕ, IsOpen (U n)) (hne : ∀ n : ℕ, (U n).Nonempty) :
    (⋂ n, U n).Nonempty ∧ IsCompactSaturated (⋂ n, U n) :=
  sInter_range U ▸ IsOpenOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_sInter
    hU.isRelCompactFilteredFamily_range (countable_range U) (forall_mem_range.mpr hopen)
    (forall_mem_range.mpr hne)

end CompactSaturatedIntersections

/-! ### Characterizations and hierarchy implications -/

section CharacterizationsAndHierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every well-filtered space is $\omega$-well-filtered. -/
theorem IsWellFilteredSpace.isOmegaWellFilteredSpace [IsWellFilteredSpace X] :
    IsOmegaWellFilteredSpace X :=
  ⟨fun _ hℱ _ hK _ hU hsub ↦ IsWellFilteredSpace.exists_subset_of_sInter_subset hℱ hK hU hsub⟩

private lemma isCompact_tail_range {A : ℕ → Set X} (hA : IsRelCompactChain A)
    {F : Set X} (hFmin : F ∈ minimalHitCloseds (Set.range A))
    {x : ℕ → X} (hxF : ∀ k, x k ∈ F) (hxA : ∀ k, x k ∈ A k) (n : ℕ) :
    IsCompact (Set.range (fun k ↦ x (n + k))) := by
  classical
  let H : Set X := Set.range (fun k ↦ x (n + k))
  refine isCompact_iff_finite_subfamily_closed.mpr fun Z hZcl hZdisj ↦ ?_
  by_contra! hnot
  have hFcl : IsClosed F := isClosed_of_mem_minimalHitCloseds hFmin
  by_cases hinf : ∀ i, (Z i ∩ H).Infinite
  · have hFZ : F ⊆ ⋂ i, Z i := subset_iInter fun i ↦ by
      have hidx_inf : {k : ℕ | x (n + k) ∈ Z i}.Infinite := fun hfin ↦ hinf i <|
        (hfin.image (fun k ↦ x (n + k))).subset (by rintro _ ⟨hyZ, k, rfl⟩; exact ⟨k, hyZ, rfl⟩)
      have hhit : Z i ∩ F ∈ hitCloseds (Set.range A) := by
        refine mem_hitCloseds_iff.mpr ⟨(hZcl i).inter hFcl, ?_⟩
        rintro _ ⟨m, rfl⟩
        have hnotbdd : ¬ BddAbove {k : ℕ | x (n + k) ∈ Z i} :=
          fun ⟨M, hM⟩ ↦ hidx_inf ((Set.finite_le_nat M).subset hM)
        obtain ⟨k, hkx, hmk⟩ := not_bddAbove_iff.mp hnotbdd m
        exact ⟨x (n + k), ⟨hkx, hxF (n + k)⟩,
          hA.antitone (le_trans hmk.le (Nat.le_add_left k n)) (hxA (n + k))⟩
      exact (hFmin.eq_of_subset hhit inter_subset_right) ▸ inter_subset_left
    exact disjoint_left.mp hZdisj (show x n ∈ H from ⟨0, by simp⟩) (hFZ (hxF n))
  · push Not at hinf
    obtain ⟨i₀, hi₀fin⟩ := hinf
    obtain ⟨t, ht⟩ := isCompact_iff_finite_subfamily_closed.mp hi₀fin.isCompact Z hZcl
      (disjoint_of_subset_left inter_subset_right hZdisj)
    refine hnot (insert i₀ t) (disjoint_left.mpr fun y hyH hyins ↦ ?_)
    rw [mem_iInter₂] at hyins
    exact disjoint_left.mp ht ⟨hyins i₀ (Finset.mem_insert_self i₀ t), hyH⟩
      (mem_iInter₂.mpr fun i hi ↦ hyins i (Finset.mem_insert_of_mem hi))

/-- **Shen--Xi--Xu--Zhao countable characterization**: a topological space $X$ is saturated
$\omega$-well-filtered if and only if $X$ is $\omega$-well-filtered. -/
theorem isSaturatedOmegaWellFilteredSpace_iff_isOmegaWellFilteredSpace :
    IsSaturatedOmegaWellFilteredSpace X ↔ IsOmegaWellFilteredSpace X := by
  constructor
  · intro hSat
    rw [isOmegaWellFilteredSpace_iff_antitone]
    intro K hanti hKcs U hU hsub
    exact isSaturatedOmegaWellFilteredSpace_iff_isRelCompactChain.mp hSat
      (isRelCompactChain_of_antitone_isCompact hanti fun n ↦ (hKcs n).isCompact)
      (fun n ↦ (hKcs n).stableUnderGeneralization) hU hsub
  · intro hOWF
    rw [isSaturatedOmegaWellFilteredSpace_iff_isRelCompactChain]
    intro A hA hsat U hU hsub
    by_contra! hnot
    have hUchit : Uᶜ ∈ hitCloseds (Set.range A) := by
      refine mem_hitCloseds_iff.mpr ⟨hU.isClosed_compl, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Set.inter_comm]
      exact inter_compl_nonempty_iff.mpr (hnot n)
    obtain ⟨F, hFmin, hFUc⟩ :=
      exists_minimalHitCloseds_subset_of_isRelCompactFilteredFamily
        hA.isRelCompactFilteredFamily_range hUchit
    choose x hxF hxA using fun n : ℕ ↦ (mem_hitCloseds_of_mem_minimalHitCloseds hFmin).2
      (A n) (mem_range_self n)
    let Q : ℕ → Set X := fun n ↦ nhdsKer (Set.range fun k ↦ x (n + k))
    have hQanti : Antitone Q := fun m n hmn ↦ nhdsKer_mono (by
      rintro _ ⟨k, rfl⟩
      exact ⟨(n - m) + k, by dsimp only; rw [← Nat.add_assoc, Nat.add_sub_of_le hmn]⟩)
    have hQcs : ∀ n, IsCompactSaturated (Q n) :=
      fun n ↦ (isCompact_tail_range hA hFmin hxF hxA n).isCompactSaturated_nhdsKer
    have hQsubA : ∀ n, Q n ⊆ A n := fun n ↦ by
      refine (PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff
        (hsat n)).mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hA.antitone (Nat.le_add_right n k) (hxA (n + k))
    have hQsubU : (⋂ n, Q n) ⊆ U := (iInter_mono hQsubA).trans hsub
    obtain ⟨n₀, hn₀⟩ := isOmegaWellFilteredSpace_iff_antitone.mp hOWF hQanti hQcs hU hQsubU
    have hxU : x n₀ ∈ U := hn₀ (subset_nhdsKer ⟨0, by simp⟩)
    exact hFUc (hxF n₀) hxU

/-- **Shen--Xi--Xu--Zhao equivalence**: a topological space $X$ is saturated well-filtered if and
only if $X$ is well-filtered. -/
theorem isSaturatedWellFilteredSpace_iff_isWellFilteredSpace :
    IsSaturatedWellFilteredSpace X ↔ IsWellFilteredSpace X := by
  constructor
  · intro hSat
    refine ⟨fun ℱ hℱ hK U hU hsub ↦ ?_⟩
    have hrel : IsRelCompactFilteredFamily ℱ :=
      (isRelCompactFilteredFamily_iff_isFilteredFamily_of_forall_isCompactSaturated hK).mpr hℱ
    exact hSat.exists_subset_of_sInter_subset hrel
      (fun K hKmem ↦ (hK K hKmem).stableUnderGeneralization) hU hsub
  · intro hWF
    have hSatO : IsSaturatedOmegaWellFilteredSpace X :=
      isSaturatedOmegaWellFilteredSpace_iff_isOmegaWellFilteredSpace.mpr
        IsWellFilteredSpace.isOmegaWellFilteredSpace
    refine ⟨fun 𝒜 h𝒜 hsat U hU hsub ↦ ?_⟩
    let ℱ : Set (Set X) :=
      {Q : Set X | ∃ C : ℕ → Set X, (∀ n, C n ∈ 𝒜) ∧ IsRelCompactChain C ∧ Q = ⋂ n, C n}
    choose step hstep_mem hstep_rel using fun (A : 𝒜) ↦ h𝒜.exists_relCompact A.property
    let step' : 𝒜 → 𝒜 := fun A ↦ ⟨step A, hstep_mem A⟩
    let chainFrom : 𝒜 → ℕ → Set X := fun A₀ n ↦ (step'^[n] A₀).val
    have hchainFrom_mem : ∀ (A₀ : 𝒜) (n : ℕ), chainFrom A₀ n ∈ 𝒜 :=
      fun A₀ n ↦ (step'^[n] A₀).property
    have hchainFrom_rel : ∀ (A₀ : 𝒜), IsRelCompactChain (chainFrom A₀) := fun A₀ n ↦ by
      simpa only [chainFrom, Function.iterate_succ_apply'] using hstep_rel (step'^[n] A₀)
    have hℱne : ℱ.Nonempty := by
      obtain ⟨A₀, hA₀⟩ := h𝒜.nonempty
      exact ⟨_, chainFrom ⟨A₀, hA₀⟩, hchainFrom_mem _, hchainFrom_rel _, rfl⟩
    choose pair hpair_mem hpair₁ hpair₂ using
      fun (A₁ A₂ : 𝒜) ↦ h𝒜.exists_relCompact_pair A₁.property A₂.property
    have hℱdir : DirectedOn (· ⊇ ·) ℱ := by
      rintro _ ⟨A, hAmem, _, rfl⟩ _ ⟨B, hBmem, _, rfl⟩
      let p : ℕ → 𝒜 := fun n ↦ ⟨pair ⟨A n, hAmem n⟩ ⟨B n, hBmem n⟩, hpair_mem _ _⟩
      let next : ℕ → 𝒜 → 𝒜 := fun n cur ↦ ⟨pair cur (p (n + 1)), hpair_mem _ _⟩
      let seq : ℕ → 𝒜 := Nat.rec (p 0) next
      let C : ℕ → Set X := fun n ↦ (seq n).val
      have hCAB : ∀ n, C n ⊆ A n ∧ C n ⊆ B n := fun n ↦ by
        cases n with
        | zero => exact ⟨(hpair₁ _ _).subset, (hpair₂ _ _).subset⟩
        | succ n =>
          have hCD := hpair₂ (seq n) (p (n + 1))
          exact ⟨(hCD.trans (hpair₁ _ _)).subset, (hCD.trans (hpair₂ _ _)).subset⟩
      exact ⟨⋂ n, C n, ⟨C, fun n ↦ (seq n).property, fun n ↦ hpair₁ (seq n) _, rfl⟩,
        iInter_mono fun n ↦ (hCAB n).1, iInter_mono fun n ↦ (hCAB n).2⟩
    have hℱcs : ∀ Q ∈ ℱ, IsCompactSaturated Q := by
      rintro _ ⟨C, hCmem, hCchain, rfl⟩
      exact @IsSaturatedOmegaWellFilteredSpace.isCompactSaturated_iInter X _ hSatO C hCchain
        (fun n ↦ hsat (C n) (hCmem n))
    have hℱsubA : ⋂₀ ℱ ⊆ ⋂₀ 𝒜 := fun x hx A hA ↦
      mem_iInter.mp (hx _ ⟨chainFrom ⟨A, hA⟩, hchainFrom_mem _, hchainFrom_rel _, rfl⟩) 0
    obtain ⟨_, ⟨C, hCmem, hCchain, rfl⟩, hCU⟩ :=
      hWF.exists_subset_of_sInter_subset ⟨hℱne, hℱdir⟩ hℱcs hU (hℱsubA.trans hsub)
    obtain ⟨n₀, hn₀⟩ := isSaturatedOmegaWellFilteredSpace_iff_isRelCompactChain.mp hSatO
      hCchain (fun n ↦ hsat (C n) (hCmem n)) hU hCU
    exact ⟨C n₀, hCmem n₀, hn₀⟩

/-- Every well-filtered space is saturated well-filtered. -/
theorem IsWellFilteredSpace.isSaturatedWellFilteredSpace [IsWellFilteredSpace X] :
    IsSaturatedWellFilteredSpace X :=
  isSaturatedWellFilteredSpace_iff_isWellFilteredSpace.mpr ‹_›

/-- Every saturated well-filtered space is saturated $\omega$-well-filtered. -/
theorem IsSaturatedWellFilteredSpace.isSaturatedOmegaWellFilteredSpace
    [IsSaturatedWellFilteredSpace X] :
    IsSaturatedOmegaWellFilteredSpace X :=
  ⟨fun _ h𝒜 _ hsat _ hU hsub ↦
    IsSaturatedWellFilteredSpace.exists_subset_of_sInter_subset h𝒜 hsat hU hsub⟩

/-- Every saturated well-filtered space is open well-filtered. -/
theorem IsSaturatedWellFilteredSpace.isOpenWellFilteredSpace
    [IsSaturatedWellFilteredSpace X] :
    IsOpenWellFilteredSpace X :=
  ⟨fun _ h𝒰 hopen _ hV hsub ↦
    IsSaturatedWellFilteredSpace.exists_subset_of_sInter_subset h𝒰
      (fun U hU ↦ (hopen U hU).stableUnderGeneralization) hV hsub⟩

/-- Every well-filtered space is open well-filtered. -/
theorem IsWellFilteredSpace.isOpenWellFilteredSpace [IsWellFilteredSpace X] :
    IsOpenWellFilteredSpace X :=
  let _ : IsSaturatedWellFilteredSpace X := IsWellFilteredSpace.isSaturatedWellFilteredSpace
  IsSaturatedWellFilteredSpace.isOpenWellFilteredSpace

/-- Every saturated $\omega$-well-filtered space is open $\omega$-well-filtered. -/
theorem IsSaturatedOmegaWellFilteredSpace.isOpenOmegaWellFilteredSpace
    [IsSaturatedOmegaWellFilteredSpace X] :
    IsOpenOmegaWellFilteredSpace X :=
  ⟨fun _ h𝒰 hcnt hopen _ hV hsub ↦
    IsSaturatedOmegaWellFilteredSpace.exists_subset_of_sInter_subset h𝒰 hcnt
      (fun U hU ↦ (hopen U hU).stableUnderGeneralization) hV hsub⟩

/-- Every $\omega$-well-filtered space is open $\omega$-well-filtered. -/
theorem IsOmegaWellFilteredSpace.isOpenOmegaWellFilteredSpace [IsOmegaWellFilteredSpace X] :
    IsOpenOmegaWellFilteredSpace X :=
  let _ : IsSaturatedOmegaWellFilteredSpace X :=
    isSaturatedOmegaWellFilteredSpace_iff_isOmegaWellFilteredSpace.mpr ‹_›
  IsSaturatedOmegaWellFilteredSpace.isOpenOmegaWellFilteredSpace

/-- Every open well-filtered space is open $\omega$-well-filtered. -/
theorem IsOpenWellFilteredSpace.isOpenOmegaWellFilteredSpace [IsOpenWellFilteredSpace X] :
    IsOpenOmegaWellFilteredSpace X :=
  ⟨fun _ h𝒰 _ hopen _ hV hsub ↦
    IsOpenWellFilteredSpace.exists_subset_of_sInter_subset h𝒰 hopen hV hsub⟩

/-- Every quasi-sober space is open well-filtered. -/
theorem IsOpenWellFilteredSpace.of_quasiSober [QuasiSober X] : IsOpenWellFilteredSpace X :=
  let _ : IsWellFilteredSpace X := IsWellFilteredSpace.of_quasiSober
  IsWellFilteredSpace.isOpenWellFilteredSpace

/-- Every quasi-sober space is open $\omega$-well-filtered. -/
theorem IsOpenOmegaWellFilteredSpace.of_quasiSober [QuasiSober X] :
    IsOpenOmegaWellFilteredSpace X :=
  let _ : IsOpenWellFilteredSpace X := IsOpenWellFilteredSpace.of_quasiSober
  IsOpenWellFilteredSpace.isOpenOmegaWellFilteredSpace

end CharacterizationsAndHierarchy

/-! ### Main theorems: sobriety, local compactness, and countable directed joins -/

section MainTheorems

variable {X : Type*} [TopologicalSpace X]

/-- Every core-compact open well-filtered space is quasi-sober. -/
theorem quasiSober_of_coreCompactSpace_of_isOpenWellFilteredSpace
    [PaperLib.CoreCompactSpace X] [IsOpenWellFilteredSpace X] :
    QuasiSober X := by
  refine ⟨fun {A} hA hAcl ↦ ?_⟩
  let ℱ : Set (Set X) := {U : Set X | IsOpen U ∧ (U ∩ A).Nonempty}
  have hℱopen : ∀ U ∈ ℱ, IsOpen U := fun _ hU ↦ hU.1
  have hℱrel : IsRelCompactFilteredFamily ℱ := by
    refine isRelCompactFilteredFamily_iff.mpr ⟨⟨Set.univ, isOpen_univ, by simpa using hA.nonempty⟩,
      ?_⟩
    rintro U₁ U₂ ⟨hU₁o, hU₁A⟩ ⟨hU₂o, hU₂A⟩
    obtain ⟨x, hxA, hx₁, hx₂⟩ := hA.isPreirreducible U₁ U₂ hU₁o hU₂o
      (Set.inter_comm U₁ A ▸ hU₁A) (Set.inter_comm U₂ A ▸ hU₂A)
    let O : Opens X := ⟨U₁ ∩ U₂, hU₁o.inter hU₂o⟩
    obtain ⟨V, hxV, hVO⟩ := PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := O) ⟨hx₁, hx₂⟩
    have hVrel : RelCompact (V : Set X) (U₁ ∩ U₂) := Opens.wayBelow_iff_relCompact.mp hVO
    exact ⟨(V : Set X), ⟨V.isOpen, x, hxV, hxA⟩,
      hVrel.mono Subset.rfl inter_subset_left, hVrel.mono Subset.rfl inter_subset_right⟩
  have hnot : ¬ (⋂₀ ℱ ⊆ Aᶜ) := fun hsub ↦ by
    obtain ⟨_, ⟨_, ⟨x, hxU, hxA⟩⟩, hUA⟩ :=
      IsOpenWellFilteredSpace.exists_subset_of_sInter_subset hℱrel hℱopen hAcl.isOpen_compl hsub
    exact hUA hxU hxA
  rw [not_subset] at hnot
  obtain ⟨x₀, hx₀ℱ, hx₀A⟩ := hnot
  rw [mem_compl_iff, not_not] at hx₀A
  refine ⟨x₀, Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hx₀A) hAcl) fun y hyA ↦ ?_⟩
  by_contra hynot
  exact hx₀ℱ (closure ({x₀} : Set X))ᶜ ⟨isClosed_closure.isOpen_compl, y, hynot, hyA⟩
    (subset_closure (mem_singleton x₀))

/-- In a $T_0$ core-compact open well-filtered space, every irreducible closed subset has a unique
generic point. -/
theorem existsUnique_isGenericPoint_of_coreCompactSpace_of_isOpenWellFilteredSpace
    [T0Space X] [PaperLib.CoreCompactSpace X] [IsOpenWellFilteredSpace X]
    {A : Set X} (hA : IsIrreducible A) (hAcl : IsClosed A) :
    ∃! x : X, IsGenericPoint x A := by
  have hQS : QuasiSober X := quasiSober_of_coreCompactSpace_of_isOpenWellFilteredSpace
  obtain ⟨x, hx⟩ := hQS.sober hA hAcl
  exact ⟨x, hx, fun x' hx' ↦ hx'.eq hx⟩

/-- Every core-compact well-filtered space is quasi-sober. -/
theorem quasiSober_of_coreCompactSpace_of_isWellFilteredSpace
    [PaperLib.CoreCompactSpace X] [IsWellFilteredSpace X] :
    QuasiSober X :=
  let _ : IsOpenWellFilteredSpace X := IsWellFilteredSpace.isOpenWellFilteredSpace
  quasiSober_of_coreCompactSpace_of_isOpenWellFilteredSpace

/-- In a $T_0$ core-compact well-filtered space, every irreducible closed subset has a unique
generic point. -/
theorem existsUnique_isGenericPoint_of_coreCompactSpace_of_isWellFilteredSpace
    [T0Space X] [PaperLib.CoreCompactSpace X] [IsWellFilteredSpace X]
    {A : Set X} (hA : IsIrreducible A) (hAcl : IsClosed A) :
    ∃! x : X, IsGenericPoint x A :=
  let _ : IsOpenWellFilteredSpace X := IsWellFilteredSpace.isOpenWellFilteredSpace
  existsUnique_isGenericPoint_of_coreCompactSpace_of_isOpenWellFilteredSpace hA hAcl

/-- Every core-compact open $\omega$-well-filtered space is locally compact. -/
theorem locallyCompactSpace_of_coreCompactSpace_of_isOpenOmegaWellFilteredSpace
    [PaperLib.CoreCompactSpace X] [IsOpenOmegaWellFilteredSpace X] :
    LocallyCompactSpace X := by
  refine ⟨fun x N hN ↦ ?_⟩
  obtain ⟨U₀, hU₀N, hU₀open, hxU₀⟩ := mem_nhds_iff.mp hN
  let U : Opens X := ⟨U₀, hU₀open⟩
  obtain ⟨W, hxW, hWU⟩ := PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := U) hxU₀
  choose mid hWmid hmidV using fun
      (V : {V : Opens X // Order.WayBelow W V}) ↦ V.property.exists_between
  let seq : ℕ → {V : Opens X // Order.WayBelow W V} :=
    Nat.rec ⟨U, hWU⟩ fun _ cur ↦ ⟨mid cur, hWmid cur⟩
  let U_seq : ℕ → Opens X := fun n ↦ (seq n).val
  have hchain : IsRelCompactChain (fun n ↦ (U_seq n : Set X)) :=
    fun n ↦ Opens.wayBelow_iff_relCompact.mp (hmidV (seq n))
  have hQ : IsCompactSaturated (⋂ n, (U_seq n : Set X)) :=
    IsOpenOmegaWellFilteredSpace.isCompactSaturated_iInter hchain fun n ↦ (U_seq n).isOpen
  have hWQ : (W : Set X) ⊆ ⋂ n, (U_seq n : Set X) :=
    subset_iInter fun n ↦ (seq n).property.le
  exact ⟨⋂ n, (U_seq n : Set X), mem_of_superset (W.isOpen.mem_nhds hxW) hWQ,
    (iInter_subset _ 0).trans hU₀N, hQ.isCompact⟩

/-- In a well-filtered space, core-compactness is equivalent to local compactness. -/
theorem coreCompactSpace_iff_locallyCompactSpace_of_isWellFilteredSpace [IsWellFilteredSpace X] :
    PaperLib.CoreCompactSpace X ↔ LocallyCompactSpace X :=
  ⟨fun _ ↦
    let _ : IsOpenOmegaWellFilteredSpace X :=
      let _ : IsOpenWellFilteredSpace X := IsWellFilteredSpace.isOpenWellFilteredSpace
      IsOpenWellFilteredSpace.isOpenOmegaWellFilteredSpace
    locallyCompactSpace_of_coreCompactSpace_of_isOpenOmegaWellFilteredSpace,
   fun _ ↦ inferInstance⟩

/-- **Kou's theorem (countable generic point form)**: in an $\omega$-well-filtered space, the
closure of every countable directed set admits a generic point. -/
theorem IsDirectedSet.exists_isGenericPoint_closure_of_countable [IsOmegaWellFilteredSpace X]
    {D : Set X} (hD : IsDirectedSet D) (hcnt : D.Countable) :
    ∃ x : X, IsGenericPoint x (closure D) := by
  let ℱ : Set (Set X) := (fun x : X ↦ nhdsKer ({x} : Set X)) '' D
  have hℱ : IsFilteredFamily ℱ := by
    refine isFilteredFamily_iff.mpr ⟨hD.nonempty.image _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzx, hzy⟩ := hD.directedOn x hx y hy
    exact ⟨nhdsKer {z}, ⟨z, hz, rfl⟩,
      specializes_iff_nhdsKer_subset.mp hzx, specializes_iff_nhdsKer_subset.mp hzy⟩
  have hℱcnt : ℱ.Countable := hcnt.image _
  have hℱcs : ∀ K ∈ ℱ, IsCompactSaturated K := by
    rintro _ ⟨x, _, rfl⟩
    exact isCompactSaturated_nhdsKer_singleton x
  have hnot : ¬ (⋂₀ ℱ ⊆ (closure D)ᶜ) := by
    intro hsub
    obtain ⟨_, ⟨x, hxD, rfl⟩, hsubU⟩ := IsOmegaWellFilteredSpace.exists_subset_of_sInter_subset
      hℱ hℱcnt hℱcs isClosed_closure.isOpen_compl hsub
    exact hsubU (subset_nhdsKer (mem_singleton x)) (subset_closure hxD)
  rw [not_subset] at hnot
  obtain ⟨x, hxℱ, hxcl⟩ := hnot
  rw [mem_compl_iff, not_not] at hxcl
  refine ⟨x, Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hxcl) isClosed_closure)
    (closure_minimal (fun d hdD ↦ ?_) isClosed_closure)⟩
  exact specializes_iff_mem_closure.mp
    (mem_nhdsKer_singleton.mp (hxℱ (nhdsKer {d}) ⟨d, hdD, rfl⟩))

private lemma isLUB_specialization_of_isGenericPoint_closure {D : Set X} {x : X}
    (hx : IsGenericPoint x (closure D)) :
    IsLUB (Specialization.ofEquiv ⁻¹' D) (Specialization.toEquiv x) := by
  refine ⟨fun d hd ↦ ?_, fun b hb ↦ ?_⟩
  · have hmem : Specialization.ofEquiv d ∈ closure ({x} : Set X) :=
      hx.def ▸ subset_closure hd
    exact Specialization.ofEquiv_specializes_ofEquiv.mp (specializes_iff_mem_closure.mpr hmem)
  · have hsub : D ⊆ closure ({Specialization.ofEquiv b} : Set X) := fun d hd ↦
      specializes_iff_mem_closure.mp
        (Specialization.ofEquiv_specializes_ofEquiv.mpr
          (hb (show Specialization.toEquiv d ∈ Specialization.ofEquiv ⁻¹' D by simpa using hd)))
    have hxcl : x ∈ closure ({Specialization.ofEquiv b} : Set X) :=
      (closure_minimal hsub isClosed_closure) (hx.def ▸ hx.mem)
    exact Specialization.ofEquiv_specializes_ofEquiv.mp (specializes_iff_mem_closure.mpr hxcl)

/-- **Kou's theorem (countable specialization LUB form)**: in an $\omega$-well-filtered space,
every countable directed set admits a least upper bound in `Specialization X`. -/
theorem IsDirectedSet.exists_isLUB_specialization_of_countable [IsOmegaWellFilteredSpace X]
    {D : Set X} (hD : IsDirectedSet D) (hcnt : D.Countable) :
    ∃ u : Specialization X, IsLUB (Specialization.ofEquiv ⁻¹' D) u :=
  let ⟨x, hx⟩ := hD.exists_isGenericPoint_closure_of_countable hcnt
  ⟨Specialization.toEquiv x, isLUB_specialization_of_isGenericPoint_closure hx⟩

/-- **Kou's theorem (unique countable specialization LUB form)**: in a $T_0$
$\omega$-well-filtered space, every countable directed set admits a unique least upper bound in
`Specialization X`. -/
theorem IsDirectedSet.existsUnique_isLUB_specialization_of_countable [T0Space X]
    [IsOmegaWellFilteredSpace X] {D : Set X} (hD : IsDirectedSet D) (hcnt : D.Countable) :
    ∃! u : Specialization X, IsLUB (Specialization.ofEquiv ⁻¹' D) u :=
  let ⟨u, hu⟩ := hD.exists_isLUB_specialization_of_countable hcnt
  ⟨u, hu, fun _ hv ↦ hv.unique hu⟩

/-- **Kou's theorem (cardinal generic point form)**: in an $\omega$-well-filtered space, the
closure of every directed set of cardinality at most $\aleph_0$ admits a generic point. -/
theorem IsDirectedSet.exists_isGenericPoint_closure_of_cardinal_le [IsOmegaWellFilteredSpace X]
    {D : Set X} (hD : IsDirectedSet D) (hcard : #D ≤ Cardinal.aleph0) :
    ∃ x : X, IsGenericPoint x (closure D) :=
  hD.exists_isGenericPoint_closure_of_countable
    (Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hcard))

/-- **Kou's theorem (cardinal specialization LUB form)**: in an $\omega$-well-filtered space,
every directed set of cardinality at most $\aleph_0$ admits a least upper bound in
`Specialization X`. -/
theorem IsDirectedSet.exists_isLUB_specialization_of_cardinal_le [IsOmegaWellFilteredSpace X]
    {D : Set X} (hD : IsDirectedSet D) (hcard : #D ≤ Cardinal.aleph0) :
    ∃ u : Specialization X, IsLUB (Specialization.ofEquiv ⁻¹' D) u :=
  hD.exists_isLUB_specialization_of_countable
    (Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hcard))

/-- **Kou's theorem (unique cardinal specialization LUB form)**: in a $T_0$
$\omega$-well-filtered space, every directed set of cardinality at most $\aleph_0$ admits a unique
least upper bound in `Specialization X`. -/
theorem IsDirectedSet.existsUnique_isLUB_specialization_of_cardinal_le [T0Space X]
    [IsOmegaWellFilteredSpace X] {D : Set X} (hD : IsDirectedSet D)
    (hcard : #D ≤ Cardinal.aleph0) :
    ∃! u : Specialization X, IsLUB (Specialization.ofEquiv ⁻¹' D) u :=
  hD.existsUnique_isLUB_specialization_of_countable
    (Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hcard))

end MainTheorems

/-! ### Concrete positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: Sierpiński space `Prop` is open well-filtered. -/
theorem isOpenWellFilteredSpace_prop : IsOpenWellFilteredSpace Prop :=
  let _ : QuasiSober Prop := quasiSober_prop
  IsOpenWellFilteredSpace.of_quasiSober

/-- Sharpness witness on Sierpiński space `Prop`: `{(∅ : Set Prop)}` is a $\ll$-filtered family
of open sets with empty intersection, showing that nonemptiness of members cannot be omitted from
`TopologicalSpace.IsOpenWellFilteredSpace.nonempty_and_isCompactSaturated_sInter`. -/
theorem sInter_singleton_empty_prop :
    IsRelCompactFilteredFamily ({(∅ : Set Prop)} : Set (Set Prop)) ∧
      (∀ U ∈ ({(∅ : Set Prop)} : Set (Set Prop)), IsOpen U) ∧
      ⋂₀ ({(∅ : Set Prop)} : Set (Set Prop)) = ∅ := by
  refine ⟨isRelCompactFilteredFamily_iff.mpr ⟨⟨∅, mem_singleton ∅⟩, fun A₁ A₂ h₁ h₂ ↦ ?_⟩,
    fun U hU ↦ mem_singleton_iff.mp hU ▸ isOpen_empty, sInter_singleton ∅⟩
  rw [mem_singleton_iff] at h₁ h₂; subst h₁ h₂
  exact ⟨∅, mem_singleton ∅, relCompact_empty, relCompact_empty⟩

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is open well-filtered. -/
theorem isOpenWellFilteredSpace_real : IsOpenWellFilteredSpace ℝ :=
  let _ : IsWellFilteredSpace ℝ := isWellFilteredSpace_real
  IsWellFilteredSpace.isOpenWellFilteredSpace

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is open
$\omega$-well-filtered. -/
theorem isOpenOmegaWellFilteredSpace_real : IsOpenOmegaWellFilteredSpace ℝ :=
  let _ : IsOpenWellFilteredSpace ℝ := isOpenWellFilteredSpace_real
  IsOpenWellFilteredSpace.isOpenOmegaWellFilteredSpace

/-- Positive `[Nontrivial]` witness: the uncountable cocountable space `CocountableSetNat` is open
well-filtered. -/
theorem isOpenWellFilteredSpace_cocountableSetNat : IsOpenWellFilteredSpace CocountableSetNat :=
  let _ : IsWellFilteredSpace CocountableSetNat := isWellFilteredSpace_cocountableSetNat
  IsWellFilteredSpace.isOpenWellFilteredSpace

/-- Negative `[Nontrivial]` witness: `CocountableSetNat` is not core-compact (by sobriety of
core-compact open well-filtered spaces together with `not_quasiSober_cocountableSetNat`). -/
theorem not_coreCompactSpace_cocountableSetNat : ¬ PaperLib.CoreCompactSpace CocountableSetNat := by
  intro _
  let _ : IsOpenWellFilteredSpace CocountableSetNat := isOpenWellFilteredSpace_cocountableSetNat
  exact not_quasiSober_cocountableSetNat quasiSober_of_coreCompactSpace_of_isOpenWellFilteredSpace

private lemma isCompact_cofinite_nat (K : Set (CofiniteTopology ℕ)) : IsCompact K := by
  refine isCompact_of_finite_subcover fun U hUopen hUcov ↦ ?_
  by_cases hne : ∃ i, (U i).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    have hfin : (K ∩ (U i₀)ᶜ).Finite :=
      ((CofiniteTopology.isOpen_iff.mp (hUopen i₀)) hi₀).subset inter_subset_right
    obtain ⟨t, ht⟩ := hfin.isCompact.elim_finite_subcover U hUopen (inter_subset_left.trans hUcov)
    classical
    refine ⟨insert i₀ t, fun x hxK ↦ ?_⟩
    by_cases hxi₀ : x ∈ U i₀
    · exact mem_biUnion (Finset.mem_insert_self _ _) hxi₀
    · exact (biUnion_mono (Finset.subset_insert i₀ t) fun _ _ ↦ Subset.rfl) (ht ⟨hxK, hxi₀⟩)
  · push Not at hne
    exact ⟨∅, fun x hxK ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUcov hxK); rw [hne i] at hxi; exact False.elim hxi⟩

/-- Negative `[Nontrivial]` witness: `CofiniteTopology ℕ` is not open $\omega$-well-filtered
(even though it is $T_1$ and a $d$-space), witnessed by the descending $\ll$-chain of cofinite
rays `{x | n ≤ CofiniteTopology.of.symm x}`. -/
theorem not_isOpenOmegaWellFilteredSpace_cofinite_nat :
    ¬ IsOpenOmegaWellFilteredSpace (CofiniteTopology ℕ) := by
  intro hOOWF
  let U : ℕ → Set (CofiniteTopology ℕ) := fun n ↦ {x | n ≤ CofiniteTopology.of.symm x}
  have hchain : IsRelCompactChain U := isRelCompactChain_of_antitone_isCompact
    (fun m n hmn x hx ↦ le_trans hmn hx) fun n ↦ isCompact_cofinite_nat (U n)
  have hopen : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    rw [CofiniteTopology.isOpen_iff]
    intro _
    have hcompl : (U n)ᶜ = CofiniteTopology.of '' Set.Iio n := by ext x; simp [U, not_le]
    exact hcompl ▸ (Set.finite_lt_nat n).image CofiniteTopology.of
  have hinter : (⋂ n, U n) ⊆ (∅ : Set (CofiniteTopology ℕ)) := fun x hx ↦ by
    have hle : CofiniteTopology.of.symm x + 1 ≤ CofiniteTopology.of.symm x :=
      mem_iInter.mp hx (CofiniteTopology.of.symm x + 1)
    omega
  obtain ⟨n, hn⟩ := isOpenOmegaWellFilteredSpace_iff_isRelCompactChain.mp hOOWF
    hchain hopen isOpen_empty hinter
  exact hn (show CofiniteTopology.of n ∈ U n by simp [U])

/-- Negative `[Nontrivial]` witness: `CofiniteTopology ℕ` is not $\omega$-well-filtered. -/
theorem not_isOmegaWellFilteredSpace_cofinite_nat :
    ¬ IsOmegaWellFilteredSpace (CofiniteTopology ℕ) := fun h ↦
  not_isOpenOmegaWellFilteredSpace_cofinite_nat
    (@IsOmegaWellFilteredSpace.isOpenOmegaWellFilteredSpace (CofiniteTopology ℕ) _ h)

/-- Negative `[Nontrivial]` witness: `CofiniteTopology ℕ` is not open well-filtered. -/
theorem not_isOpenWellFilteredSpace_cofinite_nat :
    ¬ IsOpenWellFilteredSpace (CofiniteTopology ℕ) := fun h ↦
  not_isOpenOmegaWellFilteredSpace_cofinite_nat
    (@IsOpenWellFilteredSpace.isOpenOmegaWellFilteredSpace (CofiniteTopology ℕ) _ h)

end Witnesses

end TopologicalSpace

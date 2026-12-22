module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Compactification.Realcompact
import PaperLib.Topology.Compactness.Pseudocompact

/-!
# Lindelöf $\Sigma$-Spaces

This module develops Nagami's class of *Lindelöf $\Sigma$-spaces*
(`TopologicalSpace.IsLindelofSigma`), defined via the existence of a compact cover $\mathcal{C}$
admitting a countable *network modulo $\mathcal{C}$* (`TopologicalSpace.IsNetworkMod`), following
Nagami (1969) and Arhangel'skiĭ--Tkachenko (2008).

We establish sufficient conditions bridging `CompactSpace`, `SigmaCompactSpace`,
`TopologicalSpace.IsTopologicalNetwork`, `TopologicalSpace.networkWeight`,
`SecondCountableTopology`, and `Countable`; prove that every Lindelöf $\Sigma$-space is a
`LindelofSpace` (equivalently has `TopologicalSpace.lindelofDegree` at most $\aleph_0$), that
every regular $T_0$ Lindelöf $\Sigma$-space is Hewitt--Nachbin realcompact, and that every regular
(in particular Tychonoff) pseudocompact Lindelöf $\Sigma$-space is compact; prove permanence under
closed embeddings, closed subspaces, continuous surjective images, homeomorphisms, binary, finite,
and countable products, countable unions, and the Nagami $K \times M$ closed-subspace image
construction (alongside missing space-level permanence lemmas for `SigmaCompactSpace`); and
exhibit `[Nontrivial]` positive, separation, and negative witnesses ($\mathbb{R}$,
`UnitAddCircle`, $\mathbb{N} \to \mathrm{Bool}$, the Baire space $\mathbb{N}^{\mathbb{N}}$
separating Lindelöf $\Sigma$-spaces from $\sigma$-compact spaces, discrete $\mathbb{R}$, and
`FirstUncountableOrdinal`).

## Main declarations

- `TopologicalSpace.IsNetworkMod`, `TopologicalSpace.isNetworkMod_range_singleton_iff`:
  networks modulo a family of subsets and equivalence with `TopologicalSpace.IsTopologicalNetwork`
  modulo singletons.
- `TopologicalSpace.IsLindelofSigma`, `TopologicalSpace.isLindelofSigma_def`,
  `TopologicalSpace.isLindelofSigma_iff`,
  `TopologicalSpace.isLindelofSigma_iff_exists_isNetworkMod`: Lindelöf $\Sigma$-spaces.
- `TopologicalSpace.IsLindelofSigma.of_compactSpace`,
  `TopologicalSpace.IsLindelofSigma.of_sigmaCompactSpace`,
  `TopologicalSpace.IsLindelofSigma.of_isTopologicalNetwork`,
  `TopologicalSpace.IsLindelofSigma.of_networkWeight_le_aleph0`,
  `TopologicalSpace.IsLindelofSigma.of_secondCountableTopology`,
  `TopologicalSpace.IsLindelofSigma.of_countable`: sufficient conditions.
- `TopologicalSpace.IsLindelofSigma.lindelofSpace`,
  `TopologicalSpace.lindelofSpace_iff_lindelofDegree_le_aleph0`,
  `TopologicalSpace.IsLindelofSigma.lindelofDegree_le_aleph0`,
  `TopologicalSpace.IsLindelofSigma.isRealcompactSpace`,
  `TopologicalSpace.IsLindelofSigma.compactSpace_of_isPseudocompact`: Lindelöf property,
  Lindelöf degree bridge, realcompactness, and compactness under regularity and pseudocompactness.
- `TopologicalSpace.IsLindelofSigma.of_isClosedEmbedding`,
  `TopologicalSpace.IsLindelofSigma.of_isClosed`,
  `TopologicalSpace.IsLindelofSigma.of_continuous_surjective`,
  `Homeomorph.isLindelofSigma_iff`,
  `TopologicalSpace.IsLindelofSigma.prod`,
  `TopologicalSpace.IsLindelofSigma.pi_countable`,
  `TopologicalSpace.IsLindelofSigma.pi_finite`,
  `TopologicalSpace.IsLindelofSigma.of_countable_iUnion`,
  `TopologicalSpace.IsLindelofSigma.of_countable_sUnion`,
  `TopologicalSpace.IsLindelofSigma.of_continuous_surjective_isClosed_prod`,
  `TopologicalSpace.IsLindelofSigma.of_continuousOn_isClosed_prod`: permanence properties and the
  Nagami $K \times M$ construction.
- `SigmaCompactSpace.of_continuous_surjective`, `Homeomorph.sigmaCompactSpace_iff`,
  `SigmaCompactSpace.of_countable_iUnion`: space-level `SigmaCompactSpace` permanence helpers
  complementing Mathlib.
- `TopologicalSpace.isLindelofSigma_real`, `TopologicalSpace.isLindelofSigma_unitAddCircle`,
  `TopologicalSpace.isLindelofSigma_nat_to_bool`, `TopologicalSpace.isLindelofSigma_nat_to_nat`,
  `TopologicalSpace.not_sigmaCompactSpace_nat_to_nat`,
  `TopologicalSpace.not_isLindelofSigma_of_discreteTopology_of_not_countable`,
  `TopologicalSpace.not_isLindelofSigma_discrete_real`,
  `TopologicalSpace.not_isLindelofSigma_firstUncountableOrdinal`,
  `TopologicalSpace.exists_isLindelofSigma_not_sigmaCompactSpace`,
  `TopologicalSpace.exists_not_isLindelofSigma`: nontrivial positive, separation, and negative
  witnesses.
-/

@[expose] public section

open Set Topology Cardinal

universe u v

namespace TopologicalSpace

/-! ### 1. Networks modulo a cover and Lindelöf $\Sigma$-spaces -/

section NetworkMod

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{N}$ of subsets of a topological space $X$ is a *network modulo* a family
$\mathcal{C}$ of subsets of $X$ if for every $K \in \mathcal{C}$ and every open set
$U \subseteq X$ with $K \subseteq U$, there exists $N \in \mathcal{N}$ such that
$K \subseteq N \subseteq U$. -/
def IsNetworkMod (𝒩 𝒞 : Set (Set X)) : Prop :=
  ∀ ⦃K : Set X⦄, K ∈ 𝒞 → ∀ ⦃U : Set X⦄, IsOpen U → K ⊆ U → ∃ N ∈ 𝒩, K ⊆ N ∧ N ⊆ U

lemma isNetworkMod_def (𝒩 𝒞 : Set (Set X)) :
    IsNetworkMod 𝒩 𝒞 =
      (∀ ⦃K : Set X⦄, K ∈ 𝒞 → ∀ ⦃U : Set X⦄, IsOpen U → K ⊆ U → ∃ N ∈ 𝒩, K ⊆ N ∧ N ⊆ U) :=
  rfl

@[simp, grind =]
lemma isNetworkMod_iff {𝒩 𝒞 : Set (Set X)} :
    IsNetworkMod 𝒩 𝒞 ↔
      ∀ ⦃K : Set X⦄, K ∈ 𝒞 → ∀ ⦃U : Set X⦄, IsOpen U → K ⊆ U → ∃ N ∈ 𝒩, K ⊆ N ∧ N ⊆ U :=
  Iff.rfl

/-- Upward monotonicity of `TopologicalSpace.IsNetworkMod` in the network family. -/
theorem IsNetworkMod.mono {𝒩 ℳ 𝒞 : Set (Set X)} (h𝒩 : IsNetworkMod 𝒩 𝒞) (hsub : 𝒩 ⊆ ℳ) :
    IsNetworkMod ℳ 𝒞 :=
  fun _ hK _ hU hKU ↦ let ⟨N, hN, hKN, hNU⟩ := h𝒩 hK hU hKU; ⟨N, hsub hN, hKN, hNU⟩

/-- A family $\mathcal{N}$ of subsets of $X$ is a network modulo the singleton cover
$\{\{x\} \mid x \in X\}$ if and only if $\mathcal{N}$ is a topological network on $X$. -/
theorem isNetworkMod_range_singleton_iff {𝒩 : Set (Set X)} :
    IsNetworkMod 𝒩 (Set.range fun x : X ↦ ({x} : Set X)) ↔ IsTopologicalNetwork 𝒩 := by
  rw [isNetworkMod_iff, isTopologicalNetwork_iff]
  refine ⟨fun h U hU x hxU ↦ ?_, fun h K hK U hU hKU ↦ ?_⟩
  · obtain ⟨N, hN, hxN, hNU⟩ := h ⟨x, rfl⟩ hU (Set.singleton_subset_iff.mpr hxU)
    exact ⟨N, hN, Set.singleton_subset_iff.mp hxN, hNU⟩
  · rcases hK with ⟨x, rfl⟩
    obtain ⟨N, hN, hxN, hNU⟩ := h hU x (Set.singleton_subset_iff.mp hKU)
    exact ⟨N, hN, Set.singleton_subset_iff.mpr hxN, hNU⟩

end NetworkMod

section LindelofSigmaDef

/-- A topological space $X$ is a *Lindelöf $\Sigma$-space* (Nagami 1969; Arhangel'skiĭ--Tkachenko
2008) if it admits a compact cover $\mathcal{C}$ of $X$ and a countable family $\mathcal{N}$ of
subsets of $X$ forming a network modulo $\mathcal{C}$: for every $K \in \mathcal{C}$ and every
open set $U \subseteq X$ with $K \subseteq U$, there exists $N \in \mathcal{N}$ with
$K \subseteq N \subseteq U$. -/
def IsLindelofSigma (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ 𝒞 𝒩 : Set (Set X),
    (∀ K ∈ 𝒞, IsCompact K) ∧ ⋃₀ 𝒞 = Set.univ ∧ 𝒩.Countable ∧
      ∀ ⦃K : Set X⦄, K ∈ 𝒞 → ∀ ⦃U : Set X⦄, IsOpen U → K ⊆ U → ∃ N ∈ 𝒩, K ⊆ N ∧ N ⊆ U

lemma isLindelofSigma_def (X : Type u) [TopologicalSpace X] :
    IsLindelofSigma X =
      ∃ 𝒞 𝒩 : Set (Set X),
        (∀ K ∈ 𝒞, IsCompact K) ∧ ⋃₀ 𝒞 = Set.univ ∧ 𝒩.Countable ∧
          ∀ ⦃K : Set X⦄, K ∈ 𝒞 → ∀ ⦃U : Set X⦄, IsOpen U → K ⊆ U → ∃ N ∈ 𝒩, K ⊆ N ∧ N ⊆ U :=
  rfl

@[simp, grind =]
lemma isLindelofSigma_iff (X : Type u) [TopologicalSpace X] :
    IsLindelofSigma X ↔
      ∃ 𝒞 𝒩 : Set (Set X),
        (∀ K ∈ 𝒞, IsCompact K) ∧ ⋃₀ 𝒞 = Set.univ ∧ 𝒩.Countable ∧
          ∀ ⦃K : Set X⦄, K ∈ 𝒞 → ∀ ⦃U : Set X⦄, IsOpen U → K ⊆ U → ∃ N ∈ 𝒩, K ⊆ N ∧ N ⊆ U :=
  Iff.rfl

/-- Characterization of `TopologicalSpace.IsLindelofSigma` in terms of
`TopologicalSpace.IsNetworkMod`. -/
theorem isLindelofSigma_iff_exists_isNetworkMod (X : Type u) [TopologicalSpace X] :
    IsLindelofSigma X ↔
      ∃ 𝒞 𝒩 : Set (Set X),
        (∀ K ∈ 𝒞, IsCompact K) ∧ ⋃₀ 𝒞 = Set.univ ∧ 𝒩.Countable ∧ IsNetworkMod 𝒩 𝒞 :=
  Iff.rfl

end LindelofSigmaDef

/-! ### 2. Sufficient conditions -/

section Sufficient

variable {X : Type u} [TopologicalSpace X]

/-- Every $\sigma$-compact topological space is a Lindelöf $\Sigma$-space. -/
theorem IsLindelofSigma.of_sigmaCompactSpace [SigmaCompactSpace X] : IsLindelofSigma X := by
  obtain ⟨K, hKc, hKcov⟩ := SigmaCompactSpace.exists_compact_covering (X := X)
  refine ⟨Set.range K, Set.range K, ?_, ?_, Set.countable_range K, fun C hC _ _ hCU ↦
    ⟨C, hC, Set.Subset.rfl, hCU⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact hKc n
  · rw [Set.sUnion_range, hKcov]

/-- Every compact topological space is a Lindelöf $\Sigma$-space. -/
theorem IsLindelofSigma.of_compactSpace [CompactSpace X] : IsLindelofSigma X :=
  IsLindelofSigma.of_sigmaCompactSpace

/-- Any topological space admitting a countable topological network is a Lindelöf $\Sigma$-space. -/
theorem IsLindelofSigma.of_isTopologicalNetwork {𝒩 : Set (Set X)}
    (h𝒩 : IsTopologicalNetwork 𝒩) (hcnt : 𝒩.Countable) : IsLindelofSigma X := by
  refine (isLindelofSigma_iff_exists_isNetworkMod X).mpr
    ⟨Set.range fun x : X ↦ ({x} : Set X), 𝒩, ?_, ?_, hcnt,
      isNetworkMod_range_singleton_iff.mpr h𝒩⟩
  · rintro _ ⟨x, rfl⟩
    exact isCompact_singleton
  · ext x
    simp

/-- Every topological space of countable network weight ($nw(X) \le \aleph_0$) is a Lindelöf
$\Sigma$-space. -/
theorem IsLindelofSigma.of_networkWeight_le_aleph0 (h : networkWeight X ≤ Cardinal.aleph0) :
    IsLindelofSigma X := by
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isTopologicalNetwork_card_le X
  exact IsLindelofSigma.of_isTopologicalNetwork h𝒩 (mk_le_aleph0_iff.mp (hcard.trans h))

/-- Every second-countable topological space is a Lindelöf $\Sigma$-space. -/
theorem IsLindelofSigma.of_secondCountableTopology [SecondCountableTopology X] :
    IsLindelofSigma X := by
  obtain ⟨ℬ, hℬcnt, -, hℬ⟩ := exists_countable_basis X
  exact IsLindelofSigma.of_isTopologicalNetwork hℬ.isTopologicalNetwork hℬcnt

/-- Every countable topological space is a Lindelöf $\Sigma$-space. -/
theorem IsLindelofSigma.of_countable [Countable X] : IsLindelofSigma X :=
  IsLindelofSigma.of_isTopologicalNetwork isTopologicalNetwork_range_singleton
    (Set.countable_range _)

end Sufficient

/-! ### 3. Lindelöf property, realcompactness, and pseudocompact compactness -/

section LindelofAndCompact

variable {X : Type u} [TopologicalSpace X]

/-- Every Lindelöf $\Sigma$-space is a `LindelofSpace`. -/
theorem IsLindelofSigma.lindelofSpace (hX : IsLindelofSigma X) : LindelofSpace X := by
  obtain ⟨𝒞, 𝒩, h𝒞c, h𝒞cov, h𝒩cnt, hmod⟩ := hX
  refine isLindelof_univ_iff.mp <| isLindelof_of_countable_subcover fun {ι} U hUo hUcov ↦ ?_
  let 𝒩' : Set (Set X) := {N ∈ 𝒩 | ∃ F : Finset ι, N ⊆ ⋃ i ∈ F, U i}
  have h𝒩'cnt : 𝒩'.Countable := h𝒩cnt.mono fun _ hN ↦ hN.1
  have : Countable 𝒩' := h𝒩'cnt.to_subtype
  choose F hF using fun N : 𝒩' ↦ N.property.2
  refine ⟨⋃ N : 𝒩', (F N : Set ι), Set.countable_iUnion fun N ↦ (F N).countable_toSet, ?_⟩
  intro x _
  have hx𝒞 : x ∈ ⋃₀ 𝒞 := h𝒞cov.symm ▸ Set.mem_univ x
  obtain ⟨K, hK𝒞, hxK⟩ := Set.mem_sUnion.mp hx𝒞
  obtain ⟨F₀, hKF₀⟩ := (h𝒞c K hK𝒞).elim_finite_subcover U hUo
    ((Set.subset_univ K).trans hUcov)
  have hopen : IsOpen (⋃ i ∈ F₀, U i) := isOpen_biUnion fun i _ ↦ hUo i
  obtain ⟨N, hN𝒩, hKN, hNF₀⟩ := hmod hK𝒞 hopen hKF₀
  have hN' : N ∈ 𝒩' := ⟨hN𝒩, F₀, hNF₀⟩
  obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF ⟨N, hN'⟩ (hKN hxK))
  exact Set.mem_iUnion₂.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨N, hN'⟩, hiF⟩, hxi⟩

/-- A topological space $X$ is a `LindelofSpace` if and only if its Lindelöf degree satisfies
$l(X) \le \aleph_0$. -/
theorem lindelofSpace_iff_lindelofDegree_le_aleph0 :
    LindelofSpace X ↔ lindelofDegree X ≤ Cardinal.aleph0 := by
  rw [lindelofDegree_le_iff]
  constructor
  · intro hL 𝒰 h𝒰
    obtain ⟨r, hrcnt, hrcov⟩ :=
      isLindelof_univ.elim_countable_subcover (fun U : 𝒰 ↦ U.val) (fun U ↦ h𝒰.isOpen U.property)
        (fun x _ ↦ let ⟨U, hU, hxU⟩ := h𝒰.exists_mem x; Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩)
    refine ⟨Subtype.val '' r, ?_, mk_le_aleph0_iff.mpr (hrcnt.image Subtype.val), ?_⟩
    · rintro _ ⟨U, -, rfl⟩
      exact U.property
    · ext x
      simp only [Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
      obtain ⟨U, hUr, hxU⟩ := Set.mem_iUnion₂.mp (hrcov (Set.mem_univ x))
      exact ⟨U.val, ⟨U, hUr, rfl⟩, hxU⟩
  · intro hdeg
    refine isLindelof_univ_iff.mp <| isLindelof_of_countable_subcover fun {ι} U hUo hUcov ↦ ?_
    have hcov : (Set.range U).IsOpenCover := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hUo i
      · rw [Set.sUnion_range]
        exact Set.eq_univ_of_univ_subset hUcov
    obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱cov⟩ := hdeg (Set.range U) hcov
    have h𝒱cnt : 𝒱.Countable := mk_le_aleph0_iff.mp h𝒱card
    have : Countable 𝒱 := h𝒱cnt.to_subtype
    choose idx hidx using fun V : 𝒱 ↦ h𝒱sub V.property
    refine ⟨Set.range idx, Set.countable_range idx, fun x _ ↦ ?_⟩
    obtain ⟨V, hV𝒱, hxV⟩ := Set.mem_sUnion.mp (h𝒱cov.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨idx ⟨V, hV𝒱⟩, ⟨⟨V, hV𝒱⟩, rfl⟩, (hidx ⟨V, hV𝒱⟩).symm ▸ hxV⟩

/-- Every Lindelöf $\Sigma$-space has Lindelöf degree at most $\aleph_0$. -/
theorem IsLindelofSigma.lindelofDegree_le_aleph0 (hX : IsLindelofSigma X) :
    lindelofDegree X ≤ Cardinal.aleph0 :=
  lindelofSpace_iff_lindelofDegree_le_aleph0.mp hX.lindelofSpace

/-- Every regular $T_0$ Lindelöf $\Sigma$-space is Hewitt--Nachbin realcompact. -/
theorem IsLindelofSigma.isRealcompactSpace [RegularSpace X] [T0Space X]
    (hX : IsLindelofSigma X) : IsRealcompactSpace X := by
  have : LindelofSpace X := hX.lindelofSpace
  exact IsRealcompactSpace.of_regularSpace_lindelofSpace

/-- Every regular (in particular, every Tychonoff) pseudocompact Lindelöf $\Sigma$-space is
compact. -/
theorem IsLindelofSigma.compactSpace_of_isPseudocompact [RegularSpace X] [IsPseudocompact X]
    (hX : IsLindelofSigma X) : CompactSpace X := by
  have : LindelofSpace X := hX.lindelofSpace
  have : LindelofSpace (SeparationQuotient X) :=
    isLindelof_univ_iff.mp <| by
      rw [← SeparationQuotient.surjective_mk.range_eq, ← Set.image_univ]
      exact isLindelof_univ.image SeparationQuotient.continuous_mk
  have : IsPseudocompact (SeparationQuotient X) :=
    IsPseudocompact.of_continuous_surjective SeparationQuotient.continuous_mk
      SeparationQuotient.surjective_mk
  have hrc : IsRealcompactSpace (SeparationQuotient X) :=
    IsRealcompactSpace.of_regularSpace_lindelofSpace
  have hcompQ : CompactSpace (SeparationQuotient X) := hrc.compactSpace_of_isPseudocompact
  refine isCompact_univ_iff.mp <| SeparationQuotient.isInducing_mk.isCompact_iff.mpr ?_
  rw [Set.image_univ, SeparationQuotient.surjective_mk.range_eq]
  exact isCompact_univ

end LindelofAndCompact

/-! ### 4. Permanence properties -/

section Permanence

/-- The domain of a closed topological embedding into a Lindelöf $\Sigma$-space is a Lindelöf
$\Sigma$-space. -/
theorem IsLindelofSigma.of_isClosedEmbedding {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (hY : IsLindelofSigma Y) {f : X → Y} (hf : IsClosedEmbedding f) :
    IsLindelofSigma X := by
  obtain ⟨𝒞, 𝒩, h𝒞c, h𝒞cov, h𝒩cnt, hmod⟩ := hY
  refine ⟨(fun K ↦ f ⁻¹' K) '' 𝒞, (fun N ↦ f ⁻¹' N) '' 𝒩, ?_, ?_, h𝒩cnt.image _, ?_⟩
  · rintro _ ⟨K, hK𝒞, rfl⟩
    exact hf.isCompact_preimage (h𝒞c K hK𝒞)
  · rw [Set.sUnion_image, ← Set.preimage_iUnion₂, ← Set.sUnion_eq_biUnion, h𝒞cov,
      Set.preimage_univ]
  · rintro _ ⟨K, hK𝒞, rfl⟩ U hUo hKU
    obtain ⟨V, hVo, rfl⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp hUo
    let W : Set Y := V ∪ (Set.range f)ᶜ
    have hWo : IsOpen W := hVo.union hf.isClosed_range.isOpen_compl
    have hKW : K ⊆ W := fun y hyK ↦ by
      by_cases hyr : y ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hyr
        exact Or.inl (hKU hyK)
      · exact Or.inr hyr
    obtain ⟨N, hN𝒩, hKN, hNW⟩ := hmod hK𝒞 hWo hKW
    refine ⟨f ⁻¹' N, ⟨N, hN𝒩, rfl⟩, Set.preimage_mono hKN, fun x hx ↦ ?_⟩
    rcases hNW hx with hxV | hxr
    · exact hxV
    · exact False.elim (hxr ⟨x, rfl⟩)

/-- Every closed subspace of a Lindelöf $\Sigma$-space is a Lindelöf $\Sigma$-space. -/
theorem IsLindelofSigma.of_isClosed {X : Type u} [TopologicalSpace X] (hX : IsLindelofSigma X)
    {F : Set X} (hF : IsClosed F) : IsLindelofSigma F :=
  hX.of_isClosedEmbedding hF.isClosedEmbedding_subtypeVal

/-- Continuous surjective images of Lindelöf $\Sigma$-spaces are Lindelöf $\Sigma$-spaces. -/
theorem IsLindelofSigma.of_continuous_surjective {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsLindelofSigma X) {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsLindelofSigma Y := by
  obtain ⟨𝒞, 𝒩, h𝒞c, h𝒞cov, h𝒩cnt, hmod⟩ := hX
  refine ⟨(fun K ↦ f '' K) '' 𝒞, (fun N ↦ f '' N) '' 𝒩, ?_, ?_, h𝒩cnt.image _, ?_⟩
  · rintro _ ⟨K, hK𝒞, rfl⟩
    exact (h𝒞c K hK𝒞).image hf
  · rw [Set.sUnion_image, ← Set.image_iUnion₂, ← Set.sUnion_eq_biUnion, h𝒞cov, Set.image_univ,
      hsurj.range_eq]
  · rintro _ ⟨K, hK𝒞, rfl⟩ U hUo hKU
    obtain ⟨N, hN𝒩, hKN, hNU⟩ := hmod hK𝒞 (hUo.preimage hf) (Set.image_subset_iff.mp hKU)
    exact ⟨f '' N, ⟨N, hN𝒩, rfl⟩, Set.image_mono hKN, Set.image_subset_iff.mpr hNU⟩

/-- Homeomorphisms preserve and reflect the Lindelöf $\Sigma$-property. -/
theorem _root_.Homeomorph.isLindelofSigma_iff {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsLindelofSigma X ↔ IsLindelofSigma Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Binary Cartesian products of Lindelöf $\Sigma$-spaces are Lindelöf $\Sigma$-spaces. -/
theorem IsLindelofSigma.prod {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLindelofSigma X) (hY : IsLindelofSigma Y) : IsLindelofSigma (X × Y) := by
  obtain ⟨𝒞X, 𝒩X, h𝒞Xc, h𝒞Xcov, h𝒩Xcnt, hmodX⟩ := hX
  obtain ⟨𝒞Y, 𝒩Y, h𝒞Yc, h𝒞Ycov, h𝒩Ycnt, hmodY⟩ := hY
  refine ⟨(fun p : Set X × Set Y ↦ p.1 ×ˢ p.2) '' (𝒞X ×ˢ 𝒞Y),
    (fun p : Set X × Set Y ↦ p.1 ×ˢ p.2) '' (𝒩X ×ˢ 𝒩Y), ?_, ?_,
    (h𝒩Xcnt.prod h𝒩Ycnt).image _, ?_⟩
  · rintro _ ⟨⟨K, L⟩, ⟨hK, hL⟩, rfl⟩
    exact (h𝒞Xc K hK).prod (h𝒞Yc L hL)
  · ext ⟨x, y⟩
    simp only [Set.mem_sUnion, Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_univ, iff_true]
    obtain ⟨K, hK, hxK⟩ := Set.mem_sUnion.mp (h𝒞Xcov.symm ▸ Set.mem_univ x)
    obtain ⟨L, hL, hyL⟩ := Set.mem_sUnion.mp (h𝒞Ycov.symm ▸ Set.mem_univ y)
    exact ⟨K ×ˢ L, ⟨K, L, ⟨hK, hL⟩, rfl⟩, hxK, hyL⟩
  · rintro _ ⟨⟨K, L⟩, ⟨hK, hL⟩, rfl⟩ W hWo hKLW
    obtain ⟨U, V, hUo, hVo, hKU, hLV, hUVW⟩ :=
      generalized_tube_lemma (h𝒞Xc K hK) (h𝒞Yc L hL) hWo hKLW
    obtain ⟨N, hN, hKN, hNU⟩ := hmodX hK hUo hKU
    obtain ⟨M, hM, hLM, hMV⟩ := hmodY hL hVo hLV
    exact ⟨N ×ˢ M, ⟨⟨N, M⟩, ⟨hN, hM⟩, rfl⟩, Set.prod_mono hKN hLM,
      (Set.prod_mono hNU hMV).trans hUVW⟩

private lemma generalized_tube_lemma_pi_fintype :
    ∀ (n : ℕ) {α : Type v} [Fintype α] (_ : Fintype.card α = n) {X : α → Type u}
      [∀ i, TopologicalSpace (X i)] {K : ∀ i, Set (X i)} (_ : ∀ i, IsCompact (K i))
      {W : Set (∀ i, X i)} (_ : IsOpen W) (_ : Set.pi Set.univ K ⊆ W),
      ∃ U : ∀ i, Set (X i), (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧ Set.pi Set.univ U ⊆ W
  | 0, α, hfin, hcard, X, _, K, _, W, _, hsub => by
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, fun x _ ↦ ?_⟩
    exact hsub fun i _ ↦ isEmptyElim i
  | n + 1, α, hfin, hcard, X, _, K, hK, W, hW, hsub => by
    classical
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    let e := Homeomorph.piSplitAt i₀ X
    have hKprod :
        K i₀ ×ˢ Set.pi Set.univ (fun j : {j : α // j ≠ i₀} ↦ K j.val) ⊆ e.symm ⁻¹' W := by
      rintro ⟨x₀, x'⟩ ⟨hx₀, hx'⟩
      refine hsub fun j _ ↦ ?_
      change e.symm (x₀, x') j ∈ K j
      simp only [e, Homeomorph.piSplitAt_symm_apply]
      split_ifs with h
      · subst h
        exact hx₀
      · exact hx' ⟨j, h⟩ trivial
    obtain ⟨U₀, W', hU₀o, hW'o, hKU₀, hKW', hU₀W'⟩ :=
      generalized_tube_lemma (hK i₀) (isCompact_univ_pi fun j ↦ hK j.val)
        (hW.preimage e.symm.continuous) hKprod
    have hcard' : Fintype.card {j : α // j ≠ i₀} = n := by
      have hsubcard : Fintype.card {j : α // j = i₀} = 1 := Fintype.card_unique
      have hcompl : Fintype.card {j : α // j ≠ i₀} =
          Fintype.card α - Fintype.card {j : α // j = i₀} := by
        simpa only [ne_eq] using Fintype.card_subtype_compl (fun j : α ↦ j = i₀)
      omega
    obtain ⟨U', hU'o, hKU', hU'W'⟩ :=
      generalized_tube_lemma_pi_fintype n hcard' (fun j ↦ hK j.val) hW'o hKW'
    let U : ∀ i : α, Set (X i) := fun i ↦ if h : i = i₀ then h ▸ U₀ else U' ⟨i, h⟩
    refine ⟨U, fun i ↦ ?_, fun i ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [U]
      split_ifs with h
      · subst h
        exact hU₀o
      · exact hU'o ⟨i, h⟩
    · dsimp only [U]
      split_ifs with h
      · subst h
        exact hKU₀
      · exact hKU' ⟨i, h⟩
    · have hx₀ : x i₀ ∈ U₀ := by
        have hxi := hx i₀ trivial
        simpa [U] using hxi
      have hx' : (fun j : {j : α // j ≠ i₀} ↦ x j.val) ∈ Set.pi Set.univ U' := fun j _ ↦ by
        have hxj := hx j.val trivial
        simpa [U, j.property] using hxj
      have hmem : e.symm (e x) ∈ W := hU₀W' ⟨hx₀, hU'W' hx'⟩
      simpa only [Homeomorph.symm_apply_apply] using hmem

/-- Countable Cartesian products of Lindelöf $\Sigma$-spaces are Lindelöf $\Sigma$-spaces. -/
theorem IsLindelofSigma.pi_countable {ι : Type v} [Countable ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, IsLindelofSigma (X i)) :
    IsLindelofSigma (∀ i, X i) := by
  classical
  choose 𝒞 𝒩 h𝒞c h𝒞cov h𝒩cnt hmod using hX
  let 𝒞P : Set (Set (∀ i, X i)) :=
    {S | ∃ K : ∀ i, Set (X i), (∀ i, K i ∈ 𝒞 i) ∧ S = Set.pi Set.univ K}
  let 𝒮 : Set (Set (∀ i, X i)) :=
    ⋃ i : ι, (fun N : Set (X i) ↦ (fun x : ∀ j, X j ↦ x i) ⁻¹' N) '' 𝒩 i
  have h𝒮cnt : 𝒮.Countable := Set.countable_iUnion fun i ↦ (h𝒩cnt i).image _
  have : Countable 𝒮 := h𝒮cnt.to_subtype
  let 𝒩P : Set (Set (∀ i, X i)) :=
    insert ∅ (Set.range fun T : Finset 𝒮 ↦ ⋂ S ∈ T, (S : Set (∀ i, X i)))
  refine ⟨𝒞P, 𝒩P, ?_, ?_, (Set.countable_range _).insert ∅, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    exact isCompact_univ_pi fun i ↦ h𝒞c i (K i) (hK i)
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    choose K hK hxK using fun i ↦ Set.mem_sUnion.mp ((h𝒞cov i).symm ▸ Set.mem_univ (x i))
    exact ⟨Set.pi Set.univ K, ⟨K, hK, rfl⟩, fun i _ ↦ hxK i⟩
  · rintro _ ⟨K, hK, rfl⟩ W hWo hKW
    rcases (Set.pi Set.univ K).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp]
      exact ⟨∅, Set.mem_insert ∅ _, Set.Subset.rfl, Set.empty_subset W⟩
    · have hbox : ∀ x : Set.pi Set.univ K,
          ∃ (Fx : Finset ι) (Ux : ∀ i, Set (X i)),
            (∀ i ∈ Fx, IsOpen (Ux i) ∧ x.val i ∈ Ux i) ∧ Set.pi (Fx : Set ι) Ux ⊆ W :=
        fun x ↦ isOpen_pi_iff.mp hWo x.val (hKW x.property)
      choose Fx Ux hUx hUxW using hbox
      have hcov : Set.pi Set.univ K ⊆ ⋃ x : Set.pi Set.univ K, Set.pi (Fx x : Set ι) (Ux x) :=
        fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, fun i hi ↦ (hUx ⟨x, hx⟩ i hi).2⟩
      obtain ⟨G, hGcov⟩ :=
        (isCompact_univ_pi fun i ↦ h𝒞c i (K i) (hK i)).elim_finite_subcover
          (fun x : Set.pi Set.univ K ↦ Set.pi (Fx x : Set ι) (Ux x))
          (fun x ↦ isOpen_set_pi (Fx x).finite_toSet fun i hi ↦ (hUx x i hi).1) hcov
      let F : Finset ι := G.biUnion Fx
      let W' : Set (∀ i : F, X i.val) :=
        ⋃ x ∈ G, Set.pi {i : F | i.val ∈ Fx x} (fun i : F ↦ Ux x i.val)
      have hW'o : IsOpen W' := isOpen_biUnion fun x _ ↦
        isOpen_set_pi (Set.toFinite _) fun i hi ↦ (hUx x i.val hi).1
      have hKW' : Set.pi Set.univ (fun i : F ↦ K i.val) ⊆ W' := fun y hy ↦ by
        let z : ∀ i, X i := fun i ↦ if hi : i ∈ F then y ⟨i, hi⟩ else x₀ i
        have hzK : z ∈ Set.pi Set.univ K := fun i _ ↦ by
          dsimp only [z]
          split_ifs with hi
          · exact hy ⟨i, hi⟩ trivial
          · exact hx₀ i trivial
        obtain ⟨x, hxG, hzx⟩ := Set.mem_iUnion₂.mp (hGcov hzK)
        refine Set.mem_iUnion₂.mpr ⟨x, hxG, fun i hi ↦ ?_⟩
        have hzi := hzx i.val hi
        simpa [z, i.property] using hzi
      obtain ⟨V, hVo, hKV, hVW'⟩ :=
        generalized_tube_lemma_pi_fintype (Fintype.card F) rfl
          (fun i : F ↦ h𝒞c i.val (K i.val) (hK i.val)) hW'o hKW'
      choose M hM hKM hMV using fun i : F ↦ hmod i.val (hK i.val) (hVo i) (hKV i)
      let cyl : F → 𝒮 := fun i ↦
        ⟨(fun z : ∀ j, X j ↦ z i.val) ⁻¹' M i,
          Set.mem_iUnion.mpr ⟨i.val, ⟨M i, hM i, rfl⟩⟩⟩
      let T : Finset 𝒮 := Finset.univ.image cyl
      refine ⟨⋂ S ∈ T, (S : Set (∀ i, X i)), Set.mem_insert_of_mem _ ⟨T, rfl⟩, ?_, ?_⟩
      · intro z hz
        refine Set.mem_iInter₂.mpr fun S hST ↦ ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hST
        exact hKM i (hz i.val trivial)
      · intro z hz
        have hzV : (fun i : F ↦ z i.val) ∈ Set.pi Set.univ V := fun i _ ↦
          hMV i (Set.mem_iInter₂.mp hz (cyl i) (Finset.mem_image_of_mem cyl (Finset.mem_univ i)))
        obtain ⟨x, hxG, hzx⟩ := Set.mem_iUnion₂.mp (hVW' hzV)
        refine hUxW x fun i hi ↦ ?_
        have hiF : i ∈ F := Finset.mem_biUnion.mpr ⟨x, hxG, hi⟩
        exact hzx ⟨i, hiF⟩ hi

/-- Finite Cartesian products of Lindelöf $\Sigma$-spaces are Lindelöf $\Sigma$-spaces. -/
theorem IsLindelofSigma.pi_finite {ι : Type v} [Finite ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, IsLindelofSigma (X i)) :
    IsLindelofSigma (∀ i, X i) :=
  IsLindelofSigma.pi_countable hX

/-- A space covered by countably many Lindelöf $\Sigma$-subspaces is a Lindelöf $\Sigma$-space. -/
theorem IsLindelofSigma.of_countable_iUnion {X : Type u} [TopologicalSpace X] {ι : Type v}
    [Countable ι] {S : ι → Set X} (hS : ∀ i, IsLindelofSigma (S i))
    (hcov : ⋃ i, S i = Set.univ) : IsLindelofSigma X := by
  choose 𝒞 𝒩 h𝒞c h𝒞cov h𝒩cnt hmod using hS
  refine ⟨⋃ i : ι, (fun K : Set (S i) ↦ (Subtype.val '' K : Set X)) '' 𝒞 i,
    ⋃ i : ι, (fun N : Set (S i) ↦ (Subtype.val '' N : Set X)) '' 𝒩 i,
    ?_, ?_, Set.countable_iUnion fun i ↦ (h𝒩cnt i).image _, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, K, hK, rfl⟩
    exact (h𝒞c i K hK).image continuous_subtypeVal
  · ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    obtain ⟨K, hK, hxK⟩ := Set.mem_sUnion.mp ((h𝒞cov i).symm ▸ Set.mem_univ (⟨x, hxi⟩ : S i))
    exact ⟨Subtype.val '' K, ⟨i, K, hK, rfl⟩, ⟨⟨x, hxi⟩, hxK, rfl⟩⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, K, hK, rfl⟩ U hUo hKU
    obtain ⟨N, hN, hKN, hNU⟩ :=
      hmod i hK (hUo.preimage continuous_subtypeVal) (Set.image_subset_iff.mp hKU)
    exact ⟨Subtype.val '' N, Set.mem_iUnion.mpr ⟨i, ⟨N, hN, rfl⟩⟩, Set.image_mono hKN,
      Set.image_subset_iff.mpr hNU⟩

/-- A space covered by a countable family of Lindelöf $\Sigma$-subspaces is a Lindelöf
$\Sigma$-space. -/
theorem IsLindelofSigma.of_countable_sUnion {X : Type u} [TopologicalSpace X] {𝒮 : Set (Set X)}
    (h𝒮cnt : 𝒮.Countable) (h𝒮 : ∀ S ∈ 𝒮, IsLindelofSigma S) (hcov : ⋃₀ 𝒮 = Set.univ) :
    IsLindelofSigma X := by
  have : Countable 𝒮 := h𝒮cnt.to_subtype
  exact IsLindelofSigma.of_countable_iUnion (S := fun S : 𝒮 ↦ S.val) (fun S ↦ h𝒮 S.val S.property)
    (by rw [← Set.sUnion_eq_iUnion, hcov])

/-- Every continuous surjective image of a closed subspace of $K \times M$, where $K$ is compact
and $M$ is second-countable, is a Lindelöf $\Sigma$-space. -/
theorem IsLindelofSigma.of_continuous_surjective_isClosed_prod {K M X : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace M] [SecondCountableTopology M]
    [TopologicalSpace X] {F : Set (K × M)} (hF : IsClosed F) {f : F → X} (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsLindelofSigma X :=
  ((IsLindelofSigma.of_compactSpace.prod IsLindelofSigma.of_secondCountableTopology).of_isClosed
    hF).of_continuous_surjective hf hsurj

/-- If $K$ is compact, $M$ is second-countable, $F \subseteq K \times M$ is closed, and
$f : K \times M \to X$ is continuous on $F$ with $f(F) = X$, then $X$ is a Lindelöf
$\Sigma$-space. -/
theorem IsLindelofSigma.of_continuousOn_isClosed_prod {K M X : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace M] [SecondCountableTopology M]
    [TopologicalSpace X] {F : Set (K × M)} (hF : IsClosed F) {f : K × M → X}
    (hf : ContinuousOn f F) (hsurj : f '' F = Set.univ) : IsLindelofSigma X :=
  IsLindelofSigma.of_continuous_surjective_isClosed_prod hF
    (continuousOn_iff_continuous_domRestrict.mp hf) fun x ↦ by
      obtain ⟨p, hpF, rfl⟩ := hsurj.symm ▸ Set.mem_univ x
      exact ⟨⟨p, hpF⟩, rfl⟩

end Permanence

end TopologicalSpace

/-! ### 5. Complementary `SigmaCompactSpace` permanence helpers -/

section SigmaCompactPermanence

/-- Continuous surjective images of $\sigma$-compact spaces are $\sigma$-compact. -/
theorem SigmaCompactSpace.of_continuous_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace X] {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) : SigmaCompactSpace Y :=
  isSigmaCompact_univ_iff.mp (hsurj.range_eq ▸ isSigmaCompact_range hf)

/-- Homeomorphisms preserve and reflect $\sigma$-compactness. -/
theorem Homeomorph.sigmaCompactSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : SigmaCompactSpace X ↔ SigmaCompactSpace Y :=
  ⟨fun _ ↦ SigmaCompactSpace.of_continuous_surjective e.continuous e.surjective,
    fun _ ↦ SigmaCompactSpace.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- A space covered by countably many $\sigma$-compact subspaces is $\sigma$-compact. -/
theorem SigmaCompactSpace.of_countable_iUnion {X ι : Type*} [TopologicalSpace X] [Countable ι]
    {S : ι → Set X} (hS : ∀ i, SigmaCompactSpace (S i)) (hcov : ⋃ i, S i = Set.univ) :
    SigmaCompactSpace X :=
  isSigmaCompact_univ_iff.mp <|
    hcov ▸ isSigmaCompact_iUnion S fun i ↦ isSigmaCompact_iff_sigmaCompactSpace.mpr (hS i)

end SigmaCompactPermanence

/-! ### 6. Concrete witnesses and separation counterexamples -/

namespace TopologicalSpace

section Witnesses

/-- The Euclidean real line $\mathbb{R}$ is a nontrivial Lindelöf $\Sigma$-space. -/
theorem isLindelofSigma_real : IsLindelofSigma ℝ :=
  IsLindelofSigma.of_sigmaCompactSpace

/-- The unit additive circle `UnitAddCircle` ($\mathbb{R} / \mathbb{Z}$) is a nontrivial
Lindelöf $\Sigma$-space. -/
theorem isLindelofSigma_unitAddCircle : IsLindelofSigma UnitAddCircle :=
  IsLindelofSigma.of_compactSpace

/-- The Cantor space $\mathbb{N} \to \mathrm{Bool}$ is a nontrivial Lindelöf $\Sigma$-space. -/
theorem isLindelofSigma_nat_to_bool : IsLindelofSigma (ℕ → Bool) :=
  IsLindelofSigma.of_compactSpace

/-- The Baire space $\mathbb{N}^{\mathbb{N}}$ is a nontrivial Lindelöf $\Sigma$-space. -/
theorem isLindelofSigma_nat_to_nat : IsLindelofSigma (ℕ → ℕ) :=
  IsLindelofSigma.of_secondCountableTopology

/-- The Baire space $\mathbb{N}^{\mathbb{N}}$ is not $\sigma$-compact. -/
theorem not_sigmaCompactSpace_nat_to_nat : ¬ SigmaCompactSpace (ℕ → ℕ) := by
  intro h
  obtain ⟨K, hKc, hKcov⟩ := h.exists_compact_covering
  let S : ℕ → Finset ℕ := fun n ↦
    ((hKc n).image (continuous_apply n)).finite_of_discrete.toFinset
  let g : ℕ → ℕ := fun n ↦ (S n).sup id + 1
  obtain ⟨n, hgn⟩ := Set.mem_iUnion.mp (hKcov.symm ▸ Set.mem_univ g)
  have hmem : g n ∈ S n := by
    simp only [S, Set.Finite.mem_toFinset]
    exact ⟨g, hgn, rfl⟩
  have hle : g n ≤ (S n).sup id := Finset.le_sup (f := id) hmem
  have hlt : (S n).sup id < g n := Nat.lt_succ_self _
  omega

/-- No uncountable discrete topological space is a Lindelöf $\Sigma$-space. -/
theorem not_isLindelofSigma_of_discreteTopology_of_not_countable {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] (hX : ¬ Countable X) : ¬ IsLindelofSigma X := fun h ↦ by
  have : LindelofSpace X := h.lindelofSpace
  obtain ⟨r, hrcnt, hrcov⟩ :=
    isLindelof_univ.elim_countable_subcover (fun x : X ↦ ({x} : Set X))
      (fun x ↦ isOpen_discrete {x}) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, rfl⟩
  have huniv : (Set.univ : Set X) ⊆ r := fun x _ ↦ by
    obtain ⟨y, hyr, hxy⟩ := Set.mem_iUnion₂.mp (hrcov (Set.mem_univ x))
    exact Set.mem_singleton_iff.mp hxy ▸ hyr
  exact hX (Set.countable_univ_iff.mp (hrcnt.mono huniv))

/-- Negative witness: $\mathbb{R}$ equipped with the discrete topology (`WithTopology ℝ ⊥`) is
nontrivial yet not a Lindelöf $\Sigma$-space. -/
theorem not_isLindelofSigma_discrete_real : ¬ IsLindelofSigma (WithTopology ℝ ⊥) := by
  have hdisc : DiscreteTopology (WithTopology ℝ ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  have hunc : ¬ Countable (WithTopology ℝ ⊥) := fun h ↦
    Cardinal.not_countable_real <| Set.countable_univ_iff.mpr <|
      Function.Surjective.countable (f := WithTopology.ofTopology (t := (⊥ : TopologicalSpace ℝ)))
        fun r ↦ ⟨WithTopology.toTopology ⊥ r, rfl⟩
  exact not_isLindelofSigma_of_discreteTopology_of_not_countable hunc

/-- Negative witness (Tychonoff, non-discrete): the space of countable ordinals
`FirstUncountableOrdinal` is nontrivial, Tychonoff, and pseudocompact, yet not a Lindelöf
$\Sigma$-space. -/
theorem not_isLindelofSigma_firstUncountableOrdinal :
    ¬ IsLindelofSigma FirstUncountableOrdinal := fun h ↦ by
  have : T5Space FirstUncountableOrdinal := t5Space_firstUncountableOrdinal
  have : CountablyCompactSpace FirstUncountableOrdinal :=
    countablyCompactSpace_firstUncountableOrdinal
  have : IsPseudocompact FirstUncountableOrdinal := IsPseudocompact.of_countablyCompactSpace
  exact not_compactSpace_firstUncountableOrdinal h.compactSpace_of_isPseudocompact

/-- Separation witness: there exists a nontrivial Lindelöf $\Sigma$-space (namely
$\mathbb{N}^{\mathbb{N}}$) that is not $\sigma$-compact. -/
theorem exists_isLindelofSigma_not_sigmaCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @IsLindelofSigma X t ∧ ¬ @SigmaCompactSpace X t :=
  ⟨ℕ → ℕ, inferInstance, inferInstance, isLindelofSigma_nat_to_nat,
    not_sigmaCompactSpace_nat_to_nat⟩

/-- Non-tautology witness: there exists a nontrivial discrete topological space (namely
$\mathbb{R}$ with the discrete topology) that is not a Lindelöf $\Sigma$-space. -/
theorem exists_not_isLindelofSigma :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @DiscreteTopology X t ∧ ¬ @IsLindelofSigma X t :=
  ⟨WithTopology ℝ ⊥, inferInstance,
    ⟨WithTopology.toTopology ⊥ 0, WithTopology.toTopology ⊥ 1, fun h ↦
      zero_ne_one (congrArg WithTopology.ofTopology h)⟩,
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial,
    not_isLindelofSigma_discrete_real⟩

end Witnesses

end TopologicalSpace

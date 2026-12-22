module

public import PaperLib.Topology.Cardinal.CompactSneider
public import PaperLib.Topology.Compactness.LindelofSigma

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Countable Topological Networks, Sequential Limits, and Metrization of Compacta

This module develops general-topological permanence properties of countable topological networks
(`TopologicalSpace.IsTopologicalNetwork`, `TopologicalSpace.networkWeight`), the Hausdorff criterion
from first-countability and unique sequential limits, and the separation-free and Hausdorff bridges
from sequential compactness and Lindelöf / countable-network hypotheses to compactness,
second-countability, and metrizability.

Specifically, we prove:
1. **Unique sequential limits and Hausdorffness**: a first-countable topological space is Hausdorff
   (`T2Space`) if and only if sequential limits in it are unique
   (`t2Space_of_firstCountableTopology_of_unique_seq_limits`,
   `t2Space_iff_unique_seq_limits_of_firstCountableTopology`).
2. **Countable topological networks and permanence**: characterization of countable network weight
   $nw(X) \le \aleph_0$ via existence of a countable topological network; monotonicity of
   `IsTopologicalNetwork` and `networkWeight` under topological embeddings, subspaces, continuous
   surjective images, continuous maps onto subspace coverings, countable indexed and set-family
   unions of subspaces or continuous images (specializing to finite covers), and binary, finite,
   and countable Cartesian products.
3. **Sequential compactness, countable networks, and metrizability**: separation-free compactness
   of sequentially compact Lindelöf sets and spaces (`isCompact_of_isSeqCompact_of_isLindelof`,
   `compactSpace_of_seqCompactSpace_of_lindelofSpace`), compactness of sequentially compact spaces
   admitting a countable topological network or satisfying `IsLindelofSigma`, characterization of
   `SecondCountableTopology` via $w(X) \le \aleph_0$, and Arhangel'skiĭ--Šneider second-countability
   and metrization of compact (or sequentially compact) Hausdorff spaces with countable networks
   (`secondCountableTopology_of_compactSpace_t2Space_of_isTopologicalNetwork`,
   `metrizableSpace_of_compactSpace_t2Space_of_isTopologicalNetwork`,
   `compactSpace_secondCountableTopology_metrizableSpace_of_seqCompactSpace_isTopologicalNetwork`
   (in namespace `TopologicalSpace`)).
4. **Domain-authentic `[Nontrivial]` witnesses**: positive witness on $[0, 1] \subseteq \mathbb{R}$
   and four sharpness counterexamples refuting the conclusions when first-countability lacks unique
   sequential limits (`WithTopology Bool ⊤`), when `SeqCompactSpace` + `T2Space` lacks
   `LindelofSpace` (`FirstUncountableOrdinal`), when `CompactSpace` + countable network lacks
   `T2Space` (`WithTopology Bool ⊤`), and when `LindelofSpace` + `T2Space` lacks `SeqCompactSpace`
   ($\mathbb{R}$).

## Main declarations

- `t2Space_of_firstCountableTopology_of_unique_seq_limits`,
  `t2Space_iff_unique_seq_limits_of_firstCountableTopology`: Hausdorff characterization via unique
  sequential limits in first-countable spaces.
- `TopologicalSpace.networkWeight_le_aleph0_iff`,
  `TopologicalSpace.IsTopologicalNetwork.preimage_isInducing`,
  `TopologicalSpace.networkWeight_le_of_isInducing`,
  `TopologicalSpace.IsTopologicalNetwork.image_of_continuous_surjective`,
  `TopologicalSpace.networkWeight_le_of_continuous_surjective`,
  `TopologicalSpace.exists_countable_isTopologicalNetwork_of_continuous_surjective`,
  `TopologicalSpace.exists_countable_isTopologicalNetwork_of_secondCountable_continuous_surjective`,
  `TopologicalSpace.exists_countable_isTopologicalNetwork_subtype`,
  `TopologicalSpace.IsTopologicalNetwork.of_iUnion_subtype`,
  `TopologicalSpace.exists_countable_isTopologicalNetwork_of_countable_iUnion`,
  `TopologicalSpace.exists_countable_isTopologicalNetwork_of_finite_iUnion`,
  `TopologicalSpace.exists_countable_isTopologicalNetwork_of_countable_cover_continuous`,
  `TopologicalSpace.exists_countable_isTopologicalNetwork_of_finite_cover_continuous`,
  `TopologicalSpace.IsTopologicalNetwork.prod`,
  `TopologicalSpace.exists_countable_isTopologicalNetwork_pi`: permanence of topological networks
  and countable network weight.
- `isCompact_of_isSeqCompact_of_isLindelof`,
  `compactSpace_of_seqCompactSpace_of_lindelofSpace`,
  `TopologicalSpace.IsLindelofSigma.compactSpace_of_seqCompactSpace`,
  `TopologicalSpace.compactSpace_of_seqCompactSpace_of_isTopologicalNetwork`,
  `TopologicalSpace.compactSpace_of_seqCompactSpace_of_networkWeight_le_aleph0`: sequential
  compactness + Lindelöf / countable network implies compactness without separation axioms.
- `TopologicalSpace.secondCountableTopology_iff_topologicalWeight_le_aleph0`,
  `TopologicalSpace.secondCountableTopology_of_compactSpace_t2Space_of_networkWeight_le_aleph0`,
  `TopologicalSpace.secondCountableTopology_of_compactSpace_t2Space_of_isTopologicalNetwork`,
  `TopologicalSpace.metrizableSpace_of_compactSpace_t2Space_of_networkWeight_le_aleph0`,
  `TopologicalSpace.metrizableSpace_of_compactSpace_t2Space_of_isTopologicalNetwork`,
  `TopologicalSpace.compactSpace_tfae_of_t2Space`: second-countability, metrization, and four-way
  characterization of metrizable compacta, together with
  `compactSpace_secondCountableTopology_metrizableSpace_of_seqCompactSpace_isTopologicalNetwork`
  (in namespace `TopologicalSpace`).
- `TopologicalSpace.exists_countable_isTopologicalNetwork_Icc_zero_one`,
  `TopologicalSpace.not_unique_seq_limits_indiscreteBool`,
  `TopologicalSpace.not_metrizableSpace_indiscreteBool`,
  `TopologicalSpace.not_seqCompactSpace_real`,
  `TopologicalSpace.exists_nontrivial_firstCountable_not_unique_seq_limits`,
  `TopologicalSpace.exists_nontrivial_seqCompact_t2_not_lindelof_not_compact`,
  `TopologicalSpace.exists_nontrivial_compact_countable_network_not_metrizable`,
  `TopologicalSpace.exists_nontrivial_lindelof_t2_not_seqCompact_not_compact`: positive and
  sharpness witnesses.

## References

* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

universe u v w

/-! ### 1. Unique sequential limits and Hausdorffness -/

section UniqueSeqLimits

variable {X : Type u} [TopologicalSpace X]

/-- Every first-countable topological space in which convergent sequences have unique limits is
Hausdorff (`T2Space`). -/
theorem t2Space_of_firstCountableTopology_of_unique_seq_limits [FirstCountableTopology X]
    (huniq : ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) → x = y) :
    T2Space X := by
  refine t2_iff_nhds.mpr fun {x y} hne ↦ ?_
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
  rw [tendsto_inf] at hu
  exact huniq hu.1 hu.2

/-- A first-countable topological space is Hausdorff (`T2Space`) if and only if every sequence in
$X$ has at most one limit. -/
theorem t2Space_iff_unique_seq_limits_of_firstCountableTopology [FirstCountableTopology X] :
    T2Space X ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) → x = y :=
  ⟨fun h _ _ _ hx hy ↦ @tendsto_nhds_unique X ℕ _ h _ atTop _ _ inferInstance hx hy,
    t2Space_of_firstCountableTopology_of_unique_seq_limits⟩

end UniqueSeqLimits

/-! ### 2. Countable topological networks and permanence -/

namespace TopologicalSpace

section NetworkPermanence

/-- A topological space $X$ has network weight at most $\aleph_0$ if and only if it admits a
countable topological network. -/
theorem networkWeight_le_aleph0_iff {X : Type u} [TopologicalSpace X] :
    networkWeight X ≤ Cardinal.aleph0 ↔
      ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩 := by
  refine ⟨fun h ↦ ?_, fun ⟨𝒩, hcnt, h𝒩⟩ ↦
    (networkWeight_le_of_isTopologicalNetwork h𝒩).trans (Cardinal.mk_le_aleph0_iff.mpr hcnt)⟩
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isTopologicalNetwork_card_le X
  exact ⟨𝒩, Cardinal.mk_le_aleph0_iff.mp (hcard.trans h), h𝒩⟩

/-- Pulling back a topological network along a topological inducing map yields a topological
network on the domain. -/
theorem IsTopologicalNetwork.preimage_isInducing {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {𝒩 : Set (Set Y)} (h𝒩 : IsTopologicalNetwork 𝒩)
    {f : X → Y} (hf : IsInducing f) :
    IsTopologicalNetwork ((fun N : Set Y ↦ f ⁻¹' N) '' 𝒩) := by
  rw [isTopologicalNetwork_iff]
  intro U hUo x hxU
  obtain ⟨V, hVo, rfl⟩ := hf.isOpen_iff.mp hUo
  obtain ⟨N, hN, hfxN, hNV⟩ := h𝒩.exists_mem_subset hVo hxU
  exact ⟨f ⁻¹' N, ⟨N, hN, rfl⟩, hfxN, preimage_mono hNV⟩

/-- Network weight is monotone along topological inducing maps between spaces in the same universe:
if $f : X \to Y$ is inducing, then $nw(X) \le nw(Y)$. -/
theorem networkWeight_le_of_isInducing {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsInducing f) : networkWeight X ≤ networkWeight Y := by
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isTopologicalNetwork_card_le Y
  exact (networkWeight_le_of_isTopologicalNetwork (h𝒩.preimage_isInducing hf)).trans
    (Cardinal.mk_image_le.trans hcard)

/-- Direct image along a continuous surjective map sends a topological network on the domain to a
topological network on the codomain. -/
theorem IsTopologicalNetwork.image_of_continuous_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {𝒩 : Set (Set X)} (h𝒩 : IsTopologicalNetwork 𝒩)
    {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) :
    IsTopologicalNetwork ((fun N : Set X ↦ f '' N) '' 𝒩) := by
  rw [isTopologicalNetwork_iff]
  intro V hVo y hyV
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨N, hN, hxN, hNV⟩ := h𝒩.exists_mem_subset (hVo.preimage hf) hyV
  exact ⟨f '' N, ⟨N, hN, rfl⟩, mem_image_of_mem f hxN, image_subset_iff.mpr hNV⟩

/-- Network weight does not increase under continuous surjections between spaces in the same
universe: if $f : X \to Y$ is continuous and surjective, then $nw(Y) \le nw(X)$. -/
theorem networkWeight_le_of_continuous_surjective {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) :
    networkWeight Y ≤ networkWeight X := by
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isTopologicalNetwork_card_le X
  exact (networkWeight_le_of_isTopologicalNetwork
    (h𝒩.image_of_continuous_surjective hf hsurj)).trans (Cardinal.mk_image_le.trans hcard)

/-- Every second-countable topological space admits a countable topological network. -/
theorem exists_countable_isTopologicalNetwork_of_secondCountableTopology (X : Type u)
    [TopologicalSpace X] [SecondCountableTopology X] :
    ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩 := by
  obtain ⟨ℬ, hℬcnt, -, hℬ⟩ := exists_countable_basis X
  exact ⟨ℬ, hℬcnt, hℬ.isTopologicalNetwork⟩

/-- Any continuous surjective image of a space admitting a countable topological network also
admits a countable topological network. -/
theorem exists_countable_isTopologicalNetwork_of_continuous_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {𝒩 : Set (Set X)} (h𝒩cnt : 𝒩.Countable)
    (h𝒩 : IsTopologicalNetwork 𝒩) {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) :
    ∃ ℳ : Set (Set Y), ℳ.Countable ∧ IsTopologicalNetwork ℳ :=
  ⟨(fun N : Set X ↦ f '' N) '' 𝒩, h𝒩cnt.image _, h𝒩.image_of_continuous_surjective hf hsurj⟩

/-- Any continuous surjective image of a second-countable topological space admits a countable
topological network (even when the image itself fails to be first-countable). -/
theorem exists_countable_isTopologicalNetwork_of_secondCountable_continuous_surjective
    {X : Type u} {Y : Type v} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) :
    ∃ ℳ : Set (Set Y), ℳ.Countable ∧ IsTopologicalNetwork ℳ := by
  obtain ⟨𝒩, h𝒩cnt, h𝒩⟩ := exists_countable_isTopologicalNetwork_of_secondCountableTopology X
  exact exists_countable_isTopologicalNetwork_of_continuous_surjective h𝒩cnt h𝒩 hf hsurj

/-- Every subspace (and in particular every closed subspace) of a space admitting a countable
topological network inherits a countable topological network in the subspace topology. -/
theorem exists_countable_isTopologicalNetwork_subtype {X : Type u} [TopologicalSpace X]
    {𝒩 : Set (Set X)} (h𝒩cnt : 𝒩.Countable) (h𝒩 : IsTopologicalNetwork 𝒩) (S : Set X) :
    ∃ ℳ : Set (Set S), ℳ.Countable ∧ IsTopologicalNetwork ℳ :=
  ⟨(fun N : Set X ↦ Subtype.val ⁻¹' N) '' 𝒩, h𝒩cnt.image _,
    isTopologicalNetwork_preimage_subtype h𝒩 S⟩

/-- If $X = \bigcup_{i \in \iota} S_i$ and each subspace $S_i$ admits a topological network
$\mathcal{N}_i$, then pushing forward and taking the union over $i$ yields a topological network on
$X$. -/
theorem IsTopologicalNetwork.of_iUnion_subtype {X : Type u} [TopologicalSpace X] {ι : Type v}
    {S : ι → Set X} {𝒩 : ∀ i, Set (Set (S i))} (h𝒩 : ∀ i, IsTopologicalNetwork (𝒩 i))
    (hcov : ⋃ i, S i = univ) :
    IsTopologicalNetwork (⋃ i : ι, (fun N : Set (S i) ↦ (Subtype.val '' N : Set X)) '' 𝒩 i) := by
  rw [isTopologicalNetwork_iff]
  intro U hUo x hxU
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  obtain ⟨N, hN, hxN, hNU⟩ := (h𝒩 i).exists_mem_subset
    (hUo.preimage continuous_subtypeVal) (show (⟨x, hxi⟩ : S i) ∈ _ from hxU)
  exact ⟨Subtype.val '' N, mem_iUnion.mpr ⟨i, ⟨N, hN, rfl⟩⟩, ⟨⟨x, hxi⟩, hxN, rfl⟩,
    image_subset_iff.mpr hNU⟩

/-- If $X$ is covered by a countable indexed family $(S_i)_{i \in \iota}$ of subspaces each
admitting a countable topological network, then $X$ admits a countable topological network. -/
theorem exists_countable_isTopologicalNetwork_of_countable_iUnion {X : Type u} [TopologicalSpace X]
    {ι : Type v} [Countable ι] {S : ι → Set X}
    (hS : ∀ i, ∃ 𝒩 : Set (Set (S i)), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩)
    (hcov : ⋃ i, S i = univ) :
    ∃ ℳ : Set (Set X), ℳ.Countable ∧ IsTopologicalNetwork ℳ := by
  choose 𝒩 h𝒩cnt h𝒩 using hS
  exact ⟨⋃ i : ι, (fun N : Set (S i) ↦ (Subtype.val '' N : Set X)) '' 𝒩 i,
    countable_iUnion fun i ↦ (h𝒩cnt i).image _, IsTopologicalNetwork.of_iUnion_subtype h𝒩 hcov⟩

/-- If $X$ is covered by a finite indexed family $(S_i)_{i \in \iota}$ of subspaces each admitting
a countable topological network, then $X$ admits a countable topological network. -/
theorem exists_countable_isTopologicalNetwork_of_finite_iUnion {X : Type u} [TopologicalSpace X]
    {ι : Type v} [Finite ι] {S : ι → Set X}
    (hS : ∀ i, ∃ 𝒩 : Set (Set (S i)), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩)
    (hcov : ⋃ i, S i = univ) :
    ∃ ℳ : Set (Set X), ℳ.Countable ∧ IsTopologicalNetwork ℳ :=
  exists_countable_isTopologicalNetwork_of_countable_iUnion hS hcov

/-- If $Y$ is covered by the ranges of countably many continuous maps $f_i : X_i \to Y$ whose
domains $X_i$ each admit a countable topological network, then $Y$ admits a countable topological
network. -/
theorem exists_countable_isTopologicalNetwork_of_countable_cover_continuous {Y : Type u}
    [TopologicalSpace Y] {ι : Type v} [Countable ι] {X : ι → Type w}
    [∀ i, TopologicalSpace (X i)] {f : ∀ i, X i → Y} (hf : ∀ i, Continuous (f i))
    (hX : ∀ i, ∃ 𝒩 : Set (Set (X i)), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩)
    (hcov : ⋃ i, range (f i) = univ) :
    ∃ ℳ : Set (Set Y), ℳ.Countable ∧ IsTopologicalNetwork ℳ := by
  refine exists_countable_isTopologicalNetwork_of_countable_iUnion
    (S := fun i ↦ range (f i)) (fun i ↦ ?_) hcov
  obtain ⟨𝒩, h𝒩cnt, h𝒩⟩ := hX i
  exact exists_countable_isTopologicalNetwork_of_continuous_surjective h𝒩cnt h𝒩
    (hf i).rangeFactorization fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩

/-- If $Y$ is covered by the ranges of finitely many continuous maps $f_i : X_i \to Y$ whose
domains $X_i$ each admit a countable topological network, then $Y$ admits a countable topological
network. -/
theorem exists_countable_isTopologicalNetwork_of_finite_cover_continuous {Y : Type u}
    [TopologicalSpace Y] {ι : Type v} [Finite ι] {X : ι → Type w}
    [∀ i, TopologicalSpace (X i)] {f : ∀ i, X i → Y} (hf : ∀ i, Continuous (f i))
    (hX : ∀ i, ∃ 𝒩 : Set (Set (X i)), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩)
    (hcov : ⋃ i, range (f i) = univ) :
    ∃ ℳ : Set (Set Y), ℳ.Countable ∧ IsTopologicalNetwork ℳ :=
  exists_countable_isTopologicalNetwork_of_countable_cover_continuous hf hX hcov

/-- Cartesian products of members of topological networks on $X$ and $Y$ form a topological network
on $X \times Y$. -/
theorem IsTopologicalNetwork.prod {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {𝒩X : Set (Set X)} {𝒩Y : Set (Set Y)} (hX : IsTopologicalNetwork 𝒩X)
    (hY : IsTopologicalNetwork 𝒩Y) :
    IsTopologicalNetwork (image2 (· ×ˢ ·) 𝒩X 𝒩Y) := by
  rw [isTopologicalNetwork_iff]
  intro W hWo ⟨x, y⟩ hxyW
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUVW⟩ := isOpen_prod_iff.mp hWo x y hxyW
  obtain ⟨NX, hNX, hxNX, hNXU⟩ := hX.exists_mem_subset hUo hxU
  obtain ⟨NY, hNY, hyNY, hNYV⟩ := hY.exists_mem_subset hVo hyV
  exact ⟨NX ×ˢ NY, mem_image2_of_mem hNX hNY, ⟨hxNX, hyNY⟩, (Set.prod_mono hNXU hNYV).trans hUVW⟩

/-- Binary Cartesian products of spaces admitting countable topological networks admit countable
topological networks. -/
theorem exists_countable_isTopologicalNetwork_prod {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {𝒩X : Set (Set X)} {𝒩Y : Set (Set Y)}
    (hXcnt : 𝒩X.Countable) (hX : IsTopologicalNetwork 𝒩X) (hYcnt : 𝒩Y.Countable)
    (hY : IsTopologicalNetwork 𝒩Y) :
    ∃ ℳ : Set (Set (X × Y)), ℳ.Countable ∧ IsTopologicalNetwork ℳ :=
  ⟨image2 (· ×ˢ ·) 𝒩X 𝒩Y, hXcnt.image2 hYcnt _, hX.prod hY⟩

/-- Countable Cartesian products of spaces admitting countable topological networks admit countable
topological networks. -/
theorem exists_countable_isTopologicalNetwork_pi {ι : Type v} [Countable ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, ∃ 𝒩 : Set (Set (X i)), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩) :
    ∃ ℳ : Set (Set (∀ i, X i)), ℳ.Countable ∧ IsTopologicalNetwork ℳ := by
  choose 𝒩 h𝒩cnt h𝒩 using hX
  let 𝒮 : Set (Set (∀ i, X i)) :=
    ⋃ i : ι, (fun N : Set (X i) ↦ (fun x : ∀ j, X j ↦ x i) ⁻¹' N) '' 𝒩 i
  have h𝒮cnt : 𝒮.Countable := countable_iUnion fun i ↦ (h𝒩cnt i).image _
  have : Countable 𝒮 := h𝒮cnt.to_subtype
  let ℳ : Set (Set (∀ i, X i)) :=
    range fun T : Finset 𝒮 ↦ ⋂ S ∈ T, (S : Set (∀ i, X i))
  refine ⟨ℳ, countable_range _, isTopologicalNetwork_iff.mpr fun W hWo x hxW ↦ ?_⟩
  obtain ⟨F, U, hU, hUW⟩ := isOpen_pi_iff.mp hWo x hxW
  choose M hM hxM hMU using fun i : F ↦ (h𝒩 i.val).exists_mem_subset (hU i.val i.property).1
      (hU i.val i.property).2
  let cyl : F → 𝒮 := fun i ↦
    ⟨(fun z : ∀ j, X j ↦ z i.val) ⁻¹' M i, mem_iUnion.mpr ⟨i.val, ⟨M i, hM i, rfl⟩⟩⟩
  classical
  let T : Finset 𝒮 := Finset.univ.image cyl
  refine ⟨⋂ S ∈ T, (S : Set (∀ i, X i)), ⟨T, rfl⟩, ?_, fun z hz ↦ hUW fun i hi ↦ ?_⟩
  · refine mem_iInter₂.mpr fun S hST ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hST
    exact hxM i
  · let iF : F := ⟨i, hi⟩
    exact hMU iF (mem_iInter₂.mp hz (cyl iF)
      (Finset.mem_image_of_mem cyl (Finset.mem_univ iF)))

end NetworkPermanence

end TopologicalSpace

/-! ### 3. Sequential compactness, countable networks, and metrizability -/

section SeqCompactAndLindelof

/-- Every sequentially compact Lindelöf subset of an arbitrary topological space (with no separation
hypotheses) is compact. -/
theorem isCompact_of_isSeqCompact_of_isLindelof {X : Type u} [TopologicalSpace X] {s : Set X}
    (hs : IsSeqCompact s) (hl : IsLindelof s) : IsCompact s :=
  hl.isCompact hs.isCountablyCompact

/-- Every sequentially compact Lindelöf topological space (with no separation hypotheses) is
compact. -/
theorem compactSpace_of_seqCompactSpace_of_lindelofSpace (X : Type u) [TopologicalSpace X]
    [SeqCompactSpace X] [LindelofSpace X] : CompactSpace X :=
  LindelofSpace.compactSpace

end SeqCompactAndLindelof

namespace TopologicalSpace

section MetrizationOfCompacta

/-- Every sequentially compact Lindelöf $\Sigma$-space (with no separation hypotheses) is
compact. -/
theorem IsLindelofSigma.compactSpace_of_seqCompactSpace {X : Type u} [TopologicalSpace X]
    [SeqCompactSpace X] (hX : IsLindelofSigma X) : CompactSpace X := by
  have : LindelofSpace X := hX.lindelofSpace
  exact compactSpace_of_seqCompactSpace_of_lindelofSpace X

/-- Every sequentially compact topological space admitting a countable topological network (with no
separation hypotheses) is compact. -/
theorem compactSpace_of_seqCompactSpace_of_isTopologicalNetwork {X : Type u} [TopologicalSpace X]
    [SeqCompactSpace X] {𝒩 : Set (Set X)} (h𝒩 : IsTopologicalNetwork 𝒩) (hcnt : 𝒩.Countable) :
    CompactSpace X :=
  (IsLindelofSigma.of_isTopologicalNetwork h𝒩 hcnt).compactSpace_of_seqCompactSpace

/-- Every sequentially compact topological space of countable network weight
($nw(X) \le \aleph_0$, with no separation hypotheses) is compact. -/
theorem compactSpace_of_seqCompactSpace_of_networkWeight_le_aleph0 {X : Type u}
    [TopologicalSpace X] [SeqCompactSpace X] (h : networkWeight X ≤ Cardinal.aleph0) :
    CompactSpace X :=
  (IsLindelofSigma.of_networkWeight_le_aleph0 h).compactSpace_of_seqCompactSpace

/-- A topological space is second-countable if and only if its topological weight satisfies
$w(X) \le \aleph_0$. -/
theorem secondCountableTopology_iff_topologicalWeight_le_aleph0 {X : Type u}
    [TopologicalSpace X] :
    SecondCountableTopology X ↔ topologicalWeight X ≤ Cardinal.aleph0 := by
  refine ⟨fun _ ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨ℬ, hℬcnt, -, hℬ⟩ := exists_countable_basis X
    exact (topologicalWeight_le_card_of_isTopologicalBasis hℬ).trans
      (Cardinal.mk_le_aleph0_iff.mpr hℬcnt)
  · obtain ⟨ℬ, hℬ, hcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
    exact ⟨⟨ℬ, Cardinal.le_aleph0_iff_set_countable.mp (hcard.trans_le hw),
      hℬ.eq_generateFrom⟩⟩

/-- Every compact Hausdorff space of countable network weight ($nw(X) \le \aleph_0$) is
second-countable. -/
theorem secondCountableTopology_of_compactSpace_t2Space_of_networkWeight_le_aleph0
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (h : networkWeight X ≤ Cardinal.aleph0) :
    SecondCountableTopology X :=
  secondCountableTopology_iff_topologicalWeight_le_aleph0.mpr <|
    (topologicalWeight_le_max_aleph0_networkWeight X).trans (max_le le_rfl h)

/-- Arhangel'skiĭ--Šneider network theorem: every compact Hausdorff space admitting a countable
topological network is second-countable. -/
theorem secondCountableTopology_of_compactSpace_t2Space_of_isTopologicalNetwork
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {𝒩 : Set (Set X)}
    (h𝒩 : IsTopologicalNetwork 𝒩) (hcnt : 𝒩.Countable) :
    SecondCountableTopology X :=
  secondCountableTopology_of_compactSpace_t2Space_of_networkWeight_le_aleph0
    (networkWeight_le_aleph0_iff.mpr ⟨𝒩, hcnt, h𝒩⟩)

/-- Every compact Hausdorff space of countable network weight ($nw(X) \le \aleph_0$) is
metrizable. -/
theorem metrizableSpace_of_compactSpace_t2Space_of_networkWeight_le_aleph0
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (h : networkWeight X ≤ Cardinal.aleph0) :
    MetrizableSpace X := by
  have : SecondCountableTopology X :=
    secondCountableTopology_of_compactSpace_t2Space_of_networkWeight_le_aleph0 h
  exact metrizableSpace_of_t3_secondCountable X

/-- Every compact Hausdorff space admitting a countable topological network is metrizable. -/
theorem metrizableSpace_of_compactSpace_t2Space_of_isTopologicalNetwork
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {𝒩 : Set (Set X)}
    (h𝒩 : IsTopologicalNetwork 𝒩) (hcnt : 𝒩.Countable) :
    MetrizableSpace X :=
  metrizableSpace_of_compactSpace_t2Space_of_networkWeight_le_aleph0
    (networkWeight_le_aleph0_iff.mpr ⟨𝒩, hcnt, h𝒩⟩)

/-- Every sequentially compact Hausdorff space admitting a countable topological network is
simultaneously compact, second-countable, and metrizable. -/
theorem compactSpace_secondCountableTopology_metrizableSpace_of_seqCompactSpace_isTopologicalNetwork
    {X : Type u} [TopologicalSpace X] [T2Space X] [SeqCompactSpace X] {𝒩 : Set (Set X)}
    (h𝒩 : IsTopologicalNetwork 𝒩) (hcnt : 𝒩.Countable) :
    CompactSpace X ∧ SecondCountableTopology X ∧ MetrizableSpace X := by
  have hcomp : CompactSpace X :=
    compactSpace_of_seqCompactSpace_of_isTopologicalNetwork h𝒩 hcnt
  exact ⟨hcomp, secondCountableTopology_of_compactSpace_t2Space_of_isTopologicalNetwork h𝒩 hcnt,
    metrizableSpace_of_compactSpace_t2Space_of_isTopologicalNetwork h𝒩 hcnt⟩

/-- Four-way equivalence for a Hausdorff topological space $X$:
1. $X$ is compact and metrizable;
2. $X$ is compact and second-countable;
3. $X$ is compact and admits a countable topological network;
4. $X$ is sequentially compact and admits a countable topological network. -/
theorem compactSpace_tfae_of_t2Space (X : Type u) [TopologicalSpace X] [T2Space X] :
    [CompactSpace X ∧ MetrizableSpace X,
      CompactSpace X ∧ SecondCountableTopology X,
      CompactSpace X ∧ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩,
      SeqCompactSpace X ∧ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩].TFAE := by
  tfae_have 1 → 2 := fun ⟨hc, hm⟩ ↦ ⟨hc, inferInstance⟩
  tfae_have 2 → 3 := fun ⟨hc, hsc⟩ ↦
    ⟨hc, exists_countable_isTopologicalNetwork_of_secondCountableTopology X⟩
  tfae_have 3 → 4 := fun ⟨hc, 𝒩, hcnt, h𝒩⟩ ↦ by
    have : SecondCountableTopology X :=
      secondCountableTopology_of_compactSpace_t2Space_of_isTopologicalNetwork h𝒩 hcnt
    exact ⟨inferInstance, 𝒩, hcnt, h𝒩⟩
  tfae_have 4 → 1 := fun ⟨hsc, 𝒩, hcnt, h𝒩⟩ ↦ by
    obtain ⟨hc, -, hm⟩ :=
      compactSpace_secondCountableTopology_metrizableSpace_of_seqCompactSpace_isTopologicalNetwork
        h𝒩 hcnt
    exact ⟨hc, hm⟩
  tfae_finish

end MetrizationOfCompacta

/-! ### 4. Domain-authentic positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: the compact Hausdorff unit interval $[0, 1] \subseteq \mathbb{R}$ is
nontrivial, compact, Hausdorff, second-countable, and metrizable, and admits a countable
topological network. -/
theorem exists_countable_isTopologicalNetwork_Icc_zero_one :
    Nontrivial (Icc (0 : ℝ) 1) ∧ CompactSpace (Icc (0 : ℝ) 1) ∧ T2Space (Icc (0 : ℝ) 1) ∧
      SecondCountableTopology (Icc (0 : ℝ) 1) ∧ MetrizableSpace (Icc (0 : ℝ) 1) ∧
      ∃ 𝒩 : Set (Set (Icc (0 : ℝ) 1)), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩 :=
  ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
    inferInstance, inferInstance, inferInstance, inferInstance,
    exists_countable_isTopologicalNetwork_of_secondCountableTopology (Icc (0 : ℝ) 1)⟩

/-- The two-point indiscrete space `WithTopology Bool ⊤` is second-countable (and hence
first-countable). -/
theorem firstCountableTopology_indiscreteBool :
    FirstCountableTopology (WithTopology Bool ⊤) := by
  have hB : IsTopologicalBasis ({univ} : Set (Set (WithTopology Bool ⊤))) := by
    refine isTopologicalBasis_of_isOpen_of_nhds
      (fun U hU ↦ (mem_singleton_iff.mp hU) ▸ isOpen_univ) fun x U hxU hUo ↦ ?_
    rcases (IndiscreteTopology.isOpen_iff U).mp hUo with rfl | rfl
    · exact False.elim hxU
    · exact ⟨univ, mem_singleton univ, mem_univ x, Subset.rfl⟩
  have : SecondCountableTopology (WithTopology Bool ⊤) :=
    ⟨⟨{univ}, countable_singleton univ, hB.eq_generateFrom⟩⟩
  exact inferInstance

/-- The two-point indiscrete space `WithTopology Bool ⊤` admits the countable singleton topological
network $\{\mathrm{univ}\}$. -/
theorem exists_countable_isTopologicalNetwork_indiscreteBool :
    ∃ 𝒩 : Set (Set (WithTopology Bool ⊤)), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩 := by
  refine ⟨{univ}, countable_singleton univ, isTopologicalNetwork_iff.mpr fun U hUo x hxU ↦ ?_⟩
  rcases (IndiscreteTopology.isOpen_iff U).mp hUo with rfl | rfl
  · exact False.elim hxU
  · exact ⟨univ, mem_singleton univ, mem_univ x, Subset.rfl⟩

/-- The two-point indiscrete space `WithTopology Bool ⊤` is not Hausdorff (`T2Space`). -/
theorem not_t2Space_indiscreteBool : ¬ T2Space (WithTopology Bool ⊤) := by
  intro h
  let b₀ : WithTopology Bool ⊤ := WithTopology.toTopology (⊤ : TopologicalSpace Bool) false
  let b₁ : WithTopology Bool ⊤ := WithTopology.toTopology (⊤ : TopologicalSpace Bool) true
  have hne : b₀ ≠ b₁ := fun heq ↦
    Bool.false_ne_true (congrArg (WithTopology.ofTopology (t := ⊤)) heq)
  obtain ⟨U, V, hUo, hVo, hb₀U, hb₁V, hdisj⟩ := t2_separation hne
  rcases (IndiscreteTopology.isOpen_iff U).mp hUo with rfl | rfl
  · exact hb₀U
  · rcases (IndiscreteTopology.isOpen_iff V).mp hVo with rfl | rfl
    · exact hb₁V
    · exact Set.disjoint_left.mp hdisj (mem_univ b₀) (mem_univ b₀)

/-- Sharpness witness for `t2Space_of_firstCountableTopology_of_unique_seq_limits`: on the
first-countable non-Hausdorff space `WithTopology Bool ⊤`, sequential limits are not unique. -/
theorem not_unique_seq_limits_indiscreteBool :
    ¬ ∀ ⦃u : ℕ → WithTopology Bool ⊤⦄ ⦃x y : WithTopology Bool ⊤⦄,
        Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) → x = y := by
  have : FirstCountableTopology (WithTopology Bool ⊤) := firstCountableTopology_indiscreteBool
  exact fun h ↦
    not_t2Space_indiscreteBool (t2Space_of_firstCountableTopology_of_unique_seq_limits h)

/-- The two-point indiscrete space `WithTopology Bool ⊤` is compact and admits a countable
topological network, yet is not metrizable. -/
theorem not_metrizableSpace_indiscreteBool : ¬ MetrizableSpace (WithTopology Bool ⊤) :=
  fun h ↦ not_t2Space_indiscreteBool (have := h; inferInstance)

/-- The Euclidean real line $\mathbb{R}$ is Lindelöf and Hausdorff, yet not sequentially compact. -/
theorem not_seqCompactSpace_real : ¬ SeqCompactSpace ℝ :=
  fun h ↦ not_compactSpace_iff.mpr inferInstance
    (have := h; compactSpace_of_seqCompactSpace_of_lindelofSpace ℝ)

/-- Sharpness witness 1: there exists a nontrivial first-countable topological space failing
Hausdorffness and unique sequential limits (`WithTopology Bool ⊤`). -/
theorem exists_nontrivial_firstCountable_not_unique_seq_limits :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @FirstCountableTopology X t ∧ ¬ @T2Space X t ∧
        ¬ ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄,
            Tendsto u atTop (@nhds X t x) → Tendsto u atTop (@nhds X t y) → x = y :=
  ⟨WithTopology Bool ⊤, inferInstance,
    ⟨WithTopology.toTopology ⊤ false, WithTopology.toTopology ⊤ true, fun h ↦
      Bool.false_ne_true (congrArg (WithTopology.ofTopology (t := ⊤)) h)⟩,
    firstCountableTopology_indiscreteBool,
    not_t2Space_indiscreteBool,
    not_unique_seq_limits_indiscreteBool⟩

/-- Sharpness witness 2: there exists a nontrivial sequentially compact Hausdorff space
(`FirstUncountableOrdinal`) that fails `LindelofSpace`, admits no countable topological network, and
is not compact. -/
theorem exists_nontrivial_seqCompact_t2_not_lindelof_not_compact :
    ∃ (X : Type 1) (t : TopologicalSpace X),
      Nontrivial X ∧ @SeqCompactSpace X t ∧ @T2Space X t ∧ ¬ @LindelofSpace X t ∧
        (¬ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ @IsTopologicalNetwork X t 𝒩) ∧
        ¬ @CompactSpace X t :=
  ⟨FirstUncountableOrdinal, inferInstance, inferInstance,
    seqCompactSpace_firstUncountableOrdinal,
    t2Space_firstUncountableOrdinal,
    not_lindelofSpace_firstUncountableOrdinal,
    fun h ↦ not_isLindelofSigma_firstUncountableOrdinal
      (IsLindelofSigma.of_isTopologicalNetwork h.choose_spec.2 h.choose_spec.1),
    not_compactSpace_firstUncountableOrdinal⟩

/-- Sharpness witness 3: there exists a nontrivial compact topological space admitting a countable
topological network (`WithTopology Bool ⊤`) that lacks `T2Space` and is not metrizable. -/
theorem exists_nontrivial_compact_countable_network_not_metrizable :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @CompactSpace X t ∧
        (∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ @IsTopologicalNetwork X t 𝒩) ∧
        ¬ @T2Space X t ∧ ¬ @MetrizableSpace X t :=
  ⟨WithTopology Bool ⊤, inferInstance,
    ⟨WithTopology.toTopology ⊤ false, WithTopology.toTopology ⊤ true, fun h ↦
      Bool.false_ne_true (congrArg (WithTopology.ofTopology (t := ⊤)) h)⟩,
    inferInstance,
    exists_countable_isTopologicalNetwork_indiscreteBool,
    not_t2Space_indiscreteBool,
    not_metrizableSpace_indiscreteBool⟩

/-- Sharpness witness 4: there exists a nontrivial Lindelöf Hausdorff space admitting a countable
topological network ($\mathbb{R}$) that lacks `SeqCompactSpace` and is not compact. -/
theorem exists_nontrivial_lindelof_t2_not_seqCompact_not_compact :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @LindelofSpace X t ∧ @T2Space X t ∧
        (∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ @IsTopologicalNetwork X t 𝒩) ∧
        ¬ @SeqCompactSpace X t ∧ ¬ @CompactSpace X t :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    exists_countable_isTopologicalNetwork_of_secondCountableTopology ℝ,
    not_seqCompactSpace_real,
    not_compactSpace_iff.mpr inferInstance⟩

end Witnesses

end TopologicalSpace

module

public import PaperLib.Topology.Cardinal.CompactSneider
public import PaperLib.Topology.Compactness.Metacompact

import Mathlib.Topology.UrysohnsLemma

/-!
# Bing's Metrization Theorem, Strong Developments, and Chaber--Šneider Compactness

This module develops discrete and $\sigma$-discrete collections of sets in topological spaces
(`TopologicalSpace.IsDiscreteCollection`, `TopologicalSpace.IsSigmaDiscreteCollection`),
Bing's metrization theorem via Urysohn's lemma and continuous series of pseudometrics,
strong developments (`TopologicalSpace.IsStrongDevelopment`) and the Morita--Arhangel'skii
metrization theorem, and Chaber--Šneider compactness and metrizability of countably compact spaces
with a regular $G_\delta$-diagonal, together with positive witnesses on $\mathbb{R}$ and
counterexamples on `TopologicalSpace.FirstUncountableOrdinal` and
`TopologicalSpace.CocountableSetNat`.

## Main declarations

- `TopologicalSpace.IsDiscreteCollection`, `TopologicalSpace.isDiscreteCollection_def`,
  `TopologicalSpace.isDiscreteCollection_iff`, `TopologicalSpace.IsSigmaDiscreteCollection`,
  `TopologicalSpace.isSigmaDiscreteCollection_def`,
  `TopologicalSpace.isSigmaDiscreteCollection_iff`: discrete and $\sigma$-discrete collections,
  closure properties, locally finite closures, and `Homeomorph` transfer.
- `TopologicalSpace.normalSpace_of_regularSpace_isSigmaDiscrete_basis`,
  `TopologicalSpace.normalSpace_of_t3Space_isSigmaDiscrete_basis`,
  `TopologicalSpace.pseudoMetrizableSpace_of_normalSpace_isSigmaDiscrete_basis`,
  `TopologicalSpace.pseudoMetrizableSpace_of_regularSpace_isSigmaDiscrete_basis`,
  `TopologicalSpace.metrizableSpace_of_t3Space_isSigmaDiscrete_basis`: normality and Bing's
  metrization theorem.
- `TopologicalSpace.IsStrongDevelopment`, `TopologicalSpace.isStrongDevelopment_def`,
  `TopologicalSpace.isStrongDevelopment_iff`,
  `TopologicalSpace.t3Space_of_t0Space_isStrongDevelopment`,
  `TopologicalSpace.exists_isSigmaDiscreteCollection_isTopologicalBasis_of_isStrongDevelopment`,
  `TopologicalSpace.metrizableSpace_of_isStrongDevelopment`: strong developments and the
  Morita--Arhangel'skii metrization theorem.
- `TopologicalSpace.compactSpace_of_countablyCompactSpace_of_hasRegularGDeltaDiagonal`,
  `TopologicalSpace.metrizableSpace_of_countablyCompactSpace_of_hasRegularGDeltaDiagonal`:
  Chaber--Šneider compactness and metrization for regular $G_\delta$-diagonals.
- `TopologicalSpace.isStrongDevelopment_real`,
  `TopologicalSpace.exists_isSigmaDiscreteCollection_isTopologicalBasis_real`,
  `TopologicalSpace.not_isDiscreteCollection_open_nonempty_real`,
  `TopologicalSpace.not_isStrongDevelopment_const_univ_real`,
  `TopologicalSpace.not_hasRegularGDeltaDiagonal_firstUncountableOrdinal`,
  `TopologicalSpace.not_isSigmaDiscreteCollection_open_nonempty_cocountableSetNat`,
  `TopologicalSpace.not_exists_isSigmaDiscreteCollection_isTopologicalBasis_cocountableSetNat`,
  `TopologicalSpace.not_exists_isStrongDevelopment_cocountableSetNat`: positive and negative
  witnesses.

## References

* Meng Bao, Xiaoyuan Zhang, Xiaoquan Xu, *Topological gyrogroups with Frechet-Urysohn property
  and omega^{omega}-base*, arXiv:2104.11875 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

section DiscreteCollections

open Filter Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A collection $\mathcal{B}$ of subsets of a topological space $X$ is *discrete* if every point
$x \in X$ has a neighborhood $U \in \mathcal{N}(x)$ intersecting at most one member of
$\mathcal{B}$. -/
def IsDiscreteCollection (ℬ : Set (Set X)) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, {B ∈ ℬ | (U ∩ B).Nonempty}.Subsingleton

/-- Definitional unfolding of `TopologicalSpace.IsDiscreteCollection`. -/
lemma isDiscreteCollection_def (ℬ : Set (Set X)) :
    IsDiscreteCollection ℬ =
      (∀ x : X, ∃ U ∈ 𝓝 x, {B ∈ ℬ | (U ∩ B).Nonempty}.Subsingleton) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsDiscreteCollection`. -/
@[simp, grind =]
lemma isDiscreteCollection_iff {ℬ : Set (Set X)} :
    IsDiscreteCollection ℬ ↔
      ∀ x : X, ∃ U ∈ 𝓝 x, {B ∈ ℬ | (U ∩ B).Nonempty}.Subsingleton :=
  Iff.rfl

/-- A collection $\mathcal{B}$ of subsets of a topological space $X$ is *$\sigma$-discrete* if it
can be written as a countable union $\mathcal{B} = \bigcup_{n \in \mathbb{N}} \mathcal{F}(n)$
of discrete collections $\mathcal{F}(n)$. -/
def IsSigmaDiscreteCollection (ℬ : Set (Set X)) : Prop :=
  ∃ ℱ : ℕ → Set (Set X), ℬ = (⋃ n : ℕ, ℱ n) ∧ ∀ n : ℕ, IsDiscreteCollection (ℱ n)

/-- Definitional unfolding of `TopologicalSpace.IsSigmaDiscreteCollection`. -/
lemma isSigmaDiscreteCollection_def (ℬ : Set (Set X)) :
    IsSigmaDiscreteCollection ℬ =
      (∃ ℱ : ℕ → Set (Set X), ℬ = (⋃ n : ℕ, ℱ n) ∧ ∀ n : ℕ, IsDiscreteCollection (ℱ n)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsSigmaDiscreteCollection`. -/
@[simp, grind =]
lemma isSigmaDiscreteCollection_iff {ℬ : Set (Set X)} :
    IsSigmaDiscreteCollection ℬ ↔
      ∃ ℱ : ℕ → Set (Set X), ℬ = (⋃ n : ℕ, ℱ n) ∧ ∀ n : ℕ, IsDiscreteCollection (ℱ n) :=
  Iff.rfl

/-- The empty collection of subsets of $X$ is discrete. -/
lemma isDiscreteCollection_empty : IsDiscreteCollection (∅ : Set (Set X)) :=
  fun _ ↦ ⟨univ, univ_mem, by simp⟩

/-- Every singleton collection $\{B\}$ in $X$ is discrete. -/
lemma isDiscreteCollection_singleton (B : Set X) : IsDiscreteCollection ({B} : Set (Set X)) :=
  fun _ ↦ ⟨univ, univ_mem, fun _ h₁ _ h₂ ↦ h₁.1.trans h₂.1.symm⟩

/-- Every subcollection of a discrete collection is discrete. -/
lemma IsDiscreteCollection.mono {ℬ₁ ℬ₂ : Set (Set X)} (h : IsDiscreteCollection ℬ₂)
    (hsub : ℬ₁ ⊆ ℬ₂) : IsDiscreteCollection ℬ₁ := fun x ↦
  let ⟨U, hxU, hsubU⟩ := h x; ⟨U, hxU, hsubU.anti fun _ hB ↦ ⟨hsub hB.1, hB.2⟩⟩

/-- Every discrete collection of subsets of $X$ is pairwise disjoint. -/
lemma IsDiscreteCollection.pairwiseDisjoint {ℬ : Set (Set X)} (hℬ : IsDiscreteCollection ℬ) :
    ℬ.Pairwise Disjoint := fun _ hA _ hB hne ↦ disjoint_left.mpr fun x hxA hxB ↦ by
  obtain ⟨U, hxU, hsub⟩ := hℬ x
  exact hne (hsub ⟨hA, x, mem_of_mem_nhds hxU, hxA⟩ ⟨hB, x, mem_of_mem_nhds hxU, hxB⟩)

/-- Every discrete collection induces a locally finite indexed family on its subtype. -/
lemma IsDiscreteCollection.locallyFinite_subtype {ℬ : Set (Set X)}
    (hℬ : IsDiscreteCollection ℬ) : LocallyFinite (fun B : ↥ℬ ↦ B.val) := fun x ↦ by
  obtain ⟨U, hxU, hsub⟩ := hℬ x
  refine ⟨U, hxU, Subsingleton.finite fun B₁ hB₁ B₂ hB₂ ↦ Subtype.ext ?_⟩
  exact hsub ⟨B₁.property, hB₁.imp fun _ h ↦ ⟨h.2, h.1⟩⟩ ⟨B₂.property, hB₂.imp fun _ h ↦ ⟨h.2, h.1⟩⟩

/-- Taking closures of members of a discrete collection preserves discreteness. -/
lemma IsDiscreteCollection.closure_image {ℬ : Set (Set X)} (hℬ : IsDiscreteCollection ℬ) :
    IsDiscreteCollection (closure '' ℬ) := fun x ↦ by
  obtain ⟨U, hxU, hsub⟩ := hℬ x
  refine ⟨interior U, interior_mem_nhds.mpr hxU, ?_⟩
  rintro _ ⟨⟨B₁, hB₁, rfl⟩, y₁, hy₁U, hy₁cl⟩ _ ⟨⟨B₂, hB₂, rfl⟩, y₂, hy₂U, hy₂cl⟩
  obtain ⟨z₁, hz₁U, hz₁B⟩ := mem_closure_iff.mp hy₁cl (interior U) isOpen_interior hy₁U
  obtain ⟨z₂, hz₂U, hz₂B⟩ := mem_closure_iff.mp hy₂cl (interior U) isOpen_interior hy₂U
  rw [hsub ⟨hB₁, z₁, interior_subset hz₁U, hz₁B⟩ ⟨hB₂, z₂, interior_subset hz₂U, hz₂B⟩]

/-- For a discrete collection $\mathcal{B}$, the closure of $\bigcup \mathcal{B}$ equals the
union of the closures of the members of $\mathcal{B}$. -/
lemma IsDiscreteCollection.closure_sUnion_eq {ℬ : Set (Set X)} (hℬ : IsDiscreteCollection ℬ) :
    closure (⋃₀ ℬ) = ⋃ B ∈ ℬ, closure B := by
  rw [sUnion_eq_iUnion, hℬ.locallyFinite_subtype.closure_iUnion]; ext x; simp

/-- For a discrete collection $\mathcal{B}$, the union of the closures of its members is closed. -/
lemma IsDiscreteCollection.isClosed_biUnion_closure {ℬ : Set (Set X)}
    (hℬ : IsDiscreteCollection ℬ) : IsClosed (⋃ B ∈ ℬ, closure B) :=
  hℬ.closure_sUnion_eq ▸ isClosed_closure

/-- Replacing each member of a discrete collection by a subset preserves discreteness. -/
lemma IsDiscreteCollection.image_of_subset {ℬ : Set (Set X)} (hℬ : IsDiscreteCollection ℬ)
    {g : Set X → Set X} (hg : ∀ B ∈ ℬ, g B ⊆ B) : IsDiscreteCollection (g '' ℬ) := fun x ↦ by
  obtain ⟨U, hxU, hsub⟩ := hℬ x
  refine ⟨U, hxU, ?_⟩
  rintro _ ⟨⟨B₁, hB₁, rfl⟩, y₁, hy₁U, hy₁g⟩ _ ⟨⟨B₂, hB₂, rfl⟩, y₂, hy₂U, hy₂g⟩
  rw [hsub ⟨hB₁, y₁, hy₁U, hg B₁ hB₁ hy₁g⟩ ⟨hB₂, y₂, hy₂U, hg B₂ hB₂ hy₂g⟩]

/-- Preimage along a continuous map preserves discrete collections. -/
lemma IsDiscreteCollection.preimage {f : Y → X} (hf : Continuous f) {ℬ : Set (Set X)}
    (hℬ : IsDiscreteCollection ℬ) : IsDiscreteCollection ((Set.preimage f) '' ℬ) := fun y ↦ by
  obtain ⟨U, hyU, hsub⟩ := hℬ (f y)
  refine ⟨f ⁻¹' U, hf.continuousAt hyU, ?_⟩
  rintro _ ⟨⟨B₁, hB₁, rfl⟩, z₁, hz₁U, hz₁B⟩ _ ⟨⟨B₂, hB₂, rfl⟩, z₂, hz₂U, hz₂B⟩
  rw [hsub ⟨hB₁, f z₁, hz₁U, hz₁B⟩ ⟨hB₂, f z₂, hz₂U, hz₂B⟩]

/-- Every discrete collection is $\sigma$-discrete. -/
lemma IsDiscreteCollection.isSigmaDiscreteCollection {ℬ : Set (Set X)}
    (hℬ : IsDiscreteCollection ℬ) : IsSigmaDiscreteCollection ℬ :=
  ⟨fun _ ↦ ℬ, (iUnion_const ℬ).symm, fun _ ↦ hℬ⟩

/-- The empty collection is $\sigma$-discrete. -/
lemma isSigmaDiscreteCollection_empty : IsSigmaDiscreteCollection (∅ : Set (Set X)) :=
  isDiscreteCollection_empty.isSigmaDiscreteCollection

/-- Every singleton collection is $\sigma$-discrete. -/
lemma isSigmaDiscreteCollection_singleton (B : Set X) :
    IsSigmaDiscreteCollection ({B} : Set (Set X)) :=
  (isDiscreteCollection_singleton B).isSigmaDiscreteCollection

/-- Every subcollection of a $\sigma$-discrete collection is $\sigma$-discrete. -/
lemma IsSigmaDiscreteCollection.mono {ℬ₁ ℬ₂ : Set (Set X)}
    (h : IsSigmaDiscreteCollection ℬ₂) (hsub : ℬ₁ ⊆ ℬ₂) :
    IsSigmaDiscreteCollection ℬ₁ := by
  rcases h with ⟨ℱ, rfl, hℱ⟩
  refine ⟨fun n ↦ ℬ₁ ∩ ℱ n, ?_, fun n ↦ (hℱ n).mono inter_subset_right⟩
  rw [← inter_iUnion, inter_eq_self_of_subset_left hsub]

/-- The union of two $\sigma$-discrete collections is $\sigma$-discrete. -/
lemma IsSigmaDiscreteCollection.union {ℬ₁ ℬ₂ : Set (Set X)}
    (h₁ : IsSigmaDiscreteCollection ℬ₁) (h₂ : IsSigmaDiscreteCollection ℬ₂) :
    IsSigmaDiscreteCollection (ℬ₁ ∪ ℬ₂) := by
  rcases h₁ with ⟨ℱ₁, rfl, hℱ₁⟩
  rcases h₂ with ⟨ℱ₂, rfl, hℱ₂⟩
  let ℱ : ℕ → Set (Set X) := fun n ↦ if Even n then ℱ₁ (n / 2) else ℱ₂ (n / 2)
  refine ⟨ℱ, ?_, fun n ↦ ?_⟩
  · ext B
    simp only [mem_union, mem_iUnion]
    refine ⟨?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact ⟨2 * k, by simp [ℱ, hk]⟩
      · refine ⟨2 * k + 1, ?_⟩
        have hodd : ¬ Even (2 * k + 1) := by simp
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simpa [ℱ, hodd, hdiv] using hk
    · by_cases he : Even n
      · exact Or.inl ⟨n / 2, by simpa [ℱ, he] using hn⟩
      · exact Or.inr ⟨n / 2, by simpa [ℱ, he] using hn⟩
  · by_cases he : Even n
    · simpa [ℱ, he] using hℱ₁ (n / 2)
    · simpa [ℱ, he] using hℱ₂ (n / 2)

/-- A countable union of $\sigma$-discrete collections is $\sigma$-discrete. -/
lemma isSigmaDiscreteCollection_iUnion {ℬ : ℕ → Set (Set X)}
    (h : ∀ n : ℕ, IsSigmaDiscreteCollection (ℬ n)) :
    IsSigmaDiscreteCollection (⋃ n : ℕ, ℬ n) := by
  choose ℱ hℱ_eq hℱ_disc using h
  refine ⟨fun m ↦ ℱ (Nat.unpair m).1 (Nat.unpair m).2, ?_,
    fun m ↦ hℱ_disc (Nat.unpair m).1 (Nat.unpair m).2⟩
  ext B
  simp only [mem_iUnion]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨_, by rw [hℱ_eq]; exact mem_iUnion.mpr ⟨_, hm⟩⟩⟩
  rw [hℱ_eq n, mem_iUnion] at hn
  obtain ⟨k, hk⟩ := hn
  exact ⟨Nat.pair n k, by simpa [Nat.unpair_pair] using hk⟩

/-- Every countable collection of subsets of $X$ is $\sigma$-discrete. -/
lemma _root_.Set.Countable.isSigmaDiscreteCollection {ℬ : Set (Set X)} (hℬ : ℬ.Countable) :
    IsSigmaDiscreteCollection ℬ := by
  rcases ℬ.eq_empty_or_nonempty with rfl | hne
  · exact isSigmaDiscreteCollection_empty
  · obtain ⟨f, rfl⟩ := hℬ.exists_eq_range hne
    refine ⟨fun n ↦ {f n}, ?_, fun n ↦ isDiscreteCollection_singleton (f n)⟩
    ext B
    simp

/-- Every $\sigma$-discrete collection is a $\sigma$-disjoint family. -/
lemma IsSigmaDiscreteCollection.isSigmaDisjointFamily {ℬ : Set (Set X)}
    (hℬ : IsSigmaDiscreteCollection ℬ) : ℬ.IsSigmaDisjointFamily := by
  rcases hℬ with ⟨ℱ, rfl, hℱ⟩
  exact ⟨ℱ, rfl, fun n ↦ (hℱ n).pairwiseDisjoint⟩

/-- Preimage along a continuous map preserves $\sigma$-discrete collections. -/
lemma IsSigmaDiscreteCollection.preimage {f : Y → X} (hf : Continuous f) {ℬ : Set (Set X)}
    (hℬ : IsSigmaDiscreteCollection ℬ) :
    IsSigmaDiscreteCollection ((Set.preimage f) '' ℬ) := by
  rcases hℬ with ⟨ℱ, rfl, hℱ⟩
  exact ⟨fun n ↦ (Set.preimage f) '' (ℱ n), image_iUnion, fun n ↦ (hℱ n).preimage hf⟩

private lemma image_symm_image_eq_self (e : X ≃ₜ Y) (ℬ : Set (Set X)) :
    (Set.image e.symm) '' ((Set.image e) '' ℬ) = ℬ := by
  rw [← image_comp, (by ext s; simp : (Set.image e.symm ∘ Set.image e) = id), image_id]

/-- Direct image under a homeomorphism preserves discrete collections. -/
theorem _root_.Homeomorph.isDiscreteCollection_image (e : X ≃ₜ Y) {ℬ : Set (Set X)}
    (hℬ : IsDiscreteCollection ℬ) : IsDiscreteCollection ((Set.image e) '' ℬ) := by
  have heq : (Set.image e) '' ℬ = (Set.preimage e.symm) '' ℬ := by
    ext S; simp only [mem_image, e.image_eq_preimage_symm]
  exact heq ▸ hℬ.preimage e.symm.continuous

/-- A collection $\mathcal{B}$ in $X$ is discrete if and only if its direct image under a
homeomorphism $e : X \simeq_t Y$ is discrete in $Y$. -/
lemma _root_.Homeomorph.isDiscreteCollection_image_iff (e : X ≃ₜ Y) {ℬ : Set (Set X)} :
    IsDiscreteCollection ((Set.image e) '' ℬ) ↔ IsDiscreteCollection ℬ :=
  ⟨fun h ↦ image_symm_image_eq_self e ℬ ▸ e.symm.isDiscreteCollection_image h,
    e.isDiscreteCollection_image⟩

/-- Direct image under a homeomorphism preserves $\sigma$-discrete collections. -/
theorem _root_.Homeomorph.isSigmaDiscreteCollection_image (e : X ≃ₜ Y) {ℬ : Set (Set X)}
    (hℬ : IsSigmaDiscreteCollection ℬ) :
    IsSigmaDiscreteCollection ((Set.image e) '' ℬ) := by
  rcases hℬ with ⟨ℱ, rfl, hℱ⟩
  exact ⟨fun n ↦ (Set.image e) '' (ℱ n), image_iUnion,
    fun n ↦ e.isDiscreteCollection_image (hℱ n)⟩

/-- A collection $\mathcal{B}$ in $X$ is $\sigma$-discrete if and only if its direct image under a
homeomorphism $e : X \simeq_t Y$ is $\sigma$-discrete in $Y$. -/
lemma _root_.Homeomorph.isSigmaDiscreteCollection_image_iff (e : X ≃ₜ Y) {ℬ : Set (Set X)} :
    IsSigmaDiscreteCollection ((Set.image e) '' ℬ) ↔ IsSigmaDiscreteCollection ℬ :=
  ⟨fun h ↦ image_symm_image_eq_self e ℬ ▸ e.symm.isSigmaDiscreteCollection_image h,
    e.isSigmaDiscreteCollection_image⟩

end DiscreteCollections

section BingMetrization

open Filter Set Topology

private lemma hasSeparatingCover_of_regularSpace_isSigmaDiscrete_basis {X : Type*}
    [TopologicalSpace X] [RegularSpace X] {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (hσ : IsSigmaDiscreteCollection ℬ) {s t : Set X} (ht : IsClosed t)
    (hst : Disjoint s t) : HasSeparatingCover s t := by
  rcases hσ with ⟨ℱ, rfl, hℱ⟩
  let 𝒢 : ℕ → Set (Set X) := fun n ↦ {B ∈ ℱ n | Disjoint (closure B) t}
  let u : ℕ → Set X := fun n ↦ ⋃₀ (𝒢 n)
  refine ⟨u, fun x hx ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · have htc : tᶜ ∈ 𝓝 x := ht.compl_mem_nhds (disjoint_left.mp hst hx)
    obtain ⟨B, hB, hxB, hclB⟩ := hℬ.exists_closure_subset htc
    obtain ⟨n, hn⟩ := mem_iUnion.mp hB
    exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨B, ⟨hn, subset_compl_iff_disjoint_right.mp hclB⟩, hxB⟩⟩
  · exact isOpen_sUnion fun B hB ↦ hℬ.isOpen (mem_iUnion.mpr ⟨n, hB.1⟩)
  · have h𝒢disc : IsDiscreteCollection (𝒢 n) := (hℱ n).mono fun _ hB ↦ hB.1
    rw [h𝒢disc.closure_sUnion_eq, disjoint_iUnion₂_left]
    exact fun B hB ↦ hB.2

/-- Every regular topological space admitting a $\sigma$-discrete topological basis is normal. -/
theorem normalSpace_of_regularSpace_isSigmaDiscrete_basis {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (hσ : IsSigmaDiscreteCollection ℬ) : NormalSpace X where
  normal _ _ hs ht hst := hasSeparatingCovers_iff_separatedNhds.mp
    ⟨hasSeparatingCover_of_regularSpace_isSigmaDiscrete_basis hℬ hσ ht hst,
     hasSeparatingCover_of_regularSpace_isSigmaDiscrete_basis hℬ hσ hs hst.symm⟩

/-- Every $T_3$ topological space admitting a $\sigma$-discrete topological basis is normal. -/
theorem normalSpace_of_t3Space_isSigmaDiscrete_basis {X : Type*} [TopologicalSpace X] [T3Space X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ) (hσ : IsSigmaDiscreteCollection ℬ) :
    NormalSpace X :=
  normalSpace_of_regularSpace_isSigmaDiscrete_basis hℬ hσ

private lemma continuousAt_finset_sup' {α β : Type*} [TopologicalSpace α] {S : Finset β}
    (hS : S.Nonempty) {f : β → α → ℝ} {a : α} (hf : ∀ b ∈ S, ContinuousAt (f b) a) :
    ContinuousAt (fun x ↦ S.sup' hS fun b ↦ f b x) a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert b s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf b (Finset.mem_insert_self b ∅)
    · have hcont_b : ContinuousAt (f b) a := hf b (Finset.mem_insert_self b s)
      have hcont_s : ContinuousAt (fun x ↦ s.sup' hs fun c ↦ f c x) a :=
        ih hs fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
      rw [show (fun x ↦ (insert b s).sup' (Finset.insert_nonempty b s) fun c ↦ f c x) =
          fun x ↦ max (f b x) (s.sup' hs fun c ↦ f c x) by
        ext x; rw [Finset.sup'_insert hs]]
      exact hcont_b.max hcont_s

private lemma exists_layer_pseudometric_of_normal_discrete {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (ℱ : ℕ → Set (Set X)) (hℱ_sub : ∀ n, ℱ n ⊆ ℬ)
    (hℱ_disc : ∀ n, IsDiscreteCollection (ℱ n)) (m n : ℕ) :
    ∃ d : X → X → ℝ,
      (∀ x, d x x = 0) ∧
      (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x y, d x y ∈ Icc (0 : ℝ) 1) ∧
      Continuous (fun p : X × X ↦ d p.1 p.2) ∧
      (∀ B ∈ ℱ n, ∀ x : X,
        (∃ V ∈ ℱ m, x ∈ V ∧ closure V ⊆ B) → ∀ y ∉ B, 1 ≤ d x y) := by
  classical
  have hlayer : ∀ B : ↥(ℱ n), ∃ g : C(X, ℝ),
      EqOn g 1 (⋃ V ∈ {V ∈ ℱ m | closure V ⊆ B.val}, closure V) ∧
      EqOn g 0 B.valᶜ ∧ ∀ x, g x ∈ Icc (0 : ℝ) 1 := by
    intro B
    let 𝒮 : Set (Set X) := {V ∈ ℱ m | closure V ⊆ B.val}
    let A : Set X := ⋃ V ∈ 𝒮, closure V
    have hA_closed : IsClosed A := ((hℱ_disc m).mono (sep_subset _ _)).isClosed_biUnion_closure
    have hBc_closed : IsClosed (B.valᶜ) := (hℬ.isOpen (hℱ_sub n B.property)).isClosed_compl
    have hdisj : Disjoint (B.valᶜ) A := by
      rw [disjoint_compl_left_iff_subset, iUnion₂_subset_iff]
      exact fun V hV ↦ hV.2
    obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed hBc_closed hA_closed hdisj
    refine ⟨⟨fun x ↦ f x, f.continuous⟩, hf1, hf0, hf01⟩
  choose g hg1 hg0 hg01 using hlayer
  let d : X → X → ℝ :=
    fun x y ↦ sSup (insert (0 : ℝ) (range fun B : ↥(ℱ n) ↦ |g B x - g B y|))
  have hbnd_le : ∀ x y, ∀ r ∈ insert (0 : ℝ) (range fun B : ↥(ℱ n) ↦ |g B x - g B y|), r ≤ 1 := by
    rintro x y r (rfl | ⟨B, rfl⟩)
    · exact zero_le_one
    · exact abs_sub_le_iff.mpr
        ⟨by linarith [(hg01 B x).2, (hg01 B y).1], by linarith [(hg01 B y).2, (hg01 B x).1]⟩
  have hbnd : ∀ x y, BddAbove (insert (0 : ℝ) (range fun B : ↥(ℱ n) ↦ |g B x - g B y|)) :=
    fun x y ↦ ⟨1, hbnd_le x y⟩
  have hle_d : ∀ (B : ↥(ℱ n)) (x y : X), |g B x - g B y| ≤ d x y := fun B x y ↦
    le_csSup (hbnd x y) (mem_insert_of_mem 0 (mem_range_self B))
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine le_antisymm (csSup_le (insert_nonempty 0 _) ?_)
      (le_csSup (hbnd x x) (mem_insert 0 _))
    rintro r (rfl | ⟨B, rfl⟩) <;> simp
  · intro x y
    simp only [d, abs_sub_comm]
  · intro x y z
    refine csSup_le (insert_nonempty 0 _) ?_
    rintro r (rfl | ⟨B, rfl⟩)
    · exact add_nonneg (le_csSup (hbnd x y) (mem_insert 0 _))
        (le_csSup (hbnd y z) (mem_insert 0 _))
    · exact (abs_sub_le (g B x) (g B y) (g B z)).trans (add_le_add (hle_d B x y) (hle_d B y z))
  · intro x y
    exact ⟨le_csSup (hbnd x y) (mem_insert 0 _),
      csSup_le (insert_nonempty 0 _) (hbnd_le x y)⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨x₀, y₀⟩
    obtain ⟨Ux, hxUx, hsubx⟩ := hℱ_disc n x₀
    obtain ⟨Uy, hyUy, hsuby⟩ := hℱ_disc n y₀
    have hSx_fin : {B : ↥(ℱ n) | (Ux ∩ B.val).Nonempty}.Finite :=
      Subsingleton.finite fun B₁ h₁ B₂ h₂ ↦ Subtype.ext (hsubx ⟨B₁.property, h₁⟩ ⟨B₂.property, h₂⟩)
    have hSy_fin : {B : ↥(ℱ n) | (Uy ∩ B.val).Nonempty}.Finite :=
      Subsingleton.finite fun B₁ h₁ B₂ h₂ ↦ Subtype.ext (hsuby ⟨B₁.property, h₁⟩ ⟨B₂.property, h₂⟩)
    let S : Finset ↥(ℱ n) := (hSx_fin.union hSy_fin).toFinset
    have hagree : ∀ p ∈ Ux ×ˢ Uy, d p.1 p.2 =
        if hS : S.Nonempty then S.sup' hS fun B ↦ |g B p.1 - g B p.2| else 0 := by
      rintro ⟨x, y⟩ ⟨hxU, hyU⟩
      have hzero : ∀ B : ↥(ℱ n), B ∉ S → |g B x - g B y| = 0 := fun B hBS ↦ by
        have hBS' : B ∉ {B : ↥(ℱ n) | (Ux ∩ B.val).Nonempty} ∪
            {B : ↥(ℱ n) | (Uy ∩ B.val).Nonempty} := by simpa [S] using hBS
        rw [hg0 B fun hxB ↦ hBS' (Or.inl ⟨x, hxU, hxB⟩),
          hg0 B fun hyB ↦ hBS' (Or.inr ⟨y, hyU, hyB⟩)]
        simp
      by_cases hS : S.Nonempty
      · have hS' : S.Nonempty := hS
        simp only [hS', ↓reduceDIte]
        refine le_antisymm (csSup_le (insert_nonempty 0 _) ?_)
          ((Finset.sup'_le_iff _ _).mpr fun B _ ↦ hle_d B x y)
        rintro r (rfl | ⟨B, rfl⟩)
        · obtain ⟨B₀, hB₀⟩ := hS
          exact (abs_nonneg _).trans (Finset.le_sup' (fun B ↦ |g B x - g B y|) hB₀)
        · by_cases hBS : B ∈ S
          · exact Finset.le_sup' (fun B ↦ |g B x - g B y|) hBS
          · obtain ⟨B₀, hB₀⟩ := hS
            calc |g B x - g B y| = 0 := hzero B hBS
              _ ≤ |g B₀ x - g B₀ y| := abs_nonneg _
              _ ≤ S.sup' hS' fun C ↦ |g C x - g C y| :=
                Finset.le_sup' (fun C ↦ |g C x - g C y|) hB₀
      · simp only [hS, ↓reduceDIte]
        refine le_antisymm (csSup_le (insert_nonempty 0 _) ?_)
          (le_csSup (hbnd x y) (mem_insert 0 _))
        rintro r (rfl | ⟨B, rfl⟩)
        · exact le_rfl
        · exact (hzero B fun hmem ↦ hS ⟨B, hmem⟩).le
    have hcont_at : ContinuousAt (fun p : X × X ↦
        if hS : S.Nonempty then S.sup' hS fun B ↦ |g B p.1 - g B p.2| else 0) (x₀, y₀) := by
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceDIte]
        exact continuousAt_finset_sup' hS fun B _ ↦
          (((g B).continuous.comp continuous_fst).sub
            ((g B).continuous.comp continuous_snd)).abs.continuousAt
      · simp only [hS, ↓reduceDIte]
        exact continuousAt_const
    exact hcont_at.congr (Filter.eventually_of_mem (prod_mem_nhds hxUx hyUy)
      fun p hp ↦ (hagree p hp).symm)
  · intro B hB x ⟨V, hVm, hxV, hclV⟩ y hyB
    let B' : ↥(ℱ n) := ⟨B, hB⟩
    have hxA : x ∈ ⋃ W ∈ {W ∈ ℱ m | closure W ⊆ B}, closure W :=
      mem_iUnion₂.mpr ⟨V, ⟨hVm, hclV⟩, subset_closure hxV⟩
    calc (1 : ℝ) = |g B' x - g B' y| := by rw [hg1 B' hxA, hg0 B' hyB]; norm_num
      _ ≤ d x y := hle_d B' x y

/-- **Bing's metrization theorem (pseudometrizable normal/regular form)**: every regular normal
topological space admitting a $\sigma$-discrete topological basis is pseudometrizable.
(In Mathlib, `NormalSpace` does not entail `RegularSpace`, so regularity is required explicitly
alongside normality.) -/
theorem pseudoMetrizableSpace_of_normalSpace_isSigmaDiscrete_basis {X : Type*}
    [tX : TopologicalSpace X] [RegularSpace X] [NormalSpace X] {ℬ : Set (Set X)}
    (hℬ : IsTopologicalBasis ℬ) (hσ : IsSigmaDiscreteCollection ℬ) :
    PseudoMetrizableSpace X := by
  rcases hσ with ⟨ℱ, rfl, hℱ_disc⟩
  have hℱ_sub : ∀ n, ℱ n ⊆ ⋃ k, ℱ k := fun n _ hB ↦ mem_iUnion.mpr ⟨n, hB⟩
  choose d hd_self hd_comm hd_tri hd_01 hd_cont hd_sep using fun k : ℕ ↦
    exists_layer_pseudometric_of_normal_discrete hℬ ℱ hℱ_sub hℱ_disc
      (Nat.unpair k).1 (Nat.unpair k).2
  let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) / 2 ^ k
  have hw_pos : ∀ k, 0 < w k := fun _ ↦ by positivity
  have hw_sum : Summable w := summable_geometric_two' 1
  let term : ℕ → X × X → ℝ := fun k p ↦ w k * d k p.1 p.2
  have hterm_le : ∀ k (p : X × X), ‖term k p‖ ≤ w k := fun k p ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hw_pos k).le (hd_01 k p.1 p.2).1)]
    exact mul_le_of_le_one_right (hw_pos k).le (hd_01 k p.1 p.2).2
  have hs_sum : ∀ x y : X, Summable (fun k ↦ term k (x, y)) := fun x y ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_pos k).le (hd_01 k x y).1)
      (fun k ↦ mul_le_of_le_one_right (hw_pos k).le (hd_01 k x y).2) hw_sum
  let D : X → X → ℝ := fun x y ↦ ∑' k, term k (x, y)
  have hD_self : ∀ x, D x x = 0 := fun x ↦ by simp [D, term, hd_self]
  have hD_comm : ∀ x y, D x y = D y x := fun x y ↦ by simp only [D, term, hd_comm]
  have hD_tri : ∀ x y z, D x z ≤ D x y + D y z := fun x y z ↦ by
    calc D x z = ∑' k, term k (x, z) := rfl
      _ ≤ ∑' k, (term k (x, y) + term k (y, z)) := (hs_sum x z).tsum_le_tsum (fun k ↦ by
          simp only [term, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hd_tri k x y z) (hw_pos k).le)
          ((hs_sum x y).add (hs_sum y z))
      _ = D x y + D y z := (hs_sum x y).tsum_add (hs_sum y z)
  have hD_cont : Continuous (fun p : X × X ↦ D p.1 p.2) :=
    continuous_tsum (fun k ↦ continuous_const.mul (hd_cont k)) hw_sum hterm_le
  have hopen_iff : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, D x y < ε → y ∈ s := by
    refine fun s ↦ ⟨fun hs x hx ↦ ?_, fun hs ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
    · obtain ⟨B, hB, hxB, hBs⟩ := hℬ.exists_subset_of_mem_open hx hs
      obtain ⟨n, hn⟩ := mem_iUnion.mp hB
      obtain ⟨V, hV, hxV, hclV⟩ := hℬ.exists_closure_subset ((hℬ.isOpen hB).mem_nhds hxB)
      obtain ⟨m, hm⟩ := mem_iUnion.mp hV
      let k := Nat.pair m n
      refine ⟨w k, hw_pos k, fun y hy ↦ hBs (by_contra fun hyB ↦ ?_)⟩
      have hsep1 : 1 ≤ d k x y := hd_sep k B (by simpa [k, Nat.unpair_pair] using hn) x
        ⟨V, by simpa [k, Nat.unpair_pair] using hm, hxV, hclV⟩ y hyB
      have hle_D : w k ≤ D x y := calc
        w k = w k * 1 := (mul_one _).symm
        _ ≤ term k (x, y) := mul_le_mul_of_nonneg_left hsep1 (hw_pos k).le
        _ ≤ D x y := (hs_sum x y).le_tsum k fun j _ ↦ mul_nonneg (hw_pos j).le (hd_01 j x y).1
      linarith
    · obtain ⟨ε, hε, hball⟩ := hs x hx
      refine ⟨(fun y ↦ D x y) ⁻¹' Iio ε, hball,
        isOpen_Iio.preimage (hD_cont.comp (continuous_const.prodMk continuous_id)), ?_⟩
      simpa [hD_self] using hε
  let pm : PseudoMetricSpace X :=
    PseudoMetricSpace.ofDistTopology D hD_self hD_comm hD_tri hopen_iff
  exact ⟨⟨pm.toUniformSpace, rfl, inferInstance⟩⟩

/-- Every regular topological space admitting a $\sigma$-discrete topological basis is
pseudometrizable. -/
theorem pseudoMetrizableSpace_of_regularSpace_isSigmaDiscrete_basis {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (hσ : IsSigmaDiscreteCollection ℬ) : PseudoMetrizableSpace X :=
  have : NormalSpace X := normalSpace_of_regularSpace_isSigmaDiscrete_basis hℬ hσ
  pseudoMetrizableSpace_of_normalSpace_isSigmaDiscrete_basis hℬ hσ

/-- **Bing's metrization theorem**: every $T_3$ topological space admitting a $\sigma$-discrete
topological basis is metrizable. -/
theorem metrizableSpace_of_t3Space_isSigmaDiscrete_basis {X : Type*} [TopologicalSpace X]
    [T3Space X] {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (hσ : IsSigmaDiscreteCollection ℬ) : MetrizableSpace X :=
  have : PseudoMetrizableSpace X :=
    pseudoMetrizableSpace_of_regularSpace_isSigmaDiscrete_basis hℬ hσ
  PseudoMetrizableSpace.toMetrizableSpace

end BingMetrization

section StrongDevelopment

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- A sequence $(\mathcal{U}_n)_{n \in \mathbb{N}}$ of families of subsets of a topological space
$X$ is a *strong development* if each $\mathcal{U}_n$ is an open cover of $X$ and for every
$x \in X$ and every neighborhood $W \in \mathcal{N}(x)$ there exist a neighborhood
$V \in \mathcal{N}(x)$ and an index $n \in \mathbb{N}$ such that
$\bigcup \{U \in \mathcal{U}_n \mid (V \cap U) \neq \emptyset\} \subseteq W$. -/
def IsStrongDevelopment (𝒰 : ℕ → Set (Set X)) : Prop :=
  (∀ n : ℕ, (𝒰 n).IsOpenCover) ∧
    ∀ x : X, ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, ∃ n : ℕ, ⋃₀ {U ∈ 𝒰 n | (V ∩ U).Nonempty} ⊆ W

/-- Definitional unfolding of `TopologicalSpace.IsStrongDevelopment`. -/
lemma isStrongDevelopment_def (𝒰 : ℕ → Set (Set X)) :
    IsStrongDevelopment 𝒰 =
      ((∀ n : ℕ, (𝒰 n).IsOpenCover) ∧
        ∀ x : X, ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, ∃ n : ℕ, ⋃₀ {U ∈ 𝒰 n | (V ∩ U).Nonempty} ⊆ W) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsStrongDevelopment`. -/
@[simp, grind =]
lemma isStrongDevelopment_iff {𝒰 : ℕ → Set (Set X)} :
    IsStrongDevelopment 𝒰 ↔
      (∀ n : ℕ, (𝒰 n).IsOpenCover) ∧
        ∀ x : X, ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, ∃ n : ℕ, ⋃₀ {U ∈ 𝒰 n | (V ∩ U).Nonempty} ⊆ W :=
  Iff.rfl

/-- Every $T_0$ space admitting a strong development is a $T_3$ space. -/
theorem t3Space_of_t0Space_isStrongDevelopment [T0Space X] {𝒰 : ℕ → Set (Set X)}
    (h𝒰 : IsStrongDevelopment 𝒰) : T3Space X := by
  refine @instT3Space X _ _ (RegularSpace.of_exists_mem_nhds_isClosed_subset fun x W hxW ↦ ?_)
  obtain ⟨V, hxV, n, hsub⟩ := h𝒰.2 x W hxW
  refine ⟨closure V, mem_of_superset hxV subset_closure, isClosed_closure, fun y hy ↦ ?_⟩
  obtain ⟨U, hUn, hyU⟩ := (h𝒰.1 n).exists_mem y
  obtain ⟨z, hzU, hzV⟩ := mem_closure_iff.mp hy U ((h𝒰.1 n).isOpen hUn) hyU
  exact hsub (mem_sUnion.mpr ⟨U, ⟨hUn, z, hzV, hzU⟩, hyU⟩)

private def devStar {Y : Type*} (𝒮 : Set (Set Y)) (A : Set Y) : Set Y :=
  ⋃₀ {U ∈ 𝒮 | (A ∩ U).Nonempty}

private lemma devStar_mono {Y : Type*} {𝒮 : Set (Set Y)} {A B : Set Y} (hAB : A ⊆ B) :
    devStar 𝒮 A ⊆ devStar 𝒮 B := fun _ ⟨U, ⟨hU, x, hxA, hxU⟩, hyU⟩ ↦
  ⟨U, ⟨hU, x, hAB hxA, hxU⟩, hyU⟩

private lemma subset_devStar {𝒮 : Set (Set X)} (h𝒮 : 𝒮.IsOpenCover) (A : Set X) :
    A ⊆ devStar 𝒮 A := fun x hxA ↦
  let ⟨U, hU, hxU⟩ := h𝒮.exists_mem x; ⟨U, ⟨hU, x, hxA, hxU⟩, hxU⟩

private lemma isOpen_devStar {𝒮 : Set (Set X)} (h𝒮 : 𝒮.IsOpenCover) (A : Set X) :
    IsOpen (devStar 𝒮 A) := isOpen_sUnion fun _ hU ↦ h𝒮.isOpen hU.1

private lemma devStar_subset_of_refines {Y : Type*} {𝒮₁ 𝒮₂ : Set (Set Y)}
    (href : ∀ W ∈ 𝒮₂, ∃ U ∈ 𝒮₁, W ⊆ U) (A : Set Y) : devStar 𝒮₂ A ⊆ devStar 𝒮₁ A :=
  fun _ ⟨W, ⟨hW, x, hxA, hxW⟩, hyW⟩ ↦
    let ⟨U, hU, hWU⟩ := href W hW; ⟨U, ⟨hU, x, hxA, hWU hxW⟩, hWU hyW⟩

private def nestedCover {Y : Type*} (𝒰 : ℕ → Set (Set Y)) : ℕ → Set (Set Y)
  | 0 => 𝒰 0
  | n + 1 => Set.image2 (· ∩ ·) (nestedCover 𝒰 n) (𝒰 (n + 1))

private lemma isOpenCover_nestedCover {𝒰 : ℕ → Set (Set X)} (h𝒰 : ∀ n, (𝒰 n).IsOpenCover) :
    ∀ n, (nestedCover 𝒰 n).IsOpenCover
  | 0 => h𝒰 0
  | n + 1 => by
    have ih := isOpenCover_nestedCover h𝒰 n
    rw [Set.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨A, hA, B, hB, rfl⟩; exact (ih.isOpen hA).inter ((h𝒰 (n + 1)).isOpen hB)
    · obtain ⟨A, hA, hxA⟩ := ih.exists_mem x
      obtain ⟨B, hB, hxB⟩ := (h𝒰 (n + 1)).exists_mem x
      exact mem_sUnion.mpr ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, hxA, hxB⟩

private lemma nestedCover_refines_self {Y : Type*} (𝒰 : ℕ → Set (Set Y)) :
    ∀ m n : ℕ, m ≤ n → ∀ W ∈ nestedCover 𝒰 n, ∃ U ∈ nestedCover 𝒰 m, W ⊆ U
  | m, 0, hmn, W, hW => (Nat.le_zero.mp hmn) ▸ ⟨W, hW, Subset.rfl⟩
  | m, n + 1, hmn, W, hW => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact ⟨W, hW, Subset.rfl⟩
    · rcases hW with ⟨A, hA, B, -, rfl⟩
      obtain ⟨U, hU, hAU⟩ := nestedCover_refines_self 𝒰 m n (Nat.lt_succ_iff.mp hlt) A hA
      exact ⟨U, hU, inter_subset_left.trans hAU⟩

private lemma nestedCover_refines_orig {Y : Type*} (𝒰 : ℕ → Set (Set Y)) :
    ∀ n : ℕ, ∀ W ∈ nestedCover 𝒰 n, ∃ U ∈ 𝒰 n, W ⊆ U
  | 0, W, hW => ⟨W, hW, Subset.rfl⟩
  | _ + 1, _, ⟨_, _, B, hB, rfl⟩ => ⟨B, hB, inter_subset_right⟩

private lemma isStrongDevelopment_nestedCover {𝒰 : ℕ → Set (Set X)}
    (h𝒰 : IsStrongDevelopment 𝒰) : IsStrongDevelopment (nestedCover 𝒰) := by
  refine ⟨isOpenCover_nestedCover h𝒰.1, fun x W hxW ↦ ?_⟩
  obtain ⟨V, hxV, n, hsub⟩ := h𝒰.2 x W hxW
  exact ⟨V, hxV, n, (devStar_subset_of_refines (nestedCover_refines_orig 𝒰 n) V).trans hsub⟩

/-- Every topological space admitting a strong development has a $\sigma$-discrete topological
basis. -/
theorem exists_isSigmaDiscreteCollection_isTopologicalBasis_of_isStrongDevelopment
    {𝒰 : ℕ → Set (Set X)} (h𝒰 : IsStrongDevelopment 𝒰) :
    ∃ ℬ : Set (Set X), IsTopologicalBasis ℬ ∧ IsSigmaDiscreteCollection ℬ := by
  classical
  let 𝒱 := nestedCover 𝒰
  have h𝒱 : IsStrongDevelopment 𝒱 := isStrongDevelopment_nestedCover h𝒰
  let core : ∀ n k : ℕ, ↥(𝒱 n) → Set X := fun n k U ↦
    {x ∈ U.val | (∀ U' : ↥(𝒱 n), WellOrderingRel U' U → x ∉ U'.val) ∧
      devStar (𝒱 k) (devStar (𝒱 k) (devStar (𝒱 k) {x})) ⊆ U.val}
  let h1 : ∀ n k : ℕ, ↥(𝒱 n) → Set X := fun n k U ↦ devStar (𝒱 k) (core n k U)
  let h2 : ∀ n k : ℕ, ↥(𝒱 n) → Set X := fun n k U ↦ devStar (𝒱 k) (h1 n k U)
  let cell : ∀ n k : ℕ, ↥(𝒱 n) → Set X := fun n k U ↦
    h1 n k U \ closure (⋃ (U' : ↥(𝒱 n)) (_ : WellOrderingRel U' U), h2 n k U')
  have hcell_open : ∀ n k (U : ↥(𝒱 n)), IsOpen (cell n k U) := fun n k U ↦
    (isOpen_devStar (h𝒱.1 k) _).sdiff isClosed_closure
  have hcell_sub : ∀ n k (U : ↥(𝒱 n)), cell n k U ⊆ U.val := fun n k U y hy ↦ by
    rcases hy.1 with ⟨M, ⟨hMk, x, hxcore, hxM⟩, hyM⟩
    have hM1 : M ⊆ devStar (𝒱 k) {x} := fun z hz ↦ ⟨M, ⟨hMk, x, rfl, hxM⟩, hz⟩
    exact hxcore.2.2 (subset_devStar (h𝒱.1 k) _ (subset_devStar (h𝒱.1 k) _ (hM1 hyM)))
  have hcore_sub_cell : ∀ n k (U : ↥(𝒱 n)), core n k U ⊆ cell n k U := fun n k U x hx ↦ by
    refine ⟨subset_devStar (h𝒱.1 k) _ hx, fun hxcl ↦ ?_⟩
    obtain ⟨Mx, hMxk, hxMx⟩ := (h𝒱.1 k).exists_mem x
    obtain ⟨y, hyMx, hyU'⟩ := mem_closure_iff.mp hxcl Mx ((h𝒱.1 k).isOpen hMxk) hxMx
    rcases mem_iUnion₂.mp hyU' with ⟨U', hU'lt, M₂, ⟨hM₂k, w, ⟨M₁, ⟨hM₁k, v, hvcore, hvM₁⟩, hwM₁⟩,
      hwM₂⟩, hyM₂⟩
    have h1sub : M₁ ⊆ devStar (𝒱 k) {v} := fun z hz ↦ ⟨M₁, ⟨hM₁k, v, rfl, hvM₁⟩, hz⟩
    have h2sub : M₂ ⊆ devStar (𝒱 k) (devStar (𝒱 k) {v}) := fun z hz ↦
      ⟨M₂, ⟨hM₂k, w, h1sub hwM₁, hwM₂⟩, hz⟩
    have h3sub : Mx ⊆ devStar (𝒱 k) (devStar (𝒱 k) (devStar (𝒱 k) {v})) := fun z hz ↦
      ⟨Mx, ⟨hMxk, y, h2sub hyM₂, hyMx⟩, hz⟩
    exact hx.2.1 U' hU'lt (hvcore.2.2 (h3sub hxMx))
  have hdisc : ∀ n k : ℕ, IsDiscreteCollection (Set.range (cell n k)) := fun n k z ↦ by
    obtain ⟨Mz, hMzk, hzMz⟩ := (h𝒱.1 k).exists_mem z
    refine ⟨Mz, ((h𝒱.1 k).isOpen hMzk).mem_nhds hzMz, ?_⟩
    let S : Set ↥(𝒱 n) := {U | (Mz ∩ h1 n k U).Nonempty}
    by_cases hS : S.Nonempty
    · let U₀ : ↥(𝒱 n) := WellOrderingRel.isWellOrder.wf.min S hS
      have hMz_sub : Mz ⊆ h2 n k U₀ := by
        obtain ⟨y, hyMz, hyh1⟩ := WellOrderingRel.isWellOrder.wf.min_mem S hS
        exact fun w hw ↦ ⟨Mz, ⟨hMzk, y, hyh1, hyMz⟩, hw⟩
      have hU_eq : ∀ U : ↥(𝒱 n), (Mz ∩ cell n k U).Nonempty → U = U₀ := by
        intro U ⟨y, hyMz, hycell⟩
        rcases trichotomous_of WellOrderingRel U U₀ with hlt | rfl | hgt
        · exact False.elim (WellOrderingRel.isWellOrder.wf.notMem_of_lt_min hlt ⟨y, hyMz, hycell.1⟩)
        · rfl
        · exact False.elim (hycell.2 (subset_closure (mem_iUnion₂.mpr ⟨U₀, hgt, hMz_sub hyMz⟩)))
      rintro B ⟨⟨U₁, rfl⟩, h₁⟩ C ⟨⟨U₂, rfl⟩, h₂⟩
      rw [hU_eq U₁ h₁, hU_eq U₂ h₂]
    · rintro _ ⟨⟨U₁, rfl⟩, y, hyMz, hycell⟩
      exact False.elim (hS ⟨U₁, y, hyMz, hycell.1⟩)
  let ℱ : ℕ → Set (Set X) := fun m ↦ Set.range (cell (Nat.unpair m).1 (Nat.unpair m).2)
  refine ⟨⋃ m : ℕ, ℱ m, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, ⟨ℱ, rfl, fun m ↦ hdisc _ _⟩⟩
  · intro B hB; rcases mem_iUnion.mp hB with ⟨m, U, rfl⟩; exact hcell_open _ _ U
  · intro x W hxW hWopen
    obtain ⟨V₀, hxV₀, n, hsub₀⟩ := h𝒱.2 x W (hWopen.mem_nhds hxW)
    let T : Set ↥(𝒱 n) := {U | x ∈ U.val}
    have hT : T.Nonempty := by
      obtain ⟨U, hU, hxU⟩ := (h𝒱.1 n).exists_mem x; exact ⟨⟨U, hU⟩, hxU⟩
    let U₀ : ↥(𝒱 n) := WellOrderingRel.isWellOrder.wf.min T hT
    have hxU₀ : x ∈ U₀.val := WellOrderingRel.isWellOrder.wf.min_mem T hT
    have hU₀W : U₀.val ⊆ W := fun _ hy ↦
      hsub₀ (mem_sUnion.mpr ⟨U₀.val, ⟨U₀.property, x, mem_of_mem_nhds hxV₀, hxU₀⟩, hy⟩)
    obtain ⟨V₁, hxV₁, k₁, hsub₁⟩ := h𝒱.2 x U₀.val (((h𝒱.1 n).isOpen U₀.property).mem_nhds hxU₀)
    obtain ⟨V₂, hxV₂, k₂, hsub₂⟩ := h𝒱.2 x V₁ hxV₁
    obtain ⟨V₃, hxV₃, k₃, hsub₃⟩ := h𝒱.2 x V₂ hxV₂
    let k : ℕ := max k₁ (max k₂ k₃)
    have hs1 : devStar (𝒱 k) {x} ⊆ V₂ :=
      (devStar_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hxV₃))).trans
        ((devStar_subset_of_refines (nestedCover_refines_self 𝒰 k₃ k
          ((le_max_right _ _).trans (le_max_right _ _))) V₃).trans hsub₃)
    have hs2 : devStar (𝒱 k) (devStar (𝒱 k) {x}) ⊆ V₁ :=
      (devStar_mono hs1).trans ((devStar_subset_of_refines (nestedCover_refines_self 𝒰 k₂ k
        ((le_max_left _ _).trans (le_max_right _ _))) V₂).trans hsub₂)
    have hs3 : devStar (𝒱 k) (devStar (𝒱 k) (devStar (𝒱 k) {x})) ⊆ U₀.val :=
      (devStar_mono hs2).trans ((devStar_subset_of_refines (nestedCover_refines_self 𝒰 k₁ k
        (le_max_left _ _)) V₁).trans hsub₁)
    have hx_core : x ∈ core n k U₀ :=
      ⟨hxU₀, fun _ hlt ↦ WellOrderingRel.isWellOrder.wf.notMem_of_lt_min (s := T) hlt, hs3⟩
    have hmem : cell n k U₀ ∈ ℱ (Nat.pair n k) := by
      dsimp only [ℱ]; rw [Nat.unpair_pair]; exact mem_range_self U₀
    exact ⟨cell n k U₀, mem_iUnion.mpr ⟨Nat.pair n k, hmem⟩, hcore_sub_cell n k U₀ hx_core,
      (hcell_sub n k U₀).trans hU₀W⟩

/-- **Morita--Arhangel'skii strong-development metrization theorem**: every $T_0$ topological space
admitting a strong development is metrizable. -/
theorem metrizableSpace_of_isStrongDevelopment [T0Space X]
    (hdev : ∃ 𝒰 : ℕ → Set (Set X), IsStrongDevelopment 𝒰) : MetrizableSpace X := by
  obtain ⟨𝒰, h𝒰⟩ := hdev
  have : T3Space X := t3Space_of_t0Space_isStrongDevelopment h𝒰
  obtain ⟨ℬ, hℬ, hσ⟩ :=
    exists_isSigmaDiscreteCollection_isTopologicalBasis_of_isStrongDevelopment h𝒰
  exact metrizableSpace_of_t3Space_isSigmaDiscrete_basis hℬ hσ

end StrongDevelopment

section ChaberSneider

open Filter Set Topology

private noncomputable def diagAvoidSeq {X : Type*} (U : Set (X × X))
    (hstep : ∀ n : ℕ, ∀ f : Fin n → X, ∃ y : X, ∀ i : Fin n, (f i, y) ∉ U) : ℕ → X
  | n => (hstep n fun i : Fin n ↦ diagAvoidSeq U hstep i.val).choose

private lemma diagAvoidSeq_notMem {X : Type*} (U : Set (X × X))
    (hstep : ∀ n : ℕ, ∀ f : Fin n → X, ∃ y : X, ∀ i : Fin n, (f i, y) ∉ U)
    {j k : ℕ} (hjk : j < k) : (diagAvoidSeq U hstep j, diagAvoidSeq U hstep k) ∉ U := by
  nth_rw 2 [diagAvoidSeq]
  exact (hstep k fun i : Fin k ↦ diagAvoidSeq U hstep i.val).choose_spec ⟨j, hjk⟩

private lemma exists_finset_open_diagonal_cover {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] {U : Set (X × X)} (hUo : IsOpen U) (hUd : Set.diagonal X ⊆ U) :
    ∃ F : Finset X, (⋃ x ∈ F, {y : X | (x, y) ∈ U}) = Set.univ := by
  classical
  by_contra! hnocov
  have hstep : ∀ n : ℕ, ∀ f : Fin n → X, ∃ y : X, ∀ i : Fin n, (f i, y) ∉ U := by
    intro n f
    let F : Finset X := Finset.univ.image f
    have hne : (⋃ x ∈ F, {y : X | (x, y) ∈ U}) ≠ Set.univ := hnocov F
    rw [ne_univ_iff_exists_notMem] at hne
    obtain ⟨y, hy⟩ := hne
    refine ⟨y, fun i hmem ↦ hy ?_⟩
    exact mem_iUnion₂.mpr ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), hmem⟩
  let seq : ℕ → X := diagAvoidSeq U hstep
  have hseq_prop : ∀ j k : ℕ, j < k → (seq j, seq k) ∉ U := fun j k hjk ↦
    diagAvoidSeq_notMem U hstep hjk
  obtain ⟨a, -, ha⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt seq
      (Eventually.of_forall fun _ ↦ trivial)
  obtain ⟨V₁, V₂, hV₁o, hV₂o, haV₁, haV₂, hV₁₂⟩ := isOpen_prod_iff.mp hUo a a (hUd rfl)
  let V : Set X := V₁ ∩ V₂
  have hV_nhds : V ∈ 𝓝 a := (hV₁o.inter hV₂o).mem_nhds ⟨haV₁, haV₂⟩
  have hfreq : ∃ᶠ n in atTop, seq n ∈ V :=
    mapClusterPt_iff_frequently.mp ha V hV_nhds
  obtain ⟨j, -, hjV⟩ := (frequently_atTop.mp hfreq) 0
  obtain ⟨k, hjk, hkV⟩ := (frequently_atTop.mp hfreq) (j + 1)
  exact hseq_prop j k (by omega) (hV₁₂ ⟨hjV.1, hkV.2⟩)

private lemma mem_closure_prod_of_nhds_basis {X : Type*} [TopologicalSpace X] {a b : X}
    {S : Set (X × X)}
    (h : ∀ A B : Set X, a ∈ A → IsOpen A → b ∈ B → IsOpen B → ∃ p ∈ S, p ∈ A ×ˢ B) :
    (a, b) ∈ closure S := by
  have hbas : (𝓝 (a, b)).HasBasis
      (fun p : Set X × Set X ↦ (a ∈ p.1 ∧ IsOpen p.1) ∧ b ∈ p.2 ∧ IsOpen p.2)
      (fun p : Set X × Set X ↦ p.1 ×ˢ p.2) := by
    rw [nhds_prod_eq]
    exact (nhds_basis_opens a).prod (nhds_basis_opens b)
  exact (mem_closure_iff_nhds_basis hbas).mpr fun ⟨A, B⟩ ⟨⟨haA, hAo⟩, ⟨hbB, hBo⟩⟩ ↦
    h A B haA hAo hbB hBo

/-- **Chaber--Šneider compactness theorem**: every countably compact space with a regular
$G_\delta$-diagonal is compact. -/
theorem compactSpace_of_countablyCompactSpace_of_hasRegularGDeltaDiagonal {X : Type*}
    [TopologicalSpace X] [CountablyCompactSpace X] (hdiag : HasRegularGDeltaDiagonal X) :
    CompactSpace X := by
  obtain ⟨U₀, hU₀_nhds, hU₀_cl⟩ := hasRegularGDeltaDiagonal_iff.mp hdiag
  let U : ℕ → Set (X × X) := fun n ↦ ⋂ i ≤ n, U₀ i
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    (Set.finite_le_nat n).isOpen_biInter fun i _ ↦ (hU₀_nhds i).1
  have hU_diag : ∀ n, Set.diagonal X ⊆ U n := fun n ↦ subset_iInter₂ fun i _ ↦ (hU₀_nhds i).2
  have hU_anti : Antitone U := fun _ _ hmn ↦
    iInter₂_mono' fun i him ↦ ⟨i, him.trans hmn, Subset.rfl⟩
  have hU_cl : (⋂ n, closure (U n)) = Set.diagonal X := by
    refine Subset.antisymm ?_ (subset_iInter fun n ↦ (hU_diag n).trans subset_closure)
    exact hU₀_cl ▸
      iInter_mono fun n ↦ closure_mono (iInter_subset_of_subset n (iInter_subset _ le_rfl))
  choose F hF using fun n : ℕ ↦ exists_finset_open_diagonal_cover (hU_open n) (hU_diag n)
  let ℬ : Set (Set X) := ⋃ n : ℕ, (fun x : X ↦ {y : X | (x, y) ∈ U n}) '' (F n : Set X)
  have hℬ_cnt : ℬ.Countable := countable_iUnion fun n ↦ (F n).finite_toSet.countable.image _
  have hℬ_bas : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro B hB; rcases mem_iUnion.mp hB with ⟨n, x, -, rfl⟩
      exact (hU_open n).preimage (continuous_const.prodMk continuous_id)
    · intro y W hyW hWopen
      by_contra! hno
      have hx_ex : ∀ n : ℕ, ∃ x ∈ F n, (x, y) ∈ U n := fun n ↦
        let ⟨x, hxF, hxy⟩ := mem_iUnion₂.mp (hF n ▸ mem_univ y); ⟨x, hxF, hxy⟩
      choose x hxF hxy using hx_ex
      have hz_ex : ∀ n : ℕ, ∃ z ∉ W, (x n, z) ∈ U n := fun n ↦
        have ⟨z, hxz, hzW⟩ := not_subset.mp fun hsub ↦
          hno _ (mem_iUnion.mpr ⟨n, mem_image_of_mem _ (hxF n)⟩) (hxy n) hsub
        ⟨z, hzW, hxz⟩
      choose z hzW hxz using hz_ex
      have hx_tend : Tendsto x atTop (𝓝 y) := by
        rw [tendsto_atTop_nhds]
        intro O hyO hOopen
        by_contra! hnot_ev
        obtain ⟨φ, hφ_mono, hφ_mem⟩ := Nat.exists_strictMono_subsequence fun N ↦ by
          obtain ⟨n, hn, hxn⟩ := hnot_ev (N + 1)
          exact ⟨n, by omega, hxn⟩
        obtain ⟨a, haOc, ha⟩ :=
          hOopen.isClosed_compl.isCountablyCompact.seq_clusterPt (x ∘ φ)
            (Eventually.of_forall hφ_mem)
        have hay_cl : ∀ m : ℕ, (a, y) ∈ closure (U m) := fun m ↦
          mem_closure_prod_of_nhds_basis fun A B haA hAo hyB _ ↦ by
            obtain ⟨k, hk, hxkA⟩ :=
              (frequently_atTop.mp (mapClusterPt_iff_frequently.mp ha A (hAo.mem_nhds haA))) m
            exact ⟨(x (φ k), y), hU_anti (hk.trans (hφ_mono.id_le k)) (hxy (φ k)), hxkA, hyB⟩
        have hay_diag : (a, y) ∈ Set.diagonal X := hU_cl ▸ mem_iInter.mpr hay_cl
        rw [Set.mem_diagonal_iff] at hay_diag
        change a = y at hay_diag
        exact haOc (hay_diag ▸ hyO)
      obtain ⟨b, hbWc, hb⟩ :=
        hWopen.isClosed_compl.isCountablyCompact.seq_clusterPt z (Eventually.of_forall hzW)
      have hyb_cl : ∀ m : ℕ, (y, b) ∈ closure (U m) := fun m ↦
        mem_closure_prod_of_nhds_basis fun A B hyA hAo hbB hBo ↦ by
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_tend (hAo.mem_nhds hyA))
          obtain ⟨n, hn, hznB⟩ :=
            (frequently_atTop.mp (mapClusterPt_iff_frequently.mp hb B (hBo.mem_nhds hbB)))
              (max N₀ m)
          exact ⟨(x n, z n), hU_anti (le_of_max_le_right hn) (hxz n),
            hN₀ n (le_of_max_le_left hn), hznB⟩
      have hyb_diag : (y, b) ∈ Set.diagonal X := hU_cl ▸ mem_iInter.mpr hyb_cl
      rw [Set.mem_diagonal_iff] at hyb_diag
      change y = b at hyb_diag
      exact hbWc (hyb_diag ▸ hyW)
  have : SecondCountableTopology X := hℬ_bas.secondCountableTopology hℬ_cnt
  exact LindelofSpace.compactSpace

/-- **Chaber--Šneider metrization theorem**: every countably compact space with a regular
$G_\delta$-diagonal is compact Hausdorff and metrizable. -/
theorem metrizableSpace_of_countablyCompactSpace_of_hasRegularGDeltaDiagonal {X : Type*}
    [TopologicalSpace X] [CountablyCompactSpace X] (hdiag : HasRegularGDeltaDiagonal X) :
    MetrizableSpace X := by
  have : CompactSpace X := compactSpace_of_countablyCompactSpace_of_hasRegularGDeltaDiagonal hdiag
  have : T2Space X := hdiag.t2Space
  exact metrizableSpace_of_hasGDeltaDiagonal hdiag.hasGDeltaDiagonal

end ChaberSneider

section Witnesses

open Set Topology

/-- On the real line $\mathbb{R}$, the countable cover sequence by metric balls of radius
$1 / (n + 1)$ is a strong development, so $\mathbb{R}$ admits a strong development. -/
theorem isStrongDevelopment_real :
    ∃ 𝒰 : ℕ → Set (Set ℝ), IsStrongDevelopment 𝒰 := by
  refine ⟨fun n ↦ range fun x : ℝ ↦ Metric.ball x (1 / ((n : ℝ) + 1)), fun n ↦ ⟨?_, ?_⟩,
    fun x W hxW ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩; exact Metric.isOpen_ball
  · exact eq_univ_iff_forall.mpr fun y ↦ mem_sUnion.mpr
      ⟨Metric.ball y (1 / ((n : ℝ) + 1)), mem_range_self y, Metric.mem_ball_self (by positivity)⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hxW
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 3)
    refine ⟨Metric.ball x (1 / ((n : ℝ) + 1)), Metric.ball_mem_nhds x (by positivity), n,
      fun w hw ↦ hball ?_⟩
    rcases mem_sUnion.mp hw with ⟨U, ⟨⟨y, rfl⟩, z, hzx, hzy⟩, hwy⟩
    rw [Metric.mem_ball] at hzx hzy hwy ⊢
    linarith [dist_triangle w z x, dist_triangle w y z, dist_comm y z]

/-- The Euclidean real line $\mathbb{R}$ admits a $\sigma$-discrete topological basis. -/
theorem exists_isSigmaDiscreteCollection_isTopologicalBasis_real :
    ∃ ℬ : Set (Set ℝ), IsTopologicalBasis ℬ ∧ IsSigmaDiscreteCollection ℬ :=
  ⟨countableBasis ℝ, isBasis_countableBasis ℝ,
    (countable_countableBasis ℝ).isSigmaDiscreteCollection⟩

/-- Non-tautology witness on $\mathbb{R}$: the family of all nonempty open sets is not a discrete
collection. -/
theorem not_isDiscreteCollection_open_nonempty_real :
    ¬ IsDiscreteCollection {U : Set ℝ | IsOpen U ∧ U.Nonempty} := by
  intro h
  have h1 : Ioo (0 : ℝ) 2 ∈ {U : Set ℝ | IsOpen U ∧ U.Nonempty} := ⟨isOpen_Ioo, 1, by norm_num⟩
  have h2 : Ioo (1 : ℝ) 3 ∈ {U : Set ℝ | IsOpen U ∧ U.Nonempty} := ⟨isOpen_Ioo, 2, by norm_num⟩
  have hne : Ioo (0 : ℝ) 2 ≠ Ioo (1 : ℝ) 3 := fun heq ↦ by
    have hmem : (1 / 2 : ℝ) ∈ Ioo (1 : ℝ) 3 := heq ▸ (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 2)
    norm_num at hmem
  exact (disjoint_left.mp (h.pairwiseDisjoint h1 h2 hne))
    (by norm_num : (3 / 2 : ℝ) ∈ Ioo 0 2) (by norm_num : (3 / 2 : ℝ) ∈ Ioo 1 3)

/-- Non-tautology witness on $\mathbb{R}$: the trivial constant cover `{Set.univ}` is not a strong
development. -/
theorem not_isStrongDevelopment_const_univ_real :
    ¬ IsStrongDevelopment (fun _ : ℕ ↦ ({Set.univ} : Set (Set ℝ))) := by
  intro h
  rcases (isStrongDevelopment_iff.mp h).2 (0 : ℝ) (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    with ⟨V, hxV, -, hsub⟩
  have hmem : (2 : ℝ) ∈ ⋃₀ {U ∈ ({Set.univ} : Set (Set ℝ)) | (V ∩ U).Nonempty} :=
    mem_sUnion.mpr ⟨Set.univ, ⟨rfl, 0, mem_of_mem_nhds hxV, trivial⟩, trivial⟩
  have hlt : dist (2 : ℝ) 0 < 1 := hsub hmem
  norm_num at hlt

/-- Non-tautology witness on `TopologicalSpace.FirstUncountableOrdinal`: the first uncountable
ordinal space is countably compact and non-compact, and therefore cannot have a regular
$G_\delta$-diagonal. -/
theorem not_hasRegularGDeltaDiagonal_firstUncountableOrdinal :
    ¬ HasRegularGDeltaDiagonal FirstUncountableOrdinal := by
  intro hdiag
  have : CountablyCompactSpace FirstUncountableOrdinal :=
    countablyCompactSpace_firstUncountableOrdinal
  exact not_compactSpace_firstUncountableOrdinal
    (compactSpace_of_countablyCompactSpace_of_hasRegularGDeltaDiagonal hdiag)

/-- Non-tautology witness on `TopologicalSpace.CocountableSetNat`: the family of all nonempty
open subsets is not $\sigma$-discrete. -/
theorem not_isSigmaDiscreteCollection_open_nonempty_cocountableSetNat :
    ¬ IsSigmaDiscreteCollection {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty} :=
  fun h ↦ not_isSigmaDisjointFamily_open_nonempty_cocountableSetNat h.isSigmaDisjointFamily

/-- Non-tautology witness on `TopologicalSpace.CocountableSetNat`: the cocountable topology on
$\mathcal{P}(\mathbb{N})$ does not admit a $\sigma$-discrete topological basis. -/
theorem not_exists_isSigmaDiscreteCollection_isTopologicalBasis_cocountableSetNat :
    ¬ ∃ ℬ : Set (Set CocountableSetNat),
      IsTopologicalBasis ℬ ∧ IsSigmaDiscreteCollection ℬ := by
  rintro ⟨ℬ, hℬbas, hℬsig⟩
  exact not_hasSigmaDisjointPiBase_cocountableSetNat
    ⟨ℬ \ {∅}, hℬbas.isPiBase_sdiff_empty, (hℬsig.mono sdiff_subset).isSigmaDisjointFamily⟩

/-- Non-tautology witness on `TopologicalSpace.CocountableSetNat`: the cocountable topology on
$\mathcal{P}(\mathbb{N})$ does not admit a strong development. -/
theorem not_exists_isStrongDevelopment_cocountableSetNat :
    ¬ ∃ 𝒰 : ℕ → Set (Set CocountableSetNat), IsStrongDevelopment 𝒰 := by
  rintro ⟨𝒰, h𝒰⟩
  exact not_exists_isSigmaDiscreteCollection_isTopologicalBasis_cocountableSetNat
    (exists_isSigmaDiscreteCollection_isTopologicalBasis_of_isStrongDevelopment h𝒰)

end Witnesses

end TopologicalSpace

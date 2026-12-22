module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Topology.Instances.RatLemmas
import TauCeti.Topology.Compactness.Compact

/-!
# Hemicompact Spaces and Arens's Compact-Open Metrizability Theorem

This module develops hemicompact subsets (`IsHemicompact`) and hemicompact topological spaces
(`HemicompactSpace`), establishes their four-way characterization via monotone compact cofinal
sequences and countably generated cocompact filters, proves their permanence properties and
equivalence with $\sigma$-compactness on weakly locally compact spaces, proves Arens's
compact-open metrizability theorem (including the six-way Tychonoff equivalence for
$C(X, \mathbb{R})$), and constructs the two canonical sharpness counterexamples: the rational line
$\mathbb{Q}$ and the countable bouquet of unit intervals (`TopologicalSpace.CountableIntervalStar`).

## Main declarations

- `IsHemicompact`, `HemicompactSpace`: hemicompact subsets and hemicompact topological spaces.
- `compactCofinalSeq`, `hemicompactSpace_tfae`, `IsHemicompact.isSigmaCompact`: monotone cofinal
  compact sequences, cocompact filter characterization, and $\sigma$-compactness.
- `IsHemicompact.of_isClosed_subset`, `Topology.IsClosedEmbedding.hemicompactSpace`,
  `Homeomorph.hemicompactSpace_iff`, `IsProperMap.hemicompactSpace_domain`,
  `IsProperMap.hemicompactSpace`, `hemicompactSpace_iff_sigmaCompactSpace`: permanence and weak
  local compactness equivalence.
- `ContinuousMap.instIsCountablyGeneratedUniformityOfHemicompactSpace`,
  `HemicompactSpace.of_isCountablyGenerated_nhds_zero`,
  `ContinuousMap.hemicompactSpace_tfae_of_t35Space`: Arens's compact-open metrizability theorem.
- `Rat.not_hemicompactSpace`, `TopologicalSpace.CountableIntervalStar`,
  `TopologicalSpace.CountableIntervalStar.not_weaklyLocallyCompactSpace`: sharpness counterexamples.
-/

public section

open Filter Function Set TopologicalSpace Topology
open scoped Uniformity UniformConvergence unitInterval

/-! ### Definitions and basic characterizations -/

/-- A topological space $X$ is *hemicompact* if there exists a sequence $(K_n)_{n \in \mathbb{N}}$
of compact subsets of $X$ that is cofinal under inclusion among all compact subsets of $X$. -/
class HemicompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable cofinal sequence of compact subsets of $X$. -/
  exists_isCompact_cofinal : ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧
    ∀ L : Set X, IsCompact L → ∃ n, L ⊆ K n

section Defs

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is *hemicompact* if there exists a sequence
$(K_n)_{n \in \mathbb{N}}$ of compact subsets of $X$ contained in $s$ such that every compact
subset $L \subseteq X$ with $L \subseteq s$ is contained in $K_n$ for some $n \in \mathbb{N}$. -/
def IsHemicompact (s : Set X) : Prop := ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ s) ∧
    ∀ L, IsCompact L → L ⊆ s → ∃ n, L ⊆ K n

theorem isHemicompact_def (s : Set X) :
    IsHemicompact s = (∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ s) ∧
      ∀ L, IsCompact L → L ⊆ s → ∃ n, L ⊆ K n) := by rfl

/-- Logical unfolding equivalence for `IsHemicompact`. -/
@[grind =]
theorem isHemicompact_iff {s : Set X} :
    IsHemicompact s ↔ ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ s) ∧
      ∀ L, IsCompact L → L ⊆ s → ∃ n, L ⊆ K n := by rfl

/-- Unfolding characterization of `HemicompactSpace`. -/
@[simp, grind =]
theorem hemicompactSpace_iff :
    HemicompactSpace X ↔ ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧
      ∀ L : Set X, IsCompact L → ∃ n, L ⊆ K n :=
  ⟨fun h ↦ h.exists_isCompact_cofinal, fun h ↦ ⟨h⟩⟩

/-- The whole space `Set.univ : Set X` is hemicompact if and only if $X$ is a hemicompact space. -/
theorem isHemicompact_univ_iff : IsHemicompact (univ : Set X) ↔ HemicompactSpace X := by
  simp [isHemicompact_iff, hemicompactSpace_iff]

/-- In a hemicompact space $X$, `Set.univ` is a hemicompact subset. -/
theorem isHemicompact_univ [h : HemicompactSpace X] : IsHemicompact (univ : Set X) :=
  isHemicompact_univ_iff.mpr h

/-- Every compact subset $s \subseteq X$ is hemicompact. -/
theorem IsCompact.isHemicompact {s : Set X} (hs : IsCompact s) : IsHemicompact s :=
  ⟨fun _ ↦ s, fun _ ↦ hs, fun _ ↦ Subset.rfl, fun _ _ hLs ↦ ⟨0, hLs⟩⟩

/-- The empty subset of a topological space is hemicompact. -/
@[simp]
theorem isHemicompact_empty : IsHemicompact (∅ : Set X) := isCompact_empty.isHemicompact

/-- Every compact topological space is hemicompact. -/
instance (priority := 100) HemicompactSpace.of_compactSpace [CompactSpace X] :
    HemicompactSpace X := isHemicompact_univ_iff.mp isCompact_univ.isHemicompact

end Defs

/-! ### Subspaces, cocompact filter basis, and permanence -/

section SubspaceAndFilter

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Along a topological embedding $f : X \to Y$, a subset $s \subseteq X$ is hemicompact if and
only if its image $f(s) \subseteq Y$ is hemicompact. -/
theorem Topology.IsEmbedding.isHemicompact_iff {f : X → Y} {s : Set X} (hf : IsEmbedding f) :
    IsHemicompact s ↔ IsHemicompact (f '' s) := by
  rw [_root_.isHemicompact_iff, _root_.isHemicompact_iff]
  constructor
  · rintro ⟨K, hKc, hKs, hcof⟩
    refine ⟨fun n ↦ f '' K n, fun n ↦ (hKc n).image hf.continuous, fun n ↦ image_mono (hKs n),
      fun L hLc hLs ↦ ?_⟩
    have hpre_img : f '' (f ⁻¹' L) = L :=
      image_preimage_eq_iff.mpr (hLs.trans (image_subset_range f s))
    have hpre_c : IsCompact (f ⁻¹' L) := hf.isCompact_iff.mpr (hpre_img.symm ▸ hLc)
    have hpre_s : f ⁻¹' L ⊆ s := fun x hx ↦ by
      obtain ⟨y, hys, hyx⟩ := hLs hx
      exact hf.injective hyx ▸ hys
    obtain ⟨n, hn⟩ := hcof (f ⁻¹' L) hpre_c hpre_s
    exact ⟨n, hpre_img ▸ image_mono hn⟩
  · rintro ⟨M, hMc, hMs, hcof⟩
    refine ⟨fun n ↦ f ⁻¹' M n, fun n ↦ ?_, fun n x hx ↦ ?_, fun L hLc hLs ↦ ?_⟩
    · have himg : f '' (f ⁻¹' M n) = M n :=
        image_preimage_eq_iff.mpr ((hMs n).trans (image_subset_range f s))
      exact hf.isCompact_iff.mpr (himg.symm ▸ hMc n)
    · obtain ⟨y, hys, hyx⟩ := hMs n hx
      exact hf.injective hyx ▸ hys
    · obtain ⟨n, hn⟩ := hcof (f '' L) (hLc.image hf.continuous) (image_mono hLs)
      exact ⟨n, image_subset_iff.mp hn⟩

/-- A subset of a subtype is hemicompact if and only if its coercion image in the ambient space is
hemicompact. -/
theorem Subtype.isHemicompact_iff {p : X → Prop} {s : Set {a // p a}} :
    IsHemicompact s ↔ IsHemicompact ((↑) '' s : Set X) := IsEmbedding.subtypeVal.isHemicompact_iff

/-- A subset $s \subseteq X$ is hemicompact in $X$ if and only if $s$ equipped with the subspace
topology is a hemicompact space. -/
theorem isHemicompact_iff_hemicompactSpace {s : Set X} :
    IsHemicompact s ↔ HemicompactSpace s := by
  rw [← isHemicompact_univ_iff, Subtype.isHemicompact_iff, image_univ, Subtype.range_coe]

section CofinalSeq

variable (X) [HemicompactSpace X]

/-- A canonical monotone cofinal sequence of compact subsets of a hemicompact space $X$, obtained
by accumulating a chosen cofinal compact sequence. -/
noncomputable def compactCofinalSeq : ℕ → Set X :=
  accumulate (HemicompactSpace.exists_isCompact_cofinal (X := X)).choose

theorem compactCofinalSeq_def :
    compactCofinalSeq X =
      accumulate (HemicompactSpace.exists_isCompact_cofinal (X := X)).choose := by rfl

/-- Every term of `compactCofinalSeq X` is compact. -/
theorem isCompact_compactCofinalSeq (n : ℕ) : IsCompact (compactCofinalSeq X n) :=
  isCompact_accumulate (HemicompactSpace.exists_isCompact_cofinal (X := X)).choose_spec.1 n

/-- The sequence `compactCofinalSeq X` is monotone with respect to inclusion. -/
theorem monotone_compactCofinalSeq : Monotone (compactCofinalSeq X) := monotone_accumulate

variable {X}

/-- Every compact subset $L \subseteq X$ of a hemicompact space is contained in some stage of
`compactCofinalSeq X`. -/
theorem exists_subset_compactCofinalSeq {L : Set X} (hL : IsCompact L) :
    ∃ n, L ⊆ compactCofinalSeq X n := by
  obtain ⟨n, hn⟩ := (HemicompactSpace.exists_isCompact_cofinal (X := X)).choose_spec.2 L hL
  exact ⟨n, hn.trans subset_accumulate⟩

/-- In a hemicompact space $X$, the complements `(compactCofinalSeq X n)ᶜ` form an antitone basis
for `Filter.cocompact X`. -/
theorem hasAntitoneBasis_cocompact_compactCofinalSeq :
    (cocompact X).HasAntitoneBasis fun n ↦ (compactCofinalSeq X n)ᶜ :=
  ⟨hasBasis_cocompact.to_hasBasis
      (fun _ hL ↦ let ⟨n, hn⟩ := exists_subset_compactCofinalSeq hL
        ⟨n, trivial, compl_subset_compl.mpr hn⟩)
      (fun n _ ↦ ⟨compactCofinalSeq X n, isCompact_compactCofinalSeq X n, Subset.rfl⟩),
    fun _ _ hmn ↦ compl_subset_compl.mpr (monotone_compactCofinalSeq X hmn)⟩

end CofinalSeq

variable (X) in
/-- **Four-way characterization of hemicompact spaces**: a topological space $X$ is hemicompact if
and only if it admits a monotone compact cofinal sequence, if and only if the cocompact filter
admits an antitone basis of complements of compact sets, if and only if `Filter.cocompact X` is
countably generated. -/
theorem hemicompactSpace_tfae :
    List.TFAE [
      HemicompactSpace X,
      ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, IsCompact (K n)) ∧
        ∀ L : Set X, IsCompact L → ∃ n, L ⊆ K n,
      ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧
        (cocompact X).HasAntitoneBasis (fun n ↦ (K n)ᶜ),
      (cocompact X).IsCountablyGenerated] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨@compactCofinalSeq X _ h, @monotone_compactCofinalSeq X _ h,
      @isCompact_compactCofinalSeq X _ h, fun _ hL ↦ @exists_subset_compactCofinalSeq X _ h _ hL⟩
  tfae_have 2 → 3 := fun ⟨K, hmono, hKc, hcof⟩ ↦
    ⟨K, hKc, hasBasis_cocompact.to_hasBasis
      (fun L hL ↦ let ⟨n, hn⟩ := hcof L hL; ⟨n, trivial, compl_subset_compl.mpr hn⟩)
      (fun n _ ↦ ⟨K n, hKc n, Subset.rfl⟩),
      fun _ _ hmn ↦ compl_subset_compl.mpr (hmono hmn)⟩
  tfae_have 3 → 4 := fun ⟨_, _, hB⟩ ↦ hB.isCountablyGenerated
  tfae_have 4 → 1 := fun hcg ↦ by
    obtain ⟨B, hB⟩ := @exists_antitone_basis _ (cocompact X) hcg
    have hmem : ∀ n, ∃ K : Set X, IsCompact K ∧ Kᶜ ⊆ B n :=
      fun n ↦ mem_cocompact.mp (hB.toHasBasis.mem_of_mem trivial)
    choose K hKc hKB using hmem
    refine ⟨⟨K, hKc, fun L hL ↦ ?_⟩⟩
    obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp hL.compl_mem_cocompact
    exact ⟨n, compl_subset_compl.mp ((hKB n).trans hn)⟩
  tfae_finish

/-- A topological space $X$ is hemicompact if and only if there exists a monotone cofinal sequence
of compact subsets of $X$. -/
theorem hemicompactSpace_iff_exists_monotone :
    HemicompactSpace X ↔ ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, IsCompact (K n)) ∧
      ∀ L : Set X, IsCompact L → ∃ n, L ⊆ K n := (hemicompactSpace_tfae X).out 1 2

/-- A topological space $X$ is hemicompact if and only if `Filter.cocompact X` is countably
generated. -/
theorem hemicompactSpace_iff_isCountablyGenerated_cocompact :
    HemicompactSpace X ↔ (cocompact X).IsCountablyGenerated := (hemicompactSpace_tfae X).out 1 4

/-- The cocompact filter of a hemicompact topological space is countably generated. -/
instance (priority := 100) HemicompactSpace.instIsCountablyGeneratedCocompact
    [HemicompactSpace X] : (cocompact X).IsCountablyGenerated :=
  hasAntitoneBasis_cocompact_compactCofinalSeq.isCountablyGenerated

/-- Every hemicompact subset $s \subseteq X$ is $\sigma$-compact. -/
theorem IsHemicompact.isSigmaCompact {s : Set X} (hs : IsHemicompact s) : IsSigmaCompact s := by
  rcases hs with ⟨K, hKc, hKs, hcof⟩
  refine ⟨K, hKc, Subset.antisymm (iUnion_subset hKs) fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hcof {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  exact mem_iUnion.mpr ⟨n, hn (mem_singleton x)⟩

/-- Every hemicompact topological space is $\sigma$-compact. -/
instance (priority := 100) HemicompactSpace.toSigmaCompactSpace [HemicompactSpace X] :
    SigmaCompactSpace X := isSigmaCompact_univ_iff.mp isHemicompact_univ.isSigmaCompact

/-- A closed subset $s$ contained in a hemicompact subset $t \subseteq X$ is hemicompact. -/
theorem IsHemicompact.of_isClosed_subset {s t : Set X} (ht : IsHemicompact t) (hs : IsClosed s)
    (hst : s ⊆ t) : IsHemicompact s := by
  rcases ht with ⟨K, hKc, _, hcof⟩
  refine ⟨fun n ↦ K n ∩ s, fun n ↦ (hKc n).inter_right hs, fun _ ↦ inter_subset_right,
    fun L hLc hLs ↦ ?_⟩
  obtain ⟨n, hn⟩ := hcof L hLc (hLs.trans hst)
  exact ⟨n, subset_inter hn hLs⟩

/-- Every closed subset of a hemicompact space is hemicompact. -/
theorem IsClosed.isHemicompact [HemicompactSpace X] {s : Set X} (hs : IsClosed s) :
    IsHemicompact s := isHemicompact_univ.of_isClosed_subset hs (subset_univ s)

/-- Every closed subset of a hemicompact space is a hemicompact subspace. -/
theorem IsClosed.hemicompactSpace [HemicompactSpace X] {s : Set X} (hs : IsClosed s) :
    HemicompactSpace s := isHemicompact_iff_hemicompactSpace.mp hs.isHemicompact

/-- Hemicompactness pulls back along any Bourbaki-proper map $f : X \to Y$ into a hemicompact
space $Y$. -/
theorem IsProperMap.hemicompactSpace_domain [HemicompactSpace Y] {f : X → Y} (hf : IsProperMap f) :
    HemicompactSpace X where
  exists_isCompact_cofinal := ⟨fun n ↦ f ⁻¹' compactCofinalSeq Y n,
    fun n ↦ hf.isCompact_preimage (isCompact_compactCofinalSeq Y n), fun _ hL ↦
      let ⟨n, hn⟩ := exists_subset_compactCofinalSeq (hL.image hf.continuous)
      ⟨n, image_subset_iff.mp hn⟩⟩

/-- Hemicompactness transfers to the codomain of any surjective Bourbaki-proper map $f : X \to Y$
out of a hemicompact space $X$. -/
theorem IsProperMap.hemicompactSpace [HemicompactSpace X] {f : X → Y} (hf : IsProperMap f)
    (hsurj : Surjective f) : HemicompactSpace Y where
  exists_isCompact_cofinal := ⟨fun n ↦ f '' compactCofinalSeq X n,
    fun n ↦ (isCompact_compactCofinalSeq X n).image hf.continuous, fun M hM ↦ by
      obtain ⟨n, hn⟩ := exists_subset_compactCofinalSeq (hf.isCompact_preimage hM)
      exact ⟨n, (hsurj.image_preimage M).symm.subset.trans (image_mono hn)⟩⟩

/-- If $e : X \to Y$ is a closed embedding into a hemicompact space $Y$, then $X$ is
hemicompact. -/
protected theorem Topology.IsClosedEmbedding.hemicompactSpace [HemicompactSpace Y] {e : X → Y}
    (he : IsClosedEmbedding e) : HemicompactSpace X := he.isProperMap.hemicompactSpace_domain

/-- Hemicompactness is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.hemicompactSpace_iff (e : X ≃ₜ Y) : HemicompactSpace X ↔ HemicompactSpace Y :=
  ⟨fun _ ↦ e.symm.isClosedEmbedding.hemicompactSpace, fun _ ↦ e.isClosedEmbedding.hemicompactSpace⟩

/-- Binary Cartesian products of hemicompact spaces are hemicompact. -/
instance instHemicompactSpaceProd [HemicompactSpace X] [HemicompactSpace Y] :
    HemicompactSpace (X × Y) where
  exists_isCompact_cofinal := ⟨fun n ↦ compactCofinalSeq X n ×ˢ compactCofinalSeq Y n,
    fun n ↦ (isCompact_compactCofinalSeq X n).prod (isCompact_compactCofinalSeq Y n),
    fun L hL ↦ by
      obtain ⟨m, hm⟩ := exists_subset_compactCofinalSeq (hL.image continuous_fst)
      obtain ⟨r, hr⟩ := exists_subset_compactCofinalSeq (hL.image continuous_snd)
      refine ⟨max m r, fun p hp ↦ ⟨?_, ?_⟩⟩
      · exact monotone_compactCofinalSeq X (le_max_left m r) (hm (mem_image_of_mem Prod.fst hp))
      · exact monotone_compactCofinalSeq Y (le_max_right m r) (hr (mem_image_of_mem Prod.snd hp))⟩

/-- Finite indexed products $\prod_{i \in \iota} Z_i$ of hemicompact spaces are hemicompact. -/
instance instHemicompactSpacePi {ι : Type*} [Finite ι] {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, HemicompactSpace (Z i)] :
    HemicompactSpace (∀ i, Z i) where
  exists_isCompact_cofinal := by
    cases nonempty_fintype ι
    refine ⟨fun n ↦ univ.pi fun i ↦ compactCofinalSeq (Z i) n,
      fun n ↦ isCompact_univ_pi fun i ↦ isCompact_compactCofinalSeq (Z i) n, fun L hL ↦ ?_⟩
    choose m hm using fun i ↦ exists_subset_compactCofinalSeq (hL.image (continuous_apply i))
    refine ⟨Finset.univ.sup m, fun f hf i _ ↦ ?_⟩
    exact monotone_compactCofinalSeq (Z i) (Finset.le_sup (Finset.mem_univ i))
      (hm i (mem_image_of_mem (fun g : ∀ j, Z j ↦ g i) hf))

/-- Every weakly locally compact $\sigma$-compact topological space is hemicompact. -/
instance (priority := 100) HemicompactSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] : HemicompactSpace X where
  exists_isCompact_cofinal :=
    ⟨CompactExhaustion.choice X, (CompactExhaustion.choice X).isCompact,
      fun _ hL ↦ (CompactExhaustion.choice X).exists_superset_of_isCompact hL⟩

/-- On a weakly locally compact topological space $X$, hemicompactness is equivalent to
$\sigma$-compactness. -/
theorem hemicompactSpace_iff_sigmaCompactSpace [WeaklyLocallyCompactSpace X] :
    HemicompactSpace X ↔ SigmaCompactSpace X :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end SubspaceAndFilter

/-! ### Arens's compact-open metrizability theorem -/

section ArensUniform

variable {X Y : Type*} [TopologicalSpace X] [HemicompactSpace X] [UniformSpace Y]

/-- When $X$ is hemicompact and $(V_n)_{n \in \mathbb{N}}$ is an antitone basis of entourages of
$Y$, the sets $\{(f, g) \in C(X, Y) \times C(X, Y) \mid \forall x \in K_n,\, (f(x), g(x)) \in V_n\}$
along `compactCofinalSeq X` form an antitone basis for the compact-convergence uniformity on
$C(X, Y)$. -/
theorem ContinuousMap.hasAntitoneBasis_compactConvergenceUniformity_of_hemicompactSpace
    {V : ℕ → Set (Y × Y)} (hb : (𝓤 Y).HasAntitoneBasis V) :
    (𝓤 C(X, Y)).HasAntitoneBasis
      fun n ↦ {fg : C(X, Y) × C(X, Y) | ∀ x ∈ compactCofinalSeq X n, (fg.1 x, fg.2 x) ∈ V n} := by
  rw [← ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.comap_uniformity]
  exact (UniformOnFun.hasAntitoneBasis_uniformity {K | IsCompact K}
    (isCompact_compactCofinalSeq X) (monotone_compactCofinalSeq X)
    (fun _ ↦ exists_subset_compactCofinalSeq) hb).comap _

/-- **Arens's theorem (uniformity form)**: if $X$ is hemicompact and the uniformity of $Y$ is
countably generated, then the compact-convergence uniformity on $C(X, Y)$ is countably
generated. -/
instance (priority := 100) ContinuousMap.instIsCountablyGeneratedUniformityOfHemicompactSpace
    [IsCountablyGenerated (𝓤 Y)] : IsCountablyGenerated (𝓤 C(X, Y)) :=
  let ⟨_, hV⟩ := exists_antitone_basis (𝓤 Y)
  (ContinuousMap.hasAntitoneBasis_compactConvergenceUniformity_of_hemicompactSpace
    hV).isCountablyGenerated

/-- If $X$ is hemicompact and the uniformity of $Y$ is countably generated, then $C(X, Y)$ with the
compact-open topology is pseudometrizable. -/
theorem ContinuousMap.pseudoMetrizableSpace_of_hemicompactSpace [IsCountablyGenerated (𝓤 Y)] :
    PseudoMetrizableSpace C(X, Y) := inferInstance

/-- If $X$ is hemicompact and the uniformity of $Y$ is countably generated, then $C(X, Y)$ with the
compact-open topology is first-countable. -/
theorem ContinuousMap.firstCountableTopology_of_hemicompactSpace [IsCountablyGenerated (𝓤 Y)] :
    FirstCountableTopology C(X, Y) := inferInstance

/-- If $X$ is hemicompact and $Y$ is a $T_0$ uniform space with countably generated uniformity,
then $C(X, Y)$ with the compact-open topology is metrizable. -/
theorem ContinuousMap.metrizableSpace_of_hemicompactSpace [IsCountablyGenerated (𝓤 Y)]
    [T0Space Y] : MetrizableSpace C(X, Y) := UniformSpace.metrizableSpace

end ArensUniform

section ArensTopological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If $X$ is hemicompact and $Y$ is pseudometrizable, then $C(X, Y)$ with the compact-open
topology is pseudometrizable. -/
instance (priority := 100) ContinuousMap.instPseudoMetrizableSpaceOfHemicompactSpace
    [HemicompactSpace X] [PseudoMetrizableSpace Y] : PseudoMetrizableSpace C(X, Y) :=
  let := pseudoMetrizableSpaceUniformity Y
  have := pseudoMetrizableSpaceUniformity_countably_generated Y
  inferInstance

/-- If $X$ is hemicompact and $Y$ is metrizable, then $C(X, Y)$ with the compact-open topology is
metrizable. -/
instance (priority := 100) ContinuousMap.instMetrizableSpaceOfHemicompactSpace
    [HemicompactSpace X] [MetrizableSpace Y] : MetrizableSpace C(X, Y) where

/-- **Arens's converse**: if $X$ is a Tychonoff (`T35Space`) space and the neighborhood filter of
the constant zero map $0 \in C(X, \mathbb{R})$ in the compact-open topology is countably generated,
then $X$ is hemicompact. -/
theorem HemicompactSpace.of_isCountablyGenerated_nhds_zero [T35Space X]
    [h0 : (𝓝 (0 : C(X, ℝ))).IsCountablyGenerated] : HemicompactSpace X := by
  have hbasis0 : (𝓝 (0 : C(X, ℝ))).HasBasis (fun Ki : Set X × ℝ ↦ IsCompact Ki.1 ∧ 0 < Ki.2)
      (fun Ki ↦ {f : C(X, ℝ) | MapsTo f Ki.1 (Metric.ball 0 Ki.2)}) :=
    Metric.nhds_basis_ball.nhds_continuousMapConst
  obtain ⟨W, hW⟩ := @exists_antitone_basis _ (𝓝 (0 : C(X, ℝ))) h0
  choose p hp hKW using fun n ↦ hbasis0.mem_iff.mp (hW.toHasBasis.mem_of_mem (i := n) trivial)
  refine ⟨⟨fun n ↦ (p n).1, fun n ↦ (hp n).1, fun L hL ↦ ?_⟩⟩
  have hV : {f : C(X, ℝ) | MapsTo f L (Metric.ball 0 1)} ∈ 𝓝 (0 : C(X, ℝ)) :=
    ContinuousMap.eventually_mapsTo hL Metric.isOpen_ball fun _ _ ↦
      Metric.mem_ball_self zero_lt_one
  obtain ⟨n, -, hn⟩ := hW.toHasBasis.mem_iff.mp hV
  refine ⟨n, fun x₀ hx₀L ↦ ?_⟩
  by_contra hx₀K
  obtain ⟨φ, hφc, hφ0, hφ1⟩ :=
    CompletelyRegularSpace.completely_regular x₀ (p n).1 (hp n).1.isClosed hx₀K
  let g : C(X, ℝ) := ⟨fun x ↦ 1 - (φ x : ℝ),
    continuous_const.sub (continuous_subtypeVal.comp hφc)⟩
  have hgK : MapsTo g (p n).1 (Metric.ball 0 (p n).2) := fun x hx ↦ by
    have hx1 : (φ x : ℝ) = 1 := congrArg Subtype.val (hφ1 hx)
    have hgx : g x = 0 := by simp [g, hx1]
    exact hgx ▸ Metric.mem_ball_self (hp n).2
  have hgx₀ : g x₀ ∈ Metric.ball (0 : ℝ) 1 := hn (hKW n hgK) hx₀L
  have hx0 : (φ x₀ : ℝ) = 0 := congrArg Subtype.val hφ0
  have hgx₀' : g x₀ = 1 := by simp [g, hx0]
  rw [hgx₀', Metric.mem_ball, Real.dist_eq, sub_zero, abs_one] at hgx₀
  exact lt_irrefl (1 : ℝ) hgx₀

variable (X) in
/-- **Arens's six-way metrizability equivalence**: for a Tychonoff (`T35Space`) topological space
$X$, hemicompactness of $X$ is equivalent to countable generation of the compact-convergence
uniformity on $C(X, \mathbb{R})$, metrizability, pseudometrizability, and first-countability of
$C(X, \mathbb{R})$, and countable generation of $\mathcal{N}(0)$ in $C(X, \mathbb{R})$. -/
theorem ContinuousMap.hemicompactSpace_tfae_of_t35Space [T35Space X] :
    List.TFAE [
      HemicompactSpace X,
      IsCountablyGenerated (𝓤 C(X, ℝ)),
      MetrizableSpace C(X, ℝ),
      PseudoMetrizableSpace C(X, ℝ),
      FirstCountableTopology C(X, ℝ),
      (𝓝 (0 : C(X, ℝ))).IsCountablyGenerated] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun h ↦ @UniformSpace.metrizableSpace C(X, ℝ) _ h inferInstance
  tfae_have 3 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 5 := fun _ ↦ inferInstance
  tfae_have 5 → 6 := fun _ ↦ inferInstance
  tfae_have 6 → 1 := fun h ↦ @HemicompactSpace.of_isCountablyGenerated_nhds_zero X _ _ h
  tfae_finish

/-- For a Tychonoff (`T35Space`) space $X$, $C(X, \mathbb{R})$ with the compact-open topology is
metrizable if and only if $X$ is hemicompact. -/
theorem ContinuousMap.metrizableSpace_iff_hemicompactSpace [T35Space X] :
    MetrizableSpace C(X, ℝ) ↔ HemicompactSpace X :=
  (ContinuousMap.hemicompactSpace_tfae_of_t35Space X).out 3 1

/-- For a Tychonoff (`T35Space`) space $X$, $C(X, \mathbb{R})$ with the compact-open topology is
first-countable if and only if $X$ is hemicompact. -/
theorem ContinuousMap.firstCountableTopology_iff_hemicompactSpace [T35Space X] :
    FirstCountableTopology C(X, ℝ) ↔ HemicompactSpace X :=
  (ContinuousMap.hemicompactSpace_tfae_of_t35Space X).out 5 1

end ArensTopological

/-! ### Counterexamples and nontrivial witnesses -/

section RatAndWitnesses

/-- The rational line $\mathbb{Q}$ with its Euclidean topology is $\sigma$-compact. -/
instance Rat.instSigmaCompactSpace : SigmaCompactSpace ℚ := by
  rw [← isSigmaCompact_univ_iff, ← iUnion_of_singleton]
  exact isSigmaCompact_iUnion_of_isCompact _ fun _ ↦ isCompact_singleton

/-- The rational line $\mathbb{Q}$ is not hemicompact. -/
theorem Rat.not_hemicompactSpace : ¬ HemicompactSpace ℚ :=
  fun _ ↦ Rat.not_countably_generated_cocompact inferInstance

/-- The space $C(\mathbb{Q}, \mathbb{R})$ with the compact-open topology is not first-countable. -/
theorem ContinuousMap.not_firstCountableTopology_rat_real : ¬ FirstCountableTopology C(ℚ, ℝ) :=
  fun h ↦ Rat.not_hemicompactSpace (ContinuousMap.firstCountableTopology_iff_hemicompactSpace.mp h)

/-- The space $C(\mathbb{Q}, \mathbb{R})$ with the compact-open topology is not metrizable. -/
theorem ContinuousMap.not_metrizableSpace_rat_real : ¬ MetrizableSpace C(ℚ, ℝ) :=
  fun h ↦ Rat.not_hemicompactSpace (ContinuousMap.metrizableSpace_iff_hemicompactSpace.mp h)

/-- There exists a nontrivial subset of $\mathbb{R}$ that is hemicompact. -/
theorem exists_nontrivial_isHemicompact : ∃ s : Set ℝ, s.Nontrivial ∧ IsHemicompact s :=
  ⟨univ, nontrivial_univ, isHemicompact_univ⟩

/-- There exists a nontrivial subset of $\mathbb{R}$ that is not hemicompact, witnessed by the
embedded copy of $\mathbb{Q}$ inside $\mathbb{R}$. -/
theorem exists_nontrivial_not_isHemicompact : ∃ s : Set ℝ, s.Nontrivial ∧ ¬ IsHemicompact s := by
  refine ⟨range ((↑) : ℚ → ℝ), ⟨0, ⟨0, Rat.cast_zero⟩, 1, ⟨1, Rat.cast_one⟩, zero_ne_one⟩, ?_⟩
  rw [← image_univ, ← Rat.isDenseEmbedding_coe_real.isEmbedding.isHemicompact_iff,
    isHemicompact_univ_iff]
  exact Rat.not_hemicompactSpace

/-- There exists a nontrivial hemicompact topological space, witnessed by $\mathbb{R}$. -/
theorem exists_nontrivial_hemicompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ @HemicompactSpace X t :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance⟩

/-- There exists a nontrivial $\sigma$-compact, metrizable, second-countable topological space that
is not hemicompact, witnessed by $\mathbb{Q}$. -/
theorem exists_nontrivial_sigmaCompact_not_hemicompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @SigmaCompactSpace X t ∧ @MetrizableSpace X t ∧
        @SecondCountableTopology X t ∧ ¬ @HemicompactSpace X t :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Rat.not_hemicompactSpace⟩

end RatAndWitnesses

namespace TopologicalSpace

section CountableIntervalStar

private lemma isQuotientMap_compactlyCoherentSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactlyCoherentSpace X] {f : X → Y} (hf : IsQuotientMap f) :
    CompactlyCoherentSpace Y := by
  refine CompactlyCoherentSpace.of_isOpen fun s hs ↦
    hf.isOpen_preimage.mp <| CompactlyCoherentSpace.isOpen_iff.mpr fun K hK ↦ ?_
  have hg : Continuous ((mapsTo_image f K).restrict f K (f '' K)) :=
    hf.continuous.continuousOn.mapsToRestrict (mapsTo_image f K)
  exact (hs (f '' K) (hK.image hf.continuous)).preimage hg

private lemma isClosed_prod_nat_of_slices {Y : Type*} [TopologicalSpace Y] {A : Set (ℕ × Y)}
    (hA : ∀ m : ℕ, IsClosed (Prod.mk m ⁻¹' A)) : IsClosed A := by
  rw [← isOpen_compl_iff]
  have hcov : Aᶜ = ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ (Prod.mk m ⁻¹' A)ᶜ := by
    ext ⟨m, y⟩
    simp
  rw [hcov]
  exact isOpen_iUnion fun m ↦ (isOpen_discrete {m}).prod (hA m).isOpen_compl

/-- Setoid on $\mathbb{N} \times [0, 1]$ identifying $(n, 0)$ with $(m, 0)$ for all
$n, m \in \mathbb{N}$ while leaving positive-coordinate points distinct. -/
def countableIntervalStarSetoid : Setoid (ℕ × I) where
  r p q := p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 = 0)
  iseqv := {
    refl p := ⟨rfl, Or.inl rfl⟩
    symm {p q} h := ⟨h.1.symm, h.2.imp Eq.symm fun hp0 ↦ h.1.symm.trans hp0⟩
    trans {p q r} h₁ h₂ := ⟨h₁.1.trans h₂.1, by
      rcases h₁.2 with hpq | hp0
      · exact h₂.2.imp (hpq.trans ·) (h₁.1.trans ·)
      · exact Or.inr hp0⟩
  }

lemma countableIntervalStarSetoid_rel_def (p q : ℕ × I) :
    countableIntervalStarSetoid.r p q = (p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 = 0)) := by rfl

@[simp, grind =]
lemma countableIntervalStarSetoid_rel {p q : ℕ × I} :
    countableIntervalStarSetoid.r p q ↔ p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 = 0) := by rfl

/-- The *countable bouquet of unit intervals* $S_\omega := (\mathbb{N} \times [0, 1]) / {\sim}$,
obtained from $\mathbb{N} \times [0, 1]$ by collapsing $\mathbb{N} \times \{0\}$ to a single
vertex and equipped with the quotient topology. -/
abbrev CountableIntervalStar : Type := Quotient countableIntervalStarSetoid

namespace CountableIntervalStar

/-- Canonical quotient map $\pi : \mathbb{N} \times [0, 1] \to S_\omega$. -/
def mk (p : ℕ × I) : CountableIntervalStar := Quotient.mk countableIntervalStarSetoid p

lemma mk_def (p : ℕ × I) : mk p = Quotient.mk countableIntervalStarSetoid p := by rfl

@[simp, grind =]
lemma mk_eq_mk_iff {p q : ℕ × I} :
    mk p = mk q ↔ p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 = 0) := Quotient.eq

/-- The quotient map `CountableIntervalStar.mk` is continuous. -/
theorem continuous_mk : Continuous mk := continuous_quotient_mk'

/-- The quotient map `CountableIntervalStar.mk` is a topological quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap mk := isQuotientMap_quotient_mk'

/-- The central vertex $v_0 := \pi(0, 0)$ of `CountableIntervalStar`. -/
def vertex : CountableIntervalStar := mk (0, 0)

lemma vertex_def : vertex = mk (0, 0) := by rfl

@[simp, grind =]
lemma mk_zero (n : ℕ) : mk (n, 0) = vertex := mk_eq_mk_iff.mpr ⟨rfl, Or.inr rfl⟩

/-- The $k$-th branch coordinate projection $\mathrm{coord}_k : S_\omega \to \mathbb{R}$, sending
$\pi(n, t)$ to $t \in \mathbb{R}$ when $n = k$ and to $0$ otherwise. -/
def coord (k : ℕ) : CountableIntervalStar → ℝ := Quotient.lift (s := countableIntervalStarSetoid)
    (fun p : ℕ × I ↦ if p.1 = k then (p.2 : ℝ) else 0)
    fun p q h ↦ by
      rcases h with ⟨ht, hnq | hp0⟩
      · simp [hnq, ht]
      · have hq0 : q.2 = 0 := ht.symm.trans hp0
        simp [hp0, hq0]

lemma coord_def (k : ℕ) :
    coord k = Quotient.lift (s := countableIntervalStarSetoid)
      (fun p : ℕ × I ↦ if p.1 = k then (p.2 : ℝ) else 0)
      (fun p q h ↦ by
        rcases h with ⟨ht, hnq | hp0⟩
        · simp [hnq, ht]
        · have hq0 : q.2 = 0 := ht.symm.trans hp0
          simp [hp0, hq0]) := by rfl

@[simp, grind =]
lemma coord_mk (k : ℕ) (p : ℕ × I) :
    coord k (mk p) = if p.1 = k then (p.2 : ℝ) else 0 := by rfl

@[simp, grind =]
lemma coord_vertex (k : ℕ) : coord k vertex = 0 := by
  rw [vertex_def, coord_mk]
  simp

/-- Every branch coordinate projection `coord k : CountableIntervalStar → ℝ` is continuous. -/
theorem continuous_coord (k : ℕ) : Continuous (coord k) := by
  refine Continuous.quotient_lift ?_ _
  have heq : (fun p : ℕ × I ↦ if p.1 = k then (p.2 : ℝ) else 0) =
      fun p : ℕ × I ↦ (if p.1 = k then (1 : ℝ) else 0) * (p.2 : ℝ) := by
    ext ⟨n, t⟩
    split_ifs <;> simp
  rw [heq]
  refine Continuous.mul ?_ continuous_snd.subtypeVal
  exact (continuous_of_discreteTopology (f := fun n : ℕ ↦ if n = k then (1 : ℝ) else 0)).comp
    continuous_fst

/-- The bundled coordinate evaluation `x ↦ (fun k ↦ coord k x)` into `ℕ → ℝ` is injective. -/
theorem coord_injective : Injective (fun x : CountableIntervalStar ↦ fun k : ℕ ↦ coord k x) := by
  intro x y h
  refine Quotient.inductionOn₂ x y (fun ⟨n, t⟩ ⟨m, u⟩ h ↦ ?_) h
  change (fun k ↦ coord k (mk (n, t))) = (fun k ↦ coord k (mk (m, u))) at h
  by_cases ht0 : t = 0
  · subst ht0
    have hm := congrFun h m
    simp only [coord_mk, ↓reduceIte] at hm
    have hm0 : (0 : ℝ) = (u : ℝ) := by split_ifs at hm <;> exact hm
    have hu0 : u = 0 := Subtype.ext hm0.symm
    subst hu0
    exact Quotient.sound ⟨rfl, Or.inr rfl⟩
  · have hn := congrFun h n
    simp only [coord_mk, ↓reduceIte] at hn
    have hmn : m = n := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hn
      exact ht0 (Subtype.ext hn)
    subst hmn
    simp only [↓reduceIte] at hn
    have htu : t = u := Subtype.ext hn
    subst htu
    rfl

/-- The countable bouquet of unit intervals is nontrivial. -/
instance instNontrivial : Nontrivial CountableIntervalStar := by
  refine ⟨⟨vertex, mk (0, 1), fun h ↦ ?_⟩⟩
  have h01 := congrArg (coord 0) h
  simp at h01

/-- The countable bouquet of unit intervals is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space CountableIntervalStar :=
  T2Space.of_injective_continuous coord_injective (continuous_pi continuous_coord)

/-- The countable bouquet of unit intervals is compactly coherent (`CompactlyCoherentSpace`). -/
instance instCompactlyCoherentSpace : CompactlyCoherentSpace CountableIntervalStar :=
  isQuotientMap_compactlyCoherentSpace isQuotientMap_mk

/-- The finite sub-bouquet $K_N := \pi(\{k \in \mathbb{N} \mid k < N\} \times [0, 1])$ of the first
$N$ branches in `CountableIntervalStar`. -/
def finBouquet (N : ℕ) : Set CountableIntervalStar := mk '' ({n : ℕ | n < N} ×ˢ univ)

lemma finBouquet_def (N : ℕ) : finBouquet N = mk '' ({n : ℕ | n < N} ×ˢ univ) := by rfl

/-- Every finite sub-bouquet `finBouquet N` is compact in `CountableIntervalStar`. -/
theorem isCompact_finBouquet (N : ℕ) : IsCompact (finBouquet N) :=
  (((finite_lt_nat N).isCompact).prod isCompact_univ).image continuous_mk

/-- The central vertex belongs to `finBouquet (N + 1)` for every $N \in \mathbb{N}$. -/
theorem vertex_mem_finBouquet_succ (N : ℕ) : vertex ∈ finBouquet (N + 1) :=
  ⟨(0, 0), ⟨Nat.zero_lt_succ N, trivial⟩, rfl⟩

/-- Away from the vertex ($t \neq 0$), a branch point $\pi(n, t)$ lies in `finBouquet N` if and
only if $n < N$. -/
@[simp, grind =]
theorem mk_mem_finBouquet_iff_of_ne_zero {n N : ℕ} {t : I} (ht : t ≠ 0) :
    mk (n, t) ∈ finBouquet N ↔ n < N := by
  constructor
  · rintro ⟨⟨k, s⟩, ⟨hk, -⟩, heq⟩
    rcases mk_eq_mk_iff.mp heq with ⟨hst, rfl | hs0⟩
    · exact hk
    · exact absurd (hst.symm.trans hs0) ht
  · exact fun hn ↦ ⟨(n, t), ⟨hn, trivial⟩, rfl⟩

/-- Every compact subset $L \subseteq S_\omega$ is contained in `finBouquet N` for some
$N \in \mathbb{N}$. -/
theorem exists_subset_finBouquet {L : Set CountableIntervalStar} (hL : IsCompact L) :
    ∃ N, L ⊆ finBouquet N := by
  classical
  let B : Set ℕ := {n : ℕ | ∃ t : I, t ≠ 0 ∧ mk (n, t) ∈ L}
  by_cases hBf : B.Finite
  · obtain ⟨M, hM⟩ := hBf.bddAbove
    refine ⟨M + 1, fun x hxL ↦ ?_⟩
    obtain ⟨⟨n, t⟩, rfl⟩ := Quotient.exists_rep x
    change mk (n, t) ∈ L at hxL
    change mk (n, t) ∈ finBouquet (M + 1)
    by_cases ht0 : t = 0
    · subst ht0
      rw [mk_zero]
      exact vertex_mem_finBouquet_succ M
    · have hnB : n ∈ B := ⟨t, ht0, hxL⟩
      exact (mk_mem_finBouquet_iff_of_ne_zero ht0).mpr (Nat.lt_succ_of_le (hM hnB))
  · exfalso
    have hBinf : B.Infinite := hBf
    choose t ht0 htL using fun n : B ↦ n.property
    let g : B → CountableIntervalStar := fun n ↦ mk (n.val, t n)
    have hginj : Injective g := fun a b hab ↦ by
      rcases mk_eq_mk_iff.mp hab with ⟨-, hab' | ha0⟩
      · exact Subtype.ext hab'
      · exact absurd ha0 (ht0 a)
    have : Infinite B := hBinf.to_subtype
    have hSinf : (range g).Infinite := infinite_range_of_injective hginj
    have hclosed : ∀ T ⊆ range g, IsClosed T := fun T hTS ↦ by
      rw [← isQuotientMap_mk.isClosed_preimage]
      refine isClosed_prod_nat_of_slices fun m ↦ ?_
      refine (Set.Subsingleton.finite fun u₁ hu₁ u₂ hu₂ ↦ ?_).isClosed
      obtain ⟨n₁, hn₁⟩ := hTS hu₁
      obtain ⟨n₂, hn₂⟩ := hTS hu₂
      change g n₁ = mk (m, u₁) at hn₁
      change g n₂ = mk (m, u₂) at hn₂
      rcases mk_eq_mk_iff.mp hn₁ with ⟨htu₁, hnm₁ | ht0₁⟩
      · rcases mk_eq_mk_iff.mp hn₂ with ⟨htu₂, hnm₂ | ht0₂⟩
        · have hn_eq : n₁ = n₂ := Subtype.ext (hnm₁.trans hnm₂.symm)
          exact htu₁.symm.trans ((congrArg t hn_eq).trans htu₂)
        · exact absurd ht0₂ (ht0 n₂)
      · exact absurd ht0₁ (ht0 n₁)
    exact hSinf (hL.finite_of_forall_isClosed (range_subset_iff.mpr htL) hclosed)

/-- The countable bouquet of unit intervals is hemicompact (`HemicompactSpace`). -/
instance instHemicompactSpace : HemicompactSpace CountableIntervalStar where
  exists_isCompact_cofinal := ⟨finBouquet, isCompact_finBouquet, fun _ hL ↦
    exists_subset_finBouquet hL⟩

/-- The countable bouquet of unit intervals is not weakly locally compact, because no neighborhood
of `vertex` is contained in finitely many branches. -/
theorem not_weaklyLocallyCompactSpace : ¬ WeaklyLocallyCompactSpace CountableIntervalStar := by
  intro _
  obtain ⟨W, hWc, hWnhds⟩ := exists_compact_mem_nhds vertex
  obtain ⟨N, hWN⟩ := exists_subset_finBouquet hWc
  have hcont : Continuous (fun u : I ↦ mk (N, u)) :=
    continuous_mk.comp (continuous_const.prodMk continuous_id)
  have h0 : mk (N, 0) = vertex := mk_zero N
  have hpre : (fun u : I ↦ mk (N, u)) ⁻¹' W ∈ 𝓝 (0 : I) := hcont.continuousAt (h0.symm ▸ hWnhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  let u₀ : I := ⟨δ, hδ_pos.le, min_le_right _ _⟩
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hδ_pos.ne' (congrArg Subtype.val h)
  have hu₀_ball : u₀ ∈ Metric.ball (0 : I) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Set.Icc.coe_zero, Real.dist_eq, sub_zero,
      abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hmem : mk (N, u₀) ∈ finBouquet N := hWN (hball hu₀_ball)
  exact Nat.lt_irrefl N ((mk_mem_finBouquet_iff_of_ne_zero hu₀_ne).mp hmem)

end CountableIntervalStar

/-- There exists a nontrivial Hausdorff, compactly coherent, hemicompact topological space that is
not weakly locally compact, witnessed by `CountableIntervalStar`. -/
theorem exists_hemicompactSpace_not_weaklyLocallyCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @T2Space X t ∧ @CompactlyCoherentSpace X t ∧
        @HemicompactSpace X t ∧ ¬ @WeaklyLocallyCompactSpace X t :=
  ⟨CountableIntervalStar, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, CountableIntervalStar.not_weaklyLocallyCompactSpace⟩

end CountableIntervalStar

end TopologicalSpace

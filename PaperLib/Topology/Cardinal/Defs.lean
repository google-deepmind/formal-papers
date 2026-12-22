module

public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.Topology.Sequences

import Mathlib.SetTheory.Cardinal.Basic

/-!
# Countable Tightness, Topological Networks, and the Suslin Property

This module develops countable tightness (`TopologicalSpace.IsCountablyTight`,
`TopologicalSpace.IsCountablyTightFor`), topological networks
(`TopologicalSpace.IsTopologicalNetwork`), and the Suslin property $c(X) \le \aleph_0$
(`TopologicalSpace.HasSuslinProperty`), together with preservation under inducing maps,
homeomorphisms, and subspaces, sufficient conditions from countability axioms, open-network and
union characterizations of `TopologicalSpace.IsTopologicalBasis`, continuous-surjection
monotonicity of $c$ and $\hat{c}$, and `TopologicalSpace.fortissimoSetNatTopology` alongside
domain-authentic witnesses on $\mathbb{R}$ and $\mathcal{P}(\mathbb{N})$.

## Main declarations

- `TopologicalSpace.IsCountablyTight`, `TopologicalSpace.IsCountablyTightFor`,
  `Topology.IsInducing.isCountablyTight`, `Homeomorph.isCountablyTight_iff`,
  `TopologicalSpace.isCountablyTight_subtype`, `TopologicalSpace.isCountablyTightFor_subtype`,
  `TopologicalSpace.isCountablyTight_of_frechetUrysohnSpace`,
  `TopologicalSpace.isCountablyTight_of_firstCountableTopology`,
  `TopologicalSpace.isCountablyTight_of_secondCountableTopology`: countable tightness and its
  hereditary and countability properties.
- `TopologicalSpace.IsTopologicalNetwork`,
  `TopologicalSpace.IsTopologicalBasis.isTopologicalNetwork`,
  `TopologicalSpace.isTopologicalBasis_iff_isOpen_and_isTopologicalNetwork`,
  `TopologicalSpace.isTopologicalNetwork_iff_sUnion_eq`,
  `TopologicalSpace.isTopologicalBasis_iff_isOpen_and_sUnion_eq`,
  `Homeomorph.isTopologicalNetwork_image`, `Homeomorph.isTopologicalNetwork_image_iff`:
  topological networks, open-network and union characterizations of bases, and homeomorphism
  transfer.
- `TopologicalSpace.HasSuslinProperty`,
  `TopologicalSpace.isCellularFamily_preimage_of_continuous_surjective`,
  `TopologicalSpace.cellularity_le_of_continuous_surjective`,
  `TopologicalSpace.cellularityHat_le_of_continuous_surjective`,
  `TopologicalSpace.HasSuslinProperty.of_continuous_surjective`,
  `Homeomorph.hasSuslinProperty_iff`,
  `TopologicalSpace.HasSuslinProperty.of_secondCountableTopology`: the Suslin property and
  continuous-surjection monotonicity of cellularity invariants.
- `TopologicalSpace.fortissimoSetNatTopology`,
  `TopologicalSpace.not_isCountablyTightFor_fortissimoSetNatTopology`,
  `TopologicalSpace.not_isCountablyTight_fortissimoSetNatTopology`,
  `TopologicalSpace.not_hasSuslinProperty_fortissimoSetNatTopology`,
  `TopologicalSpace.isCountablyTight_real`, `TopologicalSpace.isTopologicalNetwork_opens_real`,
  `TopologicalSpace.not_isTopologicalNetwork_singleton_Ioo_real`,
  `TopologicalSpace.hasSuslinProperty_real`: Fortissimo counterexample on
  $\mathcal{P}(\mathbb{N})$ and nontrivial positive and negative witnesses on $\mathbb{R}$.
-/

@[expose] public section

namespace TopologicalSpace

section CountableTightness

open Set Filter Topology

/-- A topological space $X$ has *countable tightness* if every point $x \in \overline{A}$
($A \subseteq X$) lies in the closure of some countable subset $B \subseteq A$. -/
def IsCountablyTight (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃A : Set X⦄ ⦃x : X⦄, x ∈ closure A → ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ x ∈ closure B

@[simp, grind =]
lemma isCountablyTight_iff {X : Type*} [TopologicalSpace X] :
    IsCountablyTight X ↔
      ∀ ⦃A : Set X⦄ ⦃x : X⦄, x ∈ closure A → ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ x ∈ closure B :=
  Iff.rfl

/-- In a space with countable tightness, every $x \in \overline{A}$ lies in the closure of a
countable subset $B \subseteq A$. -/
lemma IsCountablyTight.exists_countable_subset_closure {X : Type*} [TopologicalSpace X]
    (h : IsCountablyTight X) {A : Set X} {x : X} (hx : x ∈ closure A) :
    ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ x ∈ closure B :=
  h hx

/-- Explicit-topology formulation of `TopologicalSpace.IsCountablyTight` for a topology $\tau$ on
$X$. -/
def IsCountablyTightFor {X : Type*} (τ : TopologicalSpace X) : Prop :=
  @IsCountablyTight X τ

lemma isCountablyTightFor_def {X : Type*} (τ : TopologicalSpace X) :
    IsCountablyTightFor τ = @IsCountablyTight X τ :=
  rfl

@[simp, grind =]
lemma isCountablyTightFor_iff {X : Type*} {τ : TopologicalSpace X} :
    IsCountablyTightFor τ ↔
      ∀ ⦃A : Set X⦄ ⦃x : X⦄,
        x ∈ @closure X τ A → ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ x ∈ @closure X τ B :=
  Iff.rfl

/-- Explicit-topology projection from `TopologicalSpace.IsCountablyTightFor`. -/
lemma IsCountablyTightFor.exists_countable_subset_closure {X : Type*} {τ : TopologicalSpace X}
    (h : IsCountablyTightFor τ) {A : Set X} {x : X} (hx : x ∈ @closure X τ A) :
    ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ x ∈ @closure X τ B :=
  h hx

section Inducing

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If $f : X \to Y$ is a topological inducing map and $Y$ has countable tightness, then $X$ has
countable tightness. -/
theorem _root_.Topology.IsInducing.isCountablyTight {f : X → Y} (hf : IsInducing f)
    (hY : IsCountablyTight Y) : IsCountablyTight X := by
  intro A x hx
  rw [hf.closure_eq_preimage_closure_image, mem_preimage] at hx
  obtain ⟨B', hB'A, hB'c, hxB'⟩ := hY hx
  classical
  choose g hgA hgf using fun y (hy : y ∈ B') ↦ hB'A hy
  have : Countable B' := hB'c.to_subtype
  refine ⟨range (fun y : B' ↦ g y.val y.property), range_subset_iff.mpr fun y ↦ hgA y.val
      y.property,
    countable_range _, ?_⟩
  rw [hf.closure_eq_preimage_closure_image, mem_preimage]
  refine closure_mono ?_ hxB'
  exact fun y hy ↦ ⟨g y hy, ⟨⟨y, hy⟩, rfl⟩, hgf y hy⟩

/-- Homeomorphic topological spaces simultaneously satisfy or fail
`TopologicalSpace.IsCountablyTight`. -/
theorem _root_.Homeomorph.isCountablyTight_iff (e : X ≃ₜ Y) :
    IsCountablyTight X ↔ IsCountablyTight Y :=
  ⟨e.symm.isInducing.isCountablyTight, e.isInducing.isCountablyTight⟩

/-- Every subspace $S \subseteq X$ of a space $X$ with countable tightness has countable tightness
in the induced subspace topology. -/
theorem isCountablyTight_subtype (hX : IsCountablyTight X) (S : Set X) : IsCountablyTight S :=
  IsInducing.subtypeVal.isCountablyTight hX

end Inducing

/-- Explicit-topology subspace heredity for `TopologicalSpace.IsCountablyTightFor`. -/
lemma isCountablyTightFor_subtype {Z : Type*} {τ : TopologicalSpace Z}
    (hτ : IsCountablyTightFor τ) (S : Set Z) :
    IsCountablyTightFor (τ.induced (Subtype.val : S → Z)) := by
  let : TopologicalSpace Z := τ
  exact isCountablyTight_subtype hτ S

/-- Every Fréchet–Urysohn space has countable tightness. -/
theorem isCountablyTight_of_frechetUrysohnSpace (X : Type*) [TopologicalSpace X]
    [FrechetUrysohnSpace X] : IsCountablyTight X := by
  intro A x hx
  obtain ⟨u, huA, hux⟩ := mem_closure_iff_seq_limit.mp hx
  exact ⟨range u, range_subset_iff.mpr huA, countable_range u,
    mem_closure_of_tendsto hux (Eventually.of_forall fun n ↦ mem_range_self n)⟩

/-- Every first-countable topological space has countable tightness. -/
lemma isCountablyTight_of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] : IsCountablyTight X :=
  isCountablyTight_of_frechetUrysohnSpace X

/-- Every second-countable topological space has countable tightness. -/
lemma isCountablyTight_of_secondCountableTopology (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] : IsCountablyTight X :=
  isCountablyTight_of_firstCountableTopology X

end CountableTightness

section TopologicalNetworks

open Set

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{N}$ of subsets of a topological space $X$ is a *topological network* if for
every open set $U \subseteq X$ and every $x \in U$, there exists $N \in \mathcal{N}$ with
$x \in N \subseteq U$. -/
def IsTopologicalNetwork (𝒩 : Set (Set X)) : Prop :=
  ∀ ⦃U : Set X⦄, IsOpen U → ∀ x ∈ U, ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ U

@[simp, grind =]
lemma isTopologicalNetwork_iff {𝒩 : Set (Set X)} :
    IsTopologicalNetwork 𝒩 ↔ ∀ ⦃U : Set X⦄, IsOpen U → ∀ x ∈ U, ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ U :=
  Iff.rfl

/-- Any open neighborhood $U$ of $x \in X$ contains some $N \in \mathcal{N}$ with $x \in N$. -/
lemma IsTopologicalNetwork.exists_mem_subset {𝒩 : Set (Set X)} (h𝒩 : IsTopologicalNetwork 𝒩)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) : ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ U :=
  h𝒩 hU x hx

/-- Every topological basis $\mathcal{B}$ of $X$ is a topological network on $X$. -/
theorem IsTopologicalBasis.isTopologicalNetwork {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ) :
    IsTopologicalNetwork ℬ :=
  fun _ hU _ hx ↦ hℬ.exists_subset_of_mem_open hx hU

/-- A family $\mathcal{B}$ of subsets of $X$ is a topological basis if and only if every
$B \in \mathcal{B}$ is open in $X$ and $\mathcal{B}$ is a topological network on $X$. -/
theorem isTopologicalBasis_iff_isOpen_and_isTopologicalNetwork {ℬ : Set (Set X)} :
    IsTopologicalBasis ℬ ↔ (∀ B ∈ ℬ, IsOpen B) ∧ IsTopologicalNetwork ℬ :=
  ⟨fun hℬ ↦ ⟨fun _ hB ↦ hℬ.isOpen hB, hℬ.isTopologicalNetwork⟩,
    fun ⟨hopen, hnet⟩ ↦
      isTopologicalBasis_of_isOpen_of_nhds hopen fun x _ hx hU ↦ hnet hU x hx⟩

/-- Upward monotonicity of `TopologicalSpace.IsTopologicalNetwork` under family inclusion. -/
lemma IsTopologicalNetwork.mono {𝒩 ℳ : Set (Set X)} (h𝒩 : IsTopologicalNetwork 𝒩)
    (hsub : 𝒩 ⊆ ℳ) : IsTopologicalNetwork ℳ :=
  fun _ hU x hx ↦ let ⟨N, hN, hxN, hNU⟩ := h𝒩 hU x hx; ⟨N, hsub hN, hxN, hNU⟩

/-- The full power set $\mathcal{P}(X)$ is a topological network on $X$. -/
lemma isTopologicalNetwork_univ : IsTopologicalNetwork (Set.univ : Set (Set X)) :=
  fun U _ _ hx ↦ ⟨U, trivial, hx, Set.Subset.rfl⟩

/-- The family of all singleton subsets $\{\{x\} \mid x \in X\}$ is a topological network on $X$. -/
lemma isTopologicalNetwork_range_singleton :
    IsTopologicalNetwork (Set.range fun x : X ↦ ({x} : Set X)) :=
  fun _ _ x hx ↦ ⟨{x}, ⟨x, rfl⟩, rfl, Set.singleton_subset_iff.mpr hx⟩

/-- Union characterization of `TopologicalSpace.IsTopologicalNetwork`: $\mathcal{N}$ is a
topological network on $X$ if and only if every open set $U \subseteq X$ equals the union of all
members of $\mathcal{N}$ contained in $U$. -/
theorem isTopologicalNetwork_iff_sUnion_eq {𝒩 : Set (Set X)} :
    IsTopologicalNetwork 𝒩 ↔ ∀ ⦃U : Set X⦄, IsOpen U → U = ⋃₀ {N : Set X | N ∈ 𝒩 ∧ N ⊆ U} := by
  refine ⟨fun h𝒩 U hU ↦ Subset.antisymm (fun x hx ↦ ?_) ?_, fun h U hU x hx ↦ ?_⟩
  · obtain ⟨N, hN, hxN, hNU⟩ := h𝒩 hU x hx
    exact ⟨N, ⟨hN, hNU⟩, hxN⟩
  · rintro x ⟨N, ⟨-, hNU⟩, hxN⟩
    exact hNU hxN
  · rw [h hU] at hx
    rcases hx with ⟨N, ⟨hN, hNU⟩, hxN⟩
    exact ⟨N, hN, hxN, hNU⟩

/-- Union characterization of `TopologicalSpace.IsTopologicalBasis`: $\mathcal{B}$ is a topological
basis of $X$ if and only if every $B \in \mathcal{B}$ is open and every open set $U \subseteq X$
equals the union of all members of $\mathcal{B}$ contained in $U$. -/
theorem isTopologicalBasis_iff_isOpen_and_sUnion_eq {ℬ : Set (Set X)} :
    IsTopologicalBasis ℬ ↔
      (∀ B ∈ ℬ, IsOpen B) ∧ ∀ ⦃U : Set X⦄, IsOpen U → U = ⋃₀ {B : Set X | B ∈ ℬ ∧ B ⊆ U} := by
  rw [isTopologicalBasis_iff_isOpen_and_isTopologicalNetwork, isTopologicalNetwork_iff_sUnion_eq]

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ maps a topological network on $X$ to a
topological network on $Y$. -/
theorem _root_.Homeomorph.isTopologicalNetwork_image {Y : Type*} [TopologicalSpace Y]
    (e : X ≃ₜ Y) {𝒩 : Set (Set X)} (h𝒩 : IsTopologicalNetwork 𝒩) :
    IsTopologicalNetwork ((Set.image e) '' 𝒩) := by
  intro V hV y hyV
  obtain ⟨N, hN, hxy, hNV⟩ := h𝒩 (hV.preimage e.continuous) (e.symm y) (by simpa using hyV)
  exact ⟨e '' N, mem_image_of_mem _ hN, ⟨e.symm y, hxy, e.apply_symm_apply y⟩,
    image_subset_iff.mpr hNV⟩

/-- Under a homeomorphism $e : X \simeq_t Y$, `(Set.image e) '' 𝒩` is a topological network on $Y$
if and only if $\mathcal{N}$ is a topological network on $X$. -/
lemma _root_.Homeomorph.isTopologicalNetwork_image_iff {Y : Type*} [TopologicalSpace Y]
    (e : X ≃ₜ Y) {𝒩 : Set (Set X)} :
    IsTopologicalNetwork ((Set.image e) '' 𝒩) ↔ IsTopologicalNetwork 𝒩 := by
  refine ⟨fun h ↦ ?_, e.isTopologicalNetwork_image⟩
  have heq : (Set.image e.symm) '' ((Set.image e) '' 𝒩) = 𝒩 := by
    rw [← image_comp, (by ext s; simp : (Set.image e.symm ∘ Set.image e) = id), image_id]
  exact heq ▸ e.symm.isTopologicalNetwork_image h

end TopologicalNetworks

section SuslinProperty

open Set Cardinal Function

/-- Preimage under any continuous surjection $f : K \to X$ maps a cellular family in $X$ to a
cellular family in $K$. -/
theorem isCellularFamily_preimage_of_continuous_surjective {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] {f : K → X} (hf_cont : Continuous f) (hf_surj : Surjective f)
    {C : Set (Set X)} (hC : IsCellularFamily C) :
    IsCellularFamily ((Set.preimage f) '' C) := by
  refine isCellularFamily_iff.mpr ⟨fun U hU ↦ ?_, fun U₁ hU₁ U₂ hU₂ hne ↦ ?_⟩
  · rcases hU with ⟨V, hV, rfl⟩
    exact ⟨(hC.isOpen hV).preimage hf_cont, (hC.nonempty hV).preimage hf_surj⟩
  · rcases hU₁ with ⟨V₁, hV₁, rfl⟩
    rcases hU₂ with ⟨V₂, hV₂, rfl⟩
    exact (hC.pairwiseDisjoint hV₁ hV₂ fun h ↦ hne (congr_arg (Set.preimage f) h)).preimage f

universe u

/-- A topological space $X$ has the *Suslin property* (or *countable chain condition*) if its
cellularity satisfies $c(X) \le \aleph_0$. -/
def HasSuslinProperty (X : Type u) [TopologicalSpace X] : Prop :=
  cellularity X ≤ Cardinal.aleph0

@[simp, grind =]
lemma hasSuslinProperty_iff {X : Type u} [TopologicalSpace X] :
    HasSuslinProperty X ↔ cellularity X ≤ Cardinal.aleph0 :=
  Iff.rfl

section Surjection

variable {K X : Type u} [TopologicalSpace K] [TopologicalSpace X]

/-- If $f : K \to X$ is a continuous surjection between spaces in the same universe, then
$c(X) \le c(K)$. -/
theorem cellularity_le_of_continuous_surjective {f : K → X} (hf_cont : Continuous f)
    (hf_surj : Surjective f) : cellularity X ≤ cellularity K := by
  rw [cellularity_def X]
  refine csSup_le (nonempty_cellularity_set X) ?_
  rintro κ ⟨C, hC, rfl⟩
  have himg := isCellularFamily_preimage_of_continuous_surjective hf_cont hf_surj hC
  exact Cardinal.mk_image_eq hf_surj.preimage_injective ▸
    card_le_cellularity_of_isCellularFamily himg

/-- If $f : K \to X$ is a continuous surjection between spaces in the same universe, then
$\hat{c}(X) \le \hat{c}(K)$. -/
theorem cellularityHat_le_of_continuous_surjective {f : K → X} (hf_cont : Continuous f)
    (hf_surj : Surjective f) : cellularityHat X ≤ cellularityHat K := by
  rw [cellularityHat_def X, cellularityHat_def K]
  refine le_csInf (nonempty_cellularityHat_set K) fun κ hno ↦
    csInf_le (bddBelow_cellularityHat_set X) ?_
  rintro ⟨C, hC, rfl⟩
  exact hno ⟨(Set.preimage f) '' C,
    isCellularFamily_preimage_of_continuous_surjective hf_cont hf_surj hC,
    Cardinal.mk_image_eq hf_surj.preimage_injective⟩

/-- `TopologicalSpace.HasSuslinProperty` transfers along continuous surjections $f : K \to X$
between spaces in the same universe. -/
theorem HasSuslinProperty.of_continuous_surjective (hK : HasSuslinProperty K) {f : K → X}
    (hf_cont : Continuous f) (hf_surj : Surjective f) : HasSuslinProperty X :=
  hasSuslinProperty_iff.mpr <|
    (cellularity_le_of_continuous_surjective hf_cont hf_surj).trans (hasSuslinProperty_iff.mp hK)

/-- Homeomorphic topological spaces in the same universe simultaneously satisfy or fail
`TopologicalSpace.HasSuslinProperty`. -/
theorem _root_.Homeomorph.hasSuslinProperty_iff (e : K ≃ₜ X) :
    HasSuslinProperty K ↔ HasSuslinProperty X :=
  ⟨fun hK ↦ hK.of_continuous_surjective e.continuous e.surjective,
    fun hX ↦ hX.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

end Surjection

/-- Every second-countable topological space satisfies `TopologicalSpace.HasSuslinProperty`. -/
theorem HasSuslinProperty.of_secondCountableTopology (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] : HasSuslinProperty X := by
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis X
  have : Countable B := hBcnt.to_subtype
  exact hasSuslinProperty_iff.mpr <|
    (cellularity_le_piWeight X).trans <|
      (piWeight_le_topologicalWeight X).trans <|
        (topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans Cardinal.mk_le_aleph0

end SuslinProperty

section FortissimoCounterexample

open Set Cardinal

/-- The one-point cocountable (Fortissimo) topology on $\mathcal{P}(\mathbb{N})$ centered at
$\emptyset$, in which $U \subseteq \mathcal{P}(\mathbb{N})$ is open if and only if
$\emptyset \notin U$ or $U^{\mathrm{c}}$ is countable. -/
@[instance_reducible]
def fortissimoSetNatTopology : TopologicalSpace (Set ℕ) where
  IsOpen U := ∅ ∉ U ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with hs | hs
    · exact Or.inl fun h ↦ hs h.1
    · rcases ht with ht | ht
      · exact Or.inl fun h ↦ ht h.2
      · rw [compl_inter]
        exact Or.inr (hs.union ht)
  isOpen_sUnion S hS := by
    by_cases h : ∅ ∈ ⋃₀ S
    · rcases mem_sUnion.mp h with ⟨s, hsS, h0s⟩
      rcases hS s hsS with hns | hsc
      · exact (hns h0s).elim
      · exact Or.inr (hsc.mono (compl_subset_compl.mpr (subset_sUnion_of_mem hsS)))
    · exact Or.inl h

@[simp, grind =]
lemma isOpen_fortissimoSetNatTopology {U : Set (Set ℕ)} :
    @IsOpen (Set ℕ) fortissimoSetNatTopology U ↔ ∅ ∉ U ∨ Uᶜ.Countable :=
  Iff.rfl

/-- The one-point cocountable topology `TopologicalSpace.fortissimoSetNatTopology` on
$\mathcal{P}(\mathbb{N})$ does not satisfy `TopologicalSpace.IsCountablyTightFor`. -/
theorem not_isCountablyTightFor_fortissimoSetNatTopology :
    ¬ IsCountablyTightFor fortissimoSetNatTopology := by
  let : TopologicalSpace (Set ℕ) := fortissimoSetNatTopology
  intro h
  have hmem : (∅ : Set ℕ) ∈ closure ({∅}ᶜ) := by
    rw [mem_closure_iff]
    intro U hU h0U
    rcases isOpen_fortissimoSetNatTopology.mp hU with hn0 | hUc
    · exact (hn0 h0U).elim
    · by_contra hdisj
      have huniv : (univ : Set (Set ℕ)) ⊆ {∅} ∪ Uᶜ := fun x _ ↦
        (em (x = ∅)).imp mem_singleton_iff.mpr fun hx hxU ↦ hdisj ⟨x, hxU, hx⟩
      have : Countable (Set ℕ) :=
        countable_univ_iff.mp (((countable_singleton ∅).union hUc).mono huniv)
      obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
      exact Function.cantor_surjective f hf
  obtain ⟨B, hBsub, hBcnt, h0B⟩ := h.exists_countable_subset_closure hmem
  have hopen : IsOpen Bᶜ := isOpen_fortissimoSetNatTopology.mpr (Or.inr (by simpa using hBcnt))
  rcases mem_closure_iff.mp h0B Bᶜ hopen (fun h0 ↦ hBsub h0 rfl) with ⟨x, hxBc, hxB⟩
  exact hxBc hxB

/-- Equipped with `TopologicalSpace.fortissimoSetNatTopology`, $\mathcal{P}(\mathbb{N})$ does not
have countable tightness (`TopologicalSpace.IsCountablyTight`). -/
theorem not_isCountablyTight_fortissimoSetNatTopology :
    ¬ @IsCountablyTight (Set ℕ) fortissimoSetNatTopology :=
  not_isCountablyTightFor_fortissimoSetNatTopology

/-- Non-tautology witness for `TopologicalSpace.HasSuslinProperty`: $\mathcal{P}(\mathbb{N})$
equipped with `TopologicalSpace.fortissimoSetNatTopology` fails the Suslin property, witnessed by
the uncountable cellular family $\{\{s\} \mid s \subseteq \mathbb{N},\, s \ne \emptyset\}$ of
isolated singletons. -/
theorem not_hasSuslinProperty_fortissimoSetNatTopology :
    ¬ @HasSuslinProperty (Set ℕ) fortissimoSetNatTopology := by
  let : TopologicalSpace (Set ℕ) := fortissimoSetNatTopology
  rw [hasSuslinProperty_iff, not_le]
  let 𝒰 : Set (Set (Set ℕ)) := range fun s : {s : Set ℕ // s ≠ ∅} ↦ ({s.val} : Set (Set ℕ))
  have hcell : IsCellularFamily 𝒰 := by
    refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨isOpen_fortissimoSetNatTopology.mpr
        (Or.inl fun h0 ↦ s.property (mem_singleton_iff.mp h0).symm), singleton_nonempty s.val⟩
    · rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hne
      exact disjoint_singleton.mpr fun h ↦ hne (congr_arg _ h)
  have hinj : Function.Injective (fun s : {s : Set ℕ // s ≠ ∅} ↦ (⟨{s.val}, s, rfl⟩ : 𝒰)) :=
    fun s₁ s₂ h ↦ Subtype.ext (singleton_injective (congr_arg Subtype.val h))
  have hsub : (univ : Set (Set ℕ)) ⊆ {∅} ∪ {s : Set ℕ | s ≠ ∅} := fun s _ ↦ em (s = ∅)
  have hncnt : ¬ Countable {s : Set ℕ // s ≠ ∅} := fun hcnt ↦ by
    have : Countable (Set ℕ) := countable_univ_iff.mp <|
      ((countable_singleton ∅).union (countable_coe_iff.mp hcnt)).mono hsub
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf
  exact (lt_of_not_ge (mt mk_le_aleph0_iff.mp hncnt)).trans_le
    ((mk_le_of_injective hinj).trans (card_le_cellularity_of_isCellularFamily hcell))

/-- Non-vacuity witness for `TopologicalSpace.IsCountablyTight` on $\mathbb{R}$. -/
theorem isCountablyTight_real : IsCountablyTight ℝ :=
  isCountablyTight_of_secondCountableTopology ℝ

/-- Non-vacuity witness for `TopologicalSpace.IsCountablyTightFor` on $\mathbb{R}$. -/
theorem isCountablyTightFor_real : IsCountablyTightFor (inferInstance : TopologicalSpace ℝ) :=
  isCountablyTight_real

/-- Non-vacuity witness for `TopologicalSpace.IsTopologicalNetwork` on $\mathbb{R}$. -/
theorem isTopologicalNetwork_opens_real : IsTopologicalNetwork {U : Set ℝ | IsOpen U} :=
  isTopologicalBasis_opens.isTopologicalNetwork

/-- Non-tautology witness for `TopologicalSpace.IsTopologicalNetwork` on $\mathbb{R}$: the
singleton family $\{(0, 1)\}$ is not a topological network on $\mathbb{R}$. -/
theorem not_isTopologicalNetwork_singleton_Ioo_real :
    ¬ IsTopologicalNetwork ({Set.Ioo (0 : ℝ) 1} : Set (Set ℝ)) := by
  intro h
  obtain ⟨N, hN, hxN, -⟩ := h.exists_mem_subset isOpen_univ (Set.mem_univ (2 : ℝ))
  rw [Set.mem_singleton_iff] at hN
  subst hN
  linarith [hxN.2]

/-- Non-vacuity witness for `TopologicalSpace.HasSuslinProperty` on $\mathbb{R}$. -/
theorem hasSuslinProperty_real : HasSuslinProperty ℝ :=
  HasSuslinProperty.of_secondCountableTopology ℝ

end FortissimoCounterexample

end TopologicalSpace

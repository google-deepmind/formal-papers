module

public import PaperLib.Topology.Cardinal.Defs

import Mathlib.Analysis.Real.Cardinality

/-!
# Topological Cardinal Characteristics, Tightness, and Lindelöf Invariants

This module develops set-family open covers (`Set.IsOpenCover`), open neighborhood systems
(`TopologicalSpace.openNhds`), the global cardinal invariants network weight $nw(X)$
(`TopologicalSpace.networkWeight`), hereditary density $hd(X)$
(`TopologicalSpace.hereditaryDensity`), Lindelöf degree $l(X)$ (`TopologicalSpace.lindelofDegree`),
and hereditary Lindelöf degree $hl(X)$ (`TopologicalSpace.hereditaryLindelofDegree`), together with
local and global character $\chi$ (`TopologicalSpace.pointCharacter`,
`TopologicalSpace.spaceCharacter`), pseudocharacter $\psi$ (`TopologicalSpace.pointPseudocharacter`,
`TopologicalSpace.spacePseudocharacter`), and tightness $t$ (`TopologicalSpace.pointTightness`,
`TopologicalSpace.topologicalTightness`).

Every infimum and supremum is accompanied by explicit `BddBelow`, `BddAbove`, and `Nonempty` guards
on its defining cardinal set, threshold characterizations, fundamental cardinal inequalities,
empty-space evaluations, the equivalence `IsCountablyTight X ↔ topologicalTightness X ≤ ℵ₀`,
explicit-topology countable tightness properties, and the cocountable topology counterexample on
uncountable types (`TopologicalSpace.cocountableTopology`).

## Main declarations

- `Set.IsOpenCover`, `TopologicalSpace.openNhds`: open covers of a topological space by set
  families and open neighborhood systems at a point.
- `TopologicalSpace.networkWeight`, `TopologicalSpace.hereditaryDensity`,
  `TopologicalSpace.lindelofDegree`, `TopologicalSpace.hereditaryLindelofDegree`: global cardinal
  invariants $nw(X)$, $hd(X)$, $l(X)$, and $hl(X)$ with `BddBelow`, `BddAbove`, and `Nonempty`
  guards.
- `TopologicalSpace.pointCharacter`, `TopologicalSpace.spaceCharacter`,
  `TopologicalSpace.pointPseudocharacter`, `TopologicalSpace.spacePseudocharacter`,
  `TopologicalSpace.pointTightness`, `TopologicalSpace.topologicalTightness`,
  `TopologicalSpace.topologicalTightness_eq_iSup_pointTightness`: local and global character $\chi$,
  pseudocharacter $\psi$, and tightness $t$.
- `TopologicalSpace.networkWeight_le_topologicalWeight`,
  `TopologicalSpace.topologicalDensity_le_networkWeight`,
  `TopologicalSpace.hereditaryDensity_le_networkWeight`,
  `TopologicalSpace.cellularity_le_topologicalDensity`,
  `TopologicalSpace.HasSuslinProperty.of_topologicalDensity_le_aleph0`,
  `TopologicalSpace.lindelofDegree_le_networkWeight`,
  `TopologicalSpace.hereditaryLindelofDegree_le_networkWeight`,
  `TopologicalSpace.spacePseudocharacter_le_spaceCharacter`,
  `TopologicalSpace.spaceCharacter_le_topologicalWeight`,
  `TopologicalSpace.topologicalTightness_le_spaceCharacter`,
  `TopologicalSpace.isCountablyTight_iff_topologicalTightness_le_aleph0`: fundamental cardinal
  inequalities and the cardinal characterization of countable tightness.
- `TopologicalSpace.cocountableTopology`,
  `TopologicalSpace.not_isCountablyTightFor_cocountableTopology`,
  `TopologicalSpace.not_isCountablyTightFor_cocountableTopology_real`,
  `TopologicalSpace.isOpenCover_singleton_univ_real`,
  `TopologicalSpace.not_isOpenCover_singleton_Ioo_real`: cocountable counterexamples and nontrivial
  open-cover witnesses on $\mathbb{R}$.
-/

@[expose] public section

namespace Set

section OpenCover

/-- A family $\mathcal{U}$ of subsets of a topological space $X$ is an *open cover* of $X$ if every
$U \in \mathcal{U}$ is open in $X$ and $\bigcup \mathcal{U} = X$. (Placed in `Set` for dot notation
on `Set (Set X)` and to avoid colliding with Mathlib's indexed `Opens` predicate
`TopologicalSpace.IsOpenCover`.) -/
def IsOpenCover {X : Type*} [TopologicalSpace X] (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ

@[simp, grind =]
lemma isOpenCover_iff {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} :
    IsOpenCover 𝒰 ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ :=
  Iff.rfl

/-- The singleton family `{Set.univ}` is an open cover of any topological space $X$. -/
theorem isOpenCover_singleton_univ (X : Type*) [TopologicalSpace X] :
    IsOpenCover ({Set.univ} : Set (Set X)) :=
  ⟨fun _ hU ↦ (Set.mem_singleton_iff.mp hU) ▸ isOpen_univ, Set.sUnion_singleton Set.univ⟩

/-- Every member of an open cover is an open set. -/
theorem IsOpenCover.isOpen {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : IsOpenCover 𝒰) {u : Set X} (hu : u ∈ 𝒰) : IsOpen u :=
  h𝒰.1 u hu

/-- The union of an open cover equals `Set.univ`. -/
theorem IsOpenCover.sUnion_eq_univ {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : IsOpenCover 𝒰) : ⋃₀ 𝒰 = Set.univ :=
  h𝒰.2

/-- Every point of $X$ belongs to some member of an open cover of $X$. -/
theorem IsOpenCover.exists_mem {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : IsOpenCover 𝒰) (x : X) : ∃ u ∈ 𝒰, x ∈ u :=
  Set.mem_sUnion.mp (h𝒰.sUnion_eq_univ.symm ▸ Set.mem_univ x)

/-- Preimages of members of an open cover along a continuous map form an open cover. -/
theorem IsOpenCover.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X}
    (hf : Continuous f) {𝒰 : Set (Set X)} (h𝒰 : IsOpenCover 𝒰) :
    IsOpenCover ((fun u ↦ f ⁻¹' u) '' 𝒰) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (h𝒰.isOpen hu).preimage hf
  · rw [Set.sUnion_image, ← Set.preimage_iUnion₂, ← Set.sUnion_eq_biUnion,
      h𝒰.sUnion_eq_univ, Set.preimage_univ]

end OpenCover

end Set

namespace TopologicalSpace

section OpenNhds

variable {X : Type*} [TopologicalSpace X]

/-- The family $\mathcal{N}_x$ of all open neighborhoods of a point $x$ in a topological space
$X$. -/
def openNhds (x : X) : Set (Set X) :=
  {U : Set X | IsOpen U ∧ x ∈ U}

lemma openNhds_def (x : X) : openNhds x = {U : Set X | IsOpen U ∧ x ∈ U} :=
  rfl

@[simp, grind =]
lemma mem_openNhds_iff {x : X} {U : Set X} : U ∈ openNhds x ↔ IsOpen U ∧ x ∈ U :=
  Iff.rfl

/-- If $\mathcal{N}$ is a topological network on $X$ and $Y \subseteq X$ carries the induced
subspace topology, then $\{N \cap Y \mid N \in \mathcal{N}\}$ is a topological network on $Y$. -/
theorem isTopologicalNetwork_preimage_subtype {𝒩 : Set (Set X)} (h𝒩 : IsTopologicalNetwork 𝒩)
    (Y : Set X) :
    IsTopologicalNetwork ((fun N : Set X ↦ Subtype.val ⁻¹' N) '' 𝒩 : Set (Set ↥Y)) := by
  rw [isTopologicalNetwork_iff]
  intro W hWopen y hyW
  rcases isOpen_induced_iff.mp hWopen with ⟨U, hUopen, rfl⟩
  rcases h𝒩.exists_mem_subset hUopen hyW with ⟨N, hN𝒩, hyN, hNU⟩
  exact ⟨Subtype.val ⁻¹' N, ⟨N, hN𝒩, rfl⟩, hyN, Set.preimage_mono hNU⟩

end OpenNhds

section GlobalCardinalInvariants

open Cardinal Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

variable (X) in
/-- The *network weight* $nw(X)$ of a topological space $X$, defined as the smallest cardinal
$\kappa$ such that $X$ admits a topological network of cardinality at most $\kappa$. -/
noncomputable def networkWeight : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ 𝒩 : Set (Set X), IsTopologicalNetwork 𝒩 ∧ #𝒩 ≤ κ}

variable (X) in
lemma networkWeight_def :
    networkWeight X =
      sInf {κ : Cardinal.{u} | ∃ 𝒩 : Set (Set X), IsTopologicalNetwork 𝒩 ∧ #𝒩 ≤ κ} :=
  rfl

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.networkWeight` is bounded below. -/
theorem bddBelow_networkWeight_set :
    BddBelow {κ : Cardinal.{u} | ∃ 𝒩 : Set (Set X), IsTopologicalNetwork 𝒩 ∧ #𝒩 ≤ κ} :=
  OrderBot.bddBelow _

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.networkWeight` is nonempty. -/
theorem nonempty_networkWeight_set :
    {κ : Cardinal.{u} | ∃ 𝒩 : Set (Set X), IsTopologicalNetwork 𝒩 ∧ #𝒩 ≤ κ}.Nonempty :=
  ⟨#(Set.univ : Set (Set X)), Set.univ, isTopologicalNetwork_univ, le_rfl⟩

variable (X) in
/-- Every topological space $X$ admits a topological network of cardinality at most $nw(X)$. -/
lemma exists_isTopologicalNetwork_card_le :
    ∃ 𝒩 : Set (Set X), IsTopologicalNetwork 𝒩 ∧ #𝒩 ≤ networkWeight X :=
  csInf_mem (nonempty_networkWeight_set X)

/-- For any topological network $\mathcal{N}$ on $X$, $nw(X) \le \#\mathcal{N}$. -/
lemma networkWeight_le_of_isTopologicalNetwork {𝒩 : Set (Set X)} (h𝒩 : IsTopologicalNetwork 𝒩) :
    networkWeight X ≤ #𝒩 :=
  csInf_le (bddBelow_networkWeight_set X) ⟨𝒩, h𝒩, le_rfl⟩

variable (X) in
/-- The network weight of any topological space $X$ is at most $\#X$, witnessed by singletons. -/
theorem networkWeight_le_mk : networkWeight X ≤ #X :=
  (networkWeight_le_of_isTopologicalNetwork isTopologicalNetwork_range_singleton).trans mk_range_le

variable (X) in
/-- Network weight is monotone on subspaces: for any $Y \subseteq X$, $nw(Y) \le nw(X)$. -/
theorem networkWeight_subtype_le (Y : Set X) : networkWeight ↥Y ≤ networkWeight X := by
  rcases exists_isTopologicalNetwork_card_le X with ⟨𝒩, h𝒩, hcard⟩
  exact (networkWeight_le_of_isTopologicalNetwork
    (isTopologicalNetwork_preimage_subtype h𝒩 Y)).trans (mk_image_le.trans hcard)

variable (X) in
/-- For any topological space $X$, the network weight is at most the topological weight:
$nw(X) \le w(X)$. -/
theorem networkWeight_le_topologicalWeight : networkWeight X ≤ topologicalWeight X := by
  rcases exists_isTopologicalBasis_card_eq_topologicalWeight X with ⟨ℬ, hℬ, hcard⟩
  rw [← hcard]
  exact networkWeight_le_of_isTopologicalNetwork hℬ.isTopologicalNetwork

variable (X) in
/-- The *hereditary density* $hd(X) = \sup\{d(Y) \mid Y \subseteq X\}$ of a topological space
$X$. -/
noncomputable def hereditaryDensity : Cardinal.{u} :=
  sSup (Set.range fun Y : Set X ↦ topologicalDensity ↥Y)

variable (X) in
lemma hereditaryDensity_def :
    hereditaryDensity X = sSup (Set.range fun Y : Set X ↦ topologicalDensity ↥Y) :=
  rfl

variable (X) in
/-- The range of subspace densities defining `TopologicalSpace.hereditaryDensity` is bounded above
by $\#X$. -/
theorem bddAbove_hereditaryDensity_range :
    BddAbove (Set.range fun Y : Set X ↦ topologicalDensity ↥Y) := by
  refine ⟨#X, ?_⟩
  rintro _ ⟨Y, rfl⟩
  exact ((topologicalDensity_le_card_of_dense dense_univ).trans (mk_set_le Set.univ)).trans
    (mk_set_le Y)

variable (X) in
/-- For any topological space $X$, the density is at most the network weight: $d(X) \le nw(X)$. -/
theorem topologicalDensity_le_networkWeight : topologicalDensity X ≤ networkWeight X := by
  rcases exists_isTopologicalNetwork_card_le X with ⟨𝒩, h𝒩, hcard⟩
  let 𝒩' : Set (Set X) := {N : Set X | N ∈ 𝒩 ∧ N.Nonempty}
  choose f hf using fun N : 𝒩' ↦ N.property.2
  have hAdense : Dense (Set.range f) := by
    rw [dense_iff_inter_open]
    intro U hUopen ⟨x, hxU⟩
    rcases h𝒩.exists_mem_subset hUopen hxU with ⟨N, hN𝒩, hxN, hNU⟩
    exact ⟨f ⟨N, hN𝒩, ⟨x, hxN⟩⟩, hNU (hf ⟨N, hN𝒩, ⟨x, hxN⟩⟩), ⟨N, hN𝒩, ⟨x, hxN⟩⟩, rfl⟩
  have hAcard : #(Set.range f) ≤ #𝒩 :=
    mk_range_le.trans (Cardinal.mk_le_mk_of_subset fun _ hN ↦ hN.1)
  exact (topologicalDensity_le_card_of_dense hAdense).trans (hAcard.trans hcard)

variable (X) in
/-- For any topological space $X$, the density is at most the hereditary density:
$d(X) \le hd(X)$. -/
theorem topologicalDensity_le_hereditaryDensity : topologicalDensity X ≤ hereditaryDensity X :=
  (Homeomorph.Set.univ X).symm.topologicalDensity_eq.trans_le
    (le_csSup (bddAbove_hereditaryDensity_range X) ⟨Set.univ, rfl⟩)

variable (X) in
/-- For any topological space $X$, the hereditary density is at most the network weight:
$hd(X) \le nw(X)$. -/
theorem hereditaryDensity_le_networkWeight : hereditaryDensity X ≤ networkWeight X := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨Y, rfl⟩
  exact (topologicalDensity_le_networkWeight ↥Y).trans (networkWeight_subtype_le X Y)

variable (X) in
/-- For any topological space $X$, the cellularity is at most the density: $c(X) \le d(X)$. -/
theorem cellularity_le_topologicalDensity : cellularity X ≤ topologicalDensity X := by
  rcases exists_dense_card_eq_topologicalDensity X with ⟨A, hAdense, hAcard⟩
  rw [← hAcard, cellularity_def]
  refine csSup_le (nonempty_cellularity_set X) ?_
  rintro _ ⟨𝒰, h𝒰, rfl⟩
  choose f hfU hfA using fun U : 𝒰 ↦ hAdense.inter_open_nonempty U.val (h𝒰.isOpen U.property)
    (h𝒰.nonempty U.property)
  refine Cardinal.mk_le_of_injective (f := fun U : 𝒰 ↦ (⟨f U, hfA U⟩ : A)) fun U₁ U₂ h ↦ ?_
  have hf : f U₁ = f U₂ := congr_arg Subtype.val h
  by_contra hne
  exact Set.disjoint_left.mp (h𝒰.pairwiseDisjoint U₁.property U₂.property fun heq ↦ hne
      (Subtype.ext heq))
    (hfU U₁) (hf ▸ hfU U₂)

/-- Any topological space with countable density $d(X) \le \aleph_0$ satisfies
`TopologicalSpace.HasSuslinProperty`. -/
theorem HasSuslinProperty.of_topologicalDensity_le_aleph0
    (hd : topologicalDensity X ≤ Cardinal.aleph0) : HasSuslinProperty X :=
  hasSuslinProperty_iff.mpr <| (cellularity_le_topologicalDensity X).trans hd

variable (X) in
/-- The *Lindelöf degree* $l(X)$ of a topological space $X$, defined as the smallest cardinal
$\kappa$ such that every open cover $\mathcal{U}$ of $X$ admits a subcover
$\mathcal{V} \subseteq \mathcal{U}$ of cardinality at most $\kappa$. -/
noncomputable def lindelofDegree : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = Set.univ}

variable (X) in
lemma lindelofDegree_def :
    lindelofDegree X = sInf {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
      ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = Set.univ} :=
  rfl

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.lindelofDegree` is bounded below. -/
theorem bddBelow_lindelofDegree_set :
    BddBelow {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
      ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = Set.univ} :=
  OrderBot.bddBelow _

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.lindelofDegree` is nonempty. -/
theorem nonempty_lindelofDegree_set :
    {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
      ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = Set.univ}.Nonempty :=
  ⟨#(Set X), fun 𝒰 h𝒰 ↦ ⟨𝒰, Set.Subset.rfl, mk_set_le 𝒰, h𝒰.sUnion_eq_univ⟩⟩

/-- Every open cover $\mathcal{U}$ of $X$ admits a subcover $\mathcal{V} \subseteq \mathcal{U}$ of
cardinality at most `TopologicalSpace.lindelofDegree X`. -/
lemma lindelofDegree_spec {𝒰 : Set (Set X)} (h𝒰 : 𝒰.IsOpenCover) :
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ lindelofDegree X ∧ ⋃₀ 𝒱 = Set.univ :=
  csInf_mem (nonempty_lindelofDegree_set X) 𝒰 h𝒰

/-- Threshold characterization of `TopologicalSpace.lindelofDegree`: $l(X) \le \kappa$ if and only
if every open cover $\mathcal{U}$ of $X$ admits a subcover of cardinality at most $\kappa$. -/
theorem lindelofDegree_le_iff {κ : Cardinal.{u}} :
    lindelofDegree X ≤ κ ↔ ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
      ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = Set.univ :=
  ⟨fun h _ h𝒰 ↦ let ⟨𝒱, h₁, h₂, h₃⟩ := lindelofDegree_spec h𝒰; ⟨𝒱, h₁, h₂.trans h, h₃⟩,
    fun h ↦ csInf_le (bddBelow_lindelofDegree_set X) h⟩

variable (X) in
/-- For any topological space $X$, the Lindelöf degree is at most the network weight:
$l(X) \le nw(X)$. -/
theorem lindelofDegree_le_networkWeight : lindelofDegree X ≤ networkWeight X := by
  rcases exists_isTopologicalNetwork_card_le X with ⟨𝒩, h𝒩, hcard⟩
  refine (lindelofDegree_le_iff.mpr fun 𝒰 h𝒰 ↦ ?_).trans hcard
  let 𝒩' : Set (Set X) := {N : Set X | N ∈ 𝒩 ∧ ∃ U ∈ 𝒰, N ⊆ U}
  choose f hf𝒰 hfsub using fun N : 𝒩' ↦ N.property.2
  refine ⟨Set.range f, by rintro _ ⟨N, rfl⟩; exact hf𝒰 N,
    mk_range_le.trans (Cardinal.mk_le_mk_of_subset fun _ hN ↦ hN.1), ?_⟩
  ext x
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  rcases h𝒰.exists_mem x with ⟨U, hU𝒰, hxU'⟩
  rcases h𝒩.exists_mem_subset (h𝒰.isOpen hU𝒰) hxU' with ⟨N, hN𝒩, hxN, hNU⟩
  exact ⟨f ⟨N, hN𝒩, U, hU𝒰, hNU⟩, ⟨⟨N, hN𝒩, U, hU𝒰, hNU⟩, rfl⟩,
    hfsub ⟨N, hN𝒩, U, hU𝒰, hNU⟩ hxN⟩

variable (X) in
/-- The *hereditary Lindelöf degree* $hl(X) = \sup\{l(Y) \mid Y \subseteq X\}$ of a topological
space $X$. -/
noncomputable def hereditaryLindelofDegree : Cardinal.{u} :=
  sSup (Set.range fun Y : Set X ↦ lindelofDegree ↥Y)

variable (X) in
lemma hereditaryLindelofDegree_def :
    hereditaryLindelofDegree X = sSup (Set.range fun Y : Set X ↦ lindelofDegree ↥Y) :=
  rfl

variable (X) in
/-- The range of subspace Lindelöf degrees defining `TopologicalSpace.hereditaryLindelofDegree` is
bounded above by $\#X$. -/
theorem bddAbove_hereditaryLindelofDegree_range :
    BddAbove (Set.range fun Y : Set X ↦ lindelofDegree ↥Y) := by
  refine ⟨#X, ?_⟩
  rintro _ ⟨Y, rfl⟩
  exact ((lindelofDegree_le_networkWeight ↥Y).trans (networkWeight_le_mk ↥Y)).trans (mk_set_le Y)

variable (X) in
/-- For any topological space $X$, the Lindelöf degree is at most the hereditary Lindelöf degree:
$l(X) \le hl(X)$. -/
theorem lindelofDegree_le_hereditaryLindelofDegree :
    lindelofDegree X ≤ hereditaryLindelofDegree X := by
  have hle : lindelofDegree ↥(Set.univ : Set X) ≤ hereditaryLindelofDegree X :=
    le_csSup (bddAbove_hereditaryLindelofDegree_range X) ⟨Set.univ, rfl⟩
  rw [lindelofDegree_le_iff]
  intro 𝒰 h𝒰
  let g : 𝒰 → Set ↥(Set.univ : Set X) := fun U ↦ Subtype.val ⁻¹' U.val
  have hcov : (Set.range g).IsOpenCover := by
    refine ⟨by rintro _ ⟨U, rfl⟩; exact (h𝒰.isOpen U.property).preimage continuous_subtypeVal, ?_⟩
    ext y
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    rcases h𝒰.exists_mem y.val with ⟨U, hU𝒰, hyU'⟩
    exact ⟨⟨U, hU𝒰⟩, hyU'⟩
  rcases lindelofDegree_spec hcov with ⟨𝒱', h𝒱'g, h𝒱'card, h𝒱'univ⟩
  choose f hf using fun V : 𝒱' ↦ h𝒱'g V.property
  refine ⟨Set.range fun V : 𝒱' ↦ (f V).val, by rintro _ ⟨V, rfl⟩; exact (f V).property,
    mk_range_le.trans (h𝒱'card.trans hle), ?_⟩
  ext x
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  have hx : (⟨x, Set.mem_univ x⟩ : ↥(Set.univ : Set X)) ∈ ⋃₀ 𝒱' :=
    h𝒱'univ.symm ▸ Set.mem_univ _
  rcases Set.mem_sUnion.mp hx with ⟨V, hV, hxV⟩
  have hVeq : g (f ⟨V, hV⟩) = V := hf ⟨V, hV⟩
  have hgx : (⟨x, Set.mem_univ x⟩ : ↥(Set.univ : Set X)) ∈ g (f ⟨V, hV⟩) := hVeq.symm ▸ hxV
  exact ⟨(f ⟨V, hV⟩).val, ⟨⟨V, hV⟩, rfl⟩, hgx⟩

variable (X) in
/-- For any topological space $X$, the hereditary Lindelöf degree is at most the network weight:
$hl(X) \le nw(X)$. -/
theorem hereditaryLindelofDegree_le_networkWeight :
    hereditaryLindelofDegree X ≤ networkWeight X := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨Y, rfl⟩
  exact (lindelofDegree_le_networkWeight ↥Y).trans (networkWeight_subtype_le X Y)

end GlobalCardinalInvariants

section LocalAndGlobalCharacteristics

open Cardinal Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The *character* $\chi(x, X)$ of a topological space $X$ at a point $x$, defined as the smallest
cardinality of an open neighborhood base at $x$. -/
noncomputable def pointCharacter (x : X) : Cardinal.{u} :=
  sInf {#ℬ | (ℬ : Set (Set X)) (_ : ℬ ⊆ openNhds x ∧ ∀ U ∈ openNhds x, ∃ B ∈ ℬ, B ⊆ U)}

lemma pointCharacter_def (x : X) :
    pointCharacter x =
      sInf {#ℬ | (ℬ : Set (Set X)) (_ : ℬ ⊆ openNhds x ∧ ∀ U ∈ openNhds x, ∃ B ∈ ℬ, B ⊆ U)} :=
  rfl

/-- The defining cardinal set for `TopologicalSpace.pointCharacter` is bounded below. -/
theorem bddBelow_pointCharacter_set (x : X) :
    BddBelow {#ℬ | (ℬ : Set (Set X)) (_ : ℬ ⊆ openNhds x ∧ ∀ U ∈ openNhds x, ∃ B ∈ ℬ, B ⊆ U)} :=
  OrderBot.bddBelow _

/-- The defining cardinal set for `TopologicalSpace.pointCharacter` is nonempty. -/
theorem nonempty_pointCharacter_set (x : X) :
    {#ℬ | (ℬ : Set (Set X)) (_ : ℬ ⊆ openNhds x ∧ ∀ U ∈ openNhds x, ∃ B ∈ ℬ, B ⊆ U)}.Nonempty :=
  ⟨#(openNhds x), openNhds x, ⟨Set.Subset.rfl, fun U hU ↦ ⟨U, hU, Set.Subset.rfl⟩⟩, rfl⟩

/-- For any open neighborhood base $\mathcal{B} \subseteq \mathcal{N}_x$ at $x \in X$,
$\chi(x, X) \le \#\mathcal{B}$. -/
lemma pointCharacter_le_of_isBase {x : X} {ℬ : Set (Set X)}
    (hsub : ℬ ⊆ openNhds x) (hbase : ∀ U ∈ openNhds x, ∃ B ∈ ℬ, B ⊆ U) :
    pointCharacter x ≤ #ℬ :=
  csInf_le (bddBelow_pointCharacter_set x) ⟨ℬ, ⟨hsub, hbase⟩, rfl⟩

/-- Every point $x \in X$ admits an open neighborhood base $\mathcal{B} \subseteq \mathcal{N}_x$ of
cardinality equal to `TopologicalSpace.pointCharacter x`. -/
lemma exists_eq_pointCharacter (x : X) :
    ∃ ℬ : Set (Set X), (ℬ ⊆ openNhds x ∧ ∀ U ∈ openNhds x, ∃ B ∈ ℬ, B ⊆ U) ∧
      #ℬ = pointCharacter x :=
  let ⟨ℬ, hℬ, hcard⟩ := csInf_mem (nonempty_pointCharacter_set x); ⟨ℬ, hℬ, hcard⟩

variable (X) in
/-- The *character* $\chi(X) = \sup_{x \in X} \chi(x, X)$ of a topological space $X$. -/
noncomputable def spaceCharacter : Cardinal.{u} :=
  ⨆ x : X, pointCharacter x

variable (X) in
lemma spaceCharacter_def : spaceCharacter X = ⨆ x : X, pointCharacter x :=
  rfl

variable (X) in
/-- The range of local characters $\chi(x, X)$ is bounded above by $\#\mathcal{P}(X)$. -/
theorem bddAbove_range_pointCharacter : BddAbove (Set.range fun x : X ↦ pointCharacter x) :=
  ⟨#(Set X), by
    rintro _ ⟨x, rfl⟩
    exact (pointCharacter_le_of_isBase Set.Subset.rfl
      fun U hU ↦ ⟨U, hU, Set.Subset.rfl⟩).trans (mk_set_le _)⟩

/-- At every point $x \in X$, $\chi(x, X) \le \chi(X)$. -/
theorem pointCharacter_le_spaceCharacter (x : X) : pointCharacter x ≤ spaceCharacter X :=
  le_ciSup (bddAbove_range_pointCharacter X) x

variable (X) in
/-- For any topological space $X$, $\chi(X) \le w(X)$. -/
theorem spaceCharacter_le_topologicalWeight : spaceCharacter X ≤ topologicalWeight X := by
  rcases exists_isTopologicalBasis_card_eq_topologicalWeight X with ⟨ℬ, hℬ, hcard⟩
  rw [← hcard]
  refine ciSup_le' fun x ↦ (pointCharacter_le_of_isBase (ℬ := {B : Set X | B ∈ ℬ ∧ x ∈ B})
    (fun _ hB ↦ ⟨hℬ.isOpen hB.1, hB.2⟩) fun U ⟨hUo, hxU⟩ ↦ ?_).trans
    (Cardinal.mk_le_mk_of_subset fun _ hB ↦ hB.1)
  rcases hℬ.exists_subset_of_mem_open hxU hUo with ⟨B, hBℬ, hxB, hBU⟩
  exact ⟨B, ⟨hBℬ, hxB⟩, hBU⟩

/-- The *pseudocharacter* $\psi(x, X)$ of a topological space $X$ at a point $x$, defined as the
smallest cardinality of $\mathcal{U} \subseteq \mathcal{N}_x$ with
$\bigcap_{U \in \mathcal{U}} U = \bigcap_{V \in \mathcal{N}_x} V$. -/
noncomputable def pointPseudocharacter (x : X) : Cardinal.{u} :=
  sInf {#𝒰 | (𝒰 : Set (Set X)) (_ : 𝒰 ⊆ openNhds x ∧ (⋂ U ∈ 𝒰, U) = ⋂ U ∈ openNhds x, U)}

lemma pointPseudocharacter_def (x : X) :
    pointPseudocharacter x = sInf {#𝒰 | (𝒰 : Set (Set X))
      (_ : 𝒰 ⊆ openNhds x ∧ (⋂ U ∈ 𝒰, U) = ⋂ U ∈ openNhds x, U)} :=
  rfl

/-- The defining cardinal set for `TopologicalSpace.pointPseudocharacter` is bounded below. -/
theorem bddBelow_pointPseudocharacter_set (x : X) :
    BddBelow {#𝒰 | (𝒰 : Set (Set X))
      (_ : 𝒰 ⊆ openNhds x ∧ (⋂ U ∈ 𝒰, U) = ⋂ U ∈ openNhds x, U)} :=
  OrderBot.bddBelow _

/-- The defining cardinal set for `TopologicalSpace.pointPseudocharacter` is nonempty. -/
theorem nonempty_pointPseudocharacter_set (x : X) :
    {#𝒰 | (𝒰 : Set (Set X))
      (_ : 𝒰 ⊆ openNhds x ∧ (⋂ U ∈ 𝒰, U) = ⋂ U ∈ openNhds x, U)}.Nonempty :=
  ⟨#(openNhds x), openNhds x, ⟨Set.Subset.rfl, rfl⟩, rfl⟩

variable (X) in
/-- The *pseudocharacter* $\psi(X) = \sup_{x \in X} \psi(x, X)$ of a topological space $X$. -/
noncomputable def spacePseudocharacter : Cardinal.{u} :=
  ⨆ x : X, pointPseudocharacter x

variable (X) in
lemma spacePseudocharacter_def : spacePseudocharacter X = ⨆ x : X, pointPseudocharacter x :=
  rfl

/-- At every point $x$ of a topological space $X$, $\psi(x, X) \le \chi(x, X)$. -/
theorem pointPseudocharacter_le_pointCharacter (x : X) :
    pointPseudocharacter x ≤ pointCharacter x := by
  rcases exists_eq_pointCharacter x with ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩
  rw [← hcard]
  have hinter : (⋂ U ∈ ℬ, U) = ⋂ U ∈ openNhds x, U := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.biInter_subset_biInter_left hsub)
    simp only [Set.mem_iInter] at hy ⊢
    intro U hU
    rcases hbase U hU with ⟨B, hB, hBU⟩
    exact hBU (hy B hB)
  exact csInf_le (bddBelow_pointPseudocharacter_set x) ⟨ℬ, ⟨hsub, hinter⟩, rfl⟩

variable (X) in
/-- The range of local pseudocharacters $\psi(x, X)$ is bounded above by $\chi(X)$. -/
theorem bddAbove_range_pointPseudocharacter :
    BddAbove (Set.range fun x : X ↦ pointPseudocharacter x) :=
  ⟨spaceCharacter X, by
    rintro _ ⟨x, rfl⟩
    exact (pointPseudocharacter_le_pointCharacter x).trans (pointCharacter_le_spaceCharacter x)⟩

/-- At every point $x \in X$, $\psi(x, X) \le \psi(X)$. -/
theorem pointPseudocharacter_le_spacePseudocharacter (x : X) :
    pointPseudocharacter x ≤ spacePseudocharacter X :=
  le_ciSup (bddAbove_range_pointPseudocharacter X) x

variable (X) in
/-- For any topological space $X$, $\psi(X) \le \chi(X)$. -/
theorem spacePseudocharacter_le_spaceCharacter : spacePseudocharacter X ≤ spaceCharacter X :=
  ciSup_le' fun x ↦
    (pointPseudocharacter_le_pointCharacter x).trans (pointCharacter_le_spaceCharacter x)

/-- The *tightness* $t(x, X)$ of a topological space $X$ at a point $x$, defined as the smallest
cardinal $\kappa$ such that every $A \subseteq X$ with $x \in \overline{A}$ contains
$B \subseteq A$ with $|B| \le \kappa$ and $x \in \overline{B}$. -/
noncomputable def pointTightness (x : X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ ⦃A : Set X⦄, x ∈ closure A →
    ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B}

lemma pointTightness_def (x : X) :
    pointTightness x = sInf {κ : Cardinal.{u} | ∀ ⦃A : Set X⦄, x ∈ closure A →
      ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B} :=
  rfl

/-- The defining cardinal set for `TopologicalSpace.pointTightness` is bounded below. -/
theorem bddBelow_pointTightness_set (x : X) :
    BddBelow {κ : Cardinal.{u} | ∀ ⦃A : Set X⦄, x ∈ closure A →
      ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B} :=
  OrderBot.bddBelow _

/-- The defining cardinal set for `TopologicalSpace.pointTightness` is nonempty. -/
theorem nonempty_pointTightness_set (x : X) :
    {κ : Cardinal.{u} | ∀ ⦃A : Set X⦄, x ∈ closure A →
      ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B}.Nonempty :=
  ⟨#X, fun ⦃A⦄ hx ↦ ⟨A, Set.Subset.rfl, mk_set_le A, hx⟩⟩

/-- For any $A \subseteq X$ and $x \in \overline{A}$, there exists $B \subseteq A$ of cardinality
at most `TopologicalSpace.pointTightness x` with $x \in \overline{B}$. -/
lemma pointTightness_spec {x : X} {A : Set X} (hx : x ∈ closure A) :
    ∃ B : Set X, B ⊆ A ∧ #B ≤ pointTightness x ∧ x ∈ closure B :=
  csInf_mem (nonempty_pointTightness_set x) hx

/-- Threshold characterization of `TopologicalSpace.pointTightness`: $t(x, X) \le \kappa$ if and
only if every $A \subseteq X$ with $x \in \overline{A}$ contains $B \subseteq A$ with
$|B| \le \kappa$ and $x \in \overline{B}$. -/
theorem pointTightness_le_iff {x : X} {κ : Cardinal.{u}} :
    pointTightness x ≤ κ ↔ ∀ ⦃A : Set X⦄, x ∈ closure A →
      ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B :=
  ⟨fun h _ hx ↦ let ⟨B, h₁, h₂, h₃⟩ := pointTightness_spec hx; ⟨B, h₁, h₂.trans h, h₃⟩,
    fun h ↦ csInf_le (bddBelow_pointTightness_set x) h⟩

variable (X) in
/-- The *tightness* $t(X)$ of a topological space $X$, defined as the smallest cardinal $\kappa$
such that for every $A \subseteq X$ and every $x \in \overline{A}$ there exists $B \subseteq A$
with $|B| \le \kappa$ and $x \in \overline{B}$. -/
noncomputable def topologicalTightness : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ ⦃A : Set X⦄ ⦃x : X⦄, x ∈ closure A →
    ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B}

variable (X) in
lemma topologicalTightness_def :
    topologicalTightness X = sInf {κ : Cardinal.{u} | ∀ ⦃A : Set X⦄ ⦃x : X⦄, x ∈ closure A →
      ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B} :=
  rfl

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.topologicalTightness` is bounded below. -/
theorem bddBelow_topologicalTightness_set :
    BddBelow {κ : Cardinal.{u} | ∀ ⦃A : Set X⦄ ⦃x : X⦄, x ∈ closure A →
      ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B} :=
  OrderBot.bddBelow _

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.topologicalTightness` is nonempty. -/
theorem nonempty_topologicalTightness_set :
    {κ : Cardinal.{u} | ∀ ⦃A : Set X⦄ ⦃x : X⦄, x ∈ closure A →
      ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B}.Nonempty :=
  ⟨#X, fun ⦃A _⦄ hx ↦ ⟨A, Set.Subset.rfl, mk_set_le A, hx⟩⟩

/-- Threshold characterization of `TopologicalSpace.topologicalTightness`: $t(X) \le \kappa$ if and
only if for every $A \subseteq X$ and $x \in \overline{A}$ there exists $B \subseteq A$ with
$|B| \le \kappa$ and $x \in \overline{B}$. -/
theorem topologicalTightness_le_iff {κ : Cardinal.{u}} :
    topologicalTightness X ≤ κ ↔ ∀ ⦃A : Set X⦄ ⦃x : X⦄, x ∈ closure A →
      ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B := by
  refine ⟨fun h A x hx ↦ ?_, fun h ↦ csInf_le (bddBelow_topologicalTightness_set X) h⟩
  rcases csInf_mem (nonempty_topologicalTightness_set X) hx with ⟨B, h₁, h₂, h₃⟩
  exact ⟨B, h₁, h₂.trans h, h₃⟩

/-- At every point $x \in X$, $t(x, X) \le t(X)$. -/
theorem pointTightness_le_topologicalTightness (x : X) :
    pointTightness x ≤ topologicalTightness X :=
  pointTightness_le_iff.mpr fun _ hx ↦ (topologicalTightness_le_iff.mp le_rfl) hx

variable (X) in
/-- The range of local tightnesses $t(x, X)$ is bounded above by $t(X)$. -/
theorem bddAbove_range_pointTightness : BddAbove (Set.range fun x : X ↦ pointTightness x) :=
  ⟨topologicalTightness X, by
    rintro _ ⟨x, rfl⟩
    exact pointTightness_le_topologicalTightness x⟩

variable (X) in
/-- The global tightness $t(X)$ equals the supremum $\sup_{x \in X} t(x, X)$ of local
tightnesses. -/
theorem topologicalTightness_eq_iSup_pointTightness :
    topologicalTightness X = ⨆ x : X, pointTightness x := by
  refine le_antisymm ?_ (ciSup_le' fun x ↦ pointTightness_le_topologicalTightness x)
  rw [topologicalTightness_le_iff]
  intro A x hx
  rcases pointTightness_spec hx with ⟨B, hBA, hBcard, hxB⟩
  exact ⟨B, hBA, hBcard.trans (le_ciSup (bddAbove_range_pointTightness X) x), hxB⟩

variable (X) in
/-- A topological space $X$ has countable tightness if and only if $t(X) \le \aleph_0$. -/
theorem isCountablyTight_iff_topologicalTightness_le_aleph0 :
    IsCountablyTight X ↔ topologicalTightness X ≤ Cardinal.aleph0 := by
  rw [isCountablyTight_iff, topologicalTightness_le_iff]
  refine ⟨fun h A x hx ↦ ?_, fun h A x hx ↦ ?_⟩
  · rcases h hx with ⟨B, hBA, hBcnt, hxB⟩
    exact ⟨B, hBA, mk_le_aleph0_iff.mpr hBcnt, hxB⟩
  · rcases h hx with ⟨B, hBA, hBcard, hxB⟩
    exact ⟨B, hBA, mk_le_aleph0_iff.mp hBcard, hxB⟩

/-- At every point $x$ of a topological space $X$, $t(x, X) \le \chi(x, X)$. -/
theorem pointTightness_le_pointCharacter (x : X) : pointTightness x ≤ pointCharacter x := by
  rcases exists_eq_pointCharacter x with ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩
  rw [← hcard, pointTightness_le_iff]
  intro A hx
  have hne : ∀ B : ℬ, (B.val ∩ A).Nonempty := fun B ↦
    mem_closure_iff.mp hx B.val (hsub B.property).1 (hsub B.property).2
  choose f hfB hfA using hne
  refine ⟨Set.range f, by rintro _ ⟨B, rfl⟩; exact hfA B, mk_range_le, mem_closure_iff.mpr ?_⟩
  intro U hUo hxU
  rcases hbase U ⟨hUo, hxU⟩ with ⟨B, hBℬ, hBU⟩
  exact ⟨f ⟨B, hBℬ⟩, hBU (hfB ⟨B, hBℬ⟩), ⟨B, hBℬ⟩, rfl⟩

variable (X) in
/-- For any topological space $X$, $t(X) \le \chi(X)$. -/
theorem topologicalTightness_le_spaceCharacter : topologicalTightness X ≤ spaceCharacter X := by
  rw [topologicalTightness_eq_iSup_pointTightness]
  exact ciSup_le' fun x ↦
    (pointTightness_le_pointCharacter x).trans (pointCharacter_le_spaceCharacter x)

variable (X) in
/-- The network weight of an empty topological space is $0$. -/
@[simp, grind =]
theorem networkWeight_of_isEmpty [IsEmpty X] : networkWeight X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (networkWeight_le_topologicalWeight X).trans_eq (topologicalWeight_of_isEmpty X)

variable (X) in
/-- The hereditary density of an empty topological space is $0$. -/
@[simp, grind =]
theorem hereditaryDensity_of_isEmpty [IsEmpty X] : hereditaryDensity X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (hereditaryDensity_le_networkWeight X).trans_eq (networkWeight_of_isEmpty X)

variable (X) in
/-- The Lindelöf degree of an empty topological space is $0$. -/
@[simp, grind =]
theorem lindelofDegree_of_isEmpty [IsEmpty X] : lindelofDegree X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (lindelofDegree_le_networkWeight X).trans_eq (networkWeight_of_isEmpty X)

variable (X) in
/-- The hereditary Lindelöf degree of an empty topological space is $0$. -/
@[simp, grind =]
theorem hereditaryLindelofDegree_of_isEmpty [IsEmpty X] : hereditaryLindelofDegree X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (hereditaryLindelofDegree_le_networkWeight X).trans_eq (networkWeight_of_isEmpty X)

variable (X) in
/-- The character of an empty topological space is $0$. -/
@[simp, grind =]
theorem spaceCharacter_of_isEmpty [IsEmpty X] : spaceCharacter X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (spaceCharacter_le_topologicalWeight X).trans_eq (topologicalWeight_of_isEmpty X)

variable (X) in
/-- The pseudocharacter of an empty topological space is $0$. -/
@[simp, grind =]
theorem spacePseudocharacter_of_isEmpty [IsEmpty X] : spacePseudocharacter X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (spacePseudocharacter_le_spaceCharacter X).trans_eq (spaceCharacter_of_isEmpty X)

variable (X) in
/-- The tightness of an empty topological space is $0$. -/
@[simp, grind =]
theorem topologicalTightness_of_isEmpty [IsEmpty X] : topologicalTightness X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (topologicalTightness_le_spaceCharacter X).trans_eq (spaceCharacter_of_isEmpty X)

end LocalAndGlobalCharacteristics

section CountableTightnessAndCocountable

open Set Topology

variable {α : Type*}

/-- Nested subspace stability for `TopologicalSpace.IsCountablyTightFor`: if
$D_1 \subseteq D_2 \subseteq \alpha$ and the subspace topology on $D_2$ induced by $\tau$ is
countably tight, then the subspace topology on $D_1$ induced by $\tau$ is countably tight. -/
theorem isCountablyTightFor_induced_inclusion {D₁ D₂ : Set α} (hD : D₁ ⊆ D₂)
    (τ : TopologicalSpace α) (hτ : IsCountablyTightFor (τ.induced (Subtype.val : D₂ → α))) :
    IsCountablyTightFor (τ.induced (Subtype.val : D₁ → α)) := by
  let : TopologicalSpace D₂ := τ.induced Subtype.val
  let : TopologicalSpace D₁ := τ.induced Subtype.val
  have h_ind : IsInducing (Set.inclusion hD) := ⟨by rw [induced_compose]; rfl⟩
  exact h_ind.isCountablyTight hτ

/-- Every first-countable topology $\tau$ on $\alpha$ has countable tightness. -/
theorem isCountablyTightFor_of_firstCountableTopology (τ : TopologicalSpace α)
    (h1 : @FirstCountableTopology α τ) : IsCountablyTightFor τ :=
  @isCountablyTight_of_firstCountableTopology α τ h1

/-- Every second-countable topology $\tau$ on $\alpha$ has countable tightness. -/
theorem isCountablyTightFor_of_secondCountableTopology (τ : TopologicalSpace α)
    (h2 : @SecondCountableTopology α τ) : IsCountablyTightFor τ :=
  @isCountablyTight_of_secondCountableTopology α τ h2

/-- The *cocountable topology* on a type $\alpha$, in which a subset $U \subseteq \alpha$ is open
if and only if $U = \emptyset$ or $U^{\mathrm{c}}$ is countable. -/
@[instance_reducible]
def cocountableTopology (α : Type*) : TopologicalSpace α where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter := by
    rintro s t (rfl | hs) (rfl | ht)
    · exact Or.inl (inter_self ∅)
    · exact Or.inl (empty_inter t)
    · exact Or.inl (inter_empty s)
    · rw [compl_inter]
      exact Or.inr (hs.union ht)
  isOpen_sUnion S hS := by
    by_cases h_emp : ⋃₀ S = ∅
    · exact Or.inl h_emp
    · rcases ne_empty_iff_nonempty.mp h_emp with ⟨x, hx⟩
      rcases mem_sUnion.mp hx with ⟨s, hsS, hxs⟩
      rcases hS s hsS with rfl | hs_count
      · exact (ne_empty_iff_nonempty.mpr ⟨x, hxs⟩ rfl).elim
      · exact Or.inr (hs_count.mono (compl_subset_compl.mpr (subset_sUnion_of_mem hsS)))

@[simp, grind =]
lemma isOpen_cocountableTopology_iff {U : Set α} :
    @IsOpen α (cocountableTopology α) U ↔ U = ∅ ∨ Uᶜ.Countable :=
  Iff.rfl

/-- Closed-set characterization for `TopologicalSpace.cocountableTopology`: $F \subseteq \alpha$ is
closed if and only if $F = \alpha$ or $F$ is countable. -/
@[simp, grind =]
lemma isClosed_cocountableTopology_iff {F : Set α} :
    @IsClosed α (cocountableTopology α) F ↔ F = univ ∨ F.Countable := by
  let : TopologicalSpace α := cocountableTopology α
  rw [← isOpen_compl_iff, isOpen_cocountableTopology_iff, compl_compl, compl_empty_iff]

/-- On any uncountable type $\alpha$, `TopologicalSpace.cocountableTopology` fails countable
tightness. -/
theorem not_isCountablyTightFor_cocountableTopology (α : Type*) [Uncountable α] :
    ¬ IsCountablyTightFor (cocountableTopology α) := by
  let : TopologicalSpace α := cocountableTopology α
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  intro h
  have hmem : x ∈ closure ({x}ᶜ) := by
    rw [mem_closure_iff]
    intro U hU hxU
    rcases isOpen_cocountableTopology_iff.mp hU with rfl | hUc
    · exact (ne_empty_iff_nonempty.mpr ⟨x, hxU⟩ rfl).elim
    · by_contra h_disj
      have h_univ : (univ : Set α) ⊆ {x} ∪ Uᶜ := fun y _ ↦
        (em (y = x)).imp mem_singleton_iff.mpr fun hyx hyU ↦ h_disj ⟨y, hyU, hyx⟩
      exact not_countable_univ (((countable_singleton x).union hUc).mono h_univ)
  rcases h.exists_countable_subset_closure hmem with ⟨B, hB_sub, hB_count, hxB⟩
  have hB_cl : closure B = B := (isClosed_cocountableTopology_iff.mpr (Or.inr hB_count)).closure_eq
  rw [hB_cl] at hxB
  exact hB_sub hxB (mem_singleton x)

/-- Non-tautology witness: the cocountable topology on $\mathbb{R}$ fails countable tightness. -/
theorem not_isCountablyTightFor_cocountableTopology_real :
    ¬ IsCountablyTightFor (cocountableTopology ℝ) :=
  not_isCountablyTightFor_cocountableTopology ℝ

/-- Non-vacuity witness for `Set.IsOpenCover` on $\mathbb{R}$: `{Set.univ}` is an open cover of
$\mathbb{R}$. -/
theorem isOpenCover_singleton_univ_real : ({Set.univ} : Set (Set ℝ)).IsOpenCover :=
  isOpenCover_singleton_univ ℝ

/-- Non-tautology witness for `Set.IsOpenCover` on $\mathbb{R}$: the singleton family $\{(0, 1)\}$
is not an open cover of $\mathbb{R}$. -/
theorem not_isOpenCover_singleton_Ioo_real : ¬ ({Set.Ioo (0 : ℝ) 1} : Set (Set ℝ)).IsOpenCover := by
  intro h
  obtain ⟨u, hu, h2u⟩ := h.exists_mem (2 : ℝ)
  rw [Set.mem_singleton_iff] at hu
  subst hu
  linarith [h2u.2]

end CountableTightnessAndCocountable

end TopologicalSpace

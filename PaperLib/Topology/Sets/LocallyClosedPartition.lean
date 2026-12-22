module

public import PaperLib.Topology.Sets.Constructible
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Locally Closed Partitions and Constructibility Characterizations

This module develops unindexed locally closed set-theoretic partitions
(`TopologicalSpace.LocallyClosedPartition`) on arbitrary topological spaces, building on
`PaperLib.Topology.Sets.Constructible`:

1. **Locally closed partitions and refinements**: `TopologicalSpace.LocallyClosedPartition`,
   the trivial coarse partition (`LocallyClosedPartition.trivial`), binary locally closed
   partitions (`LocallyClosedPartition.ofLocallyClosedPair`), the refinement preorder
   (`LocallyClosedPartition.Refines`), and binary common refinements
   (`LocallyClosedPartition.commonRefinement`) preserving finiteness.
2. **Boolean algebra of unions of strata and frontier regularity**:
   `LocallyClosedPartition.IsUnionOfStrata` (closed under complements, unions, intersections, set
   differences, and refinement) and `LocallyClosedPartition.IsFrontierRegular`, with examples on
   $\mathbb{R}$ showing that frontier regularity is neither vacuous nor automatic.
3. **Unconditional and Noetherian constructibility characterizations**: equivalence on every
   topological space $X$ between `Topology.IsTopConstructible Z` and realizing $Z$ as a union of
   strata of a finite locally closed partition of $X$
   (`TopologicalSpace.isTopConstructible_iff_exists_finite_partition`), simultaneous adapted finite
   partitions for finite families, and specializations to `Topology.IsConstructible` on
   `NoetherianSpace`.

## Main declarations

- `TopologicalSpace.LocallyClosedPartition`, `TopologicalSpace.LocallyClosedPartition.trivial`,
  `TopologicalSpace.LocallyClosedPartition.ofLocallyClosedPair`,
  `TopologicalSpace.LocallyClosedPartition.commonRefinement`: locally closed partitions of $X$,
  coarse and binary partitions, and binary common refinements.
- `TopologicalSpace.LocallyClosedPartition.Refines`,
  `TopologicalSpace.LocallyClosedPartition.IsUnionOfStrata`,
  `TopologicalSpace.LocallyClosedPartition.IsFrontierRegular`: refinement preorder, Boolean closure
  of unions of strata, and the frontier-closure regularity condition.
- `TopologicalSpace.isTopConstructible_iff_exists_finite_partition`,
  `TopologicalSpace.exists_finite_partition_adapted_topConstructible`,
  `TopologicalSpace.isConstructible_iff_exists_finite_partition`,
  `TopologicalSpace.exists_finite_partition_adapted`: unconditional partition characterization of
  `Topology.IsTopConstructible` on arbitrary topological spaces, its simultaneous finite-family
  version, and `NoetherianSpace` corollaries for `Topology.IsConstructible`.

## References

* Donald Woukeng, *Persistent homology of Morse decomposition in Markov chains based on
  combinatorial multivector fields*, arXiv:2503.22308 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Topology

namespace TopologicalSpace

/-! ### Locally closed partitions and basic constructors -/

/-- An (unindexed) **locally closed partition** of a topological space $X$ is a collection of
nonempty, pairwise disjoint, locally closed subsets $S \subseteq X$ whose union is `Set.univ`. -/
@[ext]
structure LocallyClosedPartition (X : Type*) [TopologicalSpace X] where
  /-- The underlying set of strata $S \subseteq X$. -/
  strata : Set (Set X)
  /-- Every stratum in `strata` is nonempty. -/
  nonempty_of_mem : ∀ S ∈ strata, S.Nonempty
  /-- Every stratum in `strata` is locally closed in $X$. -/
  isLocallyClosed_of_mem : ∀ S ∈ strata, IsLocallyClosed S
  /-- Distinct strata in `strata` are disjoint. -/
  pairwiseDisjoint : strata.PairwiseDisjoint id
  /-- The union of all strata in `strata` equals `Set.univ`. -/
  sUnion_eq_univ : ⋃₀ strata = univ

namespace LocallyClosedPartition

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- Accessing the `strata` field of `LocallyClosedPartition.mk` returns `st`. -/
theorem mk_strata (st : Set (Set X)) (hne : ∀ S ∈ st, S.Nonempty)
    (hlc : ∀ S ∈ st, IsLocallyClosed S) (hdisj : st.PairwiseDisjoint id) (hcov : ⋃₀ st = univ) :
    (LocallyClosedPartition.mk st hne hlc hdisj hcov).strata = st := by rfl

variable (X) in
/-- The **trivial locally closed partition** of $X$, consisting of `{Set.univ}` when $X$ is
nonempty and `∅` when $X$ is empty. -/
def trivial : LocallyClosedPartition X where
  strata := {U : Set X | U = univ ∧ U.Nonempty}
  nonempty_of_mem _ h := h.2
  isLocallyClosed_of_mem _ h := h.1 ▸ isOpen_univ.isLocallyClosed
  pairwiseDisjoint _ h₁ _ h₂ hne := (hne (h₁.1.trans h₂.1.symm)).elim
  sUnion_eq_univ := by
    ext x
    exact ⟨fun _ ↦ mem_univ x, fun hx ↦ ⟨univ, ⟨rfl, ⟨x, hx⟩⟩, hx⟩⟩

variable (X) in
/-- Characterization of the strata of `LocallyClosedPartition.trivial`. -/
@[simp, grind =]
theorem trivial_strata : (trivial X).strata = {U : Set X | U = univ ∧ U.Nonempty} := by rfl

variable (X) in
/-- The trivial locally closed partition of $X$ has finitely many strata. -/
theorem finite_trivial : (trivial X).strata.Finite :=
  (finite_singleton (univ : Set X)).subset fun _ h ↦ h.1

/-- The **binary locally closed partition** of $X$ associated to a locally closed subset
$U \subseteq X$ whose complement $U^c$ is also locally closed, retaining the nonempty pieces among
$U$ and $U^c$. -/
def ofLocallyClosedPair {U : Set X} (hU : IsLocallyClosed U) (hUc : IsLocallyClosed Uᶜ) :
    LocallyClosedPartition X where
  strata := {S : Set X | (S = U ∨ S = Uᶜ) ∧ S.Nonempty}
  nonempty_of_mem _ h := h.2
  isLocallyClosed_of_mem _ h := h.1.elim (fun e ↦ e ▸ hU) fun e ↦ e ▸ hUc
  pairwiseDisjoint := by
    rintro S ⟨rfl | rfl, _⟩ T ⟨rfl | rfl, _⟩ hne
    · exact (hne rfl).elim
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact (hne rfl).elim
  sUnion_eq_univ := by
    ext x
    refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
    by_cases hx : x ∈ U
    · exact ⟨U, ⟨Or.inl rfl, ⟨x, hx⟩⟩, hx⟩
    · exact ⟨Uᶜ, ⟨Or.inr rfl, ⟨x, hx⟩⟩, hx⟩

/-- Characterization of the strata of `LocallyClosedPartition.ofLocallyClosedPair`. -/
@[simp, grind =]
theorem ofLocallyClosedPair_strata {U : Set X} (hU : IsLocallyClosed U)
    (hUc : IsLocallyClosed Uᶜ) :
    (ofLocallyClosedPair hU hUc).strata = {S : Set X | (S = U ∨ S = Uᶜ) ∧ S.Nonempty} := by rfl

/-- Every binary locally closed partition of $X$ has finitely many strata. -/
theorem finite_ofLocallyClosedPair {U : Set X} (hU : IsLocallyClosed U)
    (hUc : IsLocallyClosed Uᶜ) : (ofLocallyClosedPair hU hUc).strata.Finite :=
  ((finite_singleton U).union (finite_singleton Uᶜ)).subset fun _ h ↦
    h.1.elim (fun e ↦ Or.inl e) fun e ↦ Or.inr e

/-! ### Refinement preorder and common refinement -/

/-- A locally closed partition `P'` **refines** `P` if every stratum of `P` is a union of strata of
`P'`. -/
def Refines (P' P : LocallyClosedPartition X) : Prop :=
  ∀ T ∈ P.strata, ∃ B ⊆ P'.strata, T = ⋃₀ B

/-- Unfolding characterization of `LocallyClosedPartition.Refines`. -/
theorem refines_iff {P' P : LocallyClosedPartition X} :
    P'.Refines P ↔ ∀ T ∈ P.strata, ∃ B ⊆ P'.strata, T = ⋃₀ B := by rfl

/-- Refinement of locally closed partitions is reflexive. -/
theorem Refines.refl (P : LocallyClosedPartition X) : P.Refines P :=
  fun T hT ↦ ⟨{T}, singleton_subset_iff.mpr hT, (sUnion_singleton T).symm⟩

/-- The **common refinement** $P_1 \sqcap P_2$ of two locally closed partitions of $X$, consisting
of all nonempty pairwise intersections $A \cap B$ ($A \in P_1$, $B \in P_2$). -/
def commonRefinement (P₁ P₂ : LocallyClosedPartition X) : LocallyClosedPartition X where
  strata := {W : Set X | (∃ A ∈ P₁.strata, ∃ B ∈ P₂.strata, W = A ∩ B) ∧ W.Nonempty}
  nonempty_of_mem _ h := h.2
  isLocallyClosed_of_mem := by
    rintro W ⟨⟨A, hA, B, hB, rfl⟩, _⟩
    exact (P₁.isLocallyClosed_of_mem A hA).inter (P₂.isLocallyClosed_of_mem B hB)
  pairwiseDisjoint := by
    rintro W₁ ⟨⟨A₁, hA₁, B₁, hB₁, rfl⟩, _⟩ W₂ ⟨⟨A₂, hA₂, B₂, hB₂, rfl⟩, _⟩ hne
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    have hAeq : A₁ = A₂ := by
      by_contra hAne
      exact disjoint_left.mp (P₁.pairwiseDisjoint hA₁ hA₂ hAne) hx₁.1 hx₂.1
    have hBeq : B₁ = B₂ := by
      by_contra hBne
      exact disjoint_left.mp (P₂.pairwiseDisjoint hB₁ hB₂ hBne) hx₁.2 hx₂.2
    exact hne (by rw [hAeq, hBeq])
  sUnion_eq_univ := by
    ext x
    refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
    obtain ⟨A, hA, hxA⟩ : x ∈ ⋃₀ P₁.strata := P₁.sUnion_eq_univ ▸ mem_univ x
    obtain ⟨B, hB, hxB⟩ : x ∈ ⋃₀ P₂.strata := P₂.sUnion_eq_univ ▸ mem_univ x
    exact ⟨A ∩ B, ⟨⟨A, hA, B, hB, rfl⟩, ⟨x, hxA, hxB⟩⟩, hxA, hxB⟩

/-- Characterization of the strata of `LocallyClosedPartition.commonRefinement`. -/
@[simp, grind =]
theorem commonRefinement_strata (P₁ P₂ : LocallyClosedPartition X) :
    (P₁.commonRefinement P₂).strata =
      {W : Set X | (∃ A ∈ P₁.strata, ∃ B ∈ P₂.strata, W = A ∩ B) ∧ W.Nonempty} := by rfl

/-- `P₁.commonRefinement P₂` refines `P₁`. -/
theorem refines_commonRefinement_left (P₁ P₂ : LocallyClosedPartition X) :
    (P₁.commonRefinement P₂).Refines P₁ := by
  intro A hA
  refine ⟨{W : Set X | (∃ B ∈ P₂.strata, W = A ∩ B) ∧ W.Nonempty}, ?_, ?_⟩
  · rintro W ⟨⟨B, hB, rfl⟩, hne⟩
    exact ⟨⟨A, hA, B, hB, rfl⟩, hne⟩
  · ext x
    simp only [mem_sUnion, mem_ofPred_eq]
    refine ⟨fun hxA ↦ ?_, ?_⟩
    · obtain ⟨B, hB, hxB⟩ : x ∈ ⋃₀ P₂.strata := P₂.sUnion_eq_univ ▸ mem_univ x
      exact ⟨A ∩ B, ⟨⟨B, hB, rfl⟩, ⟨x, hxA, hxB⟩⟩, hxA, hxB⟩
    · rintro ⟨W, ⟨⟨_, _, rfl⟩, _⟩, hxA, _⟩
      exact hxA

/-- `P₁.commonRefinement P₂` refines `P₂`. -/
theorem refines_commonRefinement_right (P₁ P₂ : LocallyClosedPartition X) :
    (P₁.commonRefinement P₂).Refines P₂ := by
  intro B hB
  refine ⟨{W : Set X | (∃ A ∈ P₁.strata, W = A ∩ B) ∧ W.Nonempty}, ?_, ?_⟩
  · rintro W ⟨⟨A, hA, rfl⟩, hne⟩
    exact ⟨⟨A, hA, B, hB, rfl⟩, hne⟩
  · ext x
    simp only [mem_sUnion, mem_ofPred_eq]
    refine ⟨fun hxB ↦ ?_, ?_⟩
    · obtain ⟨A, hA, hxA⟩ : x ∈ ⋃₀ P₁.strata := P₁.sUnion_eq_univ ▸ mem_univ x
      exact ⟨A ∩ B, ⟨⟨A, hA, rfl⟩, ⟨x, hxA, hxB⟩⟩, hxA, hxB⟩
    · rintro ⟨W, ⟨⟨_, _, rfl⟩, _⟩, _, hxB⟩
      exact hxB

/-- The common refinement of two finite locally closed partitions is finite. -/
theorem finite_commonRefinement {P₁ P₂ : LocallyClosedPartition X} (h₁ : P₁.strata.Finite)
    (h₂ : P₂.strata.Finite) : (P₁.commonRefinement P₂).strata.Finite := by
  refine ((h₁.prod h₂).image fun p : Set X × Set X ↦ p.1 ∩ p.2).subset ?_
  rintro W ⟨⟨A, hA, B, hB, rfl⟩, _⟩
  exact ⟨(A, B), ⟨hA, hB⟩, rfl⟩

/-! ### Unions of strata and frontier regularity -/

/-- A subset $Z \subseteq X$ is a **union of strata** of `P : LocallyClosedPartition X` if
$Z = \bigcup_{T \in B} T$ for some subcollection $B \subseteq P.\mathrm{strata}$. -/
def IsUnionOfStrata (P : LocallyClosedPartition X) (Z : Set X) : Prop :=
  ∃ B ⊆ P.strata, Z = ⋃₀ B

/-- Unfolding characterization of `LocallyClosedPartition.IsUnionOfStrata`. -/
theorem isUnionOfStrata_iff {P : LocallyClosedPartition X} {Z : Set X} :
    P.IsUnionOfStrata Z ↔ ∃ B ⊆ P.strata, Z = ⋃₀ B := by rfl

/-- The empty subset is a union of strata of every locally closed partition. -/
theorem isUnionOfStrata_empty (P : LocallyClosedPartition X) : P.IsUnionOfStrata ∅ :=
  ⟨∅, empty_subset _, sUnion_empty.symm⟩

/-- The ambient space `Set.univ` is a union of strata of every locally closed partition. -/
theorem isUnionOfStrata_univ (P : LocallyClosedPartition X) : P.IsUnionOfStrata univ :=
  ⟨P.strata, Subset.rfl, P.sUnion_eq_univ.symm⟩

/-- Unions of strata of `P` are closed under set complementation. -/
theorem IsUnionOfStrata.compl {P : LocallyClosedPartition X} {Z : Set X}
    (hZ : P.IsUnionOfStrata Z) : P.IsUnionOfStrata Zᶜ := by
  obtain ⟨B, hBP, rfl⟩ := hZ
  refine ⟨P.strata \ B, sdiff_subset, ?_⟩
  ext x
  simp only [mem_compl_iff, mem_sUnion, mem_sdiff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨T, hTP, hxT⟩ : x ∈ ⋃₀ P.strata := P.sUnion_eq_univ ▸ mem_univ x
    exact ⟨T, ⟨hTP, fun hTB ↦ hx ⟨T, hTB, hxT⟩⟩, hxT⟩
  · rintro ⟨T, ⟨hTP, hTB⟩, hxT⟩ ⟨U, hUB, hxU⟩
    have hTU : T = U := by
      by_contra hne
      exact disjoint_left.mp (P.pairwiseDisjoint hTP (hBP hUB) hne) hxT hxU
    exact hTB (hTU ▸ hUB)

/-- Unions of strata of `P` are closed under binary union. -/
theorem IsUnionOfStrata.union {P : LocallyClosedPartition X} {Z₁ Z₂ : Set X}
    (h₁ : P.IsUnionOfStrata Z₁) (h₂ : P.IsUnionOfStrata Z₂) : P.IsUnionOfStrata (Z₁ ∪ Z₂) := by
  obtain ⟨B₁, hB₁, rfl⟩ := h₁
  obtain ⟨B₂, hB₂, rfl⟩ := h₂
  exact ⟨B₁ ∪ B₂, union_subset hB₁ hB₂, (sUnion_union B₁ B₂).symm⟩

/-- Unions of strata of `P` are closed under binary intersection. -/
theorem IsUnionOfStrata.inter {P : LocallyClosedPartition X} {Z₁ Z₂ : Set X}
    (h₁ : P.IsUnionOfStrata Z₁) (h₂ : P.IsUnionOfStrata Z₂) : P.IsUnionOfStrata (Z₁ ∩ Z₂) := by
  rw [← compl_compl (Z₁ ∩ Z₂), compl_inter]
  exact (h₁.compl.union h₂.compl).compl

/-- Unions of strata of `P` are closed under set difference. -/
theorem IsUnionOfStrata.sdiff {P : LocallyClosedPartition X} {Z₁ Z₂ : Set X}
    (h₁ : P.IsUnionOfStrata Z₁) (h₂ : P.IsUnionOfStrata Z₂) : P.IsUnionOfStrata (Z₁ \ Z₂) := by
  rw [sdiff_eq]
  exact h₁.inter h₂.compl

/-- Any union of strata of `P` remains a union of strata of any refinement `P'` of `P`. -/
theorem IsUnionOfStrata.of_refines {P P' : LocallyClosedPartition X} (href : P'.Refines P)
    {Z : Set X} (hZ : P.IsUnionOfStrata Z) : P'.IsUnionOfStrata Z := by
  obtain ⟨B, hBP, rfl⟩ := hZ
  refine ⟨{W : Set X | W ∈ P'.strata ∧ ∃ T ∈ B, W ⊆ T}, fun _ hW ↦ hW.1, ?_⟩
  ext x
  simp only [mem_sUnion, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hTB, hxT⟩
    obtain ⟨BT, hBT, hTeq⟩ := href T (hBP hTB)
    rw [hTeq] at hxT
    obtain ⟨W, hWBT, hxW⟩ := hxT
    exact ⟨W, ⟨hBT hWBT, T, hTB, hTeq ▸ subset_sUnion_of_mem hWBT⟩, hxW⟩
  · rintro ⟨W, ⟨_, T, hTB, hWT⟩, hxW⟩
    exact ⟨T, hTB, hWT hxW⟩

/-- Refinement of locally closed partitions is transitive. -/
theorem Refines.trans {P₁ P₂ P₃ : LocallyClosedPartition X} (h₁₂ : P₁.Refines P₂)
    (h₂₃ : P₂.Refines P₃) : P₁.Refines P₃ :=
  fun T hT ↦ IsUnionOfStrata.of_refines h₁₂ (h₂₃ T hT)

/-- A locally closed partition `P` is **frontier regular** if the topological closure of every
stratum $T \in P.\mathrm{strata}$ is a union of strata of `P`. -/
def IsFrontierRegular (P : LocallyClosedPartition X) : Prop :=
  ∀ T ∈ P.strata, P.IsUnionOfStrata (closure T)

/-- Unfolding characterization of `LocallyClosedPartition.IsFrontierRegular`. -/
theorem isFrontierRegular_iff {P : LocallyClosedPartition X} :
    P.IsFrontierRegular ↔ ∀ T ∈ P.strata, P.IsUnionOfStrata (closure T) := by rfl

variable (X) in
/-- The trivial locally closed partition of $X$ is frontier regular on every topological space. -/
theorem isFrontierRegular_trivial : (trivial X).IsFrontierRegular := by
  rintro T ⟨rfl, _⟩
  rw [closure_univ]
  exact (trivial X).isUnionOfStrata_univ

end Basic

end LocallyClosedPartition

/-! ### Frontier-regularity examples and constructibility characterizations -/

section WitnessesAndConstructibility

variable {X : Type*} [TopologicalSpace X]

/-- On $\mathbb{R}$, the binary locally closed partition into $(0, \infty)$ and $(-\infty, 0]$
is not frontier regular, because $\overline{(0, \infty)} = [0, \infty)$ meets $(-\infty, 0]$
without containing it. -/
theorem not_isFrontierRegular_puncturedReal :
    ¬ (LocallyClosedPartition.ofLocallyClosedPair (X := ℝ) (U := Ioi 0)
        isOpen_Ioi.isLocallyClosed
        isOpen_Ioi.isClosed_compl.isLocallyClosed).IsFrontierRegular := by
  intro hF
  let P := LocallyClosedPartition.ofLocallyClosedPair (X := ℝ) (U := Ioi 0)
    isOpen_Ioi.isLocallyClosed isOpen_Ioi.isClosed_compl.isLocallyClosed
  have hmem : Ioi (0 : ℝ) ∈ P.strata := ⟨Or.inl rfl, ⟨1, zero_lt_one⟩⟩
  obtain ⟨B, hBP, hcl⟩ := hF (Ioi 0) hmem
  rw [closure_Ioi] at hcl
  have h0 : (0 : ℝ) ∈ ⋃₀ B := hcl ▸ mem_Ici.mpr le_rfl
  obtain ⟨T, hTB, h0T⟩ := h0
  rcases (hBP hTB).1 with rfl | rfl
  · exact lt_irrefl (0 : ℝ) h0T
  · have hm1 : (-1 : ℝ) ∈ Ici (0 : ℝ) :=
      hcl ▸ ⟨(Ioi (0 : ℝ))ᶜ, hTB, fun h : (0 : ℝ) < -1 ↦ by norm_num at h⟩
    norm_num [mem_Ici] at hm1

/-- There exists a nontrivial topological space admitting a frontier-regular locally closed
partition. -/
theorem exists_nontrivial_isFrontierRegular :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (P : LocallyClosedPartition X),
      P.IsFrontierRegular :=
  ⟨ℝ, inferInstance, inferInstance, LocallyClosedPartition.trivial ℝ,
    LocallyClosedPartition.isFrontierRegular_trivial ℝ⟩

/-- There exists a nontrivial topological space admitting a locally closed partition that is not
frontier regular. -/
theorem exists_nontrivial_not_isFrontierRegular :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (P : LocallyClosedPartition X),
      ¬ P.IsFrontierRegular :=
  ⟨ℝ, inferInstance, inferInstance,
    LocallyClosedPartition.ofLocallyClosedPair (X := ℝ) (U := Ioi 0)
      isOpen_Ioi.isLocallyClosed isOpen_Ioi.isClosed_compl.isLocallyClosed,
    not_isFrontierRegular_puncturedReal⟩

/-- On **every** topological space $X$ (without any Noetherianity or compactness hypothesis), a
subset $Z \subseteq X$ is topologically constructible (`Topology.IsTopConstructible Z`) if and only
if $Z$ is a union of strata of some finite locally closed partition of $X$. -/
theorem isTopConstructible_iff_exists_finite_partition {Z : Set X} :
    Topology.IsTopConstructible Z ↔
      ∃ P : LocallyClosedPartition X, P.strata.Finite ∧ P.IsUnionOfStrata Z := by
  refine ⟨fun hZ ↦ ?_, ?_⟩
  · rw [Topology.isTopConstructible_iff, Topology.constructibleSubalgebra_def] at hZ
    induction hZ using BooleanSubalgebra.closure_bot_sup_induction with
    | mem U hU =>
      let P := LocallyClosedPartition.ofLocallyClosedPair hU.isLocallyClosed
        hU.isClosed_compl.isLocallyClosed
      refine ⟨P, LocallyClosedPartition.finite_ofLocallyClosedPair _ _,
        ⟨{T : Set X | T ∈ P.strata ∧ T = U}, fun _ h ↦ h.1, ?_⟩⟩
      ext x
      simp only [mem_sUnion, mem_ofPred_eq, P, LocallyClosedPartition.ofLocallyClosedPair_strata]
      exact ⟨fun hxU ↦ ⟨U, ⟨⟨Or.inl rfl, ⟨x, hxU⟩⟩, rfl⟩, hxU⟩,
        by rintro ⟨_, ⟨_, rfl⟩, hxU⟩; exact hxU⟩
    | bot =>
      exact ⟨LocallyClosedPartition.trivial X, LocallyClosedPartition.finite_trivial X,
        LocallyClosedPartition.isUnionOfStrata_empty _⟩
    | sup A _ B _ hA hB =>
      rcases hA with ⟨P₁, hfin₁, hUA⟩
      rcases hB with ⟨P₂, hfin₂, hUB⟩
      exact ⟨P₁.commonRefinement P₂, P₁.finite_commonRefinement hfin₁ hfin₂,
        (hUA.of_refines (P₁.refines_commonRefinement_left P₂)).union
          (hUB.of_refines (P₁.refines_commonRefinement_right P₂))⟩
    | compl A _ hA =>
      rcases hA with ⟨P, hfin, hUA⟩
      exact ⟨P, hfin, hUA.compl⟩
  · rintro ⟨P, hfin, B, hBP, rfl⟩
    exact Topology.IsTopConstructible.sUnion (hfin.subset hBP) fun T hTB ↦
      (P.isLocallyClosed_of_mem T (hBP hTB)).isTopConstructible

/-- Every finite family $\mathcal{F}$ of topologically constructible subsets of an arbitrary
topological space $X$ admits a single finite locally closed partition of $X$ in which every
$Z \in \mathcal{F}$ is a union of strata. -/
theorem exists_finite_partition_adapted_topConstructible {ℱ : Set (Set X)} (hFin : ℱ.Finite)
    (hCons : ∀ Z ∈ ℱ, Topology.IsTopConstructible Z) :
    ∃ P : LocallyClosedPartition X, P.strata.Finite ∧ ∀ Z ∈ ℱ, P.IsUnionOfStrata Z := by
  induction ℱ, hFin using Set.Finite.induction_on with
  | empty =>
    exact ⟨LocallyClosedPartition.trivial X, LocallyClosedPartition.finite_trivial X,
      fun _ h ↦ False.elim h⟩
  | @insert Z₀ G _ _ ih =>
    obtain ⟨P₀, hfin₀, hU₀⟩ :=
      isTopConstructible_iff_exists_finite_partition.mp (hCons Z₀ (mem_insert Z₀ G))
    obtain ⟨PG, hfinG, hUG⟩ := ih fun Z hZ ↦ hCons Z (mem_insert_of_mem Z₀ hZ)
    refine ⟨P₀.commonRefinement PG, P₀.finite_commonRefinement hfin₀ hfinG, fun Z hZ ↦ ?_⟩
    rcases mem_insert_iff.mp hZ with rfl | hZG
    · exact hU₀.of_refines (P₀.refines_commonRefinement_left PG)
    · exact (hUG Z hZG).of_refines (P₀.refines_commonRefinement_right PG)

/-- On any Noetherian topological space, a subset $Z \subseteq X$ is retrocompact-constructible
(`Topology.IsConstructible Z`) if and only if $Z$ is a union of strata of some finite locally
closed partition of $X$. -/
theorem isConstructible_iff_exists_finite_partition [NoetherianSpace X] {Z : Set X} :
    IsConstructible Z ↔
      ∃ P : LocallyClosedPartition X, P.strata.Finite ∧ P.IsUnionOfStrata Z :=
  Topology.isTopConstructible_iff_isConstructible.symm.trans
    isTopConstructible_iff_exists_finite_partition

/-- Every finite family $\mathcal{F}$ of constructible subsets of a Noetherian topological space $X$
admits a simultaneously adapted finite locally closed partition of $X$. -/
theorem exists_finite_partition_adapted [NoetherianSpace X] {ℱ : Set (Set X)} (hFin : ℱ.Finite)
    (hCons : ∀ Z ∈ ℱ, IsConstructible Z) :
    ∃ P : LocallyClosedPartition X, P.strata.Finite ∧ ∀ Z ∈ ℱ, P.IsUnionOfStrata Z :=
  exists_finite_partition_adapted_topConstructible hFin fun Z hZ ↦
    Topology.isTopConstructible_iff_isConstructible.mpr (hCons Z hZ)

end WitnessesAndConstructibility

end TopologicalSpace

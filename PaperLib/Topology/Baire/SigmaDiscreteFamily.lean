module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells

import PaperLib.Topology.Compactness.Pseudocompact
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# $\sigma$-Discrete Set Families, Hansell's Borel Union Theorems, and Stone--Montgomery Refinements

This module develops indexed $\sigma$-discrete families (`TopologicalSpace.IsSigmaDiscreteFamily`),
unindexed discrete and $\sigma$-discrete collections of subsets
(`TopologicalSpace.IsDiscreteSetFamily`, `TopologicalSpace.IsSigmaDiscreteSetFamily`), Hansell's
$F_\sigma$ ($\boldsymbol{\Sigma}^0_2$) and $G_\delta$ ($\boldsymbol{\Pi}^0_2$) union theorems,
Stone's $\sigma$-discrete open refinement theorem and small-extended-diameter open covers,
Montgomery's pairwise disjoint $\sigma$-discrete $F_\sigma$ partition refinement lemma, and concrete
integer and rational singleton witnesses on $\mathbb{R}$.

## Main declarations

- `TopologicalSpace.IsSigmaDiscreteFamily`, `TopologicalSpace.isSigmaDiscreteFamily_def`,
  `TopologicalSpace.isSigmaDiscreteFamily_iff`,
  `TopologicalSpace.IsDiscreteFamily.isSigmaDiscreteFamily`,
  `TopologicalSpace.IsSigmaDiscreteFamily.mono`,
  `TopologicalSpace.IsDiscreteFamily.isDiscreteSetFamily_range`,
  `TopologicalSpace.IsSigmaDiscreteFamily.isSigmaDiscreteSetFamily_range`: indexed
  $\sigma$-discrete families and passage to range collections.
- `TopologicalSpace.IsDiscreteSetFamily`, `TopologicalSpace.isDiscreteSetFamily_def`,
  `TopologicalSpace.isDiscreteSetFamily_iff`,
  `TopologicalSpace.isDiscreteSetFamily_iff_isDiscreteFamily_coe`,
  `TopologicalSpace.isDiscreteSetFamily_empty`, `TopologicalSpace.isDiscreteSetFamily_singleton`,
  `TopologicalSpace.IsDiscreteSetFamily.mono`,
  `TopologicalSpace.IsDiscreteSetFamily.pairwiseDisjoint`,
  `TopologicalSpace.IsDiscreteSetFamily.image_closure`,
  `TopologicalSpace.IsDiscreteSetFamily.image_inter`,
  `TopologicalSpace.IsDiscreteSetFamily.image_preimage_subtypeVal`,
  `TopologicalSpace.IsDiscreteSetFamily.image_diff`,
  `TopologicalSpace.IsDiscreteSetFamily.isClosed_sUnion`: discrete collections of subsets and
  permanence properties.
- `TopologicalSpace.IsSigmaDiscreteSetFamily`, `TopologicalSpace.isSigmaDiscreteSetFamily_def`,
  `TopologicalSpace.isSigmaDiscreteSetFamily_iff`,
  `TopologicalSpace.IsDiscreteSetFamily.isSigmaDiscreteSetFamily`,
  `TopologicalSpace.isSigmaDiscreteSetFamily_empty`,
  `TopologicalSpace.isSigmaDiscreteSetFamily_singleton`,
  `Set.Countable.isSigmaDiscreteSetFamily`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.mono`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.iUnion_nat`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.iUnion`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.union`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.image_closure`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.image_inter`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.image_preimage_subtypeVal`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.image_diff`: $\sigma$-discrete collections of subsets
  and countable-union, subfamily, closure, trace, pullback, and difference permanence.
- `TopologicalSpace.IsDiscreteSetFamily.isBoldfaceSigma0_two_sUnion`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.isBoldfaceSigma0_two_sUnion`,
  `TopologicalSpace.IsDiscreteSetFamily.isGδ_sUnion`: Hansell's $F_\sigma$ union theorem on
  arbitrary topological spaces and $G_\delta$ union theorem on pseudometrizable spaces.
- `TopologicalSpace.exists_isSigmaDiscreteFamily_isOpen_refinement`,
  `TopologicalSpace.exists_isSigmaDiscreteSetFamily_isOpen_refinement`,
  `TopologicalSpace.exists_isSigmaDiscreteSetFamily_isOpen_ediam_lt`: Stone's $\sigma$-discrete
  open refinement theorem on pseudo-extended-metric spaces and small-diameter $\sigma$-discrete
  open covers on pseudometric spaces.
- `TopologicalSpace.exists_isDiscreteFamily_isBoldfaceSigma0_two_refinement_wellFoundedLT`,
  `TopologicalSpace.exists_isDiscreteFamily_isBoldfaceSigma0_two_partition_refinement`,
  `TopologicalSpace.exists_isSigmaDiscreteSetFamily_isBoldfaceSigma0_two_partition_refinement`:
  Montgomery's pairwise disjoint $\sigma$-discrete $F_\sigma$ partition refinement lemma.
- `TopologicalSpace.isDiscreteSetFamily_singleton_int_real`,
  `TopologicalSpace.isSigmaDiscreteSetFamily_singleton_rat_real`,
  `TopologicalSpace.not_isDiscreteSetFamily_singleton_rat_real`: concrete discrete and
  non-discrete $\sigma$-discrete singleton collections on $\mathbb{R}$.

## References

* Eva Kopecká, Luděk Zajíček, *The Fréchet derivative is in the first Baire class*,
  arXiv:2608.02233 (2026) (source licensed under CC BY 4.0).
-/

public section

open Function Metric Set Topology
open scoped ENNReal

namespace TopologicalSpace

/-! ### 1. Indexed and unindexed discrete and $\sigma$-discrete families -/

section Families

variable {X : Type*} [TopologicalSpace X]

/-- An indexed family of subsets `A : ι → Set X` of a topological space $X$ is *$\sigma$-discrete*
if the index type `ι` decomposes into countably many subsets `B n` (`n : ℕ`) on each of which the
restricted family `fun i : B n ↦ A i.1` is discrete in $X$. -/
def IsSigmaDiscreteFamily {ι : Type*} (A : ι → Set X) : Prop :=
  ∃ B : ℕ → Set ι, (⋃ n : ℕ, B n) = Set.univ ∧ ∀ n : ℕ, IsDiscreteFamily (fun i : B n ↦ A i.val)

/-- Definitional unfolding of `TopologicalSpace.IsSigmaDiscreteFamily`. -/
theorem isSigmaDiscreteFamily_def {ι : Type*} (A : ι → Set X) :
    IsSigmaDiscreteFamily A =
      (∃ B : ℕ → Set ι, (⋃ n : ℕ, B n) = Set.univ ∧
        ∀ n : ℕ, IsDiscreteFamily (fun i : B n ↦ A i.val)) := by
  rfl

/-- Characterization of `TopologicalSpace.IsSigmaDiscreteFamily`. -/
@[simp, grind =]
theorem isSigmaDiscreteFamily_iff {ι : Type*} {A : ι → Set X} :
    IsSigmaDiscreteFamily A ↔
      ∃ B : ℕ → Set ι, (⋃ n : ℕ, B n) = Set.univ ∧
        ∀ n : ℕ, IsDiscreteFamily (fun i : B n ↦ A i.val) := by
  rfl

/-- Every discrete indexed family is $\sigma$-discrete. -/
theorem IsDiscreteFamily.isSigmaDiscreteFamily {ι : Type*} {A : ι → Set X}
    (hA : IsDiscreteFamily A) : IsSigmaDiscreteFamily A :=
  ⟨fun _ ↦ Set.univ, Set.iUnion_const Set.univ, fun _ ↦ hA.comp_injective Subtype.val_injective⟩

/-- Shrinking each member of a $\sigma$-discrete indexed family preserves
`TopologicalSpace.IsSigmaDiscreteFamily`. -/
theorem IsSigmaDiscreteFamily.mono {ι : Type*} {A A' : ι → Set X}
    (hAA' : ∀ i, A' i ⊆ A i) (hA : IsSigmaDiscreteFamily A) : IsSigmaDiscreteFamily A' := by
  obtain ⟨B, hcov, hdisc⟩ := hA
  exact ⟨B, hcov, fun n ↦ (hdisc n).mono fun i ↦ hAA' i.val⟩

/-- A collection `ℱ : Set (Set X)` of subsets of a topological space $X$ is *discrete* if every
point $x \in X$ has an open neighborhood `V` meeting at most one member of `ℱ`. -/
def IsDiscreteSetFamily (ℱ : Set (Set X)) : Prop :=
  ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ {F ∈ ℱ | (V ∩ F).Nonempty}.Subsingleton

/-- Definitional unfolding of `TopologicalSpace.IsDiscreteSetFamily`. -/
theorem isDiscreteSetFamily_def (ℱ : Set (Set X)) :
    IsDiscreteSetFamily ℱ =
      ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ {F ∈ ℱ | (V ∩ F).Nonempty}.Subsingleton := by
  rfl

/-- Pointwise open-neighborhood characterization of `TopologicalSpace.IsDiscreteSetFamily`. -/
@[grind =]
theorem isDiscreteSetFamily_iff {ℱ : Set (Set X)} :
    IsDiscreteSetFamily ℱ ↔
      ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ {F ∈ ℱ | (V ∩ F).Nonempty}.Subsingleton := by
  rfl

/-- A collection `ℱ : Set (Set X)` is discrete in $X$ if and only if its tautologically indexed
family `((↑) : ℱ → Set X)` is discrete in $X$. -/
theorem isDiscreteSetFamily_iff_isDiscreteFamily_coe {ℱ : Set (Set X)} :
    IsDiscreteSetFamily ℱ ↔ IsDiscreteFamily ((↑) : ℱ → Set X) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨V, hVo, hxV, hsub⟩ := h x
    exact ⟨V, hVo, hxV, fun i hi j hj ↦ Subtype.ext (hsub ⟨i.property, hi⟩ ⟨j.property, hj⟩)⟩
  · obtain ⟨V, hVo, hxV, hsub⟩ := h x
    exact ⟨V, hVo, hxV, fun F₁ h₁ F₂ h₂ ↦
      congrArg Subtype.val (@hsub ⟨F₁, h₁.1⟩ h₁.2 ⟨F₂, h₂.1⟩ h₂.2)⟩

/-- The range collection `Set.range A` of any discrete indexed family `A : ι → Set X` is discrete in
$X$. -/
theorem IsDiscreteFamily.isDiscreteSetFamily_range {ι : Type*} {A : ι → Set X}
    (hA : IsDiscreteFamily A) : IsDiscreteSetFamily (Set.range A) := fun x ↦ by
  obtain ⟨V, hVo, hxV, hsub⟩ := hA x
  refine ⟨V, hVo, hxV, ?_⟩
  rintro _ ⟨⟨i, rfl⟩, hi⟩ _ ⟨⟨j, rfl⟩, hj⟩
  exact congrArg A (hsub hi hj)

/-- The empty collection of subsets is discrete in $X$. -/
@[simp, grind .]
theorem isDiscreteSetFamily_empty : IsDiscreteSetFamily (∅ : Set (Set X)) := fun x ↦
  ⟨Set.univ, isOpen_univ, mem_univ x, subsingleton_empty.anti fun _ h ↦ h.1⟩

/-- Every singleton collection `{A}` of subsets is discrete in $X$. -/
@[simp, grind .]
theorem isDiscreteSetFamily_singleton {A : Set X} :
    IsDiscreteSetFamily ({A} : Set (Set X)) := fun x ↦
  ⟨Set.univ, isOpen_univ, mem_univ x, subsingleton_singleton.anti fun _ h ↦ h.1⟩

/-- Every subcollection of a discrete collection is discrete. -/
theorem IsDiscreteSetFamily.mono {ℱ 𝒢 : Set (Set X)} (h : 𝒢 ⊆ ℱ) (hℱ : IsDiscreteSetFamily ℱ) :
    IsDiscreteSetFamily 𝒢 := fun x ↦ by
  obtain ⟨V, hVo, hxV, hsub⟩ := hℱ x
  exact ⟨V, hVo, hxV, hsub.anti fun _ hF ↦ ⟨h hF.1, hF.2⟩⟩

/-- Distinct members of a discrete collection of subsets are disjoint. -/
theorem IsDiscreteSetFamily.pairwiseDisjoint {ℱ : Set (Set X)} (hℱ : IsDiscreteSetFamily ℱ) :
    ℱ.PairwiseDisjoint id := by
  intro F₁ h₁ F₂ h₂ hne
  rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨V, -, hxV, hsub⟩ := hℱ x
  exact hne (hsub ⟨h₁, x, hxV, hx₁⟩ ⟨h₂, x, hxV, hx₂⟩)

/-- Taking closures memberwise preserves `TopologicalSpace.IsDiscreteSetFamily`. -/
theorem IsDiscreteSetFamily.image_closure {ℱ : Set (Set X)} (hℱ : IsDiscreteSetFamily ℱ) :
    IsDiscreteSetFamily (_root_.closure '' ℱ) := by
  have hcoe := (isDiscreteSetFamily_iff_isDiscreteFamily_coe.mp hℱ).closure
  have hrange : _root_.closure '' ℱ = Set.range (fun F : ℱ ↦ _root_.closure F.val) := by
    ext A
    simp only [mem_image, mem_range, Subtype.exists, exists_prop]
  rw [hrange]
  exact hcoe.isDiscreteSetFamily_range

/-- Intersecting every member of a discrete collection with a subset `M : Set X` yields a discrete
collection in the ambient space $X$. -/
theorem IsDiscreteSetFamily.image_inter {ℱ : Set (Set X)} (hℱ : IsDiscreteSetFamily ℱ)
    (M : Set X) : IsDiscreteSetFamily ((fun F ↦ F ∩ M) '' ℱ) := fun x ↦ by
  obtain ⟨V, hVo, hxV, hsub⟩ := hℱ x
  refine ⟨V, hVo, hxV, ?_⟩
  rintro _ ⟨⟨F₁, hF₁, rfl⟩, y₁, hy₁V, hy₁F, -⟩ _ ⟨⟨F₂, hF₂, rfl⟩, y₂, hy₂V, hy₂F, -⟩
  exact congrArg (fun F ↦ F ∩ M) (hsub ⟨hF₁, y₁, hy₁V, hy₁F⟩ ⟨hF₂, y₂, hy₂V, hy₂F⟩)

/-- Pulling a discrete collection in $X$ back to a subspace `M : Set X` along `Subtype.val` yields
a discrete collection in the subspace `M`. -/
theorem IsDiscreteSetFamily.image_preimage_subtypeVal {ℱ : Set (Set X)}
    (hℱ : IsDiscreteSetFamily ℱ) (M : Set X) :
    IsDiscreteSetFamily (((Subtype.val : M → X) ⁻¹' ·) '' ℱ) := fun x ↦ by
  obtain ⟨V, hVo, hxV, hsub⟩ := hℱ x.val
  refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtypeVal, hxV, ?_⟩
  rintro _ ⟨⟨F₁, hF₁, rfl⟩, y₁, hy₁V, hy₁F⟩ _ ⟨⟨F₂, hF₂, rfl⟩, y₂, hy₂V, hy₂F⟩
  exact congrArg ((Subtype.val : M → X) ⁻¹' ·)
    (hsub ⟨hF₁, y₁.val, hy₁V, hy₁F⟩ ⟨hF₂, y₂.val, hy₂V, hy₂F⟩)

/-- Removing a subset `S : Set X` from every member of a discrete collection preserves
`TopologicalSpace.IsDiscreteSetFamily`. -/
theorem IsDiscreteSetFamily.image_diff {ℱ : Set (Set X)} (hℱ : IsDiscreteSetFamily ℱ)
    (S : Set X) : IsDiscreteSetFamily ((fun F ↦ F \ S) '' ℱ) := fun x ↦ by
  obtain ⟨V, hVo, hxV, hsub⟩ := hℱ x
  refine ⟨V, hVo, hxV, ?_⟩
  rintro _ ⟨⟨F₁, hF₁, rfl⟩, y₁, hy₁V, hy₁F, -⟩ _ ⟨⟨F₂, hF₂, rfl⟩, y₂, hy₂V, hy₂F, -⟩
  exact congrArg (fun F ↦ F \ S) (hsub ⟨hF₁, y₁, hy₁V, hy₁F⟩ ⟨hF₂, y₂, hy₂V, hy₂F⟩)

/-- The union `⋃₀ ℱ` of a discrete collection of closed subsets is closed. -/
theorem IsDiscreteSetFamily.isClosed_sUnion {ℱ : Set (Set X)} (hℱ : IsDiscreteSetFamily ℱ)
    (hc : ∀ F ∈ ℱ, IsClosed F) : IsClosed (⋃₀ ℱ) := by
  rw [sUnion_eq_iUnion]
  exact (isDiscreteSetFamily_iff_isDiscreteFamily_coe.mp hℱ).isClosed_iUnion fun F ↦ hc F.val
      F.property

/-- A collection `ℱ : Set (Set X)` of subsets of a topological space $X$ is *$\sigma$-discrete* if
it is a countable union `⋃ n : ℕ, B n` of discrete collections `B n` in $X$. -/
def IsSigmaDiscreteSetFamily (ℱ : Set (Set X)) : Prop :=
  ∃ B : ℕ → Set (Set X), ℱ = (⋃ n : ℕ, B n) ∧ ∀ n : ℕ, IsDiscreteSetFamily (B n)

/-- Definitional unfolding of `TopologicalSpace.IsSigmaDiscreteSetFamily`. -/
theorem isSigmaDiscreteSetFamily_def (ℱ : Set (Set X)) :
    IsSigmaDiscreteSetFamily ℱ =
      (∃ B : ℕ → Set (Set X), ℱ = (⋃ n : ℕ, B n) ∧ ∀ n : ℕ, IsDiscreteSetFamily (B n)) := by
  rfl

/-- Characterization of `TopologicalSpace.IsSigmaDiscreteSetFamily`. -/
@[grind =]
theorem isSigmaDiscreteSetFamily_iff {ℱ : Set (Set X)} :
    IsSigmaDiscreteSetFamily ℱ ↔
      ∃ B : ℕ → Set (Set X), ℱ = (⋃ n : ℕ, B n) ∧ ∀ n : ℕ, IsDiscreteSetFamily (B n) := by
  rfl

/-- Every discrete collection of subsets is $\sigma$-discrete. -/
theorem IsDiscreteSetFamily.isSigmaDiscreteSetFamily {ℱ : Set (Set X)}
    (hℱ : IsDiscreteSetFamily ℱ) : IsSigmaDiscreteSetFamily ℱ :=
  ⟨fun _ ↦ ℱ, (Set.iUnion_const ℱ).symm, fun _ ↦ hℱ⟩

/-- The range collection `Set.range A` of any $\sigma$-discrete indexed family `A : ι → Set X` is a
$\sigma$-discrete collection in $X$. -/
theorem IsSigmaDiscreteFamily.isSigmaDiscreteSetFamily_range {ι : Type*} {A : ι → Set X}
    (hA : IsSigmaDiscreteFamily A) : IsSigmaDiscreteSetFamily (Set.range A) := by
  obtain ⟨B, hcov, hdisc⟩ := hA
  refine ⟨fun n ↦ Set.range (fun i : B n ↦ A i.val), ?_,
    fun n ↦ (hdisc n).isDiscreteSetFamily_range⟩
  ext F
  simp only [mem_range, mem_iUnion, Subtype.exists]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ i)
  exact ⟨n, i, hn, hi⟩

/-- The empty collection of subsets is $\sigma$-discrete in $X$. -/
@[simp, grind .]
theorem isSigmaDiscreteSetFamily_empty : IsSigmaDiscreteSetFamily (∅ : Set (Set X)) :=
  isDiscreteSetFamily_empty.isSigmaDiscreteSetFamily

/-- Every singleton collection `{A}` of subsets is $\sigma$-discrete in $X$. -/
@[simp, grind .]
theorem isSigmaDiscreteSetFamily_singleton {A : Set X} :
    IsSigmaDiscreteSetFamily ({A} : Set (Set X)) :=
  isDiscreteSetFamily_singleton.isSigmaDiscreteSetFamily

/-- Every countable collection of subsets of $X$ is $\sigma$-discrete in $X$. -/
theorem _root_.Set.Countable.isSigmaDiscreteSetFamily {ℱ : Set (Set X)} (hℱ : ℱ.Countable) :
    IsSigmaDiscreteSetFamily ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · exact isSigmaDiscreteSetFamily_empty
  · obtain ⟨f, rfl⟩ := hℱ.exists_eq_range hne
    refine ⟨fun n ↦ {f n}, ?_, fun _ ↦ isDiscreteSetFamily_singleton⟩
    ext A
    simp only [mem_range, mem_iUnion, mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩

/-- Every subcollection of a $\sigma$-discrete collection is $\sigma$-discrete. -/
theorem IsSigmaDiscreteSetFamily.mono {ℱ 𝒢 : Set (Set X)} (h : 𝒢 ⊆ ℱ)
    (hℱ : IsSigmaDiscreteSetFamily ℱ) : IsSigmaDiscreteSetFamily 𝒢 := by
  obtain ⟨B, rfl, hB⟩ := hℱ
  refine ⟨fun n ↦ 𝒢 ∩ B n, ?_, fun n ↦ (hB n).mono inter_subset_right⟩
  rw [← inter_iUnion, inter_eq_self_of_subset_left h]

/-- A countable `ℕ`-indexed union of $\sigma$-discrete collections is $\sigma$-discrete. -/
theorem IsSigmaDiscreteSetFamily.iUnion_nat {B : ℕ → Set (Set X)}
    (hB : ∀ n, IsSigmaDiscreteSetFamily (B n)) :
    IsSigmaDiscreteSetFamily (⋃ n : ℕ, B n) := by
  choose C hC_eq hC_disc using hB
  refine ⟨fun p ↦ C (Nat.unpair p).1 (Nat.unpair p).2, ?_,
    fun p ↦ hC_disc (Nat.unpair p).1 (Nat.unpair p).2⟩
  ext F
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    rw [hC_eq n, mem_iUnion] at hn
    obtain ⟨m, hm⟩ := hn
    refine ⟨Nat.pair n m, ?_⟩
    rwa [Nat.unpair_pair]
  · rintro ⟨p, hp⟩
    refine ⟨(Nat.unpair p).1, ?_⟩
    rw [hC_eq]
    exact mem_iUnion.mpr ⟨(Nat.unpair p).2, hp⟩

/-- An indexed union of $\sigma$-discrete collections over any countable index type `κ` is
$\sigma$-discrete. -/
theorem IsSigmaDiscreteSetFamily.iUnion {κ : Sort*} [Countable κ] {B : κ → Set (Set X)}
    (hB : ∀ k, IsSigmaDiscreteSetFamily (B k)) :
    IsSigmaDiscreteSetFamily (⋃ k : κ, B k) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hemp : (⋃ k : κ, B k) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx ↦
        let ⟨k, _⟩ := mem_iUnion.mp hx
        hκ.false k
    rw [hemp]
    exact isSigmaDiscreteSetFamily_empty
  · obtain ⟨g, hg⟩ := exists_surjective_nat κ
    have hcomp : (⋃ k : κ, B k) = ⋃ n : ℕ, B (g n) := by
      ext F
      simp only [mem_iUnion]
      exact ⟨fun ⟨k, hk⟩ ↦ let ⟨n, hn⟩ := hg k; ⟨n, hn ▸ hk⟩, fun ⟨n, hn⟩ ↦ ⟨g n, hn⟩⟩
    rw [hcomp]
    exact .iUnion_nat fun n ↦ hB (g n)

/-- Binary unions preserve `TopologicalSpace.IsSigmaDiscreteSetFamily`. -/
theorem IsSigmaDiscreteSetFamily.union {ℱ 𝒢 : Set (Set X)} (hℱ : IsSigmaDiscreteSetFamily ℱ)
    (h𝒢 : IsSigmaDiscreteSetFamily 𝒢) : IsSigmaDiscreteSetFamily (ℱ ∪ 𝒢) := by
  have hunion : ℱ ∪ 𝒢 = ⋃ b : Bool, cond b ℱ 𝒢 := by
    ext F
    simp only [mem_union, mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨true, h1⟩) (fun h2 ↦ ⟨false, h2⟩),
      fun ⟨b, hb⟩ ↦ by cases b; exacts [Or.inr hb, Or.inl hb]⟩
  rw [hunion]
  exact .iUnion fun b ↦ by cases b; exacts [h𝒢, hℱ]

/-- Taking closures memberwise preserves `TopologicalSpace.IsSigmaDiscreteSetFamily`. -/
theorem IsSigmaDiscreteSetFamily.image_closure {ℱ : Set (Set X)}
    (hℱ : IsSigmaDiscreteSetFamily ℱ) : IsSigmaDiscreteSetFamily (_root_.closure '' ℱ) := by
  obtain ⟨B, rfl, hB⟩ := hℱ
  exact ⟨fun n ↦ _root_.closure '' B n, image_iUnion, fun n ↦ (hB n).image_closure⟩

/-- Intersecting every member of a $\sigma$-discrete collection with a subset `M : Set X` preserves
`TopologicalSpace.IsSigmaDiscreteSetFamily`. -/
theorem IsSigmaDiscreteSetFamily.image_inter {ℱ : Set (Set X)} (hℱ : IsSigmaDiscreteSetFamily ℱ)
    (M : Set X) : IsSigmaDiscreteSetFamily ((fun F ↦ F ∩ M) '' ℱ) := by
  obtain ⟨B, rfl, hB⟩ := hℱ
  exact ⟨fun n ↦ (fun F ↦ F ∩ M) '' B n, image_iUnion, fun n ↦ (hB n).image_inter M⟩

/-- Pulling a $\sigma$-discrete collection in $X$ back to a subspace `M : Set X` along `Subtype.val`
yields a $\sigma$-discrete collection in `M`. -/
theorem IsSigmaDiscreteSetFamily.image_preimage_subtypeVal {ℱ : Set (Set X)}
    (hℱ : IsSigmaDiscreteSetFamily ℱ) (M : Set X) :
    IsSigmaDiscreteSetFamily (((Subtype.val : M → X) ⁻¹' ·) '' ℱ) := by
  obtain ⟨B, rfl, hB⟩ := hℱ
  exact ⟨fun n ↦ ((Subtype.val : M → X) ⁻¹' ·) '' B n, image_iUnion,
    fun n ↦ (hB n).image_preimage_subtypeVal M⟩

/-- Removing a subset `S : Set X` from every member of a $\sigma$-discrete collection preserves
`TopologicalSpace.IsSigmaDiscreteSetFamily`. -/
theorem IsSigmaDiscreteSetFamily.image_diff {ℱ : Set (Set X)} (hℱ : IsSigmaDiscreteSetFamily ℱ)
    (S : Set X) : IsSigmaDiscreteSetFamily ((fun F ↦ F \ S) '' ℱ) := by
  obtain ⟨B, rfl, hB⟩ := hℱ
  exact ⟨fun n ↦ (fun F ↦ F \ S) '' B n, image_iUnion, fun n ↦ (hB n).image_diff S⟩

end Families

/-! ### 2. Hansell's $F_\sigma$ and $G_\delta$ union theorems -/

section HansellBorelUnions

/-- **Hansell's discrete $F_\sigma$ union theorem**: in any topological space $X$, the union
`⋃₀ ℱ` of a discrete collection `ℱ` of $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) subsets belongs to
$\boldsymbol{\Sigma}^0_2$. -/
theorem IsDiscreteSetFamily.isBoldfaceSigma0_two_sUnion {X : Type*} [TopologicalSpace X]
    {ℱ : Set (Set X)} (hℱ : IsDiscreteSetFamily ℱ)
    (hF : ∀ F ∈ ℱ, PaperLib.Descriptive.IsBoldfaceSigma0 2 F) :
    PaperLib.Descriptive.IsBoldfaceSigma0 2 (⋃₀ ℱ) := by
  have hF' : ∀ F : ℱ, ∃ C : ℕ → Set X, (∀ k : ℕ, IsClosed (C k)) ∧ F.val = ⋃ k : ℕ, C k :=
    fun F ↦ PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp (hF F.val F.property)
  choose C hC_closed hC_eq using hF'
  have hℱ_coe : IsDiscreteFamily ((↑) : ℱ → Set X) :=
    isDiscreteSetFamily_iff_isDiscreteFamily_coe.mp hℱ
  refine PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
    ⟨fun k ↦ ⋃ F : ℱ, C F k, fun k ↦ ?_, ?_⟩
  · have hC_disc : IsDiscreteFamily (fun F : ℱ ↦ C F k) :=
      hℱ_coe.mono fun F ↦ by
        rw [hC_eq F]
        exact subset_iUnion (C F) k
    exact hC_disc.isClosed_iUnion fun F ↦ hC_closed F k
  · ext x
    simp only [mem_sUnion, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨F, hF_mem, hxF⟩
      have hFeq : F = ⋃ k, C ⟨F, hF_mem⟩ k := hC_eq ⟨F, hF_mem⟩
      rw [hFeq, mem_iUnion] at hxF
      obtain ⟨k, hxk⟩ := hxF
      exact ⟨k, F, hF_mem, hxk⟩
    · rintro ⟨k, F, hF_mem, hxk⟩
      have hFeq : F = ⋃ m, C ⟨F, hF_mem⟩ m := hC_eq ⟨F, hF_mem⟩
      exact ⟨F, hF_mem, hFeq ▸ mem_iUnion.mpr ⟨k, hxk⟩⟩

/-- **Hansell's $\sigma$-discrete $F_\sigma$ union theorem**: in any topological space $X$, the
union `⋃₀ ℱ` of a $\sigma$-discrete collection `ℱ` of $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$)
subsets belongs to $\boldsymbol{\Sigma}^0_2$. -/
theorem IsSigmaDiscreteSetFamily.isBoldfaceSigma0_two_sUnion {X : Type*} [TopologicalSpace X]
    {ℱ : Set (Set X)} (hℱ : IsSigmaDiscreteSetFamily ℱ)
    (hF : ∀ F ∈ ℱ, PaperLib.Descriptive.IsBoldfaceSigma0 2 F) :
    PaperLib.Descriptive.IsBoldfaceSigma0 2 (⋃₀ ℱ) := by
  obtain ⟨B, rfl, hB⟩ := hℱ
  rw [sUnion_iUnion]
  exact PaperLib.Descriptive.IsBoldfaceSigma0.iUnion_nat fun n ↦
    (hB n).isBoldfaceSigma0_two_sUnion fun F hFB ↦ hF F (mem_iUnion.mpr ⟨n, hFB⟩)

/-- **Hansell's discrete $G_\delta$ union theorem**: in any pseudometrizable topological space $X$,
the union `⋃₀ ℱ` of a discrete collection `ℱ` of $G_\delta$ subsets is a $G_\delta$ subset of
$X$. -/
theorem IsDiscreteSetFamily.isGδ_sUnion {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {ℱ : Set (Set X)} (hℱ : IsDiscreteSetFamily ℱ) (hG : ∀ F ∈ ℱ, IsGδ F) :
    IsGδ (⋃₀ ℱ) := by
  classical
  have hℱ_coe : IsDiscreteFamily ((↑) : ℱ → Set X) :=
    isDiscreteSetFamily_iff_isDiscreteFamily_coe.mp hℱ
  have hcl : IsDiscreteFamily (fun F : ℱ ↦ _root_.closure F.val) := hℱ_coe.closure
  have hcl_disj : Pairwise (Disjoint on (fun F : ℱ ↦ _root_.closure F.val)) := hcl.pairwise_disjoint
  let K : Set X := ⋃ F : ℱ, _root_.closure F.val
  have hK_closed : IsClosed K := hcl.isClosed_iUnion fun _ ↦ isClosed_closure
  let R : ℱ → Set X := fun F ↦ ⋃ G : {G : ℱ // G ≠ F}, _root_.closure G.val.val
  have hR_closed : ∀ F : ℱ, IsClosed (R F) := fun F ↦
    (hcl.comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦ isClosed_closure
  have hR_disj : ∀ F : ℱ, Disjoint (_root_.closure F.val) (R F) := by
    intro F
    rw [Set.disjoint_left]
    intro x hxF hxR
    obtain ⟨⟨G, hGF⟩, hxG⟩ := mem_iUnion.mp hxR
    exact Set.disjoint_left.mp (hcl_disj hGF.symm) hxF hxG
  have hU_ex : ∀ F : ℱ, ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ F.val = ⋂ n, U n :=
    fun F ↦ (hG F.val F.property).eq_iInter_nat
  choose U hU_open hU_eq using hU_ex
  let W : ℱ → ℕ → Set X := fun F n ↦ U F n \ R F
  have hW_open : ∀ F n, IsOpen (W F n) := fun F n ↦ (hU_open F n).sdiff (hR_closed F)
  have heq : ⋃₀ ℱ = K ∩ ⋂ n : ℕ, ⋃ F : ℱ, W F n := by
    ext x
    simp only [K, mem_sUnion, mem_inter_iff, mem_iUnion, mem_iInter, Subtype.exists]
    constructor
    · rintro ⟨F, hF_mem, hxF⟩
      refine ⟨⟨F, hF_mem, subset_closure hxF⟩, fun n ↦ ⟨F, hF_mem, ?_, ?_⟩⟩
      · have hxF' : x ∈ ⋂ m, U ⟨F, hF_mem⟩ m := hU_eq ⟨F, hF_mem⟩ ▸ hxF
        exact mem_iInter.mp hxF' n
      · exact Set.disjoint_left.mp (hR_disj ⟨F, hF_mem⟩) (subset_closure hxF)
    · rintro ⟨⟨F, hF_mem, hxcl⟩, hxW⟩
      have hFeq : F = ⋂ n, U ⟨F, hF_mem⟩ n := hU_eq ⟨F, hF_mem⟩
      refine ⟨F, hF_mem, hFeq ▸ mem_iInter.mpr ?_⟩
      intro n
      obtain ⟨F', hF'_mem, hxW'⟩ := hxW n
      have heqF : (⟨F', hF'_mem⟩ : ℱ) = ⟨F, hF_mem⟩ := by
        by_contra hne
        have hxR' : x ∈ R ⟨F', hF'_mem⟩ :=
          mem_iUnion.mpr ⟨⟨⟨F, hF_mem⟩, Ne.symm hne⟩, hxcl⟩
        exact hxW'.2 hxR'
      cases heqF
      exact hxW'.1
  rw [heq]
  exact hK_closed.isGδ.inter (IsGδ.iInter_of_isOpen fun n ↦ isOpen_iUnion fun F ↦ hW_open F n)

end HansellBorelUnions

/-! ### 3. Stone's $\sigma$-discrete open refinement theorem and small-diameter open covers -/

section StoneRefinement

/-- **Stone's $\sigma$-discrete open refinement theorem**: every open cover `s : ι → Set X` of a
pseudo-extended-metric space $X$ admits an open refinement `D : ℕ → ι → Set X` covering $X$ such
that `D n` is a discrete family in $X$ for every `n : ℕ`. -/
theorem exists_isSigmaDiscreteFamily_isOpen_refinement {X : Type*} [PseudoEMetricSpace X]
    {ι : Type*} (s : ι → Set X) (ho : ∀ i, IsOpen (s i)) (hcov : (⋃ i, s i) = Set.univ) :
    ∃ D : ℕ → ι → Set X,
      (∀ n i, IsOpen (D n i)) ∧
      (∀ n i, D n i ⊆ s i) ∧
      (⋃ n, ⋃ i, D n i) = Set.univ ∧
      ∀ n, IsDiscreteFamily (D n) := by
  have pow_pos : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k ↦
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
  have h2pow : ∀ n : ℕ, 2 * (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 2⁻¹ ^ n := fun n ↦ by
    simp [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hcov' : ∀ x : X, ∃ i : ι, x ∈ s i := iUnion_eq_univ_iff.mp hcov
  obtain ⟨lo, wf⟩ := exists_wellFoundedLT ι
  let ind (x : X) : ι := wellFounded_lt.min {i : ι | x ∈ s i} (hcov' x)
  have mem_ind (x : X) : x ∈ s (ind x) := wellFounded_lt.min_mem {i : ι | x ∈ s i} (hcov' x)
  have notMem_of_lt_ind {x : X} {i : ι} (hlt : i < ind x) (hxi : x ∈ s i) : False :=
    wellFounded_lt.not_lt_min {i : ι | x ∈ s i} hxi hlt
  set D : ℕ → ι → Set X :=
    Nat.strongRec fun n D' i ↦
      ⋃ (x : X) (_ : ind x = i) (_ : eball x (3 * 2⁻¹ ^ n) ⊆ s i)
        (_ : ∀ (m : ℕ) (H : m < n), ∀ j : ι, x ∉ D' m H j), eball x (2⁻¹ ^ n) with hD
  have Dn (n : ℕ) (i : ι) :
      D n i = ⋃ (x : X) (_ : ind x = i) (_ : eball x (3 * 2⁻¹ ^ n) ⊆ s i)
        (_ : ∀ m < n, ∀ j : ι, x ∉ D m j), eball x (2⁻¹ ^ n) := by
    simp only [hD]
    rw [Nat.strongRec_eq]
  have memD {n : ℕ} {i : ι} {y : X} :
      y ∈ D n i ↔ ∃ x : X, ind x = i ∧ eball x (3 * 2⁻¹ ^ n) ⊆ s i ∧
        (∀ m < n, ∀ j : ι, x ∉ D m j) ∧ edist y x < 2⁻¹ ^ n := by
    rw [Dn n i]
    simp only [mem_iUnion, mem_eball, exists_prop]
  have Dcov (x : X) : ∃ n i, x ∈ D n i := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, eball x (3 * 2⁻¹ ^ n) ⊆ s (ind x) := by
      rcases EMetric.isOpen_iff.1 (ho (ind x)) x (mem_ind x) with ⟨ε, ε0, hε⟩
      have hε3 : 0 < ε / 3 := ENNReal.div_pos_iff.2 ⟨ε0.ne', ENNReal.coe_ne_top⟩
      rcases ENNReal.exists_inv_two_pow_lt hε3.ne' with ⟨n, hn⟩
      refine ⟨n, Subset.trans (eball_subset_eball ?_) hε⟩
      simpa only [div_eq_mul_inv, mul_comm] using (ENNReal.mul_lt_of_lt_div hn).le
    by_contra! h
    exact h n (ind x) (memD.2 ⟨x, rfl, hn, fun _ _ _ ↦ h _ _, mem_eball_self (pow_pos n)⟩)
  have Dopen (n : ℕ) (i : ι) : IsOpen (D n i) := by
    rw [Dn]
    iterate 4 refine isOpen_iUnion fun _ ↦ ?_
    exact isOpen_eball
  have HDS (n : ℕ) (i : ι) : D n i ⊆ s i := by
    intro x hx
    rcases memD.1 hx with ⟨y, rfl, hsub, -, hyx⟩
    exact hsub (hyx.trans_le (le_mul_of_one_le_left' (by norm_num)))
  refine ⟨D, Dopen, HDS, ?_, fun n x₀ ↦ ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact Dcov x
  · refine ⟨eball x₀ (2⁻¹ ^ (n + 1)), isOpen_eball, mem_eball_self (pow_pos (n + 1)), ?_⟩
    have haux : ∀ {j₁ j₂ : ι} {y z : X}, j₁ < j₂ →
        y ∈ eball x₀ (2⁻¹ ^ (n + 1)) ∩ D n j₁ →
        z ∈ eball x₀ (2⁻¹ ^ (n + 1)) ∩ D n j₂ → False := by
      intro j₁ j₂ y z hlt ⟨hyB, hyD⟩ ⟨hzB, hzD⟩
      rcases memD.1 hyD with ⟨y', rfl, hsuby, -, hdisty⟩
      rcases memD.1 hzD with ⟨z', rfl, -, -, hdistz⟩
      rw [mem_eball] at hyB hzB
      suffices edist z' y' < 3 * 2⁻¹ ^ n from notMem_of_lt_ind hlt (hsuby this)
      calc
        edist z' y' ≤ edist z' x₀ + edist x₀ y' := edist_triangle _ _ _
        _ ≤ (edist z z' + edist z x₀) + (edist y x₀ + edist y y') :=
          add_le_add (edist_triangle_left _ _ _) (edist_triangle_left _ _ _)
        _ < (2⁻¹ ^ n + 2⁻¹ ^ (n + 1)) + (2⁻¹ ^ (n + 1) + 2⁻¹ ^ n) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hdistz hzB) (ENNReal.add_lt_add hyB hdisty)
        _ = 2⁻¹ ^ n + (2⁻¹ ^ (n + 1) + 2⁻¹ ^ (n + 1)) + 2⁻¹ ^ n := by ac_rfl
        _ = 2⁻¹ ^ n + 2⁻¹ ^ n + 2⁻¹ ^ n := by rw [← two_mul, h2pow]
        _ = 3 * 2⁻¹ ^ n := by
          rw [← two_mul, ← two_add_one_eq_three, add_mul, one_mul]
    intro i₁ ⟨y, hy⟩ i₂ ⟨z, hz⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (haux hlt hy hz)
    · rfl
    · exact False.elim (haux hgt hz hy)

/-- Set-family form of **Stone's $\sigma$-discrete open refinement theorem**: every open cover `𝒰`
of a pseudo-extended-metric space $X$ admits a $\sigma$-discrete open cover `𝒱` refining `𝒰`. -/
theorem exists_isSigmaDiscreteSetFamily_isOpen_refinement {X : Type*} [PseudoEMetricSpace X]
    {𝒰 : Set (Set X)} (ho : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = Set.univ) :
    ∃ 𝒱 : Set (Set X),
      IsSigmaDiscreteSetFamily 𝒱 ∧
      (∀ V ∈ 𝒱, IsOpen V) ∧
      (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
      ⋃₀ 𝒱 = Set.univ := by
  have hcov' : (⋃ u : 𝒰, u.val) = Set.univ := by
    rwa [← sUnion_eq_iUnion]
  obtain ⟨D, hD_open, hD_sub, hD_cov, hD_disc⟩ :=
    exists_isSigmaDiscreteFamily_isOpen_refinement (fun u : 𝒰 ↦ u.val)
        (fun u ↦ ho u.val u.property) hcov'
  refine ⟨⋃ n : ℕ, Set.range (D n),
    ⟨fun n ↦ Set.range (D n), rfl, fun n ↦ (hD_disc n).isDiscreteSetFamily_range⟩, ?_, ?_, ?_⟩
  · rintro _ hp
    obtain ⟨n, u, rfl⟩ := mem_iUnion.mp hp
    exact hD_open n u
  · rintro _ hp
    obtain ⟨n, u, rfl⟩ := mem_iUnion.mp hp
    exact ⟨u.val, u.property, hD_sub n u⟩
  · rw [sUnion_iUnion]
    simpa only [sUnion_range] using hD_cov

/-- Every pseudometric space $X$ admits a $\sigma$-discrete open cover by sets of extended diameter
strictly less than `ENNReal.ofReal ε` for any `ε > 0`. -/
theorem exists_isSigmaDiscreteSetFamily_isOpen_ediam_lt (X : Type*) [PseudoMetricSpace X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℬ : Set (Set X),
      IsSigmaDiscreteSetFamily ℬ ∧
      (∀ U ∈ ℬ, IsOpen U) ∧
      ⋃₀ ℬ = Set.univ ∧
      ∀ U ∈ ℬ, Metric.ediam U < ENNReal.ofReal ε := by
  have hr : 0 < ε / 3 := by positivity
  have hcov : (⋃ x : X, Metric.ball x (ε / 3)) = Set.univ :=
    iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, Metric.mem_ball_self hr⟩
  obtain ⟨D, hD_open, hD_sub, hD_cov, hD_disc⟩ :=
    exists_isSigmaDiscreteFamily_isOpen_refinement (fun x : X ↦ Metric.ball x (ε / 3))
      (fun _ ↦ Metric.isOpen_ball) hcov
  refine ⟨⋃ n : ℕ, Set.range (D n),
    ⟨fun n ↦ Set.range (D n), rfl, fun n ↦ (hD_disc n).isDiscreteSetFamily_range⟩, ?_, ?_, ?_⟩
  · rintro _ hp
    obtain ⟨n, x, rfl⟩ := mem_iUnion.mp hp
    exact hD_open n x
  · rw [sUnion_iUnion]
    simpa only [sUnion_range] using hD_cov
  · rintro _ hp
    obtain ⟨n, x, rfl⟩ := mem_iUnion.mp hp
    have hball : Metric.ball x (ε / 3) = Metric.eball x (ENNReal.ofReal (ε / 3)) :=
      Metric.eball_ofReal.symm
    calc
      Metric.ediam (D n x) ≤ Metric.ediam (Metric.ball x (ε / 3)) :=
        Metric.ediam_mono (hD_sub n x)
      _ = Metric.ediam (Metric.eball x (ENNReal.ofReal (ε / 3))) := by rw [hball]
      _ ≤ 2 * ENNReal.ofReal (ε / 3) := Metric.ediam_eball_le
      _ = ENNReal.ofReal (2 * (ε / 3)) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
      _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith)

end StoneRefinement

/-! ### 4. Montgomery's $\sigma$-discrete $F_\sigma$ partition refinement lemma -/

section MontgomeryLemma

/-- **Montgomery's lemma (well-ordered form)**: for any well-ordered index type `ι` and any open
cover `U : ι → Set X` of a pseudometric space $X$, there exists a pairwise disjoint
$\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) cover `E : ℕ → ι → Set X` refining the minimal differences
`U i \ ⋃ j < i, U j` such that `E k` is discrete in $X$ for every `k : ℕ`. -/
theorem exists_isDiscreteFamily_isBoldfaceSigma0_two_refinement_wellFoundedLT
    {X : Type*} [PseudoMetricSpace X] {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hcov : (⋃ i, U i) = Set.univ) :
    ∃ E : ℕ → ι → Set X,
      (∀ k i, E k i ⊆ U i \ ⋃ j < i, U j) ∧
      (∀ k i, PaperLib.Descriptive.IsBoldfaceSigma0 2 (E k i)) ∧
      (∀ k, IsDiscreteFamily (E k)) ∧
      Pairwise (Disjoint on (fun p : ℕ × ι ↦ E p.1 p.2)) ∧
      (⋃ k, ⋃ i, E k i) = Set.univ := by
  classical
  let Wlt : ι → Set X := fun i ↦ ⋃ j < i, U j
  let Wle : ι → Set X := fun i ↦ ⋃ j ≤ i, U j
  have hWlt_open : ∀ i, IsOpen (Wlt i) := fun i ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j
  have hWle_open : ∀ i, IsOpen (Wle i) := fun i ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j
  have hW_diff : ∀ i, Wle i \ Wlt i ⊆ U i \ Wlt i := by
    intro i x ⟨hxle, hxlt⟩
    refine ⟨?_, hxlt⟩
    obtain ⟨j, hjle, hxj⟩ := mem_iUnion₂.mp hxle
    rcases lt_or_eq_of_le hjle with hjlt | rfl
    · exact False.elim (hxlt (mem_iUnion₂.mpr ⟨j, hjlt, hxj⟩))
    · exact hxj
  have hW_step : ∀ {i₁ i₂ : ι}, i₁ < i₂ → Wle i₁ ⊆ Wlt i₂ := by
    intro i₁ i₂ hlt x hx
    obtain ⟨j, hjle, hxj⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨j, lt_of_le_of_lt hjle hlt, hxj⟩
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hr_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → r k₂ ≤ r k₁ := fun {k₁ k₂} hle ↦ by
    dsimp [r]
    gcongr
  let H : ℕ → ι → Set X := fun k i ↦ (⋃ z ∈ (Wle i)ᶜ, Metric.ball z (r k))ᶜ
  have hH_closed : ∀ k i, IsClosed (H k i) := fun k i ↦
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).isClosed_compl
  have hH_sub : ∀ k i, H k i ⊆ Wle i := by
    intro k i x hx
    by_contra hxnot
    exact hx (mem_iUnion₂.mpr ⟨x, hxnot, Metric.mem_ball_self (hr_pos k)⟩)
  have hH_dist : ∀ {k i x z}, x ∈ H k i → z ∉ Wle i → r k ≤ dist x z := by
    intro k i x z hx hz
    by_contra! hlt
    exact hx (mem_iUnion₂.mpr ⟨z, hz, hlt⟩)
  have hH_mono : ∀ {k₁ k₂ : ℕ} (i : ι), k₁ ≤ k₂ → H k₁ i ⊆ H k₂ i := by
    intro k₁ k₂ i hle
    refine compl_subset_compl.mpr (iUnion₂_mono fun z _ ↦ ?_)
    exact Metric.ball_subset_ball (hr_anti hle)
  have hH_iUnion : ∀ i x, x ∈ Wle i → ∃ k : ℕ, x ∈ H k i := by
    intro i x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hWle_open i) x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun hbad ↦ ?_⟩
    obtain ⟨z, hznot, hxz⟩ := mem_iUnion₂.mp hbad
    rw [Metric.mem_ball, dist_comm] at hxz
    exact hznot (hball (lt_trans hxz hk))
  let F : ℕ → ι → Set X := fun k i ↦ H k i \ Wlt i
  have hF_closed : ∀ k i, IsClosed (F k i) := fun k i ↦ (hH_closed k i).sdiff (hWlt_open i)
  have hF_sub : ∀ k i, F k i ⊆ U i \ Wlt i := fun k i ↦
    Subset.trans (Set.sdiff_subset_sdiff_left (hH_sub k i)) (hW_diff i)
  have hF_mono : ∀ {k₁ k₂ : ℕ} (i : ι), k₁ ≤ k₂ → F k₁ i ⊆ F k₂ i := fun i hle ↦
    Set.sdiff_subset_sdiff_left (hH_mono i hle)
  have hF_disj_idx : ∀ {k₁ k₂ : ℕ} {i₁ i₂ : ι}, i₁ ≠ i₂ → Disjoint (F k₁ i₁) (F k₂ i₂) := by
    have haux : ∀ {k₁ k₂ : ℕ} {i₁ i₂ : ι}, i₁ < i₂ → Disjoint (F k₁ i₁) (F k₂ i₂) := by
      intro k₁ k₂ i₁ i₂ hlt
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact hx₂.2 (hW_step hlt (hH_sub k₁ i₁ hx₁.1))
    intro k₁ k₂ i₁ i₂ hne
    rcases hne.lt_or_gt with hlt | hgt
    · exact haux hlt
    · exact (haux hgt).symm
  have hF_disc : ∀ k, IsDiscreteFamily (F k) := by
    intro k x₀
    have hr2 : 0 < r k / 2 := half_pos (hr_pos k)
    refine ⟨Metric.ball x₀ (r k / 2), Metric.isOpen_ball, Metric.mem_ball_self hr2, ?_⟩
    have haux : ∀ {i₁ i₂ : ι} {y₁ y₂ : X}, i₁ < i₂ →
        y₁ ∈ Metric.ball x₀ (r k / 2) ∩ F k i₁ →
        y₂ ∈ Metric.ball x₀ (r k / 2) ∩ F k i₂ → False := by
      intro i₁ i₂ y₁ y₂ hlt ⟨hy₁B, hy₁F⟩ ⟨hy₂B, hy₂F⟩
      have hy₂_not : y₂ ∉ Wle i₁ := fun h ↦ hy₂F.2 (hW_step hlt h)
      have hge : r k ≤ dist y₁ y₂ := hH_dist hy₁F.1 hy₂_not
      rw [Metric.mem_ball] at hy₁B hy₂B
      have hlt_dist : dist y₁ y₂ < r k := calc
        dist y₁ y₂ ≤ dist y₁ x₀ + dist x₀ y₂ := dist_triangle y₁ x₀ y₂
        _ = dist y₁ x₀ + dist y₂ x₀ := by rw [dist_comm x₀ y₂]
        _ < r k / 2 + r k / 2 := add_lt_add hy₁B hy₂B
        _ = r k := add_halves (r k)
      exact not_lt_of_ge hge hlt_dist
    intro i₁ ⟨y₁, hy₁⟩ i₂ ⟨y₂, hy₂⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (haux hlt hy₁ hy₂)
    · rfl
    · exact False.elim (haux hgt hy₂ hy₁)
  let E : ℕ → ι → Set X := fun k i ↦
    match k with
    | 0 => F 0 i
    | m + 1 => F (m + 1) i \ F m i
  have hEF : ∀ k i, E k i ⊆ F k i := by
    intro k i
    cases k with
    | zero => exact Subset.rfl
    | succ m => exact Set.sdiff_subset
  refine ⟨E, fun k i ↦ Subset.trans (hEF k i) (hF_sub k i), ?_, ?_, ?_, ?_⟩
  · intro k i
    cases k with
    | zero =>
      exact (PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr (hF_closed 0 i)).isBoldfaceSigma0_succ
    | succ m =>
      have h1 : PaperLib.Descriptive.IsBoldfaceSigma0 2 (F (m + 1) i) :=
        (PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr
          (hF_closed (m + 1) i)).isBoldfaceSigma0_succ
      have h2 : PaperLib.Descriptive.IsBoldfaceSigma0 2 (F m i)ᶜ :=
        (PaperLib.Descriptive.isBoldfaceSigma0_one_iff.mpr (hF_closed m i).isOpen_compl).succ
      dsimp only [E]
      rw [Set.sdiff_eq]
      exact h1.inter h2
  · exact fun k ↦ (hF_disc k).mono (hEF k)
  · rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
    rw [Function.onFun]
    by_cases hi : i₁ = i₂
    · subst hi
      have hk : k₁ ≠ k₂ := fun hk ↦ hne (Prod.ext hk rfl)
      have haux_k : ∀ {a b : ℕ}, a < b → Disjoint (E a i₁) (E b i₁) := by
        intro a b hlt
        cases b with
        | zero => omega
        | succ m =>
          have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
          rw [Set.disjoint_left]
          intro x hxa hxb
          exact hxb.2 (hF_mono i₁ ham (hEF a i₁ hxa))
      rcases hk.lt_or_gt with hlt | hgt
      · exact haux_k hlt
      · exact (haux_k hgt).symm
    · exact (hF_disj_idx hi).mono (hEF k₁ i₁) (hEF k₂ i₂)
  · have hcov' : ∀ x : X, ∃ i : ι, x ∈ U i := iUnion_eq_univ_iff.mp hcov
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let i₀ : ι := wellFounded_lt.min {i : ι | x ∈ U i} (hcov' x)
    have hxi₀ : x ∈ U i₀ := wellFounded_lt.min_mem {i : ι | x ∈ U i} (hcov' x)
    have hx_le : x ∈ Wle i₀ := mem_iUnion₂.mpr ⟨i₀, le_rfl, hxi₀⟩
    have hx_not_lt : x ∉ Wlt i₀ := by
      intro hbad
      obtain ⟨j, hjlt, hxj⟩ := mem_iUnion₂.mp hbad
      exact wellFounded_lt.not_lt_min {i : ι | x ∈ U i} hxj hjlt
    obtain ⟨k, hxk⟩ := hH_iUnion i₀ x hx_le
    have hne_F : ∃ m : ℕ, x ∈ F m i₀ := ⟨k, hxk, hx_not_lt⟩
    let k₀ : ℕ := Nat.find hne_F
    have hxk₀ : x ∈ F k₀ i₀ := Nat.find_spec hne_F
    cases hk₀ : k₀ with
    | zero =>
      rw [hk₀] at hxk₀
      exact ⟨0, i₀, hxk₀⟩
    | succ m =>
      have hm_lt : m < Nat.find hne_F := by
        change m < k₀
        omega
      have hmin : x ∉ F m i₀ := Nat.find_min hne_F hm_lt
      rw [hk₀] at hxk₀
      exact ⟨m + 1, i₀, hxk₀, hmin⟩

/-- **Montgomery's lemma**: for any open cover `U : ι → Set X` of a pseudometric space $X$, there
exists a pairwise disjoint $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) refinement `E : ℕ → ι → Set X`
covering $X$ such that `E k` is discrete in $X$ for every `k : ℕ`. -/
theorem exists_isDiscreteFamily_isBoldfaceSigma0_two_partition_refinement
    {X : Type*} [PseudoMetricSpace X] {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hcov : (⋃ i, U i) = Set.univ) :
    ∃ E : ℕ → ι → Set X,
      (∀ k i, E k i ⊆ U i) ∧
      (∀ k i, PaperLib.Descriptive.IsBoldfaceSigma0 2 (E k i)) ∧
      (∀ k, IsDiscreteFamily (E k)) ∧
      Pairwise (Disjoint on (fun p : ℕ × ι ↦ E p.1 p.2)) ∧
      (⋃ k, ⋃ i, E k i) = Set.univ := by
  obtain ⟨lo, wf⟩ := exists_wellFoundedLT ι
  obtain ⟨E, hsub, hFσ, hdisc, hdisj, hEcov⟩ :=
    exists_isDiscreteFamily_isBoldfaceSigma0_two_refinement_wellFoundedLT U ho hcov
  exact ⟨E, fun k i ↦ Subset.trans (hsub k i) Set.sdiff_subset, hFσ, hdisc, hdisj, hEcov⟩

/-- Set-family form of **Montgomery's lemma**: every open cover `𝒰` of a pseudometric space $X$
admits a $\sigma$-discrete pairwise disjoint cover `ℰ` by nonempty $\boldsymbol{\Sigma}^0_2$
($F_\sigma$) subsets refining `𝒰`. -/
theorem exists_isSigmaDiscreteSetFamily_isBoldfaceSigma0_two_partition_refinement
    {X : Type*} [PseudoMetricSpace X] {𝒰 : Set (Set X)} (ho : ∀ U ∈ 𝒰, IsOpen U)
    (hcov : ⋃₀ 𝒰 = Set.univ) :
    ∃ ℰ : Set (Set X),
      IsSigmaDiscreteSetFamily ℰ ∧
      (∀ E ∈ ℰ, E.Nonempty) ∧
      (∀ E ∈ ℰ, PaperLib.Descriptive.IsBoldfaceSigma0 2 E) ∧
      (∀ E ∈ ℰ, ∃ U ∈ 𝒰, E ⊆ U) ∧
      ℰ.PairwiseDisjoint id ∧
      ⋃₀ ℰ = Set.univ := by
  have hcov' : (⋃ u : 𝒰, u.val) = Set.univ := by
    rwa [← sUnion_eq_iUnion]
  obtain ⟨E, hsub, hFσ, hdisc, hdisj, hEcov⟩ :=
    exists_isDiscreteFamily_isBoldfaceSigma0_two_partition_refinement
      (fun u : 𝒰 ↦ u.val) (fun u ↦ ho u.val u.property) hcov'
  let ℰ₀ : Set (Set X) := ⋃ k : ℕ, Set.range (E k)
  have hℰ₀_sd : IsSigmaDiscreteSetFamily ℰ₀ :=
    ⟨fun k ↦ Set.range (E k), rfl, fun k ↦ (hdisc k).isDiscreteSetFamily_range⟩
  let ℰ : Set (Set X) := {A ∈ ℰ₀ | A.Nonempty}
  refine ⟨ℰ, hℰ₀_sd.mono (sep_subset _ _), fun _ hA ↦ hA.2, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨hA, -⟩
    obtain ⟨k, u, rfl⟩ := mem_iUnion.mp hA
    exact hFσ k u
  · rintro _ ⟨hA, -⟩
    obtain ⟨k, u, rfl⟩ := mem_iUnion.mp hA
    exact ⟨u.val, u.property, hsub k u⟩
  · rintro A₁ ⟨hA₁, -⟩ A₂ ⟨hA₂, -⟩ hne
    obtain ⟨k₁, u₁, rfl⟩ := mem_iUnion.mp hA₁
    obtain ⟨k₂, u₂, rfl⟩ := mem_iUnion.mp hA₂
    have hpne : (k₁, u₁) ≠ (k₂, u₂) := by
      rintro heq
      cases heq
      exact hne rfl
    simpa only [Function.onFun, id_eq] using hdisj hpne
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    have hx : x ∈ ⋃ k, ⋃ u, E k u := hEcov.symm ▸ mem_univ x
    obtain ⟨k, u, hxu⟩ := mem_iUnion₂.mp hx
    exact ⟨E k u, ⟨mem_iUnion.mpr ⟨k, u, rfl⟩, ⟨x, hxu⟩⟩, hxu⟩

end MontgomeryLemma

/-! ### 5. Concrete discrete and $\sigma$-discrete singleton witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- The collection of integer singletons `{{(z : ℝ)} | z : ℤ}` is discrete in $\mathbb{R}$. -/
theorem isDiscreteSetFamily_singleton_int_real :
    IsDiscreteSetFamily ((fun z : ℤ ↦ {(z : ℝ)}) '' Set.univ) := fun x ↦ by
  refine ⟨Set.Ioo (x - 1 / 2) (x + 1 / 2), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
  rintro _ ⟨⟨z₁, -, rfl⟩, _, ⟨hz₁_lo, hz₁_hi⟩, rfl⟩ _ ⟨⟨z₂, -, rfl⟩, _, ⟨hz₂_lo, hz₂_hi⟩, rfl⟩
  have h1 : z₁ < z₂ + 1 := by exact_mod_cast (by linarith : (z₁ : ℝ) < (z₂ : ℝ) + 1)
  have h2 : z₂ < z₁ + 1 := by exact_mod_cast (by linarith : (z₂ : ℝ) < (z₁ : ℝ) + 1)
  have hz : z₁ = z₂ := by omega
  rw [hz]

/-- The collection of rational singletons `{{(q : ℝ)} | q : ℚ}` is $\sigma$-discrete in
$\mathbb{R}$. -/
theorem isSigmaDiscreteSetFamily_singleton_rat_real :
    IsSigmaDiscreteSetFamily ((fun q : ℚ ↦ {(q : ℝ)}) '' Set.univ) :=
  ((Set.countable_univ (α := ℚ)).image (fun q : ℚ ↦ {(q : ℝ)})).isSigmaDiscreteSetFamily

/-- The collection of rational singletons `{{(q : ℝ)} | q : ℚ}` is not discrete in $\mathbb{R}$. -/
theorem not_isDiscreteSetFamily_singleton_rat_real :
    ¬ IsDiscreteSetFamily ((fun q : ℚ ↦ {(q : ℝ)}) '' Set.univ) := by
  intro hdisc
  obtain ⟨V, hVo, h0V, hsub⟩ := hdisc 0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo 0 h0V
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
  have hqV : (q : ℝ) ∈ V := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]
    exact hqδ
  have h0_mem : ({(0 : ℝ)} : Set ℝ) ∈
      {F ∈ (fun r : ℚ ↦ {(r : ℝ)}) '' Set.univ | (V ∩ F).Nonempty} :=
    ⟨⟨0, mem_univ 0, by norm_num⟩, 0, h0V, rfl⟩
  have hq_mem : ({(q : ℝ)} : Set ℝ) ∈
      {F ∈ (fun r : ℚ ↦ {(r : ℝ)}) '' Set.univ | (V ∩ F).Nonempty} :=
    ⟨⟨q, mem_univ q, rfl⟩, (q : ℝ), hqV, rfl⟩
  have heq : ({(0 : ℝ)} : Set ℝ) = {(q : ℝ)} := hsub h0_mem hq_mem
  have hq_eq : (0 : ℝ) = (q : ℝ) := mem_singleton_iff.mp (heq ▸ mem_singleton (0 : ℝ))
  exact hq0.ne hq_eq

end RealWitnesses

end TopologicalSpace

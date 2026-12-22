module

public import PaperLib.Topology.SelectionPrinciples.Covers
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.Rat

import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Star Operations, Open Covers, and Strongly Star Selection Principles

Theory of set and point stars with respect to cover families, the set-family open cover predicate
`Topology.IsOpenCover`, and the six strongly star Menger and Rothberger selection principles:
classical (`IsStronglyStarMenger`, `IsStronglyStarRothberger`), absolute
(`IsAbsStronglyStarMenger`, `IsAbsStronglyStarRothberger`), and selective
(`IsSelStronglyStarMenger`, `IsSelStronglyStarRothberger`).

## Main declarations

- `Topology.starOf`, `Topology.starOfPoint`: star $\mathrm{St}(A, \mathcal{U})$ of a set and
  $\mathrm{St}(x, \mathcal{U})$ of a point with respect to a family $\mathcal{U}$, with
  `_def`, `@[simp, grind =] mem_*`, monotonicity, union, refinement, openness, and homeomorphism
  image/preimage laws.
- `Topology.IsOpenCover`: open cover predicate on `Set (Set X)`, with `_def`,
  `@[simp, grind =] isOpenCover_iff`, openness/union/membership projections, and homeomorphism
  preimage/image transfer.
- `Topology.IsStronglyStarMenger`, `Topology.IsStronglyStarRothberger`,
  `Topology.IsAbsStronglyStarMenger`, `Topology.IsAbsStronglyStarRothberger`,
  `Topology.IsSelStronglyStarMenger`, `Topology.IsSelStronglyStarRothberger`: the six strongly
  star selection principles with `_def`/`_iff` APIs, `IsOpenCover` range reformulations,
  topological-basis reductions, hierarchy implications, and homeomorphism invariances.
- `Topology.isSelStronglyStarRothberger_of_countable`,
  `Topology.isSelStronglyStarMenger_of_countable`,
  `Topology.isAbsStronglyStarRothberger_of_countable`,
  `Topology.isAbsStronglyStarMenger_of_countable`,
  `Topology.isStronglyStarRothberger_of_countable`,
  `Topology.isStronglyStarMenger_of_countable`,
  `Topology.isSelStronglyStarRothberger_nat`, `Topology.isSelStronglyStarRothberger_rat`,
  `Topology.not_isStronglyStarMenger_of_discrete_uncountable`,
  `Topology.not_isStronglyStarMenger_discrete_nat_fun_bool`,
  `Topology.not_isStronglyStarMenger_discrete_set_nat`: positive countable witnesses (including
  `ℕ` and `ℚ`) and negative uncountable discrete counterexamples.

## References

* Javier Casas-de la Rosa, *Variations of star selection principles on Hyperspaces*,
  arXiv:2301.11534 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Topology

/-! ### Stars of sets and points -/

section StarOperations

variable {X Y : Type*}

/-- The **star** $\mathrm{St}(A, \mathcal{U})$ of a subset $A \subseteq X$ with respect to a
family $\mathcal{U} \subseteq \mathcal{P}(X)$, defined as $\bigcup \{U \in \mathcal{U} \mid
U \cap A \neq \emptyset\}$. -/
def starOf (A : Set X) (𝒰 : Set (Set X)) : Set X :=
  ⋃₀ {U ∈ 𝒰 | (U ∩ A).Nonempty}

/-- Definitional equality unfolding `Topology.starOf`. -/
theorem starOf_def (A : Set X) (𝒰 : Set (Set X)) :
    starOf A 𝒰 = ⋃₀ {U ∈ 𝒰 | (U ∩ A).Nonempty} := by rfl

/-- The **star** $\mathrm{St}(x, \mathcal{U}) = \mathrm{St}(\{x\}, \mathcal{U})$ of a point
$x \in X$ with respect to a family $\mathcal{U} \subseteq \mathcal{P}(X)$. -/
def starOfPoint (x : X) (𝒰 : Set (Set X)) : Set X :=
  starOf {x} 𝒰

/-- Definitional equality unfolding `Topology.starOfPoint`. -/
theorem starOfPoint_def (x : X) (𝒰 : Set (Set X)) :
    starOfPoint x 𝒰 = starOf {x} 𝒰 := by rfl

@[simp, grind =]
theorem mem_starOf {A : Set X} {𝒰 : Set (Set X)} {y : X} :
    y ∈ starOf A 𝒰 ↔ ∃ U ∈ 𝒰, (U ∩ A).Nonempty ∧ y ∈ U := by
  simp only [starOf_def, mem_sUnion, mem_ofPred_eq, and_assoc]

@[simp, grind =]
theorem mem_starOfPoint {x y : X} {𝒰 : Set (Set X)} :
    y ∈ starOfPoint x 𝒰 ↔ ∃ U ∈ 𝒰, x ∈ U ∧ y ∈ U := by
  simp only [starOfPoint_def, mem_starOf, inter_singleton_nonempty]

@[simp, grind =]
theorem starOf_empty (𝒰 : Set (Set X)) : starOf ∅ 𝒰 = ∅ := by
  ext y
  simp

/-- `starOf` is monotone in its set argument. -/
theorem starOf_mono_left {A B : Set X} (hAB : A ⊆ B) (𝒰 : Set (Set X)) :
    starOf A 𝒰 ⊆ starOf B 𝒰 := by
  intro y hy
  obtain ⟨U, hU, hUA, hyU⟩ := mem_starOf.mp hy
  exact mem_starOf.mpr ⟨U, hU, hUA.mono (inter_subset_inter_right U hAB), hyU⟩

/-- `starOf` is monotone in its cover-family argument. -/
theorem starOf_mono_right (A : Set X) {𝒰 𝒱 : Set (Set X)} (h𝒰𝒱 : 𝒰 ⊆ 𝒱) :
    starOf A 𝒰 ⊆ starOf A 𝒱 := by
  intro y hy
  obtain ⟨U, hU, hUA, hyU⟩ := mem_starOf.mp hy
  exact mem_starOf.mpr ⟨U, h𝒰𝒱 hU, hUA, hyU⟩

/-- The star of a binary union equals the union of the stars. -/
theorem starOf_union_left (A B : Set X) (𝒰 : Set (Set X)) :
    starOf (A ∪ B) 𝒰 = starOf A 𝒰 ∪ starOf B 𝒰 := by
  ext y
  simp only [mem_union, mem_starOf, inter_union_distrib_left, union_nonempty]
  constructor
  · rintro ⟨U, hU, hUA | hUB, hyU⟩
    · exact Or.inl ⟨U, hU, hUA, hyU⟩
    · exact Or.inr ⟨U, hU, hUB, hyU⟩
  · rintro (⟨U, hU, hUA, hyU⟩ | ⟨U, hU, hUB, hyU⟩)
    · exact ⟨U, hU, Or.inl hUA, hyU⟩
    · exact ⟨U, hU, Or.inr hUB, hyU⟩

/-- The star of an arbitrary `sUnion` equals the union of the stars of its members. -/
theorem starOf_sUnion_left (𝒜 : Set (Set X)) (𝒰 : Set (Set X)) :
    starOf (⋃₀ 𝒜) 𝒰 = ⋃ A ∈ 𝒜, starOf A 𝒰 := by
  ext y
  simp only [mem_starOf, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨U, hU, ⟨x, hxU, A, hA, hxA⟩, hyU⟩
    exact ⟨A, hA, U, hU, ⟨x, hxU, hxA⟩, hyU⟩
  · rintro ⟨A, hA, U, hU, ⟨x, hxU, hxA⟩, hyU⟩
    exact ⟨U, hU, ⟨x, hxU, A, hA, hxA⟩, hyU⟩

/-- If $\mathcal{V}$ refines $\mathcal{U}$, then $\mathrm{St}(A, \mathcal{V}) \subseteq
\mathrm{St}(A, \mathcal{U})$ for every $A \subseteq X$. -/
theorem starOf_refinement {𝒱 𝒰 : Set (Set X)} (h : IsRefinement 𝒱 𝒰) (A : Set X) :
    starOf A 𝒱 ⊆ starOf A 𝒰 := by
  intro y hy
  obtain ⟨V, hV, hVA, hyV⟩ := mem_starOf.mp hy
  obtain ⟨U, hU, hVU⟩ := (isRefinement_iff.mp h) V hV
  exact mem_starOf.mpr ⟨U, hU, hVA.mono (inter_subset_inter_left A hVU), hVU hyV⟩

/-- Every covering family $\mathcal{U}$ satisfies $A \subseteq \mathrm{St}(A, \mathcal{U})$. -/
theorem subset_starOf_of_sUnion_eq_univ {A : Set X} {𝒰 : Set (Set X)}
    (hcov : ⋃₀ 𝒰 = Set.univ) : A ⊆ starOf A 𝒰 := by
  intro x hxA
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
  exact mem_starOf.mpr ⟨U, hU, ⟨x, hxU, hxA⟩, hxU⟩

/-- Pulling back the star of an image along a map `f : X → Y`. -/
theorem preimage_starOf_image (f : X → Y) (A : Set X) (𝒱 : Set (Set Y)) :
    f ⁻¹' starOf (f '' A) 𝒱 = starOf A ((fun V ↦ f ⁻¹' V) '' 𝒱) := by
  ext x
  simp only [mem_preimage, mem_starOf, mem_image]
  constructor
  · rintro ⟨V, hV, ⟨y, hyV, a, haA, rfl⟩, hfxV⟩
    exact ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, ⟨a, hyV, haA⟩, hfxV⟩
  · rintro ⟨U, ⟨V, hV, rfl⟩, ⟨a, haV, haA⟩, hxV⟩
    exact ⟨V, hV, ⟨f a, haV, a, haA, rfl⟩, hxV⟩

/-- Direct image inclusion `f '' starOf A 𝒰 ⊆ starOf (f '' A) ((f '' ·) '' 𝒰)`. -/
theorem image_starOf_subset (f : X → Y) (A : Set X) (𝒰 : Set (Set X)) :
    f '' starOf A 𝒰 ⊆ starOf (f '' A) ((fun U ↦ f '' U) '' 𝒰) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨U, hU, ⟨a, haU, haA⟩, hyU⟩ := mem_starOf.mp hy
  exact mem_starOf.mpr ⟨f '' U, ⟨U, hU, rfl⟩, ⟨f a, ⟨a, haU, rfl⟩, ⟨a, haA, rfl⟩⟩, ⟨y, hyU, rfl⟩⟩

end StarOperations

section TopologicalStarOperations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The star of any subset with respect to a family of open sets is open. -/
theorem isOpen_starOf (A : Set X) {𝒰 : Set (Set X)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) :
    IsOpen (starOf A 𝒰) :=
  isOpen_sUnion fun _ hU ↦ h𝒰 _ hU.1

/-- The star of any point with respect to a family of open sets is open. -/
theorem isOpen_starOfPoint (x : X) {𝒰 : Set (Set X)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) :
    IsOpen (starOfPoint x 𝒰) :=
  isOpen_starOf {x} h𝒰

/-- Direct image of a star under a homeomorphism. -/
theorem starOf_image_homeomorph (h : X ≃ₜ Y) (A : Set X) (𝒰 : Set (Set X)) :
    h '' starOf A 𝒰 = starOf (h '' A) ((fun U ↦ h '' U) '' 𝒰) := by
  refine Subset.antisymm (image_starOf_subset h A 𝒰) ?_
  intro y hy
  obtain ⟨V, ⟨U, hU, rfl⟩, ⟨z, ⟨a, haU, rfl⟩, ⟨b, hbA, hba⟩⟩, hyU⟩ := mem_starOf.mp hy
  have hab : a = b := h.injective hba.symm
  subst hab
  rcases hyU with ⟨x, hxU, rfl⟩
  exact ⟨x, mem_starOf.mpr ⟨U, hU, ⟨a, haU, hbA⟩, hxU⟩, rfl⟩

/-- Preimage of a star under a homeomorphism. -/
theorem preimage_homeomorph_starOf (h : X ≃ₜ Y) (B : Set Y) (𝒱 : Set (Set Y)) :
    h ⁻¹' starOf B 𝒱 = starOf (h ⁻¹' B) ((fun V ↦ h ⁻¹' V) '' 𝒱) := by
  rw [← h.image_preimage B]
  simpa only [h.image_preimage] using preimage_starOf_image h (h ⁻¹' B) 𝒱

end TopologicalStarOperations

/-! ### Open cover predicate -/

section OpenCovers

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is an **open cover** of a topological space $X$
if every member of $\mathcal{U}$ is open and $\bigcup \mathcal{U} = X$. -/
def IsOpenCover (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ IsUnrestrictedCover 𝒰

/-- Definitional equality unfolding `Topology.IsOpenCover`. -/
theorem isOpenCover_def (𝒰 : Set (Set X)) :
    IsOpenCover 𝒰 = ((∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ) := by
  simp only [IsOpenCover, isUnrestrictedCover_def]

@[simp, grind =]
theorem isOpenCover_iff {𝒰 : Set (Set X)} :
    IsOpenCover 𝒰 ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ := by
  simp only [IsOpenCover, isUnrestrictedCover_iff]

/-- Every member of an open cover is open. -/
theorem IsOpenCover.isOpen {𝒰 : Set (Set X)} (h : IsOpenCover 𝒰) {U : Set X} (hU : U ∈ 𝒰) :
    IsOpen U :=
  h.1 U hU

/-- The union of an open cover is `Set.univ`. -/
theorem IsOpenCover.sUnion_eq_univ {𝒰 : Set (Set X)} (h : IsOpenCover 𝒰) :
    ⋃₀ 𝒰 = Set.univ :=
  isUnrestrictedCover_iff.mp h.2

/-- Every point of $X$ belongs to some member of an open cover. -/
theorem IsOpenCover.exists_mem {𝒰 : Set (Set X)} (h : IsOpenCover 𝒰) (x : X) :
    ∃ U ∈ 𝒰, x ∈ U :=
  mem_sUnion.mp (h.sUnion_eq_univ.symm ▸ mem_univ x)

/-- Preimages of an open cover under a homeomorphism form an open cover. -/
theorem IsOpenCover.preimage_homeomorph (h : X ≃ₜ Y) {𝒱 : Set (Set Y)} (h𝒱 : IsOpenCover 𝒱) :
    IsOpenCover ((fun V ↦ h ⁻¹' V) '' 𝒱) := by
  rw [isOpenCover_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    exact h.isOpen_preimage.mpr (h𝒱.isOpen hV)
  · rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, h𝒱.sUnion_eq_univ, preimage_univ]

/-- Direct images of an open cover under a homeomorphism form an open cover. -/
theorem IsOpenCover.image_homeomorph (h : X ≃ₜ Y) {𝒰 : Set (Set X)} (h𝒰 : IsOpenCover 𝒰) :
    IsOpenCover ((fun U ↦ h '' U) '' 𝒰) := by
  rw [isOpenCover_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact h.isOpen_image.mpr (h𝒰.isOpen hU)
  · rw [sUnion_image, ← image_iUnion₂, ← sUnion_eq_biUnion, h𝒰.sUnion_eq_univ,
      image_univ_of_surjective h.surjective]

/-- Given a sequence of open covers $\mathcal{U}_n$ and sets $F_n \subseteq X$, the stars
$\mathrm{St}(F_n, \mathcal{U}_n)$ cover $X$ iff $\{\mathrm{St}(F_n, \mathcal{U}_n) : n \in
\mathbb{N}\}$ is an open cover of $X$. -/
theorem iUnion_starOf_eq_univ_iff_isOpenCover {𝒰 : ℕ → Set (Set X)}
    (h𝒰 : ∀ n, IsOpenCover (𝒰 n)) (F : ℕ → Set X) :
    (⋃ n, starOf (F n) (𝒰 n)) = Set.univ ↔
      IsOpenCover (Set.range (fun n ↦ starOf (F n) (𝒰 n))) := by
  rw [isOpenCover_iff, sUnion_range]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  rintro _ ⟨n, rfl⟩
  exact isOpen_starOf (F n) (fun U hU ↦ (h𝒰 n).isOpen hU)

/-- Point-star specialization of `iUnion_starOf_eq_univ_iff_isOpenCover`. -/
theorem iUnion_starOfPoint_eq_univ_iff_isOpenCover {𝒰 : ℕ → Set (Set X)}
    (h𝒰 : ∀ n, IsOpenCover (𝒰 n)) (x : ℕ → X) :
    (⋃ n, starOfPoint (x n) (𝒰 n)) = Set.univ ↔
      IsOpenCover (Set.range (fun n ↦ starOfPoint (x n) (𝒰 n))) :=
  iUnion_starOf_eq_univ_iff_isOpenCover h𝒰 (fun n ↦ {x n})

end OpenCovers

/-! ### Strongly star Menger and Rothberger selection principles -/

section StarSelectionPrinciples

variable (X : Type*) [TopologicalSpace X]

/-- A topological space $X$ is **strongly star-Menger** (`IsStronglyStarMenger X`) if for every
sequence $\langle \mathcal{U}_n \rangle_{n \in \mathbb{N}}$ of open covers of $X$ there exist
finite sets $F_n \subseteq X$ with $\bigcup_{n \in \mathbb{N}} \mathrm{St}(F_n, \mathcal{U}_n) = X$.
-/
def IsStronglyStarMenger : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) →
    ∃ F : ℕ → Set X, (∀ n, (F n).Finite) ∧ ⋃ n, starOf (F n) (𝒰 n) = Set.univ

/-- Definitional equality unfolding `Topology.IsStronglyStarMenger`. -/
theorem isStronglyStarMenger_def :
    IsStronglyStarMenger X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) →
        ∃ F : ℕ → Set X, (∀ n, (F n).Finite) ∧ ⋃ n, starOf (F n) (𝒰 n) = Set.univ) := by rfl

/-- A topological space $X$ is **strongly star-Rothberger** (`IsStronglyStarRothberger X`) if for
every sequence $\langle \mathcal{U}_n \rangle_{n \in \mathbb{N}}$ of open covers of $X$ there exist
points $x_n \in X$ with $\bigcup_{n \in \mathbb{N}} \mathrm{St}(x_n, \mathcal{U}_n) = X$. -/
def IsStronglyStarRothberger : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) →
    ∃ x : ℕ → X, ⋃ n, starOfPoint (x n) (𝒰 n) = Set.univ

/-- Definitional equality unfolding `Topology.IsStronglyStarRothberger`. -/
theorem isStronglyStarRothberger_def :
    IsStronglyStarRothberger X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) →
        ∃ x : ℕ → X, ⋃ n, starOfPoint (x n) (𝒰 n) = Set.univ) := by rfl

/-- A topological space $X$ is **absolutely strongly star-Menger** ($\mathrm{aSSM}$,
`IsAbsStronglyStarMenger X`) if for every sequence $\langle \mathcal{U}_n \rangle_{n \in
\mathbb{N}}$ of open covers and every dense subset $D \subseteq X$ there exist finite sets
$F_n \subseteq D$ with $\bigcup_{n \in \mathbb{N}} \mathrm{St}(F_n, \mathcal{U}_n) = X$. -/
def IsAbsStronglyStarMenger : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : Set X, Dense D →
    ∃ F : ℕ → Set X, (∀ n, F n ⊆ D ∧ (F n).Finite) ∧ ⋃ n, starOf (F n) (𝒰 n) = Set.univ

/-- Definitional equality unfolding `Topology.IsAbsStronglyStarMenger`. -/
theorem isAbsStronglyStarMenger_def :
    IsAbsStronglyStarMenger X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : Set X, Dense D →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D ∧ (F n).Finite) ∧ ⋃ n, starOf (F n) (𝒰 n) = Set.univ) := by
  rfl

/-- A topological space $X$ is **absolutely strongly star-Rothberger** ($\mathrm{aSSR}$,
`IsAbsStronglyStarRothberger X`) if for every sequence $\langle \mathcal{U}_n \rangle$ of open
covers and every dense subset $D \subseteq X$ there exist points $x_n \in D$ with
$\bigcup_{n \in \mathbb{N}} \mathrm{St}(x_n, \mathcal{U}_n) = X$. -/
def IsAbsStronglyStarRothberger : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : Set X, Dense D →
    ∃ x : ℕ → X, (∀ n, x n ∈ D) ∧ ⋃ n, starOfPoint (x n) (𝒰 n) = Set.univ

/-- Definitional equality unfolding `Topology.IsAbsStronglyStarRothberger`. -/
theorem isAbsStronglyStarRothberger_def :
    IsAbsStronglyStarRothberger X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : Set X, Dense D →
        ∃ x : ℕ → X, (∀ n, x n ∈ D) ∧ ⋃ n, starOfPoint (x n) (𝒰 n) = Set.univ) := by rfl

/-- A topological space $X$ is **selectively strongly star-Menger** ($\mathrm{selSSM}$,
`IsSelStronglyStarMenger X`) if for every sequence $\langle \mathcal{U}_n \rangle$ of open covers
and every sequence $\langle D_n \rangle$ of dense subsets of $X$ there exist finite sets
$F_n \subseteq D_n$ with $\bigcup_{n \in \mathbb{N}} \mathrm{St}(F_n, \mathcal{U}_n) = X$. -/
def IsSelStronglyStarMenger : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
    ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧ ⋃ n, starOf (F n) (𝒰 n) = Set.univ

/-- Definitional equality unfolding `Topology.IsSelStronglyStarMenger`. -/
theorem isSelStronglyStarMenger_def :
    IsSelStronglyStarMenger X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
          ⋃ n, starOf (F n) (𝒰 n) = Set.univ) := by rfl

/-- A topological space $X$ is **selectively strongly star-Rothberger** ($\mathrm{selSSR}$,
`IsSelStronglyStarRothberger X`) if for every sequence $\langle \mathcal{U}_n \rangle$ of open
covers and every sequence $\langle D_n \rangle$ of dense subsets of $X$ there exist points
$x_n \in D_n$ with $\bigcup_{n \in \mathbb{N}} \mathrm{St}(x_n, \mathcal{U}_n) = X$. -/
def IsSelStronglyStarRothberger : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
    ∃ x : ℕ → X, (∀ n, x n ∈ D n) ∧ ⋃ n, starOfPoint (x n) (𝒰 n) = Set.univ

/-- Definitional equality unfolding `Topology.IsSelStronglyStarRothberger`. -/
theorem isSelStronglyStarRothberger_def :
    IsSelStronglyStarRothberger X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ x : ℕ → X, (∀ n, x n ∈ D n) ∧ ⋃ n, starOfPoint (x n) (𝒰 n) = Set.univ) := by rfl

variable {X}

@[simp, grind =]
theorem isStronglyStarMenger_iff :
    IsStronglyStarMenger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) →
        ∃ F : ℕ → Set X, (∀ n, (F n).Finite) ∧ ⋃ n, starOf (F n) (𝒰 n) = Set.univ := by rfl

@[simp, grind =]
theorem isStronglyStarRothberger_iff :
    IsStronglyStarRothberger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) →
        ∃ x : ℕ → X, ⋃ n, starOfPoint (x n) (𝒰 n) = Set.univ := by rfl

@[simp, grind =]
theorem isAbsStronglyStarMenger_iff :
    IsAbsStronglyStarMenger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : Set X, Dense D →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D ∧ (F n).Finite) ∧ ⋃ n, starOf (F n) (𝒰 n) = Set.univ := by
  rfl

@[simp, grind =]
theorem isAbsStronglyStarRothberger_iff :
    IsAbsStronglyStarRothberger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : Set X, Dense D →
        ∃ x : ℕ → X, (∀ n, x n ∈ D) ∧ ⋃ n, starOfPoint (x n) (𝒰 n) = Set.univ := by rfl

@[simp, grind =]
theorem isSelStronglyStarMenger_iff :
    IsSelStronglyStarMenger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
          ⋃ n, starOf (F n) (𝒰 n) = Set.univ := by rfl

@[simp, grind =]
theorem isSelStronglyStarRothberger_iff :
    IsSelStronglyStarRothberger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ x : ℕ → X, (∀ n, x n ∈ D n) ∧ ⋃ n, starOfPoint (x n) (𝒰 n) = Set.univ := by rfl

/-- Open-cover range formulation of `IsStronglyStarMenger`. -/
theorem isStronglyStarMenger_iff_isOpenCover :
    IsStronglyStarMenger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) →
        ∃ F : ℕ → Set X, (∀ n, (F n).Finite) ∧
          IsOpenCover (Set.range (fun n ↦ starOf (F n) (𝒰 n))) := by
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨F, hF, hcov⟩ := h 𝒰 h𝒰
    exact ⟨F, hF, (iUnion_starOf_eq_univ_iff_isOpenCover h𝒰 F).mp hcov⟩
  · intro h 𝒰 h𝒰
    obtain ⟨F, hF, hcov⟩ := h 𝒰 h𝒰
    exact ⟨F, hF, (iUnion_starOf_eq_univ_iff_isOpenCover h𝒰 F).mpr hcov⟩

/-- Open-cover range formulation of `IsStronglyStarRothberger`. -/
theorem isStronglyStarRothberger_iff_isOpenCover :
    IsStronglyStarRothberger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) →
        ∃ x : ℕ → X, IsOpenCover (Set.range (fun n ↦ starOfPoint (x n) (𝒰 n))) := by
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨x, hcov⟩ := h 𝒰 h𝒰
    exact ⟨x, (iUnion_starOfPoint_eq_univ_iff_isOpenCover h𝒰 x).mp hcov⟩
  · intro h 𝒰 h𝒰
    obtain ⟨x, hcov⟩ := h 𝒰 h𝒰
    exact ⟨x, (iUnion_starOfPoint_eq_univ_iff_isOpenCover h𝒰 x).mpr hcov⟩

/-- Open-cover range formulation of `IsAbsStronglyStarMenger`. -/
theorem isAbsStronglyStarMenger_iff_isOpenCover :
    IsAbsStronglyStarMenger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : Set X, Dense D →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D ∧ (F n).Finite) ∧
          IsOpenCover (Set.range (fun n ↦ starOf (F n) (𝒰 n))) := by
  constructor
  · intro h 𝒰 h𝒰 D hD
    obtain ⟨F, hF, hcov⟩ := h 𝒰 h𝒰 D hD
    exact ⟨F, hF, (iUnion_starOf_eq_univ_iff_isOpenCover h𝒰 F).mp hcov⟩
  · intro h 𝒰 h𝒰 D hD
    obtain ⟨F, hF, hcov⟩ := h 𝒰 h𝒰 D hD
    exact ⟨F, hF, (iUnion_starOf_eq_univ_iff_isOpenCover h𝒰 F).mpr hcov⟩

/-- Open-cover range formulation of `IsAbsStronglyStarRothberger`. -/
theorem isAbsStronglyStarRothberger_iff_isOpenCover :
    IsAbsStronglyStarRothberger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : Set X, Dense D →
        ∃ x : ℕ → X, (∀ n, x n ∈ D) ∧
          IsOpenCover (Set.range (fun n ↦ starOfPoint (x n) (𝒰 n))) := by
  constructor
  · intro h 𝒰 h𝒰 D hD
    obtain ⟨x, hx, hcov⟩ := h 𝒰 h𝒰 D hD
    exact ⟨x, hx, (iUnion_starOfPoint_eq_univ_iff_isOpenCover h𝒰 x).mp hcov⟩
  · intro h 𝒰 h𝒰 D hD
    obtain ⟨x, hx, hcov⟩ := h 𝒰 h𝒰 D hD
    exact ⟨x, hx, (iUnion_starOfPoint_eq_univ_iff_isOpenCover h𝒰 x).mpr hcov⟩

/-- Open-cover range formulation of `IsSelStronglyStarMenger`. -/
theorem isSelStronglyStarMenger_iff_isOpenCover :
    IsSelStronglyStarMenger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
          IsOpenCover (Set.range (fun n ↦ starOf (F n) (𝒰 n))) := by
  constructor
  · intro h 𝒰 h𝒰 D hD
    obtain ⟨F, hF, hcov⟩ := h 𝒰 h𝒰 D hD
    exact ⟨F, hF, (iUnion_starOf_eq_univ_iff_isOpenCover h𝒰 F).mp hcov⟩
  · intro h 𝒰 h𝒰 D hD
    obtain ⟨F, hF, hcov⟩ := h 𝒰 h𝒰 D hD
    exact ⟨F, hF, (iUnion_starOf_eq_univ_iff_isOpenCover h𝒰 F).mpr hcov⟩

/-- Open-cover range formulation of `IsSelStronglyStarRothberger`. -/
theorem isSelStronglyStarRothberger_iff_isOpenCover :
    IsSelStronglyStarRothberger X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) → ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
        ∃ x : ℕ → X, (∀ n, x n ∈ D n) ∧
          IsOpenCover (Set.range (fun n ↦ starOfPoint (x n) (𝒰 n))) := by
  constructor
  · intro h 𝒰 h𝒰 D hD
    obtain ⟨x, hx, hcov⟩ := h 𝒰 h𝒰 D hD
    exact ⟨x, hx, (iUnion_starOfPoint_eq_univ_iff_isOpenCover h𝒰 x).mp hcov⟩
  · intro h 𝒰 h𝒰 D hD
    obtain ⟨x, hx, hcov⟩ := h 𝒰 h𝒰 D hD
    exact ⟨x, hx, (iUnion_starOfPoint_eq_univ_iff_isOpenCover h𝒰 x).mpr hcov⟩

end StarSelectionPrinciples

/-! ### Topological-basis reductions -/

section BasisReduction

variable {X : Type*} [TopologicalSpace X] {ℬ : Set (Set X)}

private lemma exists_basic_cover_refining (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    {𝒰 : Set (Set X)} (h𝒰 : IsOpenCover 𝒰) :
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ ℬ ∧ ⋃₀ 𝒱 = Set.univ ∧ IsRefinement 𝒱 𝒰 := by
  refine ⟨{B ∈ ℬ | ∃ U ∈ 𝒰, B ⊆ U}, fun _ hB ↦ hB.1, ?_,
    isRefinement_iff.mpr fun _ hB ↦ hB.2⟩
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU⟩ := h𝒰.exists_mem x
  obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬ.exists_subset_of_mem_open hxU (h𝒰.isOpen hU)
  exact mem_sUnion.mpr ⟨B, ⟨hBℬ, U, hU, hBU⟩, hxB⟩

private lemma isOpenCover_of_basis_subset (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    {𝒱 : Set (Set X)} (h𝒱ℬ : 𝒱 ⊆ ℬ) (h𝒱cov : ⋃₀ 𝒱 = Set.univ) : IsOpenCover 𝒱 :=
  isOpenCover_iff.mpr ⟨fun _ hV ↦ hℬ.isOpen (h𝒱ℬ hV), h𝒱cov⟩

omit [TopologicalSpace X] in
private lemma iUnion_starOf_eq_univ_of_refinement {𝒰 𝒱 : ℕ → Set (Set X)} {F : ℕ → Set X}
    (href : ∀ n, IsRefinement (𝒱 n) (𝒰 n)) (hcov : (⋃ n, starOf (F n) (𝒱 n)) = Set.univ) :
    (⋃ n, starOf (F n) (𝒰 n)) = Set.univ :=
  eq_univ_of_univ_subset <| hcov.symm.subset.trans <|
    iUnion_mono fun n ↦ starOf_refinement (href n) (F n)

/-- Basis reduction for `IsSelStronglyStarMenger`. -/
theorem isSelStronglyStarMenger_iff_basis (hℬ : TopologicalSpace.IsTopologicalBasis ℬ) :
    IsSelStronglyStarMenger X ↔
      ∀ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ ℬ ∧ ⋃₀ 𝒱 n = Set.univ) →
        ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
          ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧
            ⋃ n, starOf (F n) (𝒱 n) = Set.univ := by
  refine ⟨fun h 𝒱 h𝒱 ↦ h 𝒱 fun n ↦ isOpenCover_of_basis_subset hℬ (h𝒱 n).1 (h𝒱 n).2,
    fun h 𝒰 h𝒰 D hD ↦ ?_⟩
  choose 𝒱 h𝒱ℬ h𝒱cov h𝒱ref using fun n ↦ exists_basic_cover_refining hℬ (h𝒰 n)
  obtain ⟨F, hF, hcov⟩ := h 𝒱 (fun n ↦ ⟨h𝒱ℬ n, h𝒱cov n⟩) D hD
  exact ⟨F, hF, iUnion_starOf_eq_univ_of_refinement h𝒱ref hcov⟩

/-- Basis reduction for `IsSelStronglyStarRothberger`. -/
theorem isSelStronglyStarRothberger_iff_basis (hℬ : TopologicalSpace.IsTopologicalBasis ℬ) :
    IsSelStronglyStarRothberger X ↔
      ∀ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ ℬ ∧ ⋃₀ 𝒱 n = Set.univ) →
        ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
          ∃ x : ℕ → X, (∀ n, x n ∈ D n) ∧ ⋃ n, starOfPoint (x n) (𝒱 n) = Set.univ := by
  refine ⟨fun h 𝒱 h𝒱 ↦ h 𝒱 fun n ↦ isOpenCover_of_basis_subset hℬ (h𝒱 n).1 (h𝒱 n).2,
    fun h 𝒰 h𝒰 D hD ↦ ?_⟩
  choose 𝒱 h𝒱ℬ h𝒱cov h𝒱ref using fun n ↦ exists_basic_cover_refining hℬ (h𝒰 n)
  obtain ⟨x, hx, hcov⟩ := h 𝒱 (fun n ↦ ⟨h𝒱ℬ n, h𝒱cov n⟩) D hD
  exact ⟨x, hx, iUnion_starOf_eq_univ_of_refinement h𝒱ref hcov⟩

/-- Basis reduction for `IsAbsStronglyStarMenger`. -/
theorem isAbsStronglyStarMenger_iff_basis (hℬ : TopologicalSpace.IsTopologicalBasis ℬ) :
    IsAbsStronglyStarMenger X ↔
      ∀ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ ℬ ∧ ⋃₀ 𝒱 n = Set.univ) →
        ∀ D : Set X, Dense D →
          ∃ F : ℕ → Set X, (∀ n, F n ⊆ D ∧ (F n).Finite) ∧
            ⋃ n, starOf (F n) (𝒱 n) = Set.univ := by
  refine ⟨fun h 𝒱 h𝒱 ↦ h 𝒱 fun n ↦ isOpenCover_of_basis_subset hℬ (h𝒱 n).1 (h𝒱 n).2,
    fun h 𝒰 h𝒰 D hD ↦ ?_⟩
  choose 𝒱 h𝒱ℬ h𝒱cov h𝒱ref using fun n ↦ exists_basic_cover_refining hℬ (h𝒰 n)
  obtain ⟨F, hF, hcov⟩ := h 𝒱 (fun n ↦ ⟨h𝒱ℬ n, h𝒱cov n⟩) D hD
  exact ⟨F, hF, iUnion_starOf_eq_univ_of_refinement h𝒱ref hcov⟩

/-- Basis reduction for `IsAbsStronglyStarRothberger`. -/
theorem isAbsStronglyStarRothberger_iff_basis (hℬ : TopologicalSpace.IsTopologicalBasis ℬ) :
    IsAbsStronglyStarRothberger X ↔
      ∀ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ ℬ ∧ ⋃₀ 𝒱 n = Set.univ) →
        ∀ D : Set X, Dense D →
          ∃ x : ℕ → X, (∀ n, x n ∈ D) ∧ ⋃ n, starOfPoint (x n) (𝒱 n) = Set.univ := by
  refine ⟨fun h 𝒱 h𝒱 ↦ h 𝒱 fun n ↦ isOpenCover_of_basis_subset hℬ (h𝒱 n).1 (h𝒱 n).2,
    fun h 𝒰 h𝒰 D hD ↦ ?_⟩
  choose 𝒱 h𝒱ℬ h𝒱cov h𝒱ref using fun n ↦ exists_basic_cover_refining hℬ (h𝒰 n)
  obtain ⟨x, hx, hcov⟩ := h 𝒱 (fun n ↦ ⟨h𝒱ℬ n, h𝒱cov n⟩) D hD
  exact ⟨x, hx, iUnion_starOf_eq_univ_of_refinement h𝒱ref hcov⟩

/-- Basis reduction for `IsStronglyStarMenger`. -/
theorem isStronglyStarMenger_iff_basis (hℬ : TopologicalSpace.IsTopologicalBasis ℬ) :
    IsStronglyStarMenger X ↔
      ∀ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ ℬ ∧ ⋃₀ 𝒱 n = Set.univ) →
        ∃ F : ℕ → Set X, (∀ n, (F n).Finite) ∧ ⋃ n, starOf (F n) (𝒱 n) = Set.univ := by
  refine ⟨fun h 𝒱 h𝒱 ↦ h 𝒱 fun n ↦ isOpenCover_of_basis_subset hℬ (h𝒱 n).1 (h𝒱 n).2,
    fun h 𝒰 h𝒰 ↦ ?_⟩
  choose 𝒱 h𝒱ℬ h𝒱cov h𝒱ref using fun n ↦ exists_basic_cover_refining hℬ (h𝒰 n)
  obtain ⟨F, hF, hcov⟩ := h 𝒱 (fun n ↦ ⟨h𝒱ℬ n, h𝒱cov n⟩)
  exact ⟨F, hF, iUnion_starOf_eq_univ_of_refinement h𝒱ref hcov⟩

/-- Basis reduction for `IsStronglyStarRothberger`. -/
theorem isStronglyStarRothberger_iff_basis (hℬ : TopologicalSpace.IsTopologicalBasis ℬ) :
    IsStronglyStarRothberger X ↔
      ∀ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ ℬ ∧ ⋃₀ 𝒱 n = Set.univ) →
        ∃ x : ℕ → X, ⋃ n, starOfPoint (x n) (𝒱 n) = Set.univ := by
  refine ⟨fun h 𝒱 h𝒱 ↦ h 𝒱 fun n ↦ isOpenCover_of_basis_subset hℬ (h𝒱 n).1 (h𝒱 n).2,
    fun h 𝒰 h𝒰 ↦ ?_⟩
  choose 𝒱 h𝒱ℬ h𝒱cov h𝒱ref using fun n ↦ exists_basic_cover_refining hℬ (h𝒰 n)
  obtain ⟨x, hcov⟩ := h 𝒱 (fun n ↦ ⟨h𝒱ℬ n, h𝒱cov n⟩)
  exact ⟨x, iUnion_starOf_eq_univ_of_refinement h𝒱ref hcov⟩

end BasisReduction

/-! ### Hierarchy implications and homeomorphism invariance -/

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- `IsSelStronglyStarRothberger X` implies `IsSelStronglyStarMenger X`. -/
theorem IsSelStronglyStarRothberger.isSelStronglyStarMenger
    (h : IsSelStronglyStarRothberger X) : IsSelStronglyStarMenger X := by
  intro 𝒰 h𝒰 D hD
  obtain ⟨x, hx, hcov⟩ := h 𝒰 h𝒰 D hD
  exact ⟨fun n ↦ {x n}, fun n ↦ ⟨singleton_subset_iff.mpr (hx n), finite_singleton _⟩, hcov⟩

/-- `IsAbsStronglyStarRothberger X` implies `IsAbsStronglyStarMenger X`. -/
theorem IsAbsStronglyStarRothberger.isAbsStronglyStarMenger
    (h : IsAbsStronglyStarRothberger X) : IsAbsStronglyStarMenger X := by
  intro 𝒰 h𝒰 D hD
  obtain ⟨x, hx, hcov⟩ := h 𝒰 h𝒰 D hD
  exact ⟨fun n ↦ {x n}, fun n ↦ ⟨singleton_subset_iff.mpr (hx n), finite_singleton _⟩, hcov⟩

/-- `IsStronglyStarRothberger X` implies `IsStronglyStarMenger X`. -/
theorem IsStronglyStarRothberger.isStronglyStarMenger
    (h : IsStronglyStarRothberger X) : IsStronglyStarMenger X := by
  intro 𝒰 h𝒰
  obtain ⟨x, hcov⟩ := h 𝒰 h𝒰
  exact ⟨fun n ↦ {x n}, fun n ↦ finite_singleton _, hcov⟩

/-- `IsSelStronglyStarMenger X` implies `IsAbsStronglyStarMenger X`. -/
theorem IsSelStronglyStarMenger.isAbsStronglyStarMenger
    (h : IsSelStronglyStarMenger X) : IsAbsStronglyStarMenger X :=
  fun 𝒰 h𝒰 D hD ↦ h 𝒰 h𝒰 (fun _ ↦ D) (fun _ ↦ hD)

/-- `IsAbsStronglyStarMenger X` implies `IsStronglyStarMenger X`. -/
theorem IsAbsStronglyStarMenger.isStronglyStarMenger
    (h : IsAbsStronglyStarMenger X) : IsStronglyStarMenger X := by
  intro 𝒰 h𝒰
  obtain ⟨F, hF, hcov⟩ := h 𝒰 h𝒰 Set.univ dense_univ
  exact ⟨F, fun n ↦ (hF n).2, hcov⟩

/-- `IsSelStronglyStarRothberger X` implies `IsAbsStronglyStarRothberger X`. -/
theorem IsSelStronglyStarRothberger.isAbsStronglyStarRothberger
    (h : IsSelStronglyStarRothberger X) : IsAbsStronglyStarRothberger X :=
  fun 𝒰 h𝒰 D hD ↦ h 𝒰 h𝒰 (fun _ ↦ D) (fun _ ↦ hD)

/-- `IsAbsStronglyStarRothberger X` implies `IsStronglyStarRothberger X`. -/
theorem IsAbsStronglyStarRothberger.isStronglyStarRothberger
    (h : IsAbsStronglyStarRothberger X) : IsStronglyStarRothberger X := by
  intro 𝒰 h𝒰
  obtain ⟨x, _, hcov⟩ := h 𝒰 h𝒰 Set.univ dense_univ
  exact ⟨x, hcov⟩

end Hierarchy

section HomeomorphInvariance

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma starOf_image_preimage_homeomorph (h : X ≃ₜ Y) (F : Set X) (𝒱 : Set (Set Y)) :
    starOf (h '' F) 𝒱 = h '' starOf F ((fun V ↦ h ⁻¹' V) '' 𝒱) := by
  apply h.surjective.preimage_injective
  rw [h.preimage_image, preimage_starOf_image]

private lemma starOfPoint_image_preimage_homeomorph (h : X ≃ₜ Y) (x : X) (𝒱 : Set (Set Y)) :
    starOfPoint (h x) 𝒱 = h '' starOfPoint x ((fun V ↦ h ⁻¹' V) '' 𝒱) := by
  rw [starOfPoint_def, starOfPoint_def, ← image_singleton, starOf_image_preimage_homeomorph]

private theorem isSelStronglyStarMenger_of_homeomorph (h : X ≃ₜ Y)
    (hX : IsSelStronglyStarMenger X) : IsSelStronglyStarMenger Y := by
  intro 𝒱 h𝒱 E hE
  obtain ⟨F, hF, hcov⟩ := hX (fun n ↦ (fun V ↦ h ⁻¹' V) '' 𝒱 n)
    (fun n ↦ (h𝒱 n).preimage_homeomorph h) (fun n ↦ h ⁻¹' E n)
    (fun n ↦ h.isOpenQuotientMap.dense_preimage_iff.mpr (hE n))
  refine ⟨fun n ↦ h '' F n, fun n ↦ ⟨image_subset_iff.mpr (hF n).1, (hF n).2.image h⟩, ?_⟩
  simp_rw [starOf_image_preimage_homeomorph, ← image_iUnion, hcov,
    image_univ_of_surjective h.surjective]

private theorem isSelStronglyStarRothberger_of_homeomorph (h : X ≃ₜ Y)
    (hX : IsSelStronglyStarRothberger X) : IsSelStronglyStarRothberger Y := by
  intro 𝒱 h𝒱 E hE
  obtain ⟨x, hx, hcov⟩ := hX (fun n ↦ (fun V ↦ h ⁻¹' V) '' 𝒱 n)
    (fun n ↦ (h𝒱 n).preimage_homeomorph h) (fun n ↦ h ⁻¹' E n)
    (fun n ↦ h.isOpenQuotientMap.dense_preimage_iff.mpr (hE n))
  refine ⟨fun n ↦ h (x n), hx, ?_⟩
  simp_rw [starOfPoint_image_preimage_homeomorph, ← image_iUnion, hcov,
    image_univ_of_surjective h.surjective]

private theorem isAbsStronglyStarMenger_of_homeomorph (h : X ≃ₜ Y)
    (hX : IsAbsStronglyStarMenger X) : IsAbsStronglyStarMenger Y := by
  intro 𝒱 h𝒱 E hE
  obtain ⟨F, hF, hcov⟩ := hX (fun n ↦ (fun V ↦ h ⁻¹' V) '' 𝒱 n)
    (fun n ↦ (h𝒱 n).preimage_homeomorph h) (h ⁻¹' E)
    (h.isOpenQuotientMap.dense_preimage_iff.mpr hE)
  refine ⟨fun n ↦ h '' F n, fun n ↦ ⟨image_subset_iff.mpr (hF n).1, (hF n).2.image h⟩, ?_⟩
  simp_rw [starOf_image_preimage_homeomorph, ← image_iUnion, hcov,
    image_univ_of_surjective h.surjective]

private theorem isAbsStronglyStarRothberger_of_homeomorph (h : X ≃ₜ Y)
    (hX : IsAbsStronglyStarRothberger X) : IsAbsStronglyStarRothberger Y := by
  intro 𝒱 h𝒱 E hE
  obtain ⟨x, hx, hcov⟩ := hX (fun n ↦ (fun V ↦ h ⁻¹' V) '' 𝒱 n)
    (fun n ↦ (h𝒱 n).preimage_homeomorph h) (h ⁻¹' E)
    (h.isOpenQuotientMap.dense_preimage_iff.mpr hE)
  refine ⟨fun n ↦ h (x n), hx, ?_⟩
  simp_rw [starOfPoint_image_preimage_homeomorph, ← image_iUnion, hcov,
    image_univ_of_surjective h.surjective]

private theorem isStronglyStarMenger_of_homeomorph (h : X ≃ₜ Y)
    (hX : IsStronglyStarMenger X) : IsStronglyStarMenger Y := by
  intro 𝒱 h𝒱
  obtain ⟨F, hF, hcov⟩ := hX (fun n ↦ (fun V ↦ h ⁻¹' V) '' 𝒱 n)
    (fun n ↦ (h𝒱 n).preimage_homeomorph h)
  refine ⟨fun n ↦ h '' F n, fun n ↦ (hF n).image h, ?_⟩
  simp_rw [starOf_image_preimage_homeomorph, ← image_iUnion, hcov,
    image_univ_of_surjective h.surjective]

private theorem isStronglyStarRothberger_of_homeomorph (h : X ≃ₜ Y)
    (hX : IsStronglyStarRothberger X) : IsStronglyStarRothberger Y := by
  intro 𝒱 h𝒱
  obtain ⟨x, hcov⟩ := hX (fun n ↦ (fun V ↦ h ⁻¹' V) '' 𝒱 n)
    (fun n ↦ (h𝒱 n).preimage_homeomorph h)
  refine ⟨fun n ↦ h (x n), ?_⟩
  simp_rw [starOfPoint_image_preimage_homeomorph, ← image_iUnion, hcov,
    image_univ_of_surjective h.surjective]

/-- `IsSelStronglyStarMenger` is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isSelStronglyStarMenger_iff (h : X ≃ₜ Y) :
    IsSelStronglyStarMenger X ↔ IsSelStronglyStarMenger Y :=
  ⟨isSelStronglyStarMenger_of_homeomorph h, isSelStronglyStarMenger_of_homeomorph h.symm⟩

/-- `IsSelStronglyStarRothberger` is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isSelStronglyStarRothberger_iff (h : X ≃ₜ Y) :
    IsSelStronglyStarRothberger X ↔ IsSelStronglyStarRothberger Y :=
  ⟨isSelStronglyStarRothberger_of_homeomorph h, isSelStronglyStarRothberger_of_homeomorph h.symm⟩

/-- `IsAbsStronglyStarMenger` is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isAbsStronglyStarMenger_iff (h : X ≃ₜ Y) :
    IsAbsStronglyStarMenger X ↔ IsAbsStronglyStarMenger Y :=
  ⟨isAbsStronglyStarMenger_of_homeomorph h, isAbsStronglyStarMenger_of_homeomorph h.symm⟩

/-- `IsAbsStronglyStarRothberger` is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isAbsStronglyStarRothberger_iff (h : X ≃ₜ Y) :
    IsAbsStronglyStarRothberger X ↔ IsAbsStronglyStarRothberger Y :=
  ⟨isAbsStronglyStarRothberger_of_homeomorph h, isAbsStronglyStarRothberger_of_homeomorph h.symm⟩

/-- `IsStronglyStarMenger` is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isStronglyStarMenger_iff (h : X ≃ₜ Y) :
    IsStronglyStarMenger X ↔ IsStronglyStarMenger Y :=
  ⟨isStronglyStarMenger_of_homeomorph h, isStronglyStarMenger_of_homeomorph h.symm⟩

/-- `IsStronglyStarRothberger` is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isStronglyStarRothberger_iff (h : X ≃ₜ Y) :
    IsStronglyStarRothberger X ↔ IsStronglyStarRothberger Y :=
  ⟨isStronglyStarRothberger_of_homeomorph h, isStronglyStarRothberger_of_homeomorph h.symm⟩

end HomeomorphInvariance

/-! ### Positive countable witnesses and negative uncountable discrete witnesses -/

section Witnesses

/-- Every nonempty countable topological space is selectively strongly star-Rothberger. -/
theorem isSelStronglyStarRothberger_of_countable (X : Type*) [TopologicalSpace X] [Countable X]
    [Nonempty X] : IsSelStronglyStarRothberger X := by
  classical
  intro 𝒰 h𝒰 D hD
  obtain ⟨q, hq⟩ := exists_surjective_nat X
  have hpick : ∀ n : ℕ, ∃ x ∈ D n, q n ∈ starOfPoint x (𝒰 n) := fun n ↦ by
    obtain ⟨U, hU, hqnU⟩ := (h𝒰 n).exists_mem (q n)
    obtain ⟨x, hxU, hxD⟩ := (hD n).inter_open_nonempty U ((h𝒰 n).isOpen hU) ⟨q n, hqnU⟩
    exact ⟨x, hxD, mem_starOfPoint.mpr ⟨U, hU, hxU, hqnU⟩⟩
  choose x hxD hcov using hpick
  refine ⟨x, hxD, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hq y
  exact mem_iUnion.mpr ⟨n, hcov n⟩

/-- Every countable topological space is selectively strongly star-Menger. -/
theorem isSelStronglyStarMenger_of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    IsSelStronglyStarMenger X := by
  rcases isEmpty_or_nonempty X with hEmpty | _
  · intro _ _ _ _
    exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, finite_empty⟩,
      eq_univ_iff_forall.mpr fun x ↦ hEmpty.elim x⟩
  · exact (isSelStronglyStarRothberger_of_countable X).isSelStronglyStarMenger

/-- Every nonempty countable topological space is absolutely strongly star-Rothberger. -/
theorem isAbsStronglyStarRothberger_of_countable (X : Type*) [TopologicalSpace X] [Countable X]
    [Nonempty X] : IsAbsStronglyStarRothberger X :=
  (isSelStronglyStarRothberger_of_countable X).isAbsStronglyStarRothberger

/-- Every countable topological space is absolutely strongly star-Menger. -/
theorem isAbsStronglyStarMenger_of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    IsAbsStronglyStarMenger X :=
  (isSelStronglyStarMenger_of_countable X).isAbsStronglyStarMenger

/-- Every nonempty countable topological space is strongly star-Rothberger. -/
theorem isStronglyStarRothberger_of_countable (X : Type*) [TopologicalSpace X] [Countable X]
    [Nonempty X] : IsStronglyStarRothberger X :=
  (isAbsStronglyStarRothberger_of_countable X).isStronglyStarRothberger

/-- Every countable topological space is strongly star-Menger. -/
theorem isStronglyStarMenger_of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    IsStronglyStarMenger X :=
  (isAbsStronglyStarMenger_of_countable X).isStronglyStarMenger

/-- Concrete positive witness: `ℕ` is selectively strongly star-Rothberger. -/
theorem isSelStronglyStarRothberger_nat : IsSelStronglyStarRothberger ℕ :=
  isSelStronglyStarRothberger_of_countable ℕ

/-- Concrete positive witness: `ℚ` (with the Euclidean topology) is selectively strongly
star-Rothberger. -/
theorem isSelStronglyStarRothberger_rat : IsSelStronglyStarRothberger ℚ :=
  isSelStronglyStarRothberger_of_countable ℚ

/-- No uncountable discrete topological space is strongly star-Menger. -/
theorem not_isStronglyStarMenger_of_discrete_uncountable (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] (h : ¬ Countable X) : ¬ IsStronglyStarMenger X := by
  intro hSSM
  let 𝒰 : Set (Set X) := Set.range fun x : X ↦ ({x} : Set X)
  have h𝒰 : IsOpenCover 𝒰 := by
    rw [isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩
    rintro _ ⟨x, rfl⟩
    exact isOpen_discrete {x}
  obtain ⟨F, hFfin, hcov⟩ := hSSM (fun _ ↦ 𝒰) (fun _ ↦ h𝒰)
  have hstar : ∀ n, starOf (F n) 𝒰 = F n := fun n ↦ by
    ext y
    simp only [mem_starOf, 𝒰, mem_range]
    constructor
    · rintro ⟨U, ⟨x, rfl⟩, ⟨z, hz, hzF⟩, hy⟩
      rw [mem_singleton_iff.mp hy, ← mem_singleton_iff.mp hz]
      exact hzF
    · intro hyF
      exact ⟨{y}, ⟨y, rfl⟩, ⟨y, rfl, hyF⟩, rfl⟩
  have huniv_cnt : (Set.univ : Set X).Countable := by
    rw [← hcov]
    simp_rw [hstar]
    exact countable_iUnion fun n ↦ (hFfin n).countable
  exact h (countable_univ_iff.mp huniv_cnt)

private lemma not_countable_nat_fun_bool : ¬ Countable (ℕ → Bool) := by
  intro _
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n ↦ !(f n n)
  obtain ⟨n, hn⟩ := hf g
  have hgn := congrFun hn n
  change f n n = !(f n n) at hgn
  cases hval : f n n <;> simp [hval] at hgn

/-- Concrete negative witness: `WithTopology (ℕ → Bool) ⊥` (Cantor space with the discrete
topology) is not strongly star-Menger. -/
theorem not_isStronglyStarMenger_discrete_nat_fun_bool :
    ¬ IsStronglyStarMenger (WithTopology (ℕ → Bool) ⊥) := by
  have : DiscreteTopology (WithTopology (ℕ → Bool) ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  have hunc : ¬ Countable (WithTopology (ℕ → Bool) ⊥) := fun h ↦
    not_countable_nat_fun_bool <|
      Function.Surjective.countable (f := WithTopology.ofTopology (t := (⊥ : TopologicalSpace _)))
        fun x ↦ ⟨WithTopology.toTopology ⊥ x, rfl⟩
  exact not_isStronglyStarMenger_of_discrete_uncountable _ hunc

/-- Concrete negative witness: `WithTopology (Set ℕ) ⊥` ($\mathcal{P}(\mathbb{N})$ with the
discrete topology) is not strongly star-Menger. -/
theorem not_isStronglyStarMenger_discrete_set_nat :
    ¬ IsStronglyStarMenger (WithTopology (Set ℕ) ⊥) := by
  have : DiscreteTopology (WithTopology (Set ℕ) ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  have hunc : ¬ Countable (WithTopology (Set ℕ) ⊥) := fun h ↦ by
    have : Countable (Set ℕ) :=
      Function.Surjective.countable (f := WithTopology.ofTopology (t := (⊥ : TopologicalSpace _)))
        fun x ↦ ⟨WithTopology.toTopology ⊥ x, rfl⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf
  exact not_isStronglyStarMenger_of_discrete_uncountable _ hunc

end Witnesses

end Topology

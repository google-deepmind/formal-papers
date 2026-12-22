module

public import PaperLib.Topology.SelectionPrinciples.Covers
public import Mathlib.Topology.Metrizable.Basic

/-!
# Covering Uniformities, Point and Set Stars, and Barycentric and Star Refinements

This module develops the set-theoretic and topological foundations of Tukey--Isbell--Willard
covering uniformities on arbitrary types (Willard, *General Topology*, §§35--36): point stars
$\mathrm{St}(x, \mathcal{U})$, set stars $\mathrm{St}(A, \mathcal{U})$, binary meets
$\mathcal{U}_1 \wedge \mathcal{U}_2$, preimage covers $f^{-1}(\mathcal{V})$, barycentric and star
refinements, Tukey's double barycentric refinement theorem, the bundled structure
`PaperLib.CoveringUniformity X`, bases and generation from bases, discrete and indiscrete covering
uniformities, induced topologies, covering uniform continuity, cover relations $R_{\mathcal{U}}$,
the associated entourage uniformity `PaperLib.CoveringUniformity.toEntourageUniformSpace`,
countable-basis pseudometrizability and metrizability, and strict separation witnesses for the
refinement hierarchy.

## Main definitions

- `PaperLib.CoveringUniformity.coverSetStar`, `PaperLib.CoveringUniformity.coverPointStar`,
  `PaperLib.CoveringUniformity.coverMeet`, `PaperLib.CoveringUniformity.coverPreimage`: set stars
  $\mathrm{St}(A, \mathcal{U})$, point stars $\mathrm{St}(x, \mathcal{U})$, binary meets
  $\mathcal{U}_1 \wedge \mathcal{U}_2$, and preimage covers $f^{-1}(\mathcal{V})$.
- `PaperLib.CoveringUniformity.IsBarycentricRefinement`,
  `PaperLib.CoveringUniformity.IsStarRefinement`: barycentric and star refinements.
- `PaperLib.CoveringUniformity`, `PaperLib.CoveringUniformity.HasBasis`,
  `PaperLib.CoveringUniformity.IsBasis`, `PaperLib.CoveringUniformity.ofBasis`: covering
  uniformities, bases, and generation by bases.
- `PaperLib.CoveringUniformity.discrete`, `PaperLib.CoveringUniformity.indiscrete`,
  `PaperLib.CoveringUniformity.toTopologicalSpace`,
  `PaperLib.CoveringUniformity.IsUniformContinuous`: extremal covering uniformities, induced
  topology via point stars, and covering uniform continuity.
- `PaperLib.CoveringUniformity.coverRel`, `PaperLib.CoveringUniformity.coverRelFilterBasis`,
  `PaperLib.CoveringUniformity.toUniformSpaceCore`,
  `PaperLib.CoveringUniformity.toEntourageUniformSpace`: cover relations and the associated
  entourage uniformity on arbitrary types.

## Main results

- `PaperLib.CoveringUniformity.IsStarRefinement.isRefinement`,
  `PaperLib.CoveringUniformity.IsStarRefinement.isBarycentricRefinement`,
  `PaperLib.CoveringUniformity.IsBarycentricRefinement.isRefinement_of_nonempty`,
  `PaperLib.CoveringUniformity.IsBarycentricRefinement.isStarRefinement_of_nonempty`: refinement
  hierarchy implications and Tukey's double barycentric refinement theorem.
- `PaperLib.CoveringUniformity.exists_isStarRefinement`,
  `PaperLib.CoveringUniformity.hasBasis_nhds_toTopologicalSpace`,
  `PaperLib.CoveringUniformity.IsUniformContinuous.continuous`: unconditional star-refinement
  existence, point-star neighborhood basis, and continuity of covering uniformly continuous maps.
- `PaperLib.CoveringUniformity.hasBasis_uniformity_toEntourageUniformSpace`,
  `PaperLib.CoveringUniformity.HasBasis.hasBasis_uniformity_toEntourageUniformSpace`,
  `PaperLib.CoveringUniformity.t0Space_toTopologicalSpace_iff`,
  `PaperLib.CoveringUniformity.pseudoMetrizableSpace_of_countable_basis`,
  `PaperLib.CoveringUniformity.metrizableSpace_of_countable_basis`: basis independence of the
  associated entourage uniformity, point-star $T_0$ characterization, and metrizability from a
  countable basis of covers.
- `PaperLib.CoveringUniformity.exists_isRefinement_and_not_isBarycentricRefinement_fin3`,
  `PaperLib.CoveringUniformity.exists_isBarycentricRefinement_and_not_isStarRefinement_fin4`:
  strict separation of ordinary, barycentric, and star refinements on `Fin 3` and `Fin 4`.

## References

- J. W. Tukey, *Convergence and Uniformity in Topology*, Princeton University Press, 1940.
- J. R. Isbell, *Uniform Spaces*, American Mathematical Society, 1964,
  DOI `10.1090/surv/012`.
- S. Willard, *General Topology*, Dover Publications, 2004 (reprint of 1970 ed.),
  ISBN `0-486-43479-6`, §§35--36.
- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
* Daniel Windisch, *Equivalent characterizations of non-Archimedean uniform spaces*,
  arXiv:2111.09722 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace PaperLib

namespace CoveringUniformity

open Topology (IsUnrestrictedCover IsRefinement isUnrestrictedCover_iff isRefinement_iff)

/-! ### Set stars, point stars, binary meets, and preimage covers -/

section StarsAndMeets

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The **star** $\mathrm{St}(A, \mathcal{U}) = \bigcup \{U \in \mathcal{U} \mid A \cap U \neq
\emptyset\}$ of a subset $A \subseteq X$ with respect to a family $\mathcal{U} \subseteq
\mathcal{P}(X)$. -/
def coverSetStar (𝒰 : Set (Set X)) (A : Set X) : Set X := ⋃₀ {U ∈ 𝒰 | (A ∩ U).Nonempty}

theorem coverSetStar_def (𝒰 : Set (Set X)) (A : Set X) :
    coverSetStar 𝒰 A = ⋃₀ {U ∈ 𝒰 | (A ∩ U).Nonempty} := by rfl

@[grind =] theorem mem_coverSetStar_iff {𝒰 : Set (Set X)} {A : Set X} {x : X} :
    x ∈ coverSetStar 𝒰 A ↔ ∃ U ∈ 𝒰, (A ∩ U).Nonempty ∧ x ∈ U := by
  simp [coverSetStar_def, and_assoc]

/-- The **point star** $\mathrm{St}(x, \mathcal{U}) = \bigcup \{U \in \mathcal{U} \mid x \in U\}$
of a point $x \in X$ with respect to a family $\mathcal{U} \subseteq \mathcal{P}(X)$. -/
def coverPointStar (𝒰 : Set (Set X)) (x : X) : Set X := ⋃₀ {U ∈ 𝒰 | x ∈ U}

theorem coverPointStar_def (𝒰 : Set (Set X)) (x : X) :
    coverPointStar 𝒰 x = ⋃₀ {U ∈ 𝒰 | x ∈ U} := by rfl

@[grind =] theorem mem_coverPointStar_iff {𝒰 : Set (Set X)} {x y : X} :
    y ∈ coverPointStar 𝒰 x ↔ ∃ U ∈ 𝒰, x ∈ U ∧ y ∈ U := by
  simp [coverPointStar_def, and_assoc]

/-- Symmetry of mutual point-star membership: $y \in \mathrm{St}(x, \mathcal{U}) \iff x \in
\mathrm{St}(y, \mathcal{U})$. -/
theorem mem_coverPointStar_comm {𝒰 : Set (Set X)} {x y : X} :
    y ∈ coverPointStar 𝒰 x ↔ x ∈ coverPointStar 𝒰 y := by
  simp only [mem_coverPointStar_iff, and_comm]

/-- The point star at $x$ coincides with the set star of $\{x\}$. -/
theorem coverPointStar_eq_coverSetStar_singleton (𝒰 : Set (Set X)) (x : X) :
    coverPointStar 𝒰 x = coverSetStar 𝒰 {x} := by
  ext y; simp [mem_coverPointStar_iff, mem_coverSetStar_iff]

/-- Every set star decomposes as the union of point stars over its elements. -/
theorem coverSetStar_eq_biUnion_coverPointStar (𝒰 : Set (Set X)) (A : Set X) :
    coverSetStar 𝒰 A = ⋃ a ∈ A, coverPointStar 𝒰 a := by
  ext y
  simp only [mem_coverSetStar_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion,
    mem_coverPointStar_iff]
  exact ⟨fun ⟨U, hU, ⟨a, haA, haU⟩, hyU⟩ ↦ ⟨a, haA, U, hU, haU, hyU⟩,
    fun ⟨a, haA, U, hU, haU, hyU⟩ ↦ ⟨U, hU, ⟨a, haA, haU⟩, hyU⟩⟩

@[simp, grind =] theorem coverSetStar_empty_right (𝒰 : Set (Set X)) : coverSetStar 𝒰 ∅ = ∅ := by
  ext x; simp [mem_coverSetStar_iff]

@[simp, grind =] theorem coverSetStar_empty_left (A : Set X) :
    coverSetStar (∅ : Set (Set X)) A = ∅ := by ext x; simp [mem_coverSetStar_iff]

@[simp, grind =] theorem coverPointStar_empty (x : X) :
    coverPointStar (∅ : Set (Set X)) x = ∅ := by ext y; simp [mem_coverPointStar_iff]

/-- Set stars distribute over binary unions in the set argument. -/
theorem coverSetStar_union (𝒰 : Set (Set X)) (A B : Set X) :
    coverSetStar 𝒰 (A ∪ B) = coverSetStar 𝒰 A ∪ coverSetStar 𝒰 B := by
  ext x
  simp only [mem_coverSetStar_iff, Set.union_inter_distrib_right, Set.union_nonempty,
    Set.mem_union]
  constructor
  · rintro ⟨U, hU, hAU | hBU, hxU⟩
    · exact Or.inl ⟨U, hU, hAU, hxU⟩
    · exact Or.inr ⟨U, hU, hBU, hxU⟩
  · rintro (⟨U, hU, hAU, hxU⟩ | ⟨U, hU, hBU, hxU⟩)
    · exact ⟨U, hU, Or.inl hAU, hxU⟩
    · exact ⟨U, hU, Or.inr hBU, hxU⟩

/-- Monotonicity of `coverSetStar` in the cover argument under inclusion. -/
theorem coverSetStar_mono_left {𝒰₁ 𝒰₂ : Set (Set X)} (h : 𝒰₁ ⊆ 𝒰₂) (A : Set X) :
    coverSetStar 𝒰₁ A ⊆ coverSetStar 𝒰₂ A :=
  fun _ hx ↦
    let ⟨U, hU, hAU, hxU⟩ := mem_coverSetStar_iff.mp hx
    mem_coverSetStar_iff.mpr ⟨U, h hU, hAU, hxU⟩

/-- Monotonicity of `coverSetStar` in the subset argument. -/
theorem coverSetStar_mono_right (𝒰 : Set (Set X)) {A₁ A₂ : Set X} (h : A₁ ⊆ A₂) :
    coverSetStar 𝒰 A₁ ⊆ coverSetStar 𝒰 A₂ :=
  fun _ hx ↦
    let ⟨U, hU, hAU, hxU⟩ := mem_coverSetStar_iff.mp hx
    mem_coverSetStar_iff.mpr ⟨U, hU, hAU.mono (Set.inter_subset_inter_left U h), hxU⟩

/-- Joint monotonicity of `coverSetStar` in both arguments. -/
theorem coverSetStar_mono {𝒰₁ 𝒰₂ : Set (Set X)} {A₁ A₂ : Set X} (h𝒰 : 𝒰₁ ⊆ 𝒰₂)
    (hA : A₁ ⊆ A₂) : coverSetStar 𝒰₁ A₁ ⊆ coverSetStar 𝒰₂ A₂ :=
  (coverSetStar_mono_left h𝒰 A₁).trans (coverSetStar_mono_right 𝒰₂ hA)

/-- Monotonicity of `coverSetStar` along a set refinement. -/
theorem coverSetStar_mono_of_isRefinement {𝒱 𝒰 : Set (Set X)} (h : IsRefinement 𝒱 𝒰)
    (A : Set X) : coverSetStar 𝒱 A ⊆ coverSetStar 𝒰 A := by
  intro y hy
  obtain ⟨V, hV, hAV, hyV⟩ := mem_coverSetStar_iff.mp hy
  obtain ⟨U, hU, hVU⟩ := isRefinement_iff.mp h V hV
  exact mem_coverSetStar_iff.mpr ⟨U, hU, hAV.mono (Set.inter_subset_inter_right A hVU), hVU hyV⟩

/-- Monotonicity of `coverPointStar` under inclusion of cover families. -/
theorem coverPointStar_mono {𝒰₁ 𝒰₂ : Set (Set X)} (h : 𝒰₁ ⊆ 𝒰₂) (x : X) :
    coverPointStar 𝒰₁ x ⊆ coverPointStar 𝒰₂ x :=
  fun _ hy ↦
    let ⟨U, hU, hxU, hyU⟩ := mem_coverPointStar_iff.mp hy
    mem_coverPointStar_iff.mpr ⟨U, h hU, hxU, hyU⟩

/-- Monotonicity of `coverPointStar` along a set refinement. -/
theorem coverPointStar_mono_of_isRefinement {𝒱 𝒰 : Set (Set X)} (h : IsRefinement 𝒱 𝒰) (x : X) :
    coverPointStar 𝒱 x ⊆ coverPointStar 𝒰 x := by
  rw [coverPointStar_eq_coverSetStar_singleton, coverPointStar_eq_coverSetStar_singleton]
  exact coverSetStar_mono_of_isRefinement h {x}

/-- If $x \in A$, then $\mathrm{St}(x, \mathcal{U}) \subseteq \mathrm{St}(A, \mathcal{U})$. -/
theorem coverPointStar_subset_coverSetStar_of_mem {𝒰 : Set (Set X)} {A : Set X} {x : X}
    (hx : x ∈ A) : coverPointStar 𝒰 x ⊆ coverSetStar 𝒰 A := by
  rw [coverPointStar_eq_coverSetStar_singleton]
  exact coverSetStar_mono_right 𝒰 (Set.singleton_subset_iff.mpr hx)

/-- If $U \in \mathcal{U}$ and $x \in U$, then $U \subseteq \mathrm{St}(x, \mathcal{U})$. -/
theorem subset_coverPointStar_of_mem {𝒰 : Set (Set X)} {U : Set X} (hU : U ∈ 𝒰) {x : X}
    (hx : x ∈ U) : U ⊆ coverPointStar 𝒰 x :=
  fun _ hy ↦ mem_coverPointStar_iff.mpr ⟨U, hU, hx, hy⟩

/-- Every member $U \in \mathcal{U}$ is contained in its own star $\mathrm{St}(U, \mathcal{U})$. -/
theorem self_subset_coverSetStar_of_mem {𝒰 : Set (Set X)} {U : Set X} (hU : U ∈ 𝒰) :
    U ⊆ coverSetStar 𝒰 U :=
  fun x hx ↦ mem_coverSetStar_iff.mpr ⟨U, hU, ⟨x, hx, hx⟩, hx⟩

/-- For any unrestricted cover $\mathcal{U}$ of $X$, every point $x \in X$ belongs to
$\mathrm{St}(x, \mathcal{U})$. -/
theorem self_mem_coverPointStar_of_isUnrestrictedCover {𝒰 : Set (Set X)}
    (h𝒰 : IsUnrestrictedCover 𝒰) (x : X) : x ∈ coverPointStar 𝒰 x := by
  have hx : x ∈ ⋃₀ 𝒰 := (isUnrestrictedCover_iff.mp h𝒰).symm ▸ Set.mem_univ x
  obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hx
  exact mem_coverPointStar_iff.mpr ⟨U, hU, hxU, hxU⟩

/-- For any unrestricted cover $\mathcal{U}$ of $X$, every subset $A \subseteq X$ satisfies
$A \subseteq \mathrm{St}(A, \mathcal{U})$. -/
theorem subset_coverSetStar_of_isUnrestrictedCover {𝒰 : Set (Set X)}
    (h𝒰 : IsUnrestrictedCover 𝒰) (A : Set X) : A ⊆ coverSetStar 𝒰 A :=
  fun x hx ↦
    coverPointStar_subset_coverSetStar_of_mem hx
      (self_mem_coverPointStar_of_isUnrestrictedCover h𝒰 x)

/-- The **binary meet** $\mathcal{U}_1 \wedge \mathcal{U}_2 = \{U_1 \cap U_2 \mid U_1 \in
\mathcal{U}_1,\; U_2 \in \mathcal{U}_2\}$ of two subset families on $X$. -/
def coverMeet (𝒰₁ 𝒰₂ : Set (Set X)) : Set (Set X) :=
  {W : Set X | ∃ U₁ ∈ 𝒰₁, ∃ U₂ ∈ 𝒰₂, W = U₁ ∩ U₂}

theorem coverMeet_def (𝒰₁ 𝒰₂ : Set (Set X)) :
    coverMeet 𝒰₁ 𝒰₂ = {W : Set X | ∃ U₁ ∈ 𝒰₁, ∃ U₂ ∈ 𝒰₂, W = U₁ ∩ U₂} := by rfl

@[grind =] theorem mem_coverMeet_iff {𝒰₁ 𝒰₂ : Set (Set X)} {W : Set X} :
    W ∈ coverMeet 𝒰₁ 𝒰₂ ↔ ∃ U₁ ∈ 𝒰₁, ∃ U₂ ∈ 𝒰₂, W = U₁ ∩ U₂ := Iff.rfl

/-- Commutativity of `coverMeet`. -/
theorem coverMeet_comm (𝒰₁ 𝒰₂ : Set (Set X)) : coverMeet 𝒰₁ 𝒰₂ = coverMeet 𝒰₂ 𝒰₁ := by
  ext W; simp only [mem_coverMeet_iff]
  exact ⟨fun ⟨U₁, hU₁, U₂, hU₂, h⟩ ↦ ⟨U₂, hU₂, U₁, hU₁, h.trans (Set.inter_comm U₁ U₂)⟩,
    fun ⟨U₂, hU₂, U₁, hU₁, h⟩ ↦ ⟨U₁, hU₁, U₂, hU₂, h.trans (Set.inter_comm U₂ U₁)⟩⟩

/-- `coverMeet 𝒰₁ 𝒰₂` refines the left factor `𝒰₁`. -/
theorem isRefinement_coverMeet_left (𝒰₁ 𝒰₂ : Set (Set X)) :
    IsRefinement (coverMeet 𝒰₁ 𝒰₂) 𝒰₁ :=
  isRefinement_iff.mpr fun _ ⟨U₁, hU₁, _, _, h⟩ ↦ ⟨U₁, hU₁, h ▸ Set.inter_subset_left⟩

/-- `coverMeet 𝒰₁ 𝒰₂` refines the right factor `𝒰₂`. -/
theorem isRefinement_coverMeet_right (𝒰₁ 𝒰₂ : Set (Set X)) :
    IsRefinement (coverMeet 𝒰₁ 𝒰₂) 𝒰₂ :=
  isRefinement_iff.mpr fun _ ⟨_, _, U₂, hU₂, h⟩ ↦ ⟨U₂, hU₂, h ▸ Set.inter_subset_right⟩

/-- Universal property of `coverMeet`: $\mathcal{W}$ refines $\mathcal{U}_1 \wedge \mathcal{U}_2$
if and only if $\mathcal{W}$ refines both $\mathcal{U}_1$ and $\mathcal{U}_2$. -/
theorem isRefinement_coverMeet_iff {𝒲 𝒰₁ 𝒰₂ : Set (Set X)} :
    IsRefinement 𝒲 (coverMeet 𝒰₁ 𝒰₂) ↔ IsRefinement 𝒲 𝒰₁ ∧ IsRefinement 𝒲 𝒰₂ :=
  ⟨fun h ↦ ⟨h.trans (isRefinement_coverMeet_left 𝒰₁ 𝒰₂),
    h.trans (isRefinement_coverMeet_right 𝒰₁ 𝒰₂)⟩,
    fun ⟨h₁, h₂⟩ ↦ isRefinement_iff.mpr fun W hW ↦
      let ⟨U₁, hU₁, hWU₁⟩ := isRefinement_iff.mp h₁ W hW
      let ⟨U₂, hU₂, hWU₂⟩ := isRefinement_iff.mp h₂ W hW
      ⟨U₁ ∩ U₂, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, Set.subset_inter hWU₁ hWU₂⟩⟩

/-- The binary meet of two unrestricted covers of $X$ is an unrestricted cover of $X$. -/
theorem isUnrestrictedCover_coverMeet {𝒰₁ 𝒰₂ : Set (Set X)} (h₁ : IsUnrestrictedCover 𝒰₁)
    (h₂ : IsUnrestrictedCover 𝒰₂) : IsUnrestrictedCover (coverMeet 𝒰₁ 𝒰₂) := by
  refine isUnrestrictedCover_iff.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
  obtain ⟨U₁, hU₁, hx₁⟩ := Set.mem_sUnion.mp ((isUnrestrictedCover_iff.mp h₁).symm ▸ Set.mem_univ x)
  obtain ⟨U₂, hU₂, hx₂⟩ := Set.mem_sUnion.mp ((isUnrestrictedCover_iff.mp h₂).symm ▸ Set.mem_univ x)
  exact Set.mem_sUnion.mpr ⟨U₁ ∩ U₂, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, hx₁, hx₂⟩

/-- Point stars distribute over `coverMeet` as intersections. -/
theorem coverPointStar_coverMeet (𝒰₁ 𝒰₂ : Set (Set X)) (x : X) :
    coverPointStar (coverMeet 𝒰₁ 𝒰₂) x = coverPointStar 𝒰₁ x ∩ coverPointStar 𝒰₂ x := by
  ext y; simp only [mem_coverPointStar_iff, mem_coverMeet_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨_, ⟨U₁, hU₁, U₂, hU₂, h⟩, hx, hy⟩ ↦
      ⟨⟨U₁, hU₁, (h ▸ hx).1, (h ▸ hy).1⟩, ⟨U₂, hU₂, (h ▸ hx).2, (h ▸ hy).2⟩⟩,
    fun ⟨⟨U₁, hU₁, hx₁, hy₁⟩, ⟨U₂, hU₂, hx₂, hy₂⟩⟩ ↦
      ⟨U₁ ∩ U₂, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, ⟨hx₁, hx₂⟩, hy₁, hy₂⟩⟩

/-- The **preimage family** $f^{-1}(\mathcal{V}) = \{f^{-1}(V) \mid V \in \mathcal{V}\}$ of a
family $\mathcal{V} \subseteq \mathcal{P}(Y)$ along $f : X \to Y$. -/
def coverPreimage (f : X → Y) (𝒱 : Set (Set Y)) : Set (Set X) := (Set.preimage f) '' 𝒱

theorem coverPreimage_def (f : X → Y) (𝒱 : Set (Set Y)) :
    coverPreimage f 𝒱 = (Set.preimage f) '' 𝒱 := by rfl

@[grind =] theorem mem_coverPreimage_iff {f : X → Y} {𝒱 : Set (Set Y)} {U : Set X} :
    U ∈ coverPreimage f 𝒱 ↔ ∃ V ∈ 𝒱, f ⁻¹' V = U := Iff.rfl

@[simp, grind =] theorem coverPreimage_id (𝒰 : Set (Set X)) : coverPreimage id 𝒰 = 𝒰 := by
  ext U; simp [coverPreimage_def]

/-- Contravariant functoriality of `coverPreimage` under map composition. -/
theorem coverPreimage_comp (g : Y → Z) (f : X → Y) (𝒲 : Set (Set Z)) :
    coverPreimage (g ∘ f) 𝒲 = coverPreimage f (coverPreimage g 𝒲) := by
  ext U; simp [coverPreimage_def, Set.image_image, Set.preimage_comp]

/-- Pulling back an unrestricted cover of $Y$ along $f : X \to Y$ yields an unrestricted cover of
$X$. -/
theorem isUnrestrictedCover_coverPreimage (f : X → Y) {𝒱 : Set (Set Y)}
    (h𝒱 : IsUnrestrictedCover 𝒱) : IsUnrestrictedCover (coverPreimage f 𝒱) := by
  refine isUnrestrictedCover_iff.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
  have hfx : f x ∈ ⋃₀ 𝒱 := (isUnrestrictedCover_iff.mp h𝒱).symm ▸ Set.mem_univ (f x)
  obtain ⟨V, hV, hfxV⟩ := Set.mem_sUnion.mp hfx
  exact Set.mem_sUnion.mpr ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, hfxV⟩

/-- `coverPreimage f` preserves set refinements. -/
theorem isRefinement_coverPreimage (f : X → Y) {𝒱₂ 𝒱₁ : Set (Set Y)}
    (h : IsRefinement 𝒱₂ 𝒱₁) : IsRefinement (coverPreimage f 𝒱₂) (coverPreimage f 𝒱₁) := by
  refine isRefinement_iff.mpr ?_
  rintro _ ⟨V₂, hV₂, rfl⟩
  obtain ⟨V₁, hV₁, hsub⟩ := isRefinement_iff.mp h V₂ hV₂
  exact ⟨f ⁻¹' V₁, ⟨V₁, hV₁, rfl⟩, Set.preimage_mono hsub⟩

/-- Point stars of a preimage family lie inside preimages of point stars. -/
theorem coverPointStar_coverPreimage_subset (f : X → Y) (𝒱 : Set (Set Y)) (x : X) :
    coverPointStar (coverPreimage f 𝒱) x ⊆ f ⁻¹' coverPointStar 𝒱 (f x) := by
  intro z hz
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hzV⟩ := mem_coverPointStar_iff.mp hz
  exact mem_coverPointStar_iff.mpr ⟨V, hV, hxV, hzV⟩

end StarsAndMeets

/-! ### Barycentric and star refinements and Tukey's theorem -/

section Refinements

variable {X : Type u}

/-- A family $\mathcal{V}$ is a **barycentric refinement** of $\mathcal{U}$ if for every point
$x \in X$ there exists $U \in \mathcal{U}$ such that $\mathrm{St}(x, \mathcal{V}) \subseteq U$. -/
@[expose] def IsBarycentricRefinement (𝒱 𝒰 : Set (Set X)) : Prop :=
  ∀ x : X, ∃ U ∈ 𝒰, coverPointStar 𝒱 x ⊆ U

theorem isBarycentricRefinement_def (𝒱 𝒰 : Set (Set X)) :
    IsBarycentricRefinement 𝒱 𝒰 = (∀ x : X, ∃ U ∈ 𝒰, coverPointStar 𝒱 x ⊆ U) := rfl

@[grind =] theorem isBarycentricRefinement_iff {𝒱 𝒰 : Set (Set X)} :
    IsBarycentricRefinement 𝒱 𝒰 ↔ ∀ x : X, ∃ U ∈ 𝒰, coverPointStar 𝒱 x ⊆ U := Iff.rfl

/-- A family $\mathcal{V}$ is a **star refinement** of $\mathcal{U}$ if for every
$V \in \mathcal{V}$ there exists $U \in \mathcal{U}$ with $\mathrm{St}(V, \mathcal{V}) \subseteq
U$. -/
@[expose] def IsStarRefinement (𝒱 𝒰 : Set (Set X)) : Prop :=
  ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, coverSetStar 𝒱 V ⊆ U

theorem isStarRefinement_def (𝒱 𝒰 : Set (Set X)) :
    IsStarRefinement 𝒱 𝒰 = (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, coverSetStar 𝒱 V ⊆ U) := rfl

@[grind =] theorem isStarRefinement_iff {𝒱 𝒰 : Set (Set X)} :
    IsStarRefinement 𝒱 𝒰 ↔ ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, coverSetStar 𝒱 V ⊆ U := Iff.rfl

/-- Every star refinement is unconditionally a set refinement. -/
theorem IsStarRefinement.isRefinement {𝒱 𝒰 : Set (Set X)} (h : IsStarRefinement 𝒱 𝒰) :
    IsRefinement 𝒱 𝒰 :=
  isRefinement_iff.mpr fun V hV ↦
    let ⟨U, hU, hVU⟩ := h V hV
    ⟨U, hU, (self_subset_coverSetStar_of_mem hV).trans hVU⟩

/-- Every star refinement by an unrestricted cover of $X$ is a barycentric refinement. -/
theorem IsStarRefinement.isBarycentricRefinement {𝒱 𝒰 : Set (Set X)} (h : IsStarRefinement 𝒱 𝒰)
    (h𝒱 : IsUnrestrictedCover 𝒱) : IsBarycentricRefinement 𝒱 𝒰 := fun x ↦ by
  have hx : x ∈ ⋃₀ 𝒱 := (isUnrestrictedCover_iff.mp h𝒱).symm ▸ Set.mem_univ x
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp hx
  obtain ⟨U, hU, hVU⟩ := h V hV
  exact ⟨U, hU, (coverPointStar_subset_coverSetStar_of_mem hxV).trans hVU⟩

/-- Composing a set refinement on the left with a barycentric refinement yields a barycentric
refinement. -/
theorem IsRefinement.trans_isBarycentricRefinement {𝒲 𝒱 𝒰 : Set (Set X)}
    (h₁ : IsRefinement 𝒲 𝒱) (h₂ : IsBarycentricRefinement 𝒱 𝒰) :
    IsBarycentricRefinement 𝒲 𝒰 := fun x ↦
  let ⟨U, hU, hVU⟩ := h₂ x
  ⟨U, hU, (coverPointStar_mono_of_isRefinement h₁ x).trans hVU⟩

/-- Composing a barycentric refinement with a set refinement on the right yields a barycentric
refinement. -/
theorem IsBarycentricRefinement.trans_isRefinement {𝒲 𝒱 𝒰 : Set (Set X)}
    (h₁ : IsBarycentricRefinement 𝒲 𝒱) (h₂ : IsRefinement 𝒱 𝒰) :
    IsBarycentricRefinement 𝒲 𝒰 := fun x ↦
  let ⟨V, hV, hWV⟩ := h₁ x
  let ⟨U, hU, hVU⟩ := isRefinement_iff.mp h₂ V hV
  ⟨U, hU, hWV.trans hVU⟩

/-- Composing a star refinement with a set refinement on the right yields a star refinement. -/
theorem IsStarRefinement.trans_isRefinement {𝒲 𝒱 𝒰 : Set (Set X)}
    (h₁ : IsStarRefinement 𝒲 𝒱) (h₂ : IsRefinement 𝒱 𝒰) :
    IsStarRefinement 𝒲 𝒰 := fun W hW ↦
  let ⟨V, hV, hWV⟩ := h₁ W hW
  let ⟨U, hU, hVU⟩ := isRefinement_iff.mp h₂ V hV
  ⟨U, hU, hWV.trans hVU⟩

/-- If $\mathcal{V}$ barycentrically refines $\mathcal{U}$, then every nonempty $V \in \mathcal{V}$
is contained in some $U \in \mathcal{U}$. -/
theorem IsBarycentricRefinement.exists_subset_of_nonempty {𝒱 𝒰 : Set (Set X)}
    (h : IsBarycentricRefinement 𝒱 𝒰) {V : Set X} (hV : V ∈ 𝒱) (hVne : V.Nonempty) :
    ∃ U ∈ 𝒰, V ⊆ U := by
  obtain ⟨x, hx⟩ := hVne
  obtain ⟨U, hU, hVU⟩ := h x
  exact ⟨U, hU, (subset_coverPointStar_of_mem hV hx).trans hVU⟩

/-- A barycentric refinement into a nonempty family $\mathcal{U}$ is a set refinement. -/
theorem IsBarycentricRefinement.isRefinement_of_right_nonempty {𝒱 𝒰 : Set (Set X)}
    (h : IsBarycentricRefinement 𝒱 𝒰) (h𝒰 : 𝒰.Nonempty) : IsRefinement 𝒱 𝒰 :=
  isRefinement_iff.mpr fun V hV ↦ by
    rcases V.eq_empty_or_nonempty with rfl | hVne
    · obtain ⟨U, hU⟩ := h𝒰
      exact ⟨U, hU, Set.empty_subset U⟩
    · exact h.exists_subset_of_nonempty hV hVne

/-- A barycentric refinement whose members are all nonempty is a set refinement. -/
theorem IsBarycentricRefinement.isRefinement_of_forall_nonempty {𝒱 𝒰 : Set (Set X)}
    (h : IsBarycentricRefinement 𝒱 𝒰) (h𝒱 : ∀ V ∈ 𝒱, V.Nonempty) : IsRefinement 𝒱 𝒰 :=
  isRefinement_iff.mpr fun V hV ↦ h.exists_subset_of_nonempty hV (h𝒱 V hV)

/-- On a nonempty type $X$, every barycentric refinement is a set refinement. -/
theorem IsBarycentricRefinement.isRefinement_of_nonempty [Nonempty X] {𝒱 𝒰 : Set (Set X)}
    (h : IsBarycentricRefinement 𝒱 𝒰) : IsRefinement 𝒱 𝒰 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨U₀, hU₀, _⟩ := h x₀
  exact h.isRefinement_of_right_nonempty ⟨U₀, hU₀⟩

/-- If $\mathcal{W}$ barycentrically refines $\mathcal{V}$, then for every $x \in X$ and every
$y \in \mathrm{St}(x, \mathcal{W})$ we have $\mathrm{St}(y, \mathcal{W}) \subseteq \mathrm{St}(x,
\mathcal{V})$. -/
theorem IsBarycentricRefinement.coverPointStar_subset_coverPointStar {𝒲 𝒱 : Set (Set X)}
    (h : IsBarycentricRefinement 𝒲 𝒱) {x y : X} (hy : y ∈ coverPointStar 𝒲 x) :
    coverPointStar 𝒲 y ⊆ coverPointStar 𝒱 x := by
  intro z hz
  have hxW : x ∈ coverPointStar 𝒲 y := mem_coverPointStar_comm.mp hy
  obtain ⟨V, hV, hWV⟩ := h y
  exact mem_coverPointStar_iff.mpr ⟨V, hV, hWV hxW, hWV hz⟩

/-- Key inclusion in Tukey's lemma: if $\mathcal{W}$ barycentrically refines $\mathcal{V}$ and
$W \in \mathcal{W}$ contains $x_0$, then $\mathrm{St}(W, \mathcal{W}) \subseteq \mathrm{St}(x_0,
\mathcal{V})$. -/
theorem IsBarycentricRefinement.coverSetStar_subset_coverPointStar {𝒲 𝒱 : Set (Set X)}
    (h : IsBarycentricRefinement 𝒲 𝒱) {W : Set X} (hW : W ∈ 𝒲) {x₀ : X} (hx₀ : x₀ ∈ W) :
    coverSetStar 𝒲 W ⊆ coverPointStar 𝒱 x₀ := by
  intro y hy
  obtain ⟨W', hW', ⟨z, hzW, hzW'⟩, hyW'⟩ := mem_coverSetStar_iff.mp hy
  have hz_x₀ : z ∈ coverPointStar 𝒲 x₀ := mem_coverPointStar_iff.mpr ⟨W, hW, hx₀, hzW⟩
  have hy_z : y ∈ coverPointStar 𝒲 z := mem_coverPointStar_iff.mpr ⟨W', hW', hzW', hyW'⟩
  exact h.coverPointStar_subset_coverPointStar hz_x₀ hy_z

/-- **Tukey's double barycentric refinement theorem** (memberwise form): if $\mathcal{W}$
barycentrically refines $\mathcal{V}$ and $\mathcal{V}$ barycentrically refines $\mathcal{U}$, then
for every nonempty $W \in \mathcal{W}$ there exists $U \in \mathcal{U}$ such that
$\mathrm{St}(W, \mathcal{W}) \subseteq U$. -/
theorem IsBarycentricRefinement.exists_coverSetStar_subset_of_nonempty {𝒲 𝒱 𝒰 : Set (Set X)}
    (h₁ : IsBarycentricRefinement 𝒲 𝒱) (h₂ : IsBarycentricRefinement 𝒱 𝒰)
    {W : Set X} (hW : W ∈ 𝒲) (hWne : W.Nonempty) :
    ∃ U ∈ 𝒰, coverSetStar 𝒲 W ⊆ U := by
  obtain ⟨x₀, hx₀⟩ := hWne
  obtain ⟨U, hU, hVU⟩ := h₂ x₀
  exact ⟨U, hU, (h₁.coverSetStar_subset_coverPointStar hW hx₀).trans hVU⟩

/-- **Tukey's double barycentric refinement theorem** (for nonempty target $\mathcal{U}$): the
composite of two barycentric refinements into a nonempty family $\mathcal{U}$ is a star
refinement. -/
theorem IsBarycentricRefinement.isStarRefinement_of_right_nonempty {𝒲 𝒱 𝒰 : Set (Set X)}
    (h₁ : IsBarycentricRefinement 𝒲 𝒱) (h₂ : IsBarycentricRefinement 𝒱 𝒰)
    (h𝒰 : 𝒰.Nonempty) : IsStarRefinement 𝒲 𝒰 := fun W hW ↦ by
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · obtain ⟨U, hU⟩ := h𝒰
    exact ⟨U, hU, by simp⟩
  · exact h₁.exists_coverSetStar_subset_of_nonempty h₂ hW hWne

/-- **Tukey's double barycentric refinement theorem** (when every $W \in \mathcal{W}$ is nonempty):
if $\mathcal{W}$ barycentrically refines $\mathcal{V}$ and $\mathcal{V}$ barycentrically refines
$\mathcal{U}$, then $\mathcal{W}$ star-refines $\mathcal{U}$. -/
theorem IsBarycentricRefinement.isStarRefinement_of_forall_nonempty {𝒲 𝒱 𝒰 : Set (Set X)}
    (h₁ : IsBarycentricRefinement 𝒲 𝒱) (h₂ : IsBarycentricRefinement 𝒱 𝒰)
    (h𝒲 : ∀ W ∈ 𝒲, W.Nonempty) : IsStarRefinement 𝒲 𝒰 := fun W hW ↦
  h₁.exists_coverSetStar_subset_of_nonempty h₂ hW (h𝒲 W hW)

/-- **Tukey's double barycentric refinement theorem** (on nonempty types): on any nonempty type
$X$, if $\mathcal{W}$ barycentrically refines $\mathcal{V}$ and $\mathcal{V}$ barycentrically
refines $\mathcal{U}$, then $\mathcal{W}$ is a star refinement of $\mathcal{U}$. -/
theorem IsBarycentricRefinement.isStarRefinement_of_nonempty [Nonempty X] {𝒲 𝒱 𝒰 : Set (Set X)}
    (h₁ : IsBarycentricRefinement 𝒲 𝒱) (h₂ : IsBarycentricRefinement 𝒱 𝒰) :
    IsStarRefinement 𝒲 𝒰 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨U₀, hU₀, _⟩ := h₂ x₀
  exact h₁.isStarRefinement_of_right_nonempty h₂ ⟨U₀, hU₀⟩

end Refinements

/-! ### Strict separation of ordinary, barycentric, and star refinements -/

section SeparationWitnesses

/-- Strict separation of ordinary refinement and barycentric refinement on `Fin 3`: the cover
$\mathcal{U} = \{\{0, 1\}, \{1, 2\}\}$ of `Fin 3` refines itself, yet does not barycentrically
refine itself. -/
theorem exists_isRefinement_and_not_isBarycentricRefinement_fin3 :
    ∃ 𝒰 : Set (Set (Fin 3)), IsUnrestrictedCover 𝒰 ∧ IsRefinement 𝒰 𝒰 ∧
      ¬ IsBarycentricRefinement 𝒰 𝒰 := by
  let U₀₁ : Set (Fin 3) := {0, 1}
  let U₁₂ : Set (Fin 3) := {1, 2}
  refine ⟨{U₀₁, U₁₂}, ?_, IsRefinement.refl _, ?_⟩
  · refine isUnrestrictedCover_iff.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
    fin_cases x
    · exact Set.mem_sUnion.mpr ⟨U₀₁, Or.inl rfl, by simp [U₀₁]⟩
    · exact Set.mem_sUnion.mpr ⟨U₀₁, Or.inl rfl, by simp [U₀₁]⟩
    · exact Set.mem_sUnion.mpr ⟨U₁₂, Or.inr rfl, by simp [U₁₂]⟩
  · intro hbar
    obtain ⟨U, hU, hsub⟩ := hbar 1
    have h0 : (0 : Fin 3) ∈ coverPointStar {U₀₁, U₁₂} 1 :=
      mem_coverPointStar_iff.mpr ⟨U₀₁, Or.inl rfl, by simp [U₀₁], by simp [U₀₁]⟩
    have h2 : (2 : Fin 3) ∈ coverPointStar {U₀₁, U₁₂} 1 :=
      mem_coverPointStar_iff.mpr ⟨U₁₂, Or.inr rfl, by simp [U₁₂], by simp [U₁₂]⟩
    rcases hU with rfl | rfl
    · have h2' : (2 : Fin 3) ∈ U₀₁ := hsub h2
      simp [U₀₁] at h2'
    · have h0' : (0 : Fin 3) ∈ U₁₂ := hsub h0
      simp [U₁₂] at h0'

/-- Strict separation of barycentric refinement and star refinement on `Fin 4`: the path cover
$\mathcal{V} = \{\{0, 1\}, \{1, 2\}, \{2, 3\}\}$ barycentrically refines $\mathcal{U} =
\{\{0, 1, 2\}, \{1, 2, 3\}\}$, yet is not a star refinement of $\mathcal{U}$ (showing that a single
barycentric step in Tukey's theorem does not suffice). -/
theorem exists_isBarycentricRefinement_and_not_isStarRefinement_fin4 :
    ∃ 𝒱 𝒰 : Set (Set (Fin 4)), IsUnrestrictedCover 𝒱 ∧ IsUnrestrictedCover 𝒰 ∧
      IsBarycentricRefinement 𝒱 𝒰 ∧ ¬ IsStarRefinement 𝒱 𝒰 := by
  let V₀₁ : Set (Fin 4) := {0, 1}
  let V₁₂ : Set (Fin 4) := {1, 2}
  let V₂₃ : Set (Fin 4) := {2, 3}
  let U₀₁₂ : Set (Fin 4) := {0, 1, 2}
  let U₁₂₃ : Set (Fin 4) := {1, 2, 3}
  let 𝒱 : Set (Set (Fin 4)) := {V₀₁, V₁₂, V₂₃}
  let 𝒰 : Set (Set (Fin 4)) := {U₀₁₂, U₁₂₃}
  refine ⟨𝒱, 𝒰, ?_, ?_, ?_, ?_⟩
  · refine isUnrestrictedCover_iff.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
    fin_cases x
    · exact Set.mem_sUnion.mpr ⟨V₀₁, Or.inl rfl, by simp [V₀₁]⟩
    · exact Set.mem_sUnion.mpr ⟨V₀₁, Or.inl rfl, by simp [V₀₁]⟩
    · exact Set.mem_sUnion.mpr ⟨V₂₃, Or.inr (Or.inr rfl), by simp [V₂₃]⟩
    · exact Set.mem_sUnion.mpr ⟨V₂₃, Or.inr (Or.inr rfl), by simp [V₂₃]⟩
  · refine isUnrestrictedCover_iff.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
    fin_cases x
    · exact Set.mem_sUnion.mpr ⟨U₀₁₂, Or.inl rfl, by simp [U₀₁₂]⟩
    · exact Set.mem_sUnion.mpr ⟨U₀₁₂, Or.inl rfl, by simp [U₀₁₂]⟩
    · exact Set.mem_sUnion.mpr ⟨U₀₁₂, Or.inl rfl, by simp [U₀₁₂]⟩
    · exact Set.mem_sUnion.mpr ⟨U₁₂₃, Or.inr rfl, by simp [U₁₂₃]⟩
  · intro x
    fin_cases x
    · refine ⟨U₀₁₂, Or.inl rfl, fun y hy ↦ ?_⟩
      obtain ⟨V, rfl | rfl | rfl, hxV, hyV⟩ := mem_coverPointStar_iff.mp hy
      · simp only [V₀₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hyV
        rcases hyV with rfl | rfl <;> simp [U₀₁₂]
      · simp [V₁₂] at hxV
      · simp [V₂₃] at hxV
    · refine ⟨U₀₁₂, Or.inl rfl, fun y hy ↦ ?_⟩
      obtain ⟨V, rfl | rfl | rfl, hxV, hyV⟩ := mem_coverPointStar_iff.mp hy
      · simp only [V₀₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hyV
        rcases hyV with rfl | rfl <;> simp [U₀₁₂]
      · simp only [V₁₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hyV
        rcases hyV with rfl | rfl <;> simp [U₀₁₂]
      · simp [V₂₃] at hxV
    · refine ⟨U₁₂₃, Or.inr rfl, fun y hy ↦ ?_⟩
      obtain ⟨V, rfl | rfl | rfl, hxV, hyV⟩ := mem_coverPointStar_iff.mp hy
      · simp [V₀₁] at hxV
      · simp only [V₁₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hyV
        rcases hyV with rfl | rfl <;> simp [U₁₂₃]
      · simp only [V₂₃, Set.mem_insert_iff, Set.mem_singleton_iff] at hyV
        rcases hyV with rfl | rfl <;> simp [U₁₂₃]
    · refine ⟨U₁₂₃, Or.inr rfl, fun y hy ↦ ?_⟩
      obtain ⟨V, rfl | rfl | rfl, hxV, hyV⟩ := mem_coverPointStar_iff.mp hy
      · simp [V₀₁] at hxV
      · simp [V₁₂] at hxV
      · simp only [V₂₃, Set.mem_insert_iff, Set.mem_singleton_iff] at hyV
        rcases hyV with rfl | rfl <;> simp [U₁₂₃]
  · intro hstar
    have h0 : (0 : Fin 4) ∈ coverSetStar 𝒱 V₁₂ := mem_coverSetStar_iff.mpr
      ⟨V₀₁, Or.inl rfl, ⟨1, by simp [V₁₂, V₀₁]⟩, by simp [V₀₁]⟩
    have h3 : (3 : Fin 4) ∈ coverSetStar 𝒱 V₁₂ := mem_coverSetStar_iff.mpr
      ⟨V₂₃, Or.inr (Or.inr rfl), ⟨2, by simp [V₁₂, V₂₃]⟩, by simp [V₂₃]⟩
    obtain ⟨U, rfl | rfl, hsub⟩ := hstar V₁₂ (Or.inr (Or.inl rfl))
    · have h3' := hsub h3; simp [U₀₁₂] at h3'
    · have h0' := hsub h0; simp [U₁₂₃] at h0'

/-- Empty-carrier sharpness for Tukey's theorem: on `Empty`, $\mathcal{W} = \{\emptyset\}$ and
$\mathcal{V} = \mathcal{U} = \emptyset$ are unrestricted covers with $\mathcal{W}$ barycentrically
refining $\mathcal{V}$ and $\mathcal{V}$ barycentrically refining $\mathcal{U}$, yet $\mathcal{W}$
neither refines nor star-refines $\mathcal{U}$. -/
theorem exists_double_isBarycentricRefinement_not_isStarRefinement_empty :
    ∃ 𝒲 𝒱 𝒰 : Set (Set Empty), IsUnrestrictedCover 𝒲 ∧ IsUnrestrictedCover 𝒱 ∧
      IsUnrestrictedCover 𝒰 ∧ IsBarycentricRefinement 𝒲 𝒱 ∧ IsBarycentricRefinement 𝒱 𝒰 ∧
      ¬ IsRefinement 𝒲 𝒰 ∧ ¬ IsStarRefinement 𝒲 𝒰 := by
  refine ⟨{∅}, ∅, ∅, ?_, ?_, ?_, fun x ↦ x.elim, fun x ↦ x.elim, ?_, ?_⟩
  · exact isUnrestrictedCover_iff.mpr (Set.eq_univ_of_forall fun x ↦ x.elim)
  · exact isUnrestrictedCover_iff.mpr (Set.eq_univ_of_forall fun x ↦ x.elim)
  · exact isUnrestrictedCover_iff.mpr (Set.eq_univ_of_forall fun x ↦ x.elim)
  · intro href
    obtain ⟨U, hU, _⟩ := isRefinement_iff.mp href ∅ (Set.mem_singleton ∅)
    exact hU
  · intro hstar
    exact (isRefinement_iff.mp hstar.isRefinement ∅ (Set.mem_singleton ∅)).choose_spec.1

end SeparationWitnesses

end CoveringUniformity

/-! ### Covering uniformities, bases, induced topology, and uniform continuity -/

/-- A **covering uniformity** (Tukey--Isbell--Willard uniform cover structure) on a type $X$ is a
nonempty collection of unrestricted covers of $X$ closed under common refinement, barycentric
refinement, and upward refinement among covers. -/
@[ext]
structure CoveringUniformity (X : Type u) where
  /-- The family of uniform covers belonging to the covering uniformity. -/
  covers : Set (Set (Set X))
  /-- The family of uniform covers is nonempty. -/
  nonempty' : covers.Nonempty
  /-- Every uniform cover is an unrestricted cover of $X$. -/
  isCover' : ∀ ⦃𝒰⦄, 𝒰 ∈ covers → Topology.IsUnrestrictedCover 𝒰
  /-- Any two uniform covers admit a common uniform refinement. -/
  inter_refinement' :
    ∀ ⦃𝒰₁⦄, 𝒰₁ ∈ covers → ∀ ⦃𝒰₂⦄, 𝒰₂ ∈ covers →
      ∃ 𝒲 ∈ covers, Topology.IsRefinement 𝒲 𝒰₁ ∧ Topology.IsRefinement 𝒲 𝒰₂
  /-- Every uniform cover admits a uniform barycentric refinement. -/
  barycentric_refinement' :
    ∀ ⦃𝒰⦄, 𝒰 ∈ covers → ∃ 𝒱 ∈ covers, CoveringUniformity.IsBarycentricRefinement 𝒱 𝒰
  /-- Any cover of $X$ refined by a uniform cover is itself a uniform cover. -/
  upward_closed' :
    ∀ ⦃𝒰⦄, 𝒰 ∈ covers → ∀ ⦃𝒱⦄, Topology.IsUnrestrictedCover 𝒱 →
      Topology.IsRefinement 𝒰 𝒱 → 𝒱 ∈ covers

namespace CoveringUniformity

section BasicAPI

variable {X : Type u}

/-- `SetLike` instance identifying a covering uniformity with its set of uniform covers. -/
instance instSetLike : SetLike (CoveringUniformity X) (Set (Set X)) where
  coe := CoveringUniformity.covers
  coe_injective _ _ h := CoveringUniformity.ext h

/-- Partial order on `CoveringUniformity X` by inclusion of uniform cover families
($\mu_1 \le \mu_2 \iff \mu_1 \subseteq \mu_2$). -/
instance instPartialOrder : PartialOrder (CoveringUniformity X) :=
  .ofSetLike (CoveringUniformity X)

@[simp, grind =]
theorem mem_covers_iff {μ : CoveringUniformity X} {𝒰 : Set (Set X)} :
    𝒰 ∈ μ.covers ↔ 𝒰 ∈ μ := Iff.rfl

/-- Extensionality of covering uniformities in terms of uniform-cover membership. -/
theorem ext_mem {μ₁ μ₂ : CoveringUniformity X} (h : ∀ 𝒰, 𝒰 ∈ μ₁ ↔ 𝒰 ∈ μ₂) : μ₁ = μ₂ :=
  SetLike.ext h

/-- Every covering uniformity contains at least one uniform cover. -/
theorem nonempty (μ : CoveringUniformity X) : (μ : Set (Set (Set X))).Nonempty := μ.nonempty'

/-- Every member of a covering uniformity is an unrestricted cover of $X$. -/
theorem isUnrestrictedCover {μ : CoveringUniformity X} {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ∈ μ) :
    Topology.IsUnrestrictedCover 𝒰 := μ.isCover' h𝒰

/-- Any two uniform covers in $\mu$ admit a common refinement in $\mu$. -/
theorem exists_common_refinement {μ : CoveringUniformity X} {𝒰₁ 𝒰₂ : Set (Set X)}
    (h₁ : 𝒰₁ ∈ μ) (h₂ : 𝒰₂ ∈ μ) :
    ∃ 𝒲 ∈ μ, Topology.IsRefinement 𝒲 𝒰₁ ∧ Topology.IsRefinement 𝒲 𝒰₂ :=
  μ.inter_refinement' h₁ h₂

/-- Every uniform cover in $\mu$ admits a barycentric refinement in $\mu$. -/
theorem exists_isBarycentricRefinement {μ : CoveringUniformity X} {𝒰 : Set (Set X)}
    (h𝒰 : 𝒰 ∈ μ) : ∃ 𝒱 ∈ μ, CoveringUniformity.IsBarycentricRefinement 𝒱 𝒰 :=
  μ.barycentric_refinement' h𝒰

/-- Upward closure of $\mu$ among unrestricted covers of $X$. -/
theorem mem_of_isRefinement {μ : CoveringUniformity X} {𝒰 𝒱 : Set (Set X)} (h𝒰 : 𝒰 ∈ μ)
    (h𝒱 : Topology.IsUnrestrictedCover 𝒱) (href : Topology.IsRefinement 𝒰 𝒱) : 𝒱 ∈ μ :=
  μ.upward_closed' h𝒰 h𝒱 href

/-- The binary meet $\mathcal{U}_1 \wedge \mathcal{U}_2$ of two uniform covers in $\mu$ belongs to
$\mu$. -/
theorem coverMeet_mem {μ : CoveringUniformity X} {𝒰₁ 𝒰₂ : Set (Set X)} (h₁ : 𝒰₁ ∈ μ)
    (h₂ : 𝒰₂ ∈ μ) : CoveringUniformity.coverMeet 𝒰₁ 𝒰₂ ∈ μ := by
  obtain ⟨𝒲, h𝒲, h𝒲₁, h𝒲₂⟩ := μ.exists_common_refinement h₁ h₂
  exact μ.mem_of_isRefinement h𝒲
    (CoveringUniformity.isUnrestrictedCover_coverMeet (μ.isUnrestrictedCover h₁)
  (μ.isUnrestrictedCover h₂))
    (CoveringUniformity.isRefinement_coverMeet_iff.mpr ⟨h𝒲₁, h𝒲₂⟩)

/-- Every uniform cover in a covering uniformity $\mu$ admits a **star refinement** in $\mu$,
unconditionally for every type $X$ (both nonempty and empty). -/
theorem exists_isStarRefinement {μ : CoveringUniformity X} {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ∈ μ) :
    ∃ 𝒱 ∈ μ, CoveringUniformity.IsStarRefinement 𝒱 𝒰 := by
  rcases 𝒰.eq_empty_or_nonempty with rfl | h𝒰ne
  · exact ⟨∅, h𝒰, fun _ hV ↦ hV.elim⟩
  · obtain ⟨𝒲, h𝒲, h𝒲𝒰⟩ := μ.exists_isBarycentricRefinement h𝒰
    obtain ⟨𝒱, h𝒱, h𝒱𝒲⟩ := μ.exists_isBarycentricRefinement h𝒲
    exact ⟨𝒱, h𝒱, h𝒱𝒲.isStarRefinement_of_right_nonempty h𝒲𝒰 h𝒰ne⟩

end BasicAPI

/-! ### Bases and generation from a basis -/

section Bases

variable {X : Type u}

/-- A family $\beta \subseteq \mathcal{P}(\mathcal{P}(X))$ is a **basis** of a covering uniformity
$\mu$ (`μ.HasBasis β`) if $\beta \subseteq \mu$ and every uniform cover in $\mu$ is refined by some
member of $\beta$. -/
@[expose] def HasBasis (μ : CoveringUniformity X) (β : Set (Set (Set X))) : Prop :=
  β ⊆ μ.covers ∧ ∀ 𝒰 ∈ μ, ∃ ℬ ∈ β, Topology.IsRefinement ℬ 𝒰

theorem hasBasis_def (μ : CoveringUniformity X) (β : Set (Set (Set X))) :
    μ.HasBasis β = (β ⊆ μ.covers ∧ ∀ 𝒰 ∈ μ, ∃ ℬ ∈ β, Topology.IsRefinement ℬ 𝒰) := rfl

@[grind =] theorem hasBasis_iff {μ : CoveringUniformity X} {β : Set (Set (Set X))} :
    μ.HasBasis β ↔ β ⊆ μ.covers ∧ ∀ 𝒰 ∈ μ, ∃ ℬ ∈ β, Topology.IsRefinement ℬ 𝒰 := Iff.rfl

/-- Every covering uniformity admits its full family of uniform covers as a basis. -/
theorem hasBasis_covers (μ : CoveringUniformity X) : μ.HasBasis μ.covers :=
  ⟨Set.Subset.rfl, fun 𝒰 h𝒰 ↦ ⟨𝒰, h𝒰, Topology.IsRefinement.refl 𝒰⟩⟩

/-- Every element of a basis of $\mu$ belongs to $\mu$. -/
theorem HasBasis.mem_of_mem {μ : CoveringUniformity X} {β : Set (Set (Set X))}
    (h : μ.HasBasis β) {ℬ : Set (Set X)} (hℬ : ℬ ∈ β) : ℬ ∈ μ := h.1 hℬ

/-- Characterization of uniform covers in terms of a basis $\beta$ of $\mu$. -/
theorem HasBasis.mem_iff {μ : CoveringUniformity X} {β : Set (Set (Set X))} (h : μ.HasBasis β)
    {𝒰 : Set (Set X)} :
    𝒰 ∈ μ ↔ Topology.IsUnrestrictedCover 𝒰 ∧ ∃ ℬ ∈ β, Topology.IsRefinement ℬ 𝒰 :=
  ⟨fun h𝒰 ↦ ⟨μ.isUnrestrictedCover h𝒰, h.2 𝒰 h𝒰⟩,
    fun ⟨hcov, _, hℬ, href⟩ ↦ μ.mem_of_isRefinement (h.1 hℬ) hcov href⟩

/-- Two covering uniformities sharing a common basis are equal. -/
theorem HasBasis.eq_of_same_basis {μ₁ μ₂ : CoveringUniformity X} {β : Set (Set (Set X))}
    (h₁ : μ₁.HasBasis β) (h₂ : μ₂.HasBasis β) : μ₁ = μ₂ :=
  ext_mem fun _ ↦ h₁.mem_iff.trans h₂.mem_iff.symm

/-- Axioms for a family $\beta \subseteq \mathcal{P}(\mathcal{P}(X))$ to be a
**covering-uniformity basis**: $\beta$ is a nonempty collection of unrestricted covers of $X$
admitting common refinements and barycentric refinements within $\beta$. -/
@[expose] def IsBasis (β : Set (Set (Set X))) : Prop :=
  β.Nonempty ∧ (∀ ⦃ℬ⦄, ℬ ∈ β → Topology.IsUnrestrictedCover ℬ) ∧
    (∀ ⦃ℬ₁⦄, ℬ₁ ∈ β → ∀ ⦃ℬ₂⦄, ℬ₂ ∈ β →
      ∃ ℬ₃ ∈ β, Topology.IsRefinement ℬ₃ ℬ₁ ∧ Topology.IsRefinement ℬ₃ ℬ₂) ∧
    ∀ ⦃ℬ⦄, ℬ ∈ β → ∃ ℬ' ∈ β, CoveringUniformity.IsBarycentricRefinement ℬ' ℬ

theorem isBasis_def (β : Set (Set (Set X))) :
    IsBasis β = (β.Nonempty ∧ (∀ ⦃ℬ⦄, ℬ ∈ β → Topology.IsUnrestrictedCover ℬ) ∧
      (∀ ⦃ℬ₁⦄, ℬ₁ ∈ β → ∀ ⦃ℬ₂⦄, ℬ₂ ∈ β →
        ∃ ℬ₃ ∈ β, Topology.IsRefinement ℬ₃ ℬ₁ ∧ Topology.IsRefinement ℬ₃ ℬ₂) ∧
      ∀ ⦃ℬ⦄, ℬ ∈ β → ∃ ℬ' ∈ β, CoveringUniformity.IsBarycentricRefinement ℬ' ℬ) := rfl

@[grind =] theorem isBasis_iff {β : Set (Set (Set X))} :
    IsBasis β ↔ β.Nonempty ∧ (∀ ⦃ℬ⦄, ℬ ∈ β → Topology.IsUnrestrictedCover ℬ) ∧
      (∀ ⦃ℬ₁⦄, ℬ₁ ∈ β → ∀ ⦃ℬ₂⦄, ℬ₂ ∈ β →
        ∃ ℬ₃ ∈ β, Topology.IsRefinement ℬ₃ ℬ₁ ∧ Topology.IsRefinement ℬ₃ ℬ₂) ∧
      ∀ ⦃ℬ⦄, ℬ ∈ β → ∃ ℬ' ∈ β, CoveringUniformity.IsBarycentricRefinement ℬ' ℬ := Iff.rfl

/-- Every basis of an existing covering uniformity satisfies `IsBasis`. -/
theorem HasBasis.isBasis {μ : CoveringUniformity X} {β : Set (Set (Set X))}
    (h : μ.HasBasis β) : IsBasis β := by
  refine ⟨?_, fun _ hℬ ↦ μ.isUnrestrictedCover (h.1 hℬ), ?_, ?_⟩
  · obtain ⟨𝒰₀, h𝒰₀⟩ := μ.nonempty
    obtain ⟨ℬ₀, hℬ₀, _⟩ := h.2 𝒰₀ h𝒰₀
    exact ⟨ℬ₀, hℬ₀⟩
  · intro ℬ₁ hℬ₁ ℬ₂ hℬ₂
    obtain ⟨𝒲, h𝒲, h𝒲₁, h𝒲₂⟩ := μ.exists_common_refinement (h.1 hℬ₁) (h.1 hℬ₂)
    obtain ⟨ℬ₃, hℬ₃, hℬ₃𝒲⟩ := h.2 𝒲 h𝒲
    exact ⟨ℬ₃, hℬ₃, hℬ₃𝒲.trans h𝒲₁, hℬ₃𝒲.trans h𝒲₂⟩
  · intro ℬ hℬ
    obtain ⟨𝒱, h𝒱, h𝒱ℬ⟩ := μ.exists_isBarycentricRefinement (h.1 hℬ)
    obtain ⟨ℬ', hℬ', hℬ'𝒱⟩ := h.2 𝒱 h𝒱
    exact ⟨ℬ', hℬ', IsRefinement.trans_isBarycentricRefinement hℬ'𝒱 h𝒱ℬ⟩

/-- The covering uniformity generated by a covering-uniformity basis $\beta$, consisting of all
unrestricted covers of $X$ refined by some member of $\beta$. -/
def ofBasis (β : Set (Set (Set X))) (hβ : IsBasis β) : CoveringUniformity X where
  covers := {𝒰 : Set (Set X) |
    Topology.IsUnrestrictedCover 𝒰 ∧ ∃ ℬ ∈ β, Topology.IsRefinement ℬ 𝒰}
  nonempty' :=
    let ⟨ℬ₀, hℬ₀⟩ := hβ.1
    ⟨ℬ₀, hβ.2.1 hℬ₀, ℬ₀, hℬ₀, Topology.IsRefinement.refl ℬ₀⟩
  isCover' _ h𝒰 := h𝒰.1
  inter_refinement' := by
    rintro 𝒰₁ ⟨_, ℬ₁, hℬ₁, h₁⟩ 𝒰₂ ⟨_, ℬ₂, hℬ₂, h₂⟩
    obtain ⟨ℬ₃, hℬ₃, h₃₁, h₃₂⟩ := hβ.2.2.1 hℬ₁ hℬ₂
    exact ⟨ℬ₃, ⟨hβ.2.1 hℬ₃, ℬ₃, hℬ₃, Topology.IsRefinement.refl ℬ₃⟩, h₃₁.trans h₁, h₃₂.trans h₂⟩
  barycentric_refinement' := by
    rintro 𝒰 ⟨_, ℬ, hℬ, hℬ𝒰⟩
    obtain ⟨ℬ', hℬ', hℬ'ℬ⟩ := hβ.2.2.2 hℬ
    exact ⟨ℬ', ⟨hβ.2.1 hℬ', ℬ', hℬ', Topology.IsRefinement.refl ℬ'⟩, hℬ'ℬ.trans_isRefinement hℬ𝒰⟩
  upward_closed' := by
    rintro 𝒰 ⟨_, ℬ, hℬ, hℬ𝒰⟩ 𝒱 h𝒱 h𝒰𝒱
    exact ⟨h𝒱, ℬ, hℬ, hℬ𝒰.trans h𝒰𝒱⟩

theorem ofBasis_covers (β : Set (Set (Set X))) (hβ : IsBasis β) :
    (ofBasis β hβ).covers =
      {𝒰 : Set (Set X) | Topology.IsUnrestrictedCover 𝒰 ∧ ∃ ℬ ∈ β, Topology.IsRefinement ℬ 𝒰} := by
  rfl

@[grind =] theorem mem_ofBasis_iff {β : Set (Set (Set X))} {hβ : IsBasis β}
    {𝒰 : Set (Set X)} :
    𝒰 ∈ ofBasis β hβ ↔
      Topology.IsUnrestrictedCover 𝒰 ∧ ∃ ℬ ∈ β, Topology.IsRefinement ℬ 𝒰 := Iff.rfl

/-- `ofBasis β hβ` admits `β` as a basis. -/
theorem hasBasis_ofBasis (β : Set (Set (Set X))) (hβ : IsBasis β) : (ofBasis β hβ).HasBasis β :=
  ⟨fun ℬ hℬ ↦ ⟨hβ.2.1 hℬ, ℬ, hℬ, Topology.IsRefinement.refl ℬ⟩, fun _ h𝒰 ↦ h𝒰.2⟩

/-- Any covering uniformity $\mu$ with basis $\beta$ equals `ofBasis β hβ`. -/
theorem HasBasis.eq_ofBasis {μ : CoveringUniformity X} {β : Set (Set (Set X))}
    (h : μ.HasBasis β) (hβ : IsBasis β := h.isBasis) : μ = ofBasis β hβ :=
  h.eq_of_same_basis (hasBasis_ofBasis β hβ)

end Bases

/-! ### Discrete and indiscrete covering uniformities, induced topology, and uniform continuity -/

section ExtremalAndTopology

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The singleton cover $\{\{x\} \mid x \in X\}$ of a type $X$. -/
def singletonCover (X : Type u) : Set (Set X) := {U : Set X | ∃ x : X, U = {x}}

theorem singletonCover_def (X : Type u) :
    singletonCover X = {U : Set X | ∃ x : X, U = {x}} := by rfl

@[grind =] theorem mem_singletonCover_iff {U : Set X} :
    U ∈ singletonCover X ↔ ∃ x : X, U = {x} := Iff.rfl

/-- `singletonCover X` is an unrestricted cover of $X$. -/
theorem isUnrestrictedCover_singletonCover (X : Type u) :
    Topology.IsUnrestrictedCover (singletonCover X) :=
  Topology.isUnrestrictedCover_iff.mpr <|
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, Set.mem_singleton x⟩

@[simp, grind =] theorem coverPointStar_singletonCover (x : X) :
    CoveringUniformity.coverPointStar (singletonCover X) x = {x} := by
  ext y; simp only [CoveringUniformity.mem_coverPointStar_iff, mem_singletonCover_iff,
  Set.mem_singleton_iff]
  exact ⟨fun ⟨_, ⟨_, rfl⟩, rfl, hy⟩ ↦ hy, fun h ↦ ⟨{x}, ⟨x, rfl⟩, rfl, h⟩⟩

/-- `{singletonCover X}` satisfies `IsBasis`. -/
theorem isBasis_singleton_singletonCover (X : Type u) : IsBasis {singletonCover X} :=
  ⟨Set.singleton_nonempty _,
    fun _ h ↦ h ▸ isUnrestrictedCover_singletonCover X,
    fun _ h₁ _ h₂ ↦ ⟨singletonCover X, rfl, h₁ ▸ Topology.IsRefinement.refl _,
      h₂ ▸ Topology.IsRefinement.refl _⟩,
    fun _ h ↦ ⟨singletonCover X, rfl, fun x ↦ ⟨{x}, h ▸ ⟨x, rfl⟩, by simp⟩⟩⟩

/-- The **discrete covering uniformity** on $X$, generated by the singleton cover
$\{\{x\} \mid x \in X\}$. -/
def discrete (X : Type u) : CoveringUniformity X :=
  ofBasis {singletonCover X} (isBasis_singleton_singletonCover X)

theorem discrete_def (X : Type u) :
    discrete X = ofBasis {singletonCover X} (isBasis_singleton_singletonCover X) := by rfl

/-- `discrete X` has `{singletonCover X}` as a basis. -/
theorem hasBasis_discrete (X : Type u) : (discrete X).HasBasis {singletonCover X} :=
  hasBasis_ofBasis _ _

/-- A family $\mathcal{U}$ belongs to `discrete X` if and only if $\mathcal{U}$ is an unrestricted
cover of $X$. -/
@[simp, grind =] theorem mem_discrete_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ discrete X ↔ Topology.IsUnrestrictedCover 𝒰 := by
  rw [discrete_def, mem_ofBasis_iff]
  refine ⟨fun h ↦ h.1, fun hcov ↦ ⟨hcov, singletonCover X, rfl, Topology.isRefinement_iff.mpr ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp ((Topology.isUnrestrictedCover_iff.mp hcov).symm ▸
    Set.mem_univ x)
  exact ⟨U, hU, Set.singleton_subset_iff.mpr hxU⟩

/-- Every covering uniformity on $X$ is contained in `discrete X`. -/
theorem subset_discrete (μ : CoveringUniformity X) : μ ≤ discrete X :=
  fun _ h𝒰 ↦ mem_discrete_iff.mpr (μ.isUnrestrictedCover h𝒰)

/-- `{{Set.univ}}` satisfies `IsBasis`. -/
theorem isBasis_singleton_univ (X : Type u) : IsBasis {{(Set.univ : Set X)}} := by
  have hcov : Topology.IsUnrestrictedCover {(Set.univ : Set X)} :=
    Topology.isUnrestrictedCover_iff.mpr (by simp)
  exact ⟨Set.singleton_nonempty _,
    fun _ h ↦ h ▸ hcov,
    fun _ h₁ _ h₂ ↦ ⟨{Set.univ}, rfl, h₁ ▸ Topology.IsRefinement.refl _,
      h₂ ▸ Topology.IsRefinement.refl _⟩,
    fun _ h ↦ ⟨{Set.univ}, rfl, fun _ ↦ ⟨Set.univ, h ▸ Set.mem_singleton _, Set.subset_univ _⟩⟩⟩

/-- The **indiscrete covering uniformity** on $X$, generated by the trivial cover
$\{\mathrm{univ}\}$. -/
def indiscrete (X : Type u) : CoveringUniformity X :=
  ofBasis {{(Set.univ : Set X)}} (isBasis_singleton_univ X)

theorem indiscrete_def (X : Type u) :
    indiscrete X = ofBasis {{(Set.univ : Set X)}} (isBasis_singleton_univ X) := by rfl

/-- `indiscrete X` has `{{Set.univ}}` as a basis. -/
theorem hasBasis_indiscrete (X : Type u) : (indiscrete X).HasBasis {{(Set.univ : Set X)}} :=
  hasBasis_ofBasis _ _

/-- A family $\mathcal{U}$ belongs to `indiscrete X` if and only if `Set.univ ∈ 𝒰`. -/
@[simp, grind =] theorem mem_indiscrete_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ indiscrete X ↔ Set.univ ∈ 𝒰 := by
  rw [indiscrete_def, mem_ofBasis_iff]
  refine ⟨?_, fun huniv ↦ ⟨Topology.isUnrestrictedCover_iff.mpr
    (Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_sUnion.mpr ⟨Set.univ, huniv, trivial⟩),
    {Set.univ}, rfl, Topology.isRefinement_iff.mpr fun _ h ↦ ⟨Set.univ, huniv, h ▸ le_rfl⟩⟩⟩
  rintro ⟨_, _, rfl, href⟩
  obtain ⟨U, hU, hsub⟩ := Topology.isRefinement_iff.mp href Set.univ (Set.mem_singleton _)
  rwa [Set.univ_subset_iff.mp hsub] at hU

/-- `indiscrete X` is contained in every covering uniformity on $X$. -/
theorem indiscrete_subset (μ : CoveringUniformity X) : indiscrete X ≤ μ := fun _ h𝒰 ↦ by
  have huniv : Set.univ ∈ _ := mem_indiscrete_iff.mp h𝒰
  obtain ⟨𝒲, h𝒲⟩ := μ.nonempty
  exact μ.mem_of_isRefinement h𝒲
    (Topology.isUnrestrictedCover_iff.mpr
      (Set.eq_univ_iff_forall.mpr fun _ ↦ Set.mem_sUnion.mpr ⟨Set.univ, huniv, trivial⟩))
    (Topology.isRefinement_iff.mpr fun W _ ↦ ⟨Set.univ, huniv, Set.subset_univ W⟩)

/-- The **induced topology** $\tau(\mu)$ of a covering uniformity $\mu$ on $X$: a subset $G
\subseteq X$ is open if and only if for every $x \in G$ there exists $\mathcal{U} \in \mu$ with
$\mathrm{St}(x, \mathcal{U}) \subseteq G$. -/
@[expose, instance_reducible]
def toTopologicalSpace (μ : CoveringUniformity X) : TopologicalSpace X where
  IsOpen G := ∀ x ∈ G, ∃ 𝒰 ∈ μ, CoveringUniformity.coverPointStar 𝒰 x ⊆ G
  isOpen_univ x _ :=
    let ⟨𝒰, h𝒰⟩ := μ.nonempty
    ⟨𝒰, h𝒰, Set.subset_univ _⟩
  isOpen_inter G₁ G₂ h₁ h₂ x hx := by
    obtain ⟨𝒰₁, h𝒰₁, hsub₁⟩ := h₁ x hx.1
    obtain ⟨𝒰₂, h𝒰₂, hsub₂⟩ := h₂ x hx.2
    obtain ⟨𝒲, h𝒲, h𝒲₁, h𝒲₂⟩ := μ.exists_common_refinement h𝒰₁ h𝒰₂
    exact ⟨𝒲, h𝒲, Set.subset_inter
      ((CoveringUniformity.coverPointStar_mono_of_isRefinement h𝒲₁ x).trans hsub₁)
      ((CoveringUniformity.coverPointStar_mono_of_isRefinement h𝒲₂ x).trans hsub₂)⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨G, hG, hxG⟩ := Set.mem_sUnion.mp hx
    obtain ⟨𝒰, h𝒰, hsub⟩ := hS G hG x hxG
    exact ⟨𝒰, h𝒰, hsub.trans (Set.subset_sUnion_of_mem hG)⟩

/-- Characterization of open sets in `μ.toTopologicalSpace`. -/
theorem isOpen_toTopologicalSpace_iff {μ : CoveringUniformity X} {G : Set X} :
    @IsOpen X μ.toTopologicalSpace G ↔ ∀ x ∈ G, ∃ 𝒰 ∈ μ, CoveringUniformity.coverPointStar 𝒰 x ⊆ G
  :=
  Iff.rfl

/-- Every point star $\mathrm{St}(x, \mathcal{U})$ ($\mathcal{U} \in \mu$) is a neighborhood of $x$
in `μ.toTopologicalSpace`. -/
theorem coverPointStar_mem_nhds_toTopologicalSpace {μ : CoveringUniformity X} {𝒰 : Set (Set X)}
    (h𝒰 : 𝒰 ∈ μ) (x : X) :
    CoveringUniformity.coverPointStar 𝒰 x ∈ @nhds X μ.toTopologicalSpace x := by
  let t : TopologicalSpace X := μ.toTopologicalSpace
  let G : Set X := {y : X | ∃ 𝒲 ∈ μ, CoveringUniformity.coverPointStar 𝒲 y ⊆
  CoveringUniformity.coverPointStar 𝒰 x}
  refine (@mem_nhds_iff X t x _).mpr ⟨G, ?_, ?_, ⟨𝒰, h𝒰, Set.Subset.rfl⟩⟩
  · intro y ⟨𝒲, h𝒲, hy𝒲⟩
    exact hy𝒲 (CoveringUniformity.self_mem_coverPointStar_of_isUnrestrictedCover
  (μ.isUnrestrictedCover h𝒲) y)
  · refine isOpen_toTopologicalSpace_iff.mpr fun y ⟨𝒲, h𝒲, hy𝒲⟩ ↦ ?_
    obtain ⟨𝒯, h𝒯, h𝒯𝒲⟩ := μ.exists_isBarycentricRefinement h𝒲
    exact ⟨𝒯, h𝒯, fun z hz ↦ ⟨𝒯, h𝒯, (h𝒯𝒲.coverPointStar_subset_coverPointStar hz).trans hy𝒲⟩⟩

/-- At each point $x \in X$, the point stars $\{\mathrm{St}(x, \mathcal{U}) \mid \mathcal{U} \in
\mu\}$ form a neighborhood basis of $x$ in `μ.toTopologicalSpace`. -/
theorem hasBasis_nhds_toTopologicalSpace (μ : CoveringUniformity X) (x : X) :
    (@nhds X μ.toTopologicalSpace x).HasBasis (· ∈ μ) (fun 𝒰 ↦ CoveringUniformity.coverPointStar 𝒰
  x) := by
  let t : TopologicalSpace X := μ.toTopologicalSpace
  refine Filter.hasBasis_iff.mpr fun N ↦ ⟨fun hN ↦ ?_, fun ⟨𝒰, h𝒰, hsub⟩ ↦ ?_⟩
  · obtain ⟨G, hGN, hGopen, hxG⟩ := (@mem_nhds_iff X t x N).mp hN
    obtain ⟨𝒰, h𝒰, hsub⟩ := isOpen_toTopologicalSpace_iff.mp hGopen x hxG
    exact ⟨𝒰, h𝒰, hsub.trans hGN⟩
  · exact Filter.mem_of_superset (coverPointStar_mem_nhds_toTopologicalSpace h𝒰 x) hsub

/-- The induced topology of `discrete X` is the discrete topology `⊥`. -/
@[simp]
theorem toTopologicalSpace_discrete (X : Type u) :
    (discrete X).toTopologicalSpace = ⊥ := by
  refine TopologicalSpace.ext_iff.mpr fun G ↦ ⟨fun _ ↦ trivial, fun _ x hx ↦ ?_⟩
  exact ⟨singletonCover X, mem_discrete_iff.mpr (isUnrestrictedCover_singletonCover X), by
    simpa using hx⟩

/-- The induced topology of `indiscrete X` is the indiscrete topology `⊤`. -/
@[simp]
theorem toTopologicalSpace_indiscrete (X : Type u) :
    (indiscrete X).toTopologicalSpace = ⊤ := by
  refine TopologicalSpace.ext_iff.mpr fun G ↦ ?_
  rw [isOpen_toTopologicalSpace_iff, TopologicalSpace.isOpen_top_iff]
  constructor
  · intro hG
    rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl rfl
    · obtain ⟨𝒰, h𝒰, hsub⟩ := hG x₀ hx₀
      have huniv : Set.univ ∈ 𝒰 := mem_indiscrete_iff.mp h𝒰
      refine Or.inr (Set.eq_univ_iff_forall.mpr fun y ↦ hsub ?_)
      exact CoveringUniformity.mem_coverPointStar_iff.mpr ⟨Set.univ, huniv, trivial, trivial⟩
  · rintro (rfl | rfl)
    · intro x hx
      exact hx.elim
    · intro _ _
      exact ⟨{Set.univ}, mem_indiscrete_iff.mpr (Set.mem_singleton _), Set.subset_univ _⟩

/-- A map $f : X \to Y$ is **covering uniformly continuous** from $(X, \mu_X)$ to $(Y, \mu_Y)$ if
the preimage cover $f^{-1}(\mathcal{V})$ belongs to $\mu_X$ for every $\mathcal{V} \in \mu_Y$. -/
@[expose] def IsUniformContinuous (μX : CoveringUniformity X) (μY : CoveringUniformity Y)
    (f : X → Y) : Prop :=
  ∀ ⦃𝒱 : Set (Set Y)⦄, 𝒱 ∈ μY → CoveringUniformity.coverPreimage f 𝒱 ∈ μX

theorem isUniformContinuous_def (μX : CoveringUniformity X) (μY : CoveringUniformity Y)
    (f : X → Y) :
    IsUniformContinuous μX μY f =
      (∀ ⦃𝒱 : Set (Set Y)⦄, 𝒱 ∈ μY → CoveringUniformity.coverPreimage f 𝒱 ∈ μX) := rfl

@[grind =]
theorem isUniformContinuous_iff {μX : CoveringUniformity X} {μY : CoveringUniformity Y}
    {f : X → Y} :
    IsUniformContinuous μX μY f ↔
      ∀ ⦃𝒱 : Set (Set Y)⦄, 𝒱 ∈ μY → CoveringUniformity.coverPreimage f 𝒱 ∈ μX := Iff.rfl

/-- The identity map is covering uniformly continuous. -/
theorem isUniformContinuous_id (μ : CoveringUniformity X) :
    IsUniformContinuous μ μ id := fun _ h𝒱 ↦ by simpa using h𝒱

/-- Composition of covering uniformly continuous maps is covering uniformly continuous. -/
theorem IsUniformContinuous.comp {μX : CoveringUniformity X} {μY : CoveringUniformity Y}
    {μZ : CoveringUniformity Z} {g : Y → Z} {f : X → Y}
    (hg : IsUniformContinuous μY μZ g) (hf : IsUniformContinuous μX μY f) :
    IsUniformContinuous μX μZ (g ∘ f) := fun 𝒲 h𝒲 ↦ by
  rw [CoveringUniformity.coverPreimage_comp]
  exact hf (hg h𝒲)

/-- Every map out of `discrete X` is covering uniformly continuous. -/
theorem isUniformContinuous_discrete (μY : CoveringUniformity Y) (f : X → Y) :
    IsUniformContinuous (discrete X) μY f := fun _ h𝒱 ↦
  mem_discrete_iff.mpr (CoveringUniformity.isUnrestrictedCover_coverPreimage f
  (μY.isUnrestrictedCover h𝒱))

/-- Every map into `indiscrete Y` is covering uniformly continuous. -/
theorem isUniformContinuous_indiscrete (μX : CoveringUniformity X) (f : X → Y) :
    IsUniformContinuous μX (indiscrete Y) f := fun _ h𝒱 ↦
  indiscrete_subset μX <|
    mem_indiscrete_iff.mpr ⟨Set.univ, mem_indiscrete_iff.mp h𝒱, Set.preimage_univ⟩

/-- Every covering uniformly continuous map is continuous with respect to the induced topologies. -/
theorem IsUniformContinuous.continuous {μX : CoveringUniformity X} {μY : CoveringUniformity Y}
    {f : X → Y} (hf : IsUniformContinuous μX μY f) :
    @Continuous X Y μX.toTopologicalSpace μY.toTopologicalSpace f := by
  let _ : TopologicalSpace X := μX.toTopologicalSpace
  let _ : TopologicalSpace Y := μY.toTopologicalSpace
  refine continuous_def.mpr fun G hG ↦ isOpen_toTopologicalSpace_iff.mpr fun x hx ↦ ?_
  obtain ⟨𝒱, h𝒱, hsub⟩ := isOpen_toTopologicalSpace_iff.mp hG (f x) hx
  exact ⟨CoveringUniformity.coverPreimage f 𝒱, hf h𝒱,
    (CoveringUniformity.coverPointStar_coverPreimage_subset f 𝒱 x).trans (Set.preimage_mono hsub)⟩

end ExtremalAndTopology

/-! ### Cover relations, associated entourage uniformity, and countable-basis metrizability -/

section CoverRelations

open scoped SetRel

variable {X : Type u}

/-- The **cover relation** $R_{\mathcal{U}} = \{(x, y) \in X \times X \mid \exists U \in
\mathcal{U},\; x \in U \wedge y \in U\}$ associated to a family $\mathcal{U} \subseteq
\mathcal{P}(X)$. -/
@[expose] def coverRel (𝒰 : Set (Set X)) : SetRel X X :=
  {p : X × X | ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U}

theorem coverRel_def (𝒰 : Set (Set X)) :
    coverRel 𝒰 = {p : X × X | ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U} := by rfl

theorem mem_coverRel_iff {𝒰 : Set (Set X)} {p : X × X} :
    p ∈ coverRel 𝒰 ↔ ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U := Iff.rfl

/-- Every cover relation `coverRel 𝒰` is symmetric. -/
instance isSymm_coverRel (𝒰 : Set (Set X)) : (coverRel 𝒰).IsSymm where
  symm _ _ h := by
    obtain ⟨U, hU, h₁, h₂⟩ := mem_coverRel_iff.mp h
    exact mem_coverRel_iff.mpr ⟨U, hU, h₂, h₁⟩

/-- The converse `(coverRel 𝒰).inv` of any cover relation coincides with `coverRel 𝒰`. -/
theorem coverRel_inv (𝒰 : Set (Set X)) : (coverRel 𝒰).inv = coverRel 𝒰 := by
  ext ⟨x, y⟩
  simp [mem_coverRel_iff, and_comm]

/-- For an unrestricted cover $\mathcal{U}$ of $X$, `coverRel 𝒰` is reflexive. -/
theorem isRefl_coverRel_of_isUnrestrictedCover {𝒰 : Set (Set X)}
    (h𝒰 : Topology.IsUnrestrictedCover 𝒰) : (coverRel 𝒰).IsRefl where
  refl x := by
    have hx : x ∈ ⋃₀ 𝒰 := (Topology.isUnrestrictedCover_iff.mp h𝒰).symm ▸ Set.mem_univ x
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hx
    exact mem_coverRel_iff.mpr ⟨U, hU, hxU, hxU⟩

/-- Monotonicity of `coverRel` along a set refinement. -/
theorem coverRel_mono_of_isRefinement {𝒱 𝒰 : Set (Set X)} (h : Topology.IsRefinement 𝒱 𝒰) :
    coverRel 𝒱 ⊆ coverRel 𝒰 := by
  rintro ⟨x, y⟩ ⟨V, hV, hxV, hyV⟩
  obtain ⟨U, hU, hVU⟩ := Topology.isRefinement_iff.mp h V hV
  exact ⟨U, hU, hVU hxV, hVU hyV⟩

/-- If $\mathcal{V}$ is a barycentric refinement of $\mathcal{U}$, then $R_{\mathcal{V}} \circ
R_{\mathcal{V}} \subseteq R_{\mathcal{U}}$. -/
theorem coverRel_comp_subset_of_isBarycentricRefinement {𝒱 𝒰 : Set (Set X)}
    (h : CoveringUniformity.IsBarycentricRefinement 𝒱 𝒰) :
    coverRel 𝒱 ○ coverRel 𝒱 ⊆ coverRel 𝒰 := by
  rintro ⟨x, z⟩ ⟨y, ⟨V₁, hV₁, hxV₁, hyV₁⟩, ⟨V₂, hV₂, hyV₂, hzV₂⟩⟩
  obtain ⟨U, hU, hsub⟩ := h y
  exact ⟨U, hU,
    hsub (CoveringUniformity.mem_coverPointStar_iff.mpr ⟨V₁, hV₁, hyV₁, hxV₁⟩),
    hsub (CoveringUniformity.mem_coverPointStar_iff.mpr ⟨V₂, hV₂, hyV₂, hzV₂⟩)⟩

end CoverRelations

section EntourageUniformityAndMetrizability

open scoped Uniformity SetRel

variable {X : Type u}

/-- The filter basis `{coverRel 𝒰 | 𝒰 ∈ μ}` on $X \times X$ associated to a covering uniformity
$\mu$. -/
@[expose] def coverRelFilterBasis (μ : CoveringUniformity X) : FilterBasis (X × X) where
  sets := coverRel '' μ.covers
  nonempty :=
    let ⟨𝒰₀, h𝒰₀⟩ := μ.nonempty
    ⟨coverRel 𝒰₀, 𝒰₀, h𝒰₀, rfl⟩
  inter_sets := by
    rintro _ _ ⟨𝒰₁, h₁, rfl⟩ ⟨𝒰₂, h₂, rfl⟩
    obtain ⟨𝒲, h𝒲, h𝒲₁, h𝒲₂⟩ := μ.exists_common_refinement h₁ h₂
    exact ⟨coverRel 𝒲, ⟨𝒲, h𝒲, rfl⟩,
      Set.subset_inter (coverRel_mono_of_isRefinement h𝒲₁) (coverRel_mono_of_isRefinement h𝒲₂)⟩

/-- `UniformSpace.Core` constructed from `{coverRel 𝒰 | 𝒰 ∈ μ}`. -/
@[expose] def toUniformSpaceCore (μ : CoveringUniformity X) : _root_.UniformSpace.Core X :=
  _root_.UniformSpace.Core.mkOfBasis (coverRelFilterBasis μ)
    (by
      rintro _ ⟨𝒰, h𝒰, rfl⟩ x
      exact (isRefl_coverRel_of_isUnrestrictedCover (μ.isUnrestrictedCover h𝒰)).refl x)
    (by
      rintro _ ⟨𝒰, h𝒰, rfl⟩
      exact ⟨coverRel 𝒰, ⟨𝒰, h𝒰, rfl⟩, (coverRel_inv 𝒰).symm.subset⟩)
    (by
      rintro _ ⟨𝒰, h𝒰, rfl⟩
      obtain ⟨𝒱, h𝒱, h𝒱𝒰⟩ := μ.exists_isBarycentricRefinement h𝒰
      exact ⟨coverRel 𝒱, ⟨𝒱, h𝒱, rfl⟩, coverRel_comp_subset_of_isBarycentricRefinement h𝒱𝒰⟩)

/-- Agreement of `μ.toTopologicalSpace` with `(toUniformSpaceCore μ).toTopologicalSpace`. -/
theorem toTopologicalSpace_eq_core_toTopologicalSpace (μ : CoveringUniformity X) :
    μ.toTopologicalSpace = (toUniformSpaceCore μ).toTopologicalSpace := by
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  rw [(toUniformSpaceCore μ).nhds_toTopologicalSpace]
  have hB : (toUniformSpaceCore μ).uniformity.HasBasis (· ∈ μ) coverRel := by
    refine Filter.hasBasis_iff.mpr fun S ↦ ?_
    rw [toUniformSpaceCore, _root_.UniformSpace.Core.mkOfBasis, FilterBasis.mem_filter_iff]
    change (∃ s ∈ coverRel '' μ.covers, s ⊆ S) ↔ ∃ 𝒰 ∈ μ, coverRel 𝒰 ⊆ S
    simp
  refine (hasBasis_nhds_toTopologicalSpace μ x).eq_of_same_basis ?_
  have hcomap := hB.comap (Prod.mk x)
  convert hcomap using 1
  ext 𝒰 y
  simp [mem_coverRel_iff, mem_coverPointStar_iff]

/-- The **entourage uniformity associated to a covering uniformity** $\mu$ on $X$, generated by
the cover-relation basis `{coverRel 𝒰 | 𝒰 ∈ μ}` and carrying `μ.toTopologicalSpace` definitionally
as its underlying topology. -/
@[expose, instance_reducible]
def toEntourageUniformSpace (μ : CoveringUniformity X) : UniformSpace X :=
  _root_.UniformSpace.ofCoreEq (toUniformSpaceCore μ) μ.toTopologicalSpace
    (toTopologicalSpace_eq_core_toTopologicalSpace μ)

/-- The topology induced by `μ.toEntourageUniformSpace` coincides definitionally with
`μ.toTopologicalSpace`. -/
@[simp]
theorem toEntourageUniformSpace_toTopologicalSpace (μ : CoveringUniformity X) :
    (μ.toEntourageUniformSpace).toTopologicalSpace = μ.toTopologicalSpace := rfl

/-- `(𝓤[μ.toEntourageUniformSpace])` has basis `{coverRel 𝒰 | 𝒰 ∈ μ}`. -/
theorem hasBasis_uniformity_toEntourageUniformSpace (μ : CoveringUniformity X) :
    (𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ μ) coverRel := by
  refine Filter.hasBasis_iff.mpr fun S ↦ ?_
  change S ∈ (coverRelFilterBasis μ).filter ↔ ∃ 𝒰 ∈ μ, coverRel 𝒰 ⊆ S
  rw [FilterBasis.mem_filter_iff]
  change (∃ s ∈ coverRel '' μ.covers, s ⊆ S) ↔ ∃ 𝒰 ∈ μ, coverRel 𝒰 ⊆ S
  simp

/-- Membership characterization for entourages in `𝓤[μ.toEntourageUniformSpace]`. -/
theorem mem_uniformity_toEntourageUniformSpace_iff {μ : CoveringUniformity X}
    {S : SetRel X X} :
    S ∈ 𝓤[μ.toEntourageUniformSpace] ↔ ∃ 𝒰 ∈ μ, coverRel 𝒰 ⊆ S :=
  (hasBasis_uniformity_toEntourageUniformSpace μ).mem_iff

/-- **Basis independence for `toEntourageUniformSpace` (indexed form)**: for any basis `β` of `μ`,
`(𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ β) coverRel`. -/
theorem HasBasis.hasBasis_uniformity_toEntourageUniformSpace {μ : CoveringUniformity X}
    {β : Set (Set (Set X))} (hβ : μ.HasBasis β) :
    (𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ β) coverRel := by
  refine Filter.hasBasis_iff.mpr fun S ↦ ?_
  rw [mem_uniformity_toEntourageUniformSpace_iff]
  constructor
  · rintro ⟨𝒰, h𝒰, hsub⟩
    obtain ⟨ℬ, hℬ, href⟩ := hβ.2 𝒰 h𝒰
    exact ⟨ℬ, hℬ, (coverRel_mono_of_isRefinement href).trans hsub⟩
  · rintro ⟨ℬ, hℬ, hsub⟩
    exact ⟨ℬ, hβ.1 hℬ, hsub⟩

/-- **Basis independence for `toEntourageUniformSpace` (image-set form)**: for any basis `β` of
`μ`, `(𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ coverRel '' β) id`. -/
theorem HasBasis.hasBasis_uniformity_toEntourageUniformSpace_image {μ : CoveringUniformity X}
    {β : Set (Set (Set X))} (hβ : μ.HasBasis β) :
    (𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ coverRel '' β) id := by
  refine Filter.hasBasis_iff.mpr fun S ↦ ?_
  rw [(hβ.hasBasis_uniformity_toEntourageUniformSpace).mem_iff]
  simp

/-- If a covering uniformity $\mu$ admits a countable basis of covers, then its associated
entourage filter `𝓤[μ.toEntourageUniformSpace]` is countably generated. -/
theorem isCountablyGenerated_uniformity_toEntourageUniformSpace_of_countable_basis
    (μ : CoveringUniformity X) (hcount : ∃ β : Set (Set (Set X)), β.Countable ∧ μ.HasBasis β) :
    (𝓤[μ.toEntourageUniformSpace]).IsCountablyGenerated := by
  rcases hcount with ⟨β, hβ_count, hβ⟩
  have hbas := hβ.hasBasis_uniformity_toEntourageUniformSpace_image
  refine ⟨coverRel '' β, hβ_count.image coverRel, le_antisymm ?_ ?_⟩
  · refine Filter.le_generate_iff.mpr ?_
    rintro _ ⟨ℬ, hℬ, rfl⟩
    exact mem_uniformity_toEntourageUniformSpace_iff.mpr ⟨ℬ, hβ.mem_of_mem hℬ, Set.Subset.rfl⟩
  · intro S hS
    obtain ⟨_, ⟨ℬ, hℬ, rfl⟩, hsub⟩ := hbas.mem_iff.mp hS
    exact Filter.mem_of_superset (Filter.mem_generate_of_mem ⟨ℬ, hℬ, rfl⟩) hsub

/-- Characterization of the $T_0$ separation axiom for `μ.toTopologicalSpace` via point stars:
$(X, \tau(\mu))$ is $T_0$ if and only if distinct points are separated by some point star of a
uniform cover in $\mu$. -/
theorem t0Space_toTopologicalSpace_iff (μ : CoveringUniformity X) :
    @T0Space X μ.toTopologicalSpace ↔
      ∀ x y : X, x ≠ y → ∃ 𝒰 ∈ μ, x ∉ coverPointStar 𝒰 y := by
  let _ : TopologicalSpace X := μ.toTopologicalSpace
  rw [t0Space_iff_inseparable]
  constructor
  · intro ht0 x y hxy
    have hninsep : ¬ Inseparable x y := fun h ↦ hxy (ht0 _ _ h)
    rw [inseparable_iff_forall_isOpen] at hninsep
    push Not at hninsep
    obtain ⟨G, hGopen, ⟨hxG, hyG⟩ | ⟨hxG, hyG⟩⟩ := hninsep
    · obtain ⟨𝒰, h𝒰, hsub⟩ := isOpen_toTopologicalSpace_iff.mp hGopen x hxG
      exact ⟨𝒰, h𝒰, fun hxstar ↦ hyG (hsub (mem_coverPointStar_comm.mp hxstar))⟩
    · obtain ⟨𝒰, h𝒰, hsub⟩ := isOpen_toTopologicalSpace_iff.mp hGopen y hyG
      exact ⟨𝒰, h𝒰, fun hxstar ↦ hxG (hsub hxstar)⟩
  · intro hsep x y hxy
    by_contra hne
    obtain ⟨𝒰, h𝒰, hx⟩ := hsep x y hne
    have hnhds : coverPointStar 𝒰 y ∈ nhds y := coverPointStar_mem_nhds_toTopologicalSpace h𝒰 y
    rw [← hxy.nhds_eq] at hnhds
    exact hx (mem_of_mem_nhds hnhds)

/-- Every covering uniformity admitting a countable basis of covers induces a pseudometrizable
topology on $X$. -/
theorem pseudoMetrizableSpace_of_countable_basis (μ : CoveringUniformity X)
    (hcount : ∃ β : Set (Set (Set X)), β.Countable ∧ μ.HasBasis β) :
    @TopologicalSpace.PseudoMetrizableSpace X μ.toTopologicalSpace := by
  let _ : _root_.UniformSpace X := μ.toEntourageUniformSpace
  have : (𝓤 X).IsCountablyGenerated :=
    μ.isCountablyGenerated_uniformity_toEntourageUniformSpace_of_countable_basis hcount
  exact _root_.UniformSpace.pseudoMetrizableSpace

/-- Every covering uniformity admitting a countable basis of covers and separating points by point
stars induces a metrizable topology on $X$. -/
theorem metrizableSpace_of_countable_basis (μ : CoveringUniformity X)
    (hcount : ∃ β : Set (Set (Set X)), β.Countable ∧ μ.HasBasis β)
    (ht0 : ∀ x y : X, x ≠ y → ∃ 𝒰 ∈ μ, x ∉ coverPointStar 𝒰 y) :
    @TopologicalSpace.MetrizableSpace X μ.toTopologicalSpace := by
  let _ : TopologicalSpace X := μ.toTopologicalSpace
  have : TopologicalSpace.PseudoMetrizableSpace X :=
    μ.pseudoMetrizableSpace_of_countable_basis hcount
  have : T0Space X := μ.t0Space_toTopologicalSpace_iff.mpr ht0
  exact TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace

/-- Every covering uniformity admitting a countable basis of covers whose induced topology is $T_0$
induces a metrizable topology on $X$. -/
theorem metrizableSpace_of_countable_basis_of_t0 (μ : CoveringUniformity X)
    (hcount : ∃ β : Set (Set (Set X)), β.Countable ∧ μ.HasBasis β)
    (ht0 : @T0Space X μ.toTopologicalSpace) :
    @TopologicalSpace.MetrizableSpace X μ.toTopologicalSpace :=
  μ.metrizableSpace_of_countable_basis hcount (μ.t0Space_toTopologicalSpace_iff.mp ht0)

end EntourageUniformityAndMetrizability

end CoveringUniformity

end PaperLib

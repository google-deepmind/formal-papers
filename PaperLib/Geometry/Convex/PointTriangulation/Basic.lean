module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict

import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Point-Set Triangulations, Supporting Hyperplanes, and Simplex-Cone Intersections

Foundational geometric infrastructure for finite point-set triangulations in real vector and normed
spaces: embedded simplices and their extreme-point vertex recovery, relative-interior face
partitions of simplices and simplicial complexes, point-set triangulations
`PaperLib.Geometry.SimplicialComplex.IsPointTriangulation`, affine hyperplanes and open/closed
halfspaces, supporting-hyperplane restriction of point-set triangulations, relative-interior
intersection of codimension-one hyperplane simplex cones over a common open halfspace, and concrete
planar benchmark and sharpness witnesses in `EuclideanSpace ℝ (Fin 2)`. All results are proved
under standard Lean axioms.

## Main definitions

- **Embedded simplices and faces** (`namespace PaperLib.Geometry`):
  - `PaperLib.Geometry.IsEmbeddedSimplex`, `PaperLib.Geometry.IsSimplexFace`
- **Point-set triangulations** (`namespace PaperLib.Geometry.SimplicialComplex`):
  - `PaperLib.Geometry.SimplicialComplex.IsPointTriangulation`
- **Affine hyperplanes and halfspaces** (`namespace PaperLib.Geometry`):
  - `PaperLib.Geometry.IsAffineHyperplane`, `PaperLib.Geometry.IsClosedHalfspaceOf`,
    `PaperLib.Geometry.IsOpenHalfspaceOf`
- **Planar benchmark objects** (`namespace PaperLib.Geometry`):
  - `PaperLib.Geometry.planarPt`, `PaperLib.Geometry.unitSquareVertices`,
    `PaperLib.Geometry.unitSquareTriangulation`, `PaperLib.Geometry.planarXAxis`,
    `PaperLib.Geometry.planarUpperClosedHalfspace`,
    `PaperLib.Geometry.planarUpperOpenHalfspace`,
    `PaperLib.Geometry.planarLowerOpenHalfspace`, `PaperLib.Geometry.unitXSegment`

## Main results

- **Embedded simplices and face partitions**:
  - `PaperLib.Geometry.extremePoints_convexHull_of_affineIndependent`,
    `PaperLib.Geometry.IsEmbeddedSimplex.finite_extremePoints`,
    `PaperLib.Geometry.IsEmbeddedSimplex.affineIndependent_extremePoints`,
    `PaperLib.Geometry.IsEmbeddedSimplex.convexHull_extremePoints`,
    `PaperLib.Geometry.IsEmbeddedSimplex.ncard_extremePoints_le_finrank_succ`
  - `PaperLib.Geometry.IsEmbeddedSimplex.isEmbeddedSimplex_of_isSimplexFace`,
    `PaperLib.Geometry.IsEmbeddedSimplex.eq_biUnion_intrinsicInterior_faces`,
    `PaperLib.Geometry.IsEmbeddedSimplex.disjoint_intrinsicInterior_faces`
- **Finite simplicial complexes and point-set triangulations**:
  - `PaperLib.Geometry.SimplicialComplex.finite_faces_of_finite_vertices`,
    `PaperLib.Geometry.SimplicialComplex.finite_vertices_of_finite_faces`,
    `PaperLib.Geometry.SimplicialComplex.isClosed_space`,
    `PaperLib.Geometry.SimplicialComplex.space_eq_biUnion_intrinsicInterior`,
    `PaperLib.Geometry.SimplicialComplex.vertices_restrict`,
    `PaperLib.Geometry.SimplicialComplex.restrict_vertices_inter`,
    `PaperLib.Geometry.SimplicialComplex.restrict_inter_eq_restrict`,
    `PaperLib.Geometry.SimplicialComplex.isPointTriangulation_iff_of_finite`,
    `PaperLib.Geometry.SimplicialComplex.isPointTriangulation_bot`
- **Hyperplanes, halfspaces, supporting-hyperplane restriction, and simplex cones**:
  - `PaperLib.Geometry.isAffineHyperplane_iff_exists_affineSubspace_isCoatom`,
    `PaperLib.Geometry.isClosedHalfspaceOf_setOf_eq_iff`,
    `PaperLib.Geometry.isOpenHalfspaceOf_setOf_eq_iff`,
    `PaperLib.Geometry.exists_isOpenHalfspaceOf_setOf_eq_iff_mul_pos`,
    `PaperLib.Geometry.exists_isOpenHalfspaceOf_iff_disjoint_segment`
  - `PaperLib.Geometry.SimplicialComplex.IsPointTriangulation.restrict_inter_hyperplane`,
    `PaperLib.Geometry.SimplicialComplex.IsPointTriangulation.restrict_hyperplane`
  - `PaperLib.Geometry.nonempty_inter_intrinsicInterior_convexHull_insert_finset`,
    `PaperLib.Geometry.nonempty_inter_intrinsicInterior_convexHull_insert`
- **Concrete planar benchmark witnesses**:
  - `PaperLib.Geometry.isPointTriangulation_unitSquareTriangulation`,
    `PaperLib.Geometry.isPointTriangulation_restrict_unitSquareTriangulation_planarXAxis`,
    `PaperLib.Geometry.nonempty_inter_intrinsicInterior_planar_same_halfspace`,
    `PaperLib.Geometry.not_exists_isOpenHalfspaceOf_planarXAxis_opposite`,
    `PaperLib.Geometry.disjoint_intrinsicInterior_planar_opposite_halfspaces`

## References

- G. M. Ziegler, *Lectures on Polytopes*, Springer (1995), DOI `10.1007/978-1-4613-8431-1`.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer (2002), ISBN `978-0-387-95373-1`,
  DOI `10.1007/978-1-4613-0039-7`.
- H. Edelsbrunner, *Algorithms in Combinatorial Geometry*, Springer (1987),
  DOI `10.1007/978-3-642-61568-9`.
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and
  Applications*, Springer (2008), DOI `10.1007/978-3-540-77974-2`.
* Alexander Polyanskii, *KKM meets colorful Carathéodory*, arXiv:2610.22829 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.Geometry

open _root_.Geometry (SimplicialComplex)

/-! ### Embedded simplices, extreme vertices, and face partitions -/

section EmbeddedSimplexModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `σ` of a real vector space `E` is an **embedded simplex** (possibly empty) if it is
the convex hull of an affinely independent finite set of points. -/
@[expose]
def IsEmbeddedSimplex (σ : Set E) : Prop :=
  ∃ s : Finset E, AffineIndependent ℝ ((↑) : s → E) ∧ σ = convexHull ℝ (s : Set E)

theorem isEmbeddedSimplex_def (σ : Set E) :
    IsEmbeddedSimplex σ =
      (∃ s : Finset E, AffineIndependent ℝ ((↑) : s → E) ∧ σ = convexHull ℝ (s : Set E)) :=
  rfl

@[grind =]
theorem isEmbeddedSimplex_iff {σ : Set E} :
    IsEmbeddedSimplex σ ↔
      ∃ s : Finset E, AffineIndependent ℝ ((↑) : s → E) ∧ σ = convexHull ℝ (s : Set E) :=
  Iff.rfl

/-- The empty set is an embedded `(-1)`-simplex. -/
@[simp]
theorem isEmbeddedSimplex_empty : IsEmbeddedSimplex (∅ : Set E) :=
  ⟨∅, affineIndependent_of_subsingleton ℝ _, by simp⟩

/-- Every singleton `{x}` is an embedded `0`-simplex. -/
@[simp]
theorem isEmbeddedSimplex_singleton (x : E) : IsEmbeddedSimplex ({x} : Set E) :=
  ⟨{x}, affineIndependent_of_subsingleton ℝ _, by simp⟩

/-- Every embedded simplex is convex over `ℝ`. -/
theorem IsEmbeddedSimplex.convex {σ : Set E} (hσ : IsEmbeddedSimplex σ) : Convex ℝ σ := by
  obtain ⟨s, -, rfl⟩ := hσ
  exact convex_convexHull ℝ _

private lemma affineIndependent_finset_of_subset {s : Finset E} {U : Set E}
    (hU : AffineIndependent ℝ ((↑) : U → E)) (hs : (s : Set E) ⊆ U) :
    AffineIndependent ℝ ((↑) : s → E) :=
  hU.comp_embedding ⟨fun x : s ↦ (⟨x.val, hs x.property⟩ : U),
    fun _ _ h ↦ Subtype.ext (congrArg (fun u : U ↦ (u : E)) h)⟩

/-- **Extreme-point vertex recovery**: the extreme points of the convex hull of an affinely
independent finite set `s` are precisely the elements of `s`. -/
theorem extremePoints_convexHull_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    (convexHull ℝ (s : Set E)).extremePoints ℝ = (s : Set E) := by
  refine Subset.antisymm extremePoints_convexHull_subset fun x hx ↦ ?_
  have h := hs.isExtreme_convexHull ({⟨x, hx⟩} : Set s)
  simpa [Subtype.range_coe_subtype] using h

private lemma convexHull_inter_convexHull_subset_of_affineIndependent {U A B : Set E}
    (hU : AffineIndependent ℝ ((↑) : U → E)) (hAU : A ⊆ U) (hBU : B ⊆ U) :
    convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
  have hB_img : ((↑) : U → E) '' {u : U | (u : E) ∈ B} = B := by
    ext x
    exact ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hBU hx⟩, hx, rfl⟩⟩
  have hB_ext : IsExtreme ℝ (convexHull ℝ U) (convexHull ℝ B) := by
    simpa [Subtype.range_coe_subtype, hB_img] using
      hU.isExtreme_convexHull {u : U | (u : E) ∈ B}
  refine (hB_ext.convexHull_inter_subset (convexHull_mono hAU)).trans (convexHull_mono ?_)
  rintro x ⟨hxA, hxB⟩
  have hxU_ext : IsExtreme ℝ (convexHull ℝ U) {x} := by
    simpa [Subtype.range_coe_subtype] using hU.isExtreme_convexHull ({⟨x, hAU hxA⟩} : Set U)
  have hxB_ext : IsExtreme ℝ (convexHull ℝ B) {x} :=
    hxU_ext.mono (convexHull_mono hBU) (singleton_subset_iff.2 hxB)
  exact ⟨hxA, extremePoints_convexHull_subset (isExtreme_singleton.1 hxB_ext)⟩

/-- Every embedded simplex has finitely many extreme points. -/
theorem IsEmbeddedSimplex.finite_extremePoints {σ : Set E} (hσ : IsEmbeddedSimplex σ) :
    (σ.extremePoints ℝ).Finite := by
  obtain ⟨s, hs, rfl⟩ := hσ
  rw [extremePoints_convexHull_of_affineIndependent hs]
  exact s.finite_toSet

/-- The extreme points of an embedded simplex are affinely independent. -/
theorem IsEmbeddedSimplex.affineIndependent_extremePoints {σ : Set E} (hσ : IsEmbeddedSimplex σ) :
    AffineIndependent ℝ ((↑) : σ.extremePoints ℝ → E) := by
  obtain ⟨s, hs, rfl⟩ := hσ
  rw [extremePoints_convexHull_of_affineIndependent hs]
  exact hs

/-- An embedded simplex equals the convex hull of its extreme points. -/
theorem IsEmbeddedSimplex.convexHull_extremePoints {σ : Set E} (hσ : IsEmbeddedSimplex σ) :
    convexHull ℝ (σ.extremePoints ℝ) = σ := by
  obtain ⟨s, hs, rfl⟩ := hσ
  rw [extremePoints_convexHull_of_affineIndependent hs]

/-- In a finite-dimensional real vector space `E`, an embedded simplex has at most
`Module.finrank ℝ E + 1` extreme points. -/
theorem IsEmbeddedSimplex.ncard_extremePoints_le_finrank_succ [FiniteDimensional ℝ E] {σ : Set E}
    (hσ : IsEmbeddedSimplex σ) :
    (σ.extremePoints ℝ).ncard ≤ Module.finrank ℝ E + 1 := by
  obtain ⟨s, hs, rfl⟩ := hσ
  rw [extremePoints_convexHull_of_affineIndependent hs, Set.ncard_coe_finset, ← Fintype.card_coe]
  exact hs.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

/-- `τ` is a **face** of `σ` if `τ` is the convex hull of a subset of the extreme points of `σ`. -/
@[expose]
def IsSimplexFace (σ τ : Set E) : Prop :=
  ∃ t ⊆ σ.extremePoints ℝ, τ = convexHull ℝ t

theorem isSimplexFace_def (σ τ : Set E) :
    IsSimplexFace σ τ = (∃ t ⊆ σ.extremePoints ℝ, τ = convexHull ℝ t) :=
  rfl

@[grind =]
theorem isSimplexFace_iff {σ τ : Set E} :
    IsSimplexFace σ τ ↔ ∃ t ⊆ σ.extremePoints ℝ, τ = convexHull ℝ t :=
  Iff.rfl

/-- The empty set is a face of every set `σ`. -/
@[simp]
theorem isSimplexFace_empty (σ : Set E) : IsSimplexFace σ ∅ :=
  ⟨∅, empty_subset _, convexHull_empty.symm⟩

/-- Every embedded simplex is a face of itself. -/
theorem IsEmbeddedSimplex.isSimplexFace_self {σ : Set E} (hσ : IsEmbeddedSimplex σ) :
    IsSimplexFace σ σ :=
  ⟨σ.extremePoints ℝ, Subset.rfl, hσ.convexHull_extremePoints.symm⟩

/-- Every face of an embedded simplex `σ` is contained in `σ`. -/
theorem IsEmbeddedSimplex.subset_of_isSimplexFace {σ τ : Set E} (hσ : IsEmbeddedSimplex σ)
    (hτ : IsSimplexFace σ τ) : τ ⊆ σ := by
  obtain ⟨t, ht, rfl⟩ := hτ
  rw [← hσ.convexHull_extremePoints]
  exact convexHull_mono ht

/-- Every face of an embedded simplex is itself an embedded simplex. -/
theorem IsEmbeddedSimplex.isEmbeddedSimplex_of_isSimplexFace {σ τ : Set E}
    (hσ : IsEmbeddedSimplex σ) (hτ : IsSimplexFace σ τ) : IsEmbeddedSimplex τ := by
  obtain ⟨t, ht, rfl⟩ := hτ
  have ht_fin : t.Finite := hσ.finite_extremePoints.subset ht
  exact ⟨ht_fin.toFinset,
    affineIndependent_finset_of_subset hσ.affineIndependent_extremePoints (by simpa using ht),
    by simp⟩

end EmbeddedSimplexModule

section EmbeddedSimplexNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every embedded simplex in a real normed space is compact. -/
theorem IsEmbeddedSimplex.isCompact {σ : Set E} (hσ : IsEmbeddedSimplex σ) : IsCompact σ := by
  obtain ⟨s, -, rfl⟩ := hσ
  exact s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- Every embedded simplex in a real normed space is closed. -/
theorem IsEmbeddedSimplex.isClosed {σ : Set E} (hσ : IsEmbeddedSimplex σ) : IsClosed σ :=
  hσ.isCompact.isClosed

private lemma mem_intrinsicInterior_convexHull_finset_iff {t : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) {x : E} :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) ↔
      ∃ w : E → ℝ, (∀ v ∈ t, 0 < w v) ∧ ∑ v ∈ t, w v = 1 ∧ ∑ v ∈ t, w v • v = x := by
  classical
  rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype, ht.mem_intrinsicInterior_convexHull_iff]
  constructor
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    refine ⟨fun v ↦ if hv : v ∈ t then w ⟨v, hv⟩ else 0,
      fun v hv ↦ by simpa [hv] using hw₀ ⟨v, hv⟩, ?_, ?_⟩
    · rw [← Finset.sum_coe_sort t]
      exact (Finset.sum_congr rfl fun v _ ↦ by simp [v.property]).trans hw₁
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
        ← Finset.sum_coe_sort t (fun v ↦ (if hv : v ∈ t then w ⟨v, hv⟩ else 0) • v)]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [v.property]
  · rintro ⟨w, hw₀, hw₁, hcomb⟩
    have hw₁' : ∑ y : t, w y = 1 := by rw [Finset.sum_coe_sort t w, hw₁]
    refine ⟨fun y ↦ w y, fun y ↦ hw₀ y.val y.property, hw₁', ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁',
      Finset.sum_coe_sort t (fun y ↦ w y • y), hcomb]

/-- **Relative-interior face partition of an embedded simplex**: every embedded simplex `σ` is the
union of the relative interiors of its faces. -/
theorem IsEmbeddedSimplex.eq_biUnion_intrinsicInterior_faces {σ : Set E}
    (hσ : IsEmbeddedSimplex σ) :
    σ = ⋃ (τ) (_ : IsSimplexFace σ τ), intrinsicInterior ℝ τ := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_)
    (iUnion₂_subset fun τ hτ ↦ intrinsicInterior_subset.trans (hσ.subset_of_isSimplexFace hτ))
  obtain ⟨s, hs, rfl⟩ := hσ
  obtain ⟨w, hw₀, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hx
  set u := s.filter fun y ↦ w y ≠ 0
  have hu_sum : ∑ y ∈ u, w y = 1 := by rw [Finset.sum_filter_ne_zero, hw₁]
  have hu_sub : u ⊆ s := Finset.filter_subset _ _
  have hu_face : IsSimplexFace (convexHull ℝ (s : Set E)) (convexHull ℝ (u : Set E)) := by
    refine ⟨(u : Set E), ?_, rfl⟩
    rw [extremePoints_convexHull_of_affineIndependent hs]
    exact Finset.coe_subset.2 hu_sub
  refine mem_iUnion₂.2 ⟨convexHull ℝ (u : Set E), hu_face, ?_⟩
  rw [mem_intrinsicInterior_convexHull_finset_iff (hs.mono (Finset.coe_subset.2 hu_sub))]
  refine ⟨w, fun y hy ↦ (hw₀ y (Finset.mem_filter.1 hy).1).lt_of_ne' (Finset.mem_filter.1 hy).2,
    hu_sum, Finset.sum_filter_of_ne fun y _ hy ↦ left_ne_zero_of_smul hy⟩

/-- Distinct faces of an embedded simplex have disjoint relative interiors. -/
theorem IsEmbeddedSimplex.disjoint_intrinsicInterior_faces {σ τ₁ τ₂ : Set E}
    (hσ : IsEmbeddedSimplex σ) (hτ₁ : IsSimplexFace σ τ₁) (hτ₂ : IsSimplexFace σ τ₂)
    (hne : τ₁ ≠ τ₂) :
    Disjoint (intrinsicInterior ℝ τ₁) (intrinsicInterior ℝ τ₂) := by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨t₁, ht₁, rfl⟩ := hτ₁
  obtain ⟨t₂, ht₂, rfl⟩ := hτ₂
  have hinter : x ∈ convexHull ℝ (t₁ ∩ t₂) :=
    convexHull_inter_convexHull_subset_of_affineIndependent hσ.affineIndependent_extremePoints
      ht₁ ht₂ ⟨intrinsicInterior_subset hx₁, intrinsicInterior_subset hx₂⟩
  have hsub : ∀ {a b : Set E}, a ⊆ σ.extremePoints ℝ →
      x ∈ intrinsicInterior ℝ (convexHull ℝ a) → x ∈ convexHull ℝ (a ∩ b) → a ⊆ b := by
    intro a b ha hxa hxab
    have : Finite a := (hσ.finite_extremePoints.subset ha).to_subtype
    have ha_indep : AffineIndependent ℝ ((↑) : a → E) := hσ.affineIndependent_extremePoints.mono ha
    have hxa' : x ∈ intrinsicInterior ℝ (convexHull ℝ (range ((↑) : a → E))) := by
      rwa [Subtype.range_coe]
    have himg : ((↑) : a → E) '' {u : a | (u : E) ∈ b} = a ∩ b := by
      ext y
      exact ⟨fun ⟨u, hu, huy⟩ ↦ huy ▸ ⟨u.property, hu⟩, fun ⟨hya, hyb⟩ ↦ ⟨⟨y, hya⟩, hyb, rfl⟩⟩
    have huniv := ha_indep.eq_univ_of_mem_intrinsicInterior_convexHull hxa'
      (s := {u : a | (u : E) ∈ b}) (by rwa [himg])
    intro y hya
    have hy' : (⟨y, hya⟩ : a) ∈ {u : a | (u : E) ∈ b} := huniv ▸ mem_univ _
    exact hy'
  rw [Subset.antisymm (hsub ht₁ hx₁ hinter) (hsub ht₂ hx₂ (by rwa [inter_comm]))]

end EmbeddedSimplexNormed

/-! ### Finite simplicial complex complements and point-set triangulations -/

namespace SimplicialComplex

open _root_.Geometry.SimplicialComplex

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A geometric simplicial complex with finitely many vertices has finitely many faces. -/
theorem finite_faces_of_finite_vertices {K : SimplicialComplex ℝ E} (hV : K.vertices.Finite) :
    K.faces.Finite := by
  classical
  refine hV.toFinset.powerset.finite_toSet.subset fun s hs ↦ Finset.mem_powerset.2 fun x hx ↦ ?_
  rw [Set.Finite.mem_toFinset, K.vertices_eq]
  exact Set.mem_biUnion hs hx

/-- A geometric simplicial complex with finitely many faces has finitely many vertices. -/
theorem finite_vertices_of_finite_faces {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite) :
    K.vertices.Finite := by
  rw [K.vertices_eq]
  exact hfin.biUnion fun s _ ↦ s.finite_toSet

/-- The vertices of the restriction `K.restrict B` are precisely the vertices of `K` in `B`. -/
theorem vertices_restrict (K : SimplicialComplex ℝ E) (B : Set E) :
    (K.restrict B).vertices = K.vertices ∩ B := by
  ext x
  simp [mem_vertices]

/-- Restricting `K` to `K.vertices ∩ H` coincides with restricting `K` to `H`. -/
theorem restrict_vertices_inter (K : SimplicialComplex ℝ E) (H : Set E) :
    K.restrict (K.vertices ∩ H) = K.restrict H := by
  ext s
  simp only [mem_restrict_faces]
  refine ⟨fun ⟨hs, hsVH⟩ ↦ ⟨hs, hsVH.trans inter_subset_right⟩, fun ⟨hs, hsH⟩ ↦ ⟨hs, ?_⟩⟩
  refine subset_inter ?_ hsH
  rw [K.vertices_eq]
  exact subset_biUnion_of_mem hs

/-- When `K.vertices = V`, restricting `K` to `V ∩ H` coincides with restricting `K` to `H`. -/
theorem restrict_inter_eq_restrict {K : SimplicialComplex ℝ E} {V : Set E} (hV : K.vertices = V)
    (H : Set E) : K.restrict (V ∩ H) = K.restrict H :=
  hV ▸ restrict_vertices_inter K H

/-- A geometric simplicial complex `K` in `E` is a **point-set triangulation** of `V ⊆ E` if `K`
has finitely many faces, vertex set `V`, and underlying space `convexHull ℝ V`. -/
@[expose]
def IsPointTriangulation (K : SimplicialComplex ℝ E) (V : Set E) : Prop :=
  K.faces.Finite ∧ K.vertices = V ∧ K.space = convexHull ℝ V

theorem isPointTriangulation_def (K : SimplicialComplex ℝ E) (V : Set E) :
    IsPointTriangulation K V = (K.faces.Finite ∧ K.vertices = V ∧ K.space = convexHull ℝ V) :=
  rfl

@[grind =]
theorem isPointTriangulation_iff {K : SimplicialComplex ℝ E} {V : Set E} :
    IsPointTriangulation K V ↔ K.faces.Finite ∧ K.vertices = V ∧ K.space = convexHull ℝ V :=
  Iff.rfl

/-- A point-set triangulation has finitely many faces. -/
theorem IsPointTriangulation.faces_finite {K : SimplicialComplex ℝ E} {V : Set E}
    (h : IsPointTriangulation K V) : K.faces.Finite :=
  h.1

/-- The vertex set of a point-set triangulation of `V` equals `V`. -/
theorem IsPointTriangulation.vertices_eq {K : SimplicialComplex ℝ E} {V : Set E}
    (h : IsPointTriangulation K V) : K.vertices = V :=
  h.2.1

/-- The underlying space of a point-set triangulation of `V` equals `convexHull ℝ V`. -/
theorem IsPointTriangulation.space_eq {K : SimplicialComplex ℝ E} {V : Set E}
    (h : IsPointTriangulation K V) : K.space = convexHull ℝ V :=
  h.2.2

/-- Every point set `V` admitting a point-set triangulation is finite. -/
theorem IsPointTriangulation.finite_set {K : SimplicialComplex ℝ E} {V : Set E}
    (h : IsPointTriangulation K V) : V.Finite :=
  IsPointTriangulation.vertices_eq h ▸
    finite_vertices_of_finite_faces (IsPointTriangulation.faces_finite h)

/-- Every face of a point-set triangulation of `V` has all its vertices in `V`. -/
theorem IsPointTriangulation.subset_vertices {K : SimplicialComplex ℝ E} {V : Set E}
    {s : Finset E} (h : IsPointTriangulation K V) (hs : s ∈ K.faces) : (s : Set E) ⊆ V := by
  rw [← IsPointTriangulation.vertices_eq h, K.vertices_eq]
  exact subset_biUnion_of_mem hs

/-- For a finite set `V`, `K` is a point-set triangulation of `V` if and only if
`K.vertices = V` and `K.space = convexHull ℝ V`. -/
theorem isPointTriangulation_iff_of_finite {K : SimplicialComplex ℝ E} {V : Set E}
    (hV : V.Finite) :
    IsPointTriangulation K V ↔ K.vertices = V ∧ K.space = convexHull ℝ V :=
  ⟨fun h ↦ ⟨IsPointTriangulation.vertices_eq h, IsPointTriangulation.space_eq h⟩,
    fun ⟨hvert, hspace⟩ ↦ ⟨finite_faces_of_finite_vertices (hvert.symm ▸ hV), hvert, hspace⟩⟩

/-- The empty simplicial complex `⊥` is a point-set triangulation of `∅`. -/
@[simp]
theorem isPointTriangulation_bot :
    IsPointTriangulation (⊥ : SimplicialComplex ℝ E) (∅ : Set E) := by
  refine ⟨by simp [faces_bot], ?_, by simp [space_bot]⟩
  ext x
  simp [mem_vertices, faces_bot]

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The underlying space of a finite geometric simplicial complex in a real normed space is
closed. -/
theorem isClosed_space {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite) : IsClosed K.space := by
  rw [space]
  exact hfin.isClosed_biUnion fun s _ ↦ s.finite_toSet.isClosed_convexHull ℝ

/-- The underlying space of any geometric simplicial complex in a real normed space is the union of
the relative interiors of its simplices. -/
theorem space_eq_biUnion_intrinsicInterior (K : SimplicialComplex ℝ E) :
    K.space = ⋃ s ∈ K.faces, intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (iUnion₂_subset fun s hs ↦ intrinsicInterior_subset.trans (K.convexHull_subset_space hs))
  obtain ⟨s, ⟨hs, hxs⟩, -⟩ := existsUnique_mem_intrinsicInterior hx
  exact mem_biUnion hs hxs

/-- The underlying space of a point-set triangulation in a real normed space is compact. -/
theorem IsPointTriangulation.isCompact_space {K : SimplicialComplex ℝ E} {V : Set E}
    (h : IsPointTriangulation K V) : IsCompact K.space := by
  rw [IsPointTriangulation.space_eq h]
  exact (IsPointTriangulation.finite_set h).isCompact_convexHull (𝕜 := ℝ)

/-- The underlying space of a point-set triangulation in a real normed space is closed. -/
theorem IsPointTriangulation.isClosed_space {K : SimplicialComplex ℝ E} {V : Set E}
    (h : IsPointTriangulation K V) : IsClosed K.space :=
  SimplicialComplex.isClosed_space (IsPointTriangulation.faces_finite h)

end Normed

end SimplicialComplex

/-! ### Affine hyperplanes and closed/open halfspaces -/

section Hyperplanes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `H` of a real vector space `E` is an **affine hyperplane** if it is a level set
`{x | f x = c}` of a nonzero linear functional `f : E →ₗ[ℝ] ℝ`. -/
@[expose]
def IsAffineHyperplane (H : Set E) : Prop :=
  ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x : E | f x = c}

theorem isAffineHyperplane_def (H : Set E) :
    IsAffineHyperplane H = (∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x : E | f x = c}) :=
  rfl

@[grind =]
theorem isAffineHyperplane_iff {H : Set E} :
    IsAffineHyperplane H ↔ ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x : E | f x = c} :=
  Iff.rfl

private lemma exists_apply_eq_of_ne_zero {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (c : ℝ) :
    ∃ x : E, f x = c := by
  have hnot : ¬ ∀ v : E, f v = 0 := fun h ↦ hf (LinearMap.ext h)
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot
  exact ⟨(c / f v) • v, by simp [smul_eq_mul, div_mul_cancel₀ _ hv]⟩

/-- Every affine hyperplane is nonempty. -/
theorem IsAffineHyperplane.nonempty {H : Set E} (hH : IsAffineHyperplane H) : H.Nonempty := by
  obtain ⟨f, c, hf, rfl⟩ := hH
  exact exists_apply_eq_of_ne_zero hf c

/-- Every affine hyperplane is convex over `ℝ`. -/
theorem IsAffineHyperplane.convex {H : Set E} (hH : IsAffineHyperplane H) : Convex ℝ H := by
  obtain ⟨f, c, -, rfl⟩ := hH
  exact (convex_singleton c).linear_preimage f

/-- **Coordinate-free characterization of affine hyperplanes**: `H ⊆ E` is an affine hyperplane if
and only if `H` is a nonempty affine subspace whose direction is a coatom in the submodule lattice
of `E`. -/
theorem isAffineHyperplane_iff_exists_affineSubspace_isCoatom {H : Set E} :
    IsAffineHyperplane H ↔
      ∃ A : AffineSubspace ℝ E, (A : Set E).Nonempty ∧ IsCoatom A.direction ∧ H = (A : Set E) := by
  constructor
  · rintro ⟨f, c, hf, rfl⟩
    obtain ⟨x₀, hx₀⟩ := exists_apply_eq_of_ne_zero hf c
    refine ⟨AffineSubspace.mk' x₀ (LinearMap.ker f), ⟨x₀, AffineSubspace.self_mem_mk' _ _⟩,
      ?_, ?_⟩
    · rw [AffineSubspace.direction_mk']
      refine ⟨fun htop ↦ hf (LinearMap.ext fun v ↦ LinearMap.mem_ker.1 (htop ▸ trivial)),
        fun W hlt ↦ eq_top_iff.2 fun x _ ↦ ?_⟩
      obtain ⟨w, hwW, hw_ker⟩ := exists_mem_notMem_of_lt hlt
      have hfw : f w ≠ 0 := LinearMap.mem_ker.not.1 hw_ker
      have hu_ker : x - (f x / f w) • w ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
      rw [(sub_add_cancel x ((f x / f w) • w)).symm]
      exact W.add_mem (hlt.le hu_ker) (W.smul_mem _ hwW)
    · ext y
      rw [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        LinearMap.mem_ker, map_sub, hx₀, sub_eq_zero]
  · rintro ⟨A, ⟨x₀, hx₀⟩, hco, rfl⟩
    set M := A.direction
    have hnot_top : ¬ ∀ v : E, v ∈ M := fun h ↦ hco.1 (eq_top_iff.2 fun v _ ↦ h v)
    push Not at hnot_top
    obtain ⟨v, hvM⟩ := hnot_top
    have hsup : M ⊔ Submodule.span ℝ {v} = ⊤ :=
      hco.2 _ (lt_of_le_of_ne le_sup_left fun h ↦
        hvM (h ▸ Submodule.mem_sup_right (Submodule.subset_span (mem_singleton v))))
    have hdisj : Disjoint M (Submodule.span ℝ {v}) := by
      rw [Submodule.disjoint_def]
      intro u huM huv
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 huv
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · exact False.elim (hvM (by simpa [inv_smul_smul₀ hr] using M.smul_mem r⁻¹ huM))
    have hcompl : IsCompl (Submodule.span ℝ {v}) M :=
      ⟨hdisj.symm, codisjoint_iff.2 ((sup_comm M (Submodule.span ℝ {v})).symm.trans hsup)⟩
    have hv0 : v ≠ 0 := fun h ↦ hvM (h ▸ M.zero_mem)
    let eSpan : ℝ ≃ₗ[ℝ] Submodule.span ℝ ({v} : Set E) :=
      LinearEquiv.toSpanNonzeroSingleton ℝ E v hv0
    let f : E →ₗ[ℝ] ℝ :=
      eSpan.symm.toLinearMap.comp ((Submodule.span ℝ {v}).projectionOnto M hcompl)
    have hfv : f v = 1 := by
      have hv_mem : v ∈ Submodule.span ℝ ({v} : Set E) := Submodule.subset_span (mem_singleton v)
      have hproj : (Submodule.span ℝ {v}).projectionOnto M hcompl v = ⟨v, hv_mem⟩ :=
        Submodule.projectionOnto_apply_of_mem_left hcompl hv_mem
      have he1 : eSpan 1 = ⟨v, hv_mem⟩ := by simp [eSpan]
      simpa [f, hproj] using (congrArg eSpan.symm he1).symm
    have hf_ne : f ≠ 0 := fun h0 ↦ by simpa [hfv] using LinearMap.congr_fun h0 v
    have hker : LinearMap.ker f = M := by
      ext u
      simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.map_eq_zero_iff]
      exact Submodule.projectionOnto_apply_eq_zero_iff hcompl
    refine ⟨f, f x₀, hf_ne, ?_⟩
    ext y
    have hmemA : y ∈ A ↔ y -ᵥ x₀ ∈ M :=
      ⟨fun hy ↦ AffineSubspace.vsub_mem_direction hy hx₀, fun hy ↦ by
        simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hy hx₀⟩
    rw [SetLike.mem_coe, hmemA, vsub_eq_sub, ← hker, LinearMap.mem_ker, map_sub, sub_eq_zero,
      Set.mem_ofPred_eq]

/-- If a nonzero linear functional `f` and a linear functional `g` define the same level set, then
`g` is a nonzero scalar multiple of `f` with matching constant. -/
theorem exists_ne_zero_smul_eq_of_setOf_eq {f g : E →ₗ[ℝ] ℝ} {c d : ℝ}
    (hf : f ≠ 0) (hfg : {x : E | f x = c} = {x : E | g x = d}) :
    ∃ r : ℝ, r ≠ 0 ∧ g = r • f ∧ d = r * c := by
  obtain ⟨x₀, hx₀⟩ := exists_apply_eq_of_ne_zero hf c
  have hgx₀ : g x₀ = d := by
    have hx₀' : x₀ ∈ {x : E | f x = c} := hx₀
    rwa [hfg] at hx₀'
  have hker : ∀ v : E, f v = 0 ↔ g v = 0 := fun v ↦ by
    have hmem := Set.ext_iff.1 hfg (x₀ + v)
    simpa [hx₀, hgx₀] using hmem
  obtain ⟨w, hfw⟩ := exists_apply_eq_of_ne_zero hf 1
  have hgw : g w ≠ 0 := fun h0 ↦ by linarith [(hker w).2 h0]
  refine ⟨g w, hgw, LinearMap.ext fun x ↦ ?_, ?_⟩
  · have hgu := (hker (x - f x • w)).1 (by simp [hfw])
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hgu
    simpa [LinearMap.smul_apply, smul_eq_mul, mul_comm] using hgu
  · have hgu := (hker (x₀ - c • w)).1 (by simp [hx₀, hfw])
    simp only [map_sub, map_smul, smul_eq_mul, hgx₀, sub_eq_zero] at hgu
    linarith

/-- `S` is a **closed halfspace** bounded by the affine hyperplane `H` if `H = {x | f x = c}` and
`S = {x | f x ≤ c}` for some nonzero linear functional `f : E →ₗ[ℝ] ℝ` and scalar `c : ℝ`. -/
@[expose]
def IsClosedHalfspaceOf (H S : Set E) : Prop :=
  ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x : E | f x = c} ∧ S = {x : E | f x ≤ c}

theorem isClosedHalfspaceOf_def (H S : Set E) :
    IsClosedHalfspaceOf H S =
      (∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x : E | f x = c} ∧ S = {x : E | f x ≤ c}) :=
  rfl

@[grind =]
theorem isClosedHalfspaceOf_iff {H S : Set E} :
    IsClosedHalfspaceOf H S ↔
      ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x : E | f x = c} ∧ S = {x : E | f x ≤ c} :=
  Iff.rfl

/-- `{x | f x ≤ c}` is a closed halfspace bounded by `{x | f x = c}` when `f ≠ 0`. -/
theorem isClosedHalfspaceOf_le {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (c : ℝ) :
    IsClosedHalfspaceOf {x : E | f x = c} {x : E | f x ≤ c} :=
  ⟨f, c, hf, rfl, rfl⟩

/-- `{x | c ≤ f x}` is a closed halfspace bounded by `{x | f x = c}` when `f ≠ 0`. -/
theorem isClosedHalfspaceOf_ge {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (c : ℝ) :
    IsClosedHalfspaceOf {x : E | f x = c} {x : E | c ≤ f x} :=
  ⟨-f, -c, neg_ne_zero.2 hf, by ext x; simp [neg_inj], by ext x; simp⟩

/-- The boundary `H` of a closed halfspace is an affine hyperplane. -/
theorem IsClosedHalfspaceOf.isAffineHyperplane {H S : Set E} (h : IsClosedHalfspaceOf H S) :
    IsAffineHyperplane H := by
  obtain ⟨f, c, hf, rfl, -⟩ := h
  exact ⟨f, c, hf, rfl⟩

/-- Every closed halfspace is convex over `ℝ`. -/
theorem IsClosedHalfspaceOf.convex {H S : Set E} (h : IsClosedHalfspaceOf H S) : Convex ℝ S := by
  obtain ⟨f, c, -, -, rfl⟩ := h
  exact (convex_Iic c).linear_preimage f

/-- A closed halfspace contains its bounding hyperplane. -/
theorem IsClosedHalfspaceOf.hyperplane_subset {H S : Set E} (h : IsClosedHalfspaceOf H S) :
    H ⊆ S := by
  obtain ⟨f, c, -, rfl, rfl⟩ := h
  exact fun _ hx ↦ le_of_eq hx

/-- The bounding hyperplane `H` of a closed halfspace `S` is an extreme subset of `S`. -/
theorem IsClosedHalfspaceOf.isExtreme {H S : Set E} (h : IsClosedHalfspaceOf H S) :
    IsExtreme ℝ S H := by
  obtain ⟨f, c, -, rfl, rfl⟩ := h
  refine ⟨fun _ hx ↦ le_of_eq hx, fun x₁ hx₁ x₂ hx₂ x hx ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hfx : a * f x₁ + b * f x₂ = c := by
    simpa [map_add, map_smul, smul_eq_mul] using (congrArg f hcomb).trans hx
  have hzero : a * (c - f x₁) + b * (c - f x₂) = 0 := by
    calc a * (c - f x₁) + b * (c - f x₂) = (a + b) * c - (a * f x₁ + b * f x₂) := by ring
      _ = 0 := by rw [hab, one_mul, hfx, sub_self]
  have ha0 : a * (c - f x₁) = 0 :=
    le_antisymm (by linarith [mul_nonneg hb.le (sub_nonneg.2 (show f x₂ ≤ c from hx₂))])
      (mul_nonneg ha.le (sub_nonneg.2 (show f x₁ ≤ c from hx₁)))
  exact (sub_eq_zero.1 ((mul_eq_zero.1 ha0).resolve_left ha.ne')).symm

/-- `S` is an **open halfspace** bounded by the affine hyperplane `H` if `H = {x | f x = c}` and
`S = {x | f x < c}` for some nonzero linear functional `f : E →ₗ[ℝ] ℝ` and scalar `c : ℝ`. -/
@[expose]
def IsOpenHalfspaceOf (H S : Set E) : Prop :=
  ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x : E | f x = c} ∧ S = {x : E | f x < c}

theorem isOpenHalfspaceOf_def (H S : Set E) :
    IsOpenHalfspaceOf H S =
      (∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x : E | f x = c} ∧ S = {x : E | f x < c}) :=
  rfl

@[grind =]
theorem isOpenHalfspaceOf_iff {H S : Set E} :
    IsOpenHalfspaceOf H S ↔
      ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x : E | f x = c} ∧ S = {x : E | f x < c} :=
  Iff.rfl

/-- `{x | f x < c}` is an open halfspace bounded by `{x | f x = c}` when `f ≠ 0`. -/
theorem isOpenHalfspaceOf_lt {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (c : ℝ) :
    IsOpenHalfspaceOf {x : E | f x = c} {x : E | f x < c} :=
  ⟨f, c, hf, rfl, rfl⟩

/-- `{x | c < f x}` is an open halfspace bounded by `{x | f x = c}` when `f ≠ 0`. -/
theorem isOpenHalfspaceOf_gt {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (c : ℝ) :
    IsOpenHalfspaceOf {x : E | f x = c} {x : E | c < f x} :=
  ⟨-f, -c, neg_ne_zero.2 hf, by ext x; simp [neg_inj], by ext x; simp⟩

/-- The boundary `H` of an open halfspace is an affine hyperplane. -/
theorem IsOpenHalfspaceOf.isAffineHyperplane {H S : Set E} (h : IsOpenHalfspaceOf H S) :
    IsAffineHyperplane H := by
  obtain ⟨f, c, hf, rfl, -⟩ := h
  exact ⟨f, c, hf, rfl⟩

/-- Every open halfspace is convex over `ℝ`. -/
theorem IsOpenHalfspaceOf.convex {H S : Set E} (h : IsOpenHalfspaceOf H S) : Convex ℝ S := by
  obtain ⟨f, c, -, -, rfl⟩ := h
  exact (convex_Iio c).linear_preimage f

/-- Every open halfspace is disjoint from its bounding hyperplane. -/
theorem IsOpenHalfspaceOf.disjoint_hyperplane {H S : Set E} (h : IsOpenHalfspaceOf H S) :
    Disjoint S H := by
  obtain ⟨f, c, -, rfl, rfl⟩ := h
  exact Set.disjoint_left.2 fun _ hlt heq ↦ hlt.ne heq

/-- The closed halfspaces bounded by `{x | f x = c}` (`f ≠ 0`) are precisely `{x | f x ≤ c}` and
`{x | c ≤ f x}`. -/
theorem isClosedHalfspaceOf_setOf_eq_iff {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) {c : ℝ} {S : Set E} :
    IsClosedHalfspaceOf {x : E | f x = c} S ↔ S = {x : E | f x ≤ c} ∨ S = {x : E | c ≤ f x} := by
  refine ⟨fun ⟨g, d, _, hfg, hS⟩ ↦ ?_, ?_⟩
  · obtain ⟨r, hr, rfl, rfl⟩ := exists_ne_zero_smul_eq_of_setOf_eq hf hfg
    rcases hr.lt_or_gt with hr_neg | hr_pos
    · right; ext x; simp only [hS, Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · left; ext x; simp only [hS, Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  · rintro (rfl | rfl)
    · exact isClosedHalfspaceOf_le hf c
    · exact isClosedHalfspaceOf_ge hf c

/-- The open halfspaces bounded by `{x | f x = c}` (`f ≠ 0`) are precisely `{x | f x < c}` and
`{x | c < f x}`. -/
theorem isOpenHalfspaceOf_setOf_eq_iff {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) {c : ℝ} {S : Set E} :
    IsOpenHalfspaceOf {x : E | f x = c} S ↔ S = {x : E | f x < c} ∨ S = {x : E | c < f x} := by
  refine ⟨fun ⟨g, d, _, hfg, hS⟩ ↦ ?_, ?_⟩
  · obtain ⟨r, hr, rfl, rfl⟩ := exists_ne_zero_smul_eq_of_setOf_eq hf hfg
    rcases hr.lt_or_gt with hr_neg | hr_pos
    · right; ext x; simp only [hS, Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · left; ext x; simp only [hS, Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  · rintro (rfl | rfl)
    · exact isOpenHalfspaceOf_lt hf c
    · exact isOpenHalfspaceOf_gt hf c

/-- **Functional-sign characterization of common open halfspaces**: for `f ≠ 0`, two points
`x₁, x₂` lie in a common open halfspace of `{x | f x = c}` if and only if
`0 < (f x₁ - c) * (f x₂ - c)`. -/
theorem exists_isOpenHalfspaceOf_setOf_eq_iff_mul_pos {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) {c : ℝ}
    {x₁ x₂ : E} :
    (∃ S, IsOpenHalfspaceOf {x : E | f x = c} S ∧ x₁ ∈ S ∧ x₂ ∈ S) ↔
      0 < (f x₁ - c) * (f x₂ - c) := by
  constructor
  · rintro ⟨S, hS, hx₁, hx₂⟩
    rcases (isOpenHalfspaceOf_setOf_eq_iff hf).1 hS with rfl | rfl
    · exact mul_pos_of_neg_of_neg (sub_neg.2 hx₁) (sub_neg.2 hx₂)
    · exact mul_pos (sub_pos.2 hx₁) (sub_pos.2 hx₂)
  · intro hpos
    rcases mul_pos_iff.1 hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨{x | c < f x}, isOpenHalfspaceOf_gt hf c, sub_pos.1 h1, sub_pos.1 h2⟩
    · exact ⟨{x | f x < c}, isOpenHalfspaceOf_lt hf c, sub_neg.1 h1, sub_neg.1 h2⟩

/-- **Geometric segment characterization of common open halfspaces**: for an affine hyperplane `H`,
two points `x₁, x₂` lie in a common open halfspace of `H` if and only if neither lies in `H` and
the closed segment `[x₁, x₂]` is disjoint from `H`. -/
theorem exists_isOpenHalfspaceOf_iff_disjoint_segment {H : Set E} (hH : IsAffineHyperplane H)
    {x₁ x₂ : E} :
    (∃ S, IsOpenHalfspaceOf H S ∧ x₁ ∈ S ∧ x₂ ∈ S) ↔
      x₁ ∉ H ∧ x₂ ∉ H ∧ Disjoint (segment ℝ x₁ x₂) H := by
  obtain ⟨f, c, hf, rfl⟩ := hH
  rw [exists_isOpenHalfspaceOf_setOf_eq_iff_mul_pos hf]
  constructor
  · intro hpos
    refine ⟨fun (h : f x₁ = c) ↦ by simp [h] at hpos,
      fun (h : f x₂ = c) ↦ by simp [h] at hpos, ?_⟩
    rcases mul_pos_iff.1 hpos with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
    · exact (isOpenHalfspaceOf_gt hf c).disjoint_hyperplane.mono_left
        ((isOpenHalfspaceOf_gt hf c).convex.segment_subset (sub_pos.1 hp1) (sub_pos.1 hp2))
    · exact (isOpenHalfspaceOf_lt hf c).disjoint_hyperplane.mono_left
        ((isOpenHalfspaceOf_lt hf c).convex.segment_subset (sub_neg.1 hn1) (sub_neg.1 hn2))
  · rintro ⟨hx₁, hx₂, hdisj⟩
    have h1 : f x₁ - c ≠ 0 := sub_ne_zero.2 hx₁
    have h2 : f x₂ - c ≠ 0 := sub_ne_zero.2 hx₂
    by_contra hnot
    have hneg : (f x₁ - c) * (f x₂ - c) < 0 :=
      lt_of_le_of_ne (not_lt.1 hnot) (mul_ne_zero h1 h2)
    have hdenom : f x₂ - f x₁ ≠ 0 := fun h ↦ by
      have heq : f x₂ - c = f x₁ - c := by linarith
      rw [heq] at hneg
      exact (mul_self_nonneg (f x₁ - c)).not_gt hneg
    set t : ℝ := (c - f x₁) / (f x₂ - f x₁)
    have ht0 : 0 ≤ t := by
      rcases mul_neg_iff.1 hneg with ⟨hp1, hn2⟩ | ⟨hn1, hp2⟩
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · exact div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have h1t : 1 - t = (f x₂ - c) / (f x₂ - f x₁) := by dsimp [t]; field_simp [hdenom]; ring
      rw [h1t]
      rcases mul_neg_iff.1 hneg with ⟨hp1, hn2⟩ | ⟨hn1, hp2⟩
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · exact div_nonneg (by linarith) (by linarith)
    have hmem_seg : (1 - t) • x₁ + t • x₂ ∈ segment ℝ x₁ x₂ :=
      ⟨1 - t, t, ht1, ht0, sub_add_cancel 1 t, rfl⟩
    have hmem_H : f ((1 - t) • x₁ + t • x₂) = c := by
      simp only [map_add, map_smul, smul_eq_mul, t]; field_simp [hdenom]; ring
    exact Set.disjoint_left.1 hdisj hmem_seg hmem_H

end Hyperplanes

/-! ### Supporting-hyperplane restriction of point-set triangulations -/

namespace SimplicialComplex

open _root_.Geometry.SimplicialComplex

/-- **Supporting-hyperplane restriction of a point-set triangulation**: if `K` is a point-set
triangulation of `V` and `V` lies in a closed halfspace `S` bounded by an affine hyperplane `H`,
then `K.restrict (V ∩ H)` is a point-set triangulation of `V ∩ H`. -/
theorem IsPointTriangulation.restrict_inter_hyperplane {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : SimplicialComplex ℝ E} {V H S : Set E}
    (hK : IsPointTriangulation K V) (hHS : IsClosedHalfspaceOf H S) (hVS : V ⊆ S) :
    IsPointTriangulation (K.restrict (V ∩ H)) (V ∩ H) := by
  refine ⟨(IsPointTriangulation.faces_finite hK).subset restrict_le, ?_, ?_⟩
  · rw [vertices_restrict, IsPointTriangulation.vertices_eq hK,
      inter_eq_self_of_subset_right inter_subset_left]
  · have hKS : K.space ⊆ S := IsPointTriangulation.space_eq hK ▸ convexHull_min hVS hHS.convex
    have hExt : IsExtreme ℝ K.space (K.space ∩ H) :=
      ⟨inter_subset_left, fun x₁ hx₁ x₂ hx₂ x hx hseg ↦
        ⟨hx₁, hHS.isExtreme.left_mem_of_mem_openSegment (hKS hx₁) (hKS hx₂) hx.2 hseg⟩⟩
    have hKconv : Convex ℝ K.space := IsPointTriangulation.space_eq hK ▸ convex_convexHull ℝ V
    have hrest_eq : K.restrict (V ∩ H) = K.restrict (K.space ∩ H) := by
      rw [restrict_inter_eq_restrict (IsPointTriangulation.vertices_eq hK)]
      ext s
      simp only [mem_restrict_faces]
      exact ⟨fun ⟨hs, hsH⟩ ↦ ⟨hs, subset_inter (K.subset_space hs) hsH⟩,
        fun ⟨hs, hsKH⟩ ↦ ⟨hs, hsKH.trans inter_subset_right⟩⟩
    rw [hrest_eq, space_restrict_of_isExtreme hExt (hKconv.inter hHS.isAffineHyperplane.convex),
      inter_eq_self_of_subset_right inter_subset_left, IsPointTriangulation.space_eq hK]
    exact Subset.antisymm
      (hHS.isExtreme.convexHull_inter_subset (IsPointTriangulation.space_eq hK ▸ hKS))
      (subset_inter (convexHull_mono inter_subset_left)
        (convexHull_min inter_subset_right hHS.isAffineHyperplane.convex))

/-- Under the hypotheses of `IsPointTriangulation.restrict_inter_hyperplane`, `K.restrict H` is
likewise a point-set triangulation of `V ∩ H`. -/
theorem IsPointTriangulation.restrict_hyperplane {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : SimplicialComplex ℝ E} {V H S : Set E}
    (hK : IsPointTriangulation K V) (hHS : IsClosedHalfspaceOf H S) (hVS : V ⊆ S) :
    IsPointTriangulation (K.restrict H) (V ∩ H) := by
  rw [← restrict_inter_eq_restrict (IsPointTriangulation.vertices_eq hK)]
  exact IsPointTriangulation.restrict_inter_hyperplane hK hHS hVS

end SimplicialComplex

/-! ### Hyperplane simplex-cone relative-interior intersection -/

section SimplexConeIntersection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hyperplane simplex-cone relative-interior intersection (finset form)**: if `H` is an affine
hyperplane in a finite-dimensional real normed space `E`, `s ⊆ H` is an affinely independent finset
of cardinality `Module.finrank ℝ E`, and `x₁, x₂` lie in a common open halfspace of `H`, then the
relative interiors of `convexHull ℝ (insert x₁ s)` and `convexHull ℝ (insert x₂ s)` intersect. -/
theorem nonempty_inter_intrinsicInterior_convexHull_insert_finset {H : Set E}
    (hH : IsAffineHyperplane H) {s : Finset E} (hs_indep : AffineIndependent ℝ ((↑) : s → E))
    (hs_sub : (s : Set E) ⊆ H) (hs_card : s.card = Module.finrank ℝ E) {x₁ x₂ : E}
    (hopen : ∃ S, IsOpenHalfspaceOf H S ∧ x₁ ∈ S ∧ x₂ ∈ S) :
    (intrinsicInterior ℝ (convexHull ℝ (insert x₁ (s : Set E))) ∩
      intrinsicInterior ℝ (convexHull ℝ (insert x₂ (s : Set E)))).Nonempty := by
  classical
  obtain ⟨f, c, hf, rfl⟩ := hH
  have hprod : 0 < (f x₁ - c) * (f x₂ - c) :=
    (exists_isOpenHalfspaceOf_setOf_eq_iff_mul_pos hf).1 hopen
  have hd_pos : 0 < Module.finrank ℝ E := by
    obtain ⟨w, hfw⟩ := exists_apply_eq_of_ne_zero hf 1
    have : Nontrivial E := ⟨⟨w, 0, fun h ↦ by simp [h] at hfw⟩⟩
    exact Module.finrank_pos
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (hs_card ▸ hd_pos)
  have hv₀_eq : f v₀ = c := hs_sub hv₀
  have hker_finrank : Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ E := by
    have hrange : LinearMap.range f = ⊤ := eq_top_iff.2 fun y _ ↦ exists_apply_eq_of_ne_zero hf y
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self] at h
    omega
  have hvspan_le : vectorSpan ℝ (s : Set E) ≤ LinearMap.ker f := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hv₀, Submodule.span_le]
    rintro _ ⟨v, hvs, rfl⟩
    dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, map_sub, hs_sub hvs, hv₀_eq, sub_self]
  have hvspan_eq : vectorSpan ℝ (s : Set E) = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_eq hvspan_le ?_
    have : Nonempty s := ⟨⟨v₀, hv₀⟩⟩
    have hs_fr := hs_indep.finrank_vectorSpan_add_one
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, Fintype.card_coe, hs_card] at hs_fr
    omega
  have hnot_span : ∀ {z : E}, f z ≠ c → z ∉ affineSpan ℝ (s : Set E) := by
    intro z hfz hz
    have hdir : z -ᵥ v₀ ∈ (affineSpan ℝ (s : Set E)).direction :=
      AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ _ hv₀)
    rw [direction_affineSpan, hvspan_eq, vsub_eq_sub, LinearMap.mem_ker, map_sub, hv₀_eq,
      sub_eq_zero] at hdir
    exact hfz hdir
  have hfx₁ : f x₁ ≠ c := fun h ↦ by simp [h] at hprod
  have hfx₂ : f x₂ ≠ c := fun h ↦ by simp [h] at hprod
  have hx₁_not : x₁ ∉ s := fun h ↦ hfx₁ (hs_sub h)
  have hx₂_not : x₂ ∉ s := fun h ↦ hfx₂ (hs_sub h)
  have hs_indep_set : AffineIndepOn ℝ id (s : Set E) := hs_indep
  let s₁ : Finset E := insert x₁ s
  let s₂ : Finset E := insert x₂ s
  have hind₁ : AffineIndependent ℝ ((↑) : s₁ → E) :=
    affineIndependent_finset_of_subset
      (hs_indep_set.id_insert (hnot_span hfx₁)) (by simp [s₁])
  have hind₂ : AffineIndependent ℝ ((↑) : s₂ → E) :=
    affineIndependent_finset_of_subset
      (hs_indep_set.id_insert (hnot_span hfx₂)) (by simp [s₂])
  set d : ℝ := (s.card : ℝ)
  have hd_real : 0 < d := Nat.cast_pos.2 (Finset.card_pos.2 ⟨v₀, hv₀⟩)
  set b : E := d⁻¹ • ∑ v ∈ s, v
  have hfb : f b = c := by
    simp only [b, map_smul, map_sum, smul_eq_mul]
    rw [Finset.sum_congr rfl fun v hv ↦ hs_sub hv, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hd_real.ne', one_mul]
  set r : ℝ := (f x₂ - c) / (f x₁ - c)
  have hr_pos : 0 < r := by
    rcases mul_pos_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h2 h1
    · exact div_pos_of_neg_of_neg h2 h1
  set u : E := (x₂ - b) - r • (x₁ - b)
  have hfu : f u = 0 := by
    simp only [u, r, map_sub, map_smul, smul_eq_mul, hfb]
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hfx₁), sub_self]
  have hu_vsub : u ∈ Submodule.span ℝ ((· -ᵥ v₀) '' (s : Set E)) := by
    rw [← vectorSpan_eq_span_vsub_set_right ℝ hv₀, hvspan_eq, LinearMap.mem_ker]
    exact hfu
  rw [← Finset.coe_image, Submodule.mem_span_finset] at hu_vsub
  obtain ⟨g₀, -, hg₀_eq⟩ := hu_vsub
  have hg₀_sum : ∑ v ∈ s, g₀ (v -ᵥ v₀) • (v - v₀) = u := by
    have hmap : ∑ w ∈ s.image (· -ᵥ v₀), g₀ w • w = ∑ v ∈ s, g₀ (v -ᵥ v₀) • (v -ᵥ v₀) :=
      Finset.sum_image fun _ _ _ _ h ↦ vsub_left_injective v₀ h
    simpa [vsub_eq_sub, hmap] using hg₀_eq
  let a : E → ℝ := fun v ↦ g₀ (v -ᵥ v₀) - if v = v₀ then ∑ y ∈ s, g₀ (y -ᵥ v₀) else 0
  have ha_sum : ∑ v ∈ s, a v = 0 := by simp [a, Finset.sum_sub_distrib, hv₀]
  have ha_vec : ∑ v ∈ s, a v • v = u := by
    simp only [a, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq', hv₀,
      ↓reduceIte]
    simpa [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] using hg₀_sum
  let M : ℝ := ∑ v ∈ s, |a v|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let ε : ℝ := min (1 / 2) (min (1 / (2 * (r + 1))) (1 / (2 * d * (M + 1))))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεr_lt : ε * r < 1 / 2 := by
    have hle : ε ≤ 1 / (2 * (r + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    refine (mul_le_mul_of_nonneg_right hle hr_pos.le).trans_lt ?_
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hεM_lt : ε * M < (2 * d)⁻¹ := by
    have hle : ε ≤ 1 / (2 * d * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_right hle hM_nn).trans_lt ?_
    rw [one_div, inv_mul_lt_iff₀ (by positivity), mul_right_comm,
      mul_inv_cancel₀ (by positivity), one_mul]
    linarith
  set p : E := (1 - ε) • b + ε • x₂
  refine ⟨p, ?_, ?_⟩
  · rw [show insert x₁ (s : Set E) = (s₁ : Set E) by simp [s₁],
      mem_intrinsicInterior_convexHull_finset_iff hind₁]
    refine ⟨fun v ↦ if v = x₁ then ε * r else (1 - ε * r) * d⁻¹ + ε * a v, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hvs
      · simpa using mul_pos hε_pos hr_pos
      · have hv_ne : v ≠ x₁ := fun h ↦ hx₁_not (h ▸ hvs)
        simp only [hv_ne, ↓reduceIte]
        have h1 : (2 * d)⁻¹ < (1 - ε * r) * d⁻¹ := by
          rw [mul_inv_rev, mul_comm d⁻¹]
          exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hd_real)
        have h2 : |ε * a v| ≤ ε * M := by
          rw [abs_mul, abs_of_pos hε_pos]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun y ↦ |a y|) (fun _ _ ↦ abs_nonneg _) hvs) hε_pos.le
        linarith [neg_abs_le (ε * a v)]
    · have hsum_s : ∑ v ∈ s, (if v = x₁ then ε * r else (1 - ε * r) * d⁻¹ + ε * a v) =
          ∑ v ∈ s, ((1 - ε * r) * d⁻¹ + ε * a v) :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hv_ne : v ≠ x₁ := fun h ↦ hx₁_not (h ▸ hv)
          simp [hv_ne]
      rw [Finset.sum_insert hx₁_not]
      simp only [↓reduceIte]
      rw [hsum_s, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        ha_sum, mul_zero, add_zero]
      change ε * r + d * ((1 - ε * r) * d⁻¹) = 1
      field_simp [hd_real.ne']
      ring
    · have hsum_s : ∑ v ∈ s, (if v = x₁ then ε * r else (1 - ε * r) * d⁻¹ + ε * a v) • v =
          ∑ v ∈ s, ((1 - ε * r) * d⁻¹ + ε * a v) • v :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hv_ne : v ≠ x₁ := fun h ↦ hx₁_not (h ▸ hv)
          simp [hv_ne]
      rw [Finset.sum_insert hx₁_not]
      simp only [↓reduceIte]
      rw [hsum_s]
      have hsplit : ∑ v ∈ s, ((1 - ε * r) * d⁻¹ + ε * a v) • v = (1 - ε * r) • b + ε • u := by
        calc ∑ v ∈ s, ((1 - ε * r) * d⁻¹ + ε * a v) • v
            = ∑ v ∈ s, ((1 - ε * r) • (d⁻¹ • v) + ε • (a v • v)) :=
              Finset.sum_congr rfl fun v _ ↦ by rw [add_smul, mul_smul, mul_smul]
          _ = (1 - ε * r) • d⁻¹ • ∑ v ∈ s, v + ε • ∑ v ∈ s, a v • v := by
              rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
          _ = (1 - ε * r) • b + ε • u := by rw [ha_vec]
      rw [hsplit]
      simp only [p, u]
      module
  · rw [show insert x₂ (s : Set E) = (s₂ : Set E) by simp [s₂],
      mem_intrinsicInterior_convexHull_finset_iff hind₂]
    refine ⟨fun v ↦ if v = x₂ then ε else (1 - ε) * d⁻¹, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hvs
      · simpa using hε_pos
      · have hv_ne : v ≠ x₂ := fun h ↦ hx₂_not (h ▸ hvs)
        simpa [hv_ne] using mul_pos (sub_pos.2 hε_lt_one) (inv_pos.2 hd_real)
    · have hsum_s : ∑ v ∈ s, (if v = x₂ then ε else (1 - ε) * d⁻¹) =
          ∑ _ ∈ s, (1 - ε) * d⁻¹ :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hv_ne : v ≠ x₂ := fun h ↦ hx₂_not (h ▸ hv)
          simp [hv_ne]
      rw [Finset.sum_insert hx₂_not]
      simp only [↓reduceIte]
      rw [hsum_s, Finset.sum_const, nsmul_eq_mul]
      change ε + d * ((1 - ε) * d⁻¹) = 1
      field_simp [hd_real.ne']
      ring
    · have hsum_s : ∑ v ∈ s, (if v = x₂ then ε else (1 - ε) * d⁻¹) • v = (1 - ε) • b := by
        calc ∑ v ∈ s, (if v = x₂ then ε else (1 - ε) * d⁻¹) • v
            = ∑ v ∈ s, (1 - ε) • (d⁻¹ • v) :=
              Finset.sum_congr rfl fun v hv ↦ by
                have hv_ne : v ≠ x₂ := fun h ↦ hx₂_not (h ▸ hv)
                simp [hv_ne, mul_smul]
          _ = (1 - ε) • b := by rw [← Finset.smul_sum, ← Finset.smul_sum]
      rw [Finset.sum_insert hx₂_not]
      simp only [↓reduceIte]
      rw [hsum_s]
      exact add_comm _ _

/-- **Hyperplane simplex-cone relative-interior intersection (embedded-simplex form)**: if `H` is
an affine hyperplane in a finite-dimensional real normed space `E`, `σ ⊆ H` is an embedded simplex
with `Module.finrank ℝ E` extreme points, and `x₁, x₂` lie in a common open halfspace of `H`, then
the relative interiors of `convexHull ℝ (insert x₁ (σ.extremePoints ℝ))` and
`convexHull ℝ (insert x₂ (σ.extremePoints ℝ))` intersect. -/
theorem nonempty_inter_intrinsicInterior_convexHull_insert {H σ : Set E}
    (hH : IsAffineHyperplane H) (hσ : IsEmbeddedSimplex σ) (hσH : σ ⊆ H)
    (hcard : (σ.extremePoints ℝ).ncard = Module.finrank ℝ E) {x₁ x₂ : E}
    (hopen : ∃ S, IsOpenHalfspaceOf H S ∧ x₁ ∈ S ∧ x₂ ∈ S) :
    (intrinsicInterior ℝ (convexHull ℝ (insert x₁ (σ.extremePoints ℝ))) ∩
      intrinsicInterior ℝ (convexHull ℝ (insert x₂ (σ.extremePoints ℝ)))).Nonempty := by
  obtain ⟨s, hs_indep, rfl⟩ := hσ
  rw [extremePoints_convexHull_of_affineIndependent hs_indep] at hcard ⊢
  rw [Set.ncard_coe_finset] at hcard
  exact nonempty_inter_intrinsicInterior_convexHull_insert_finset hH hs_indep
    ((subset_convexHull ℝ (s : Set E)).trans hσH) hcard hopen

end SimplexConeIntersection

/-! ### Concrete planar benchmark and sharpness witnesses -/

section PlanarBenchmarks

/-- Cartesian point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

theorem planarPt_def (x y : ℝ) : planarPt x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =] theorem planarPt_zero (x y : ℝ) : planarPt x y 0 = x := rfl

@[simp, grind =] theorem planarPt_one (x y : ℝ) : planarPt x y 1 = y := rfl

@[simp]
theorem planarPt_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planarPt x₁ y₁ = planarPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

private def planarCoord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma planarCoord_apply (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    planarCoord i z = z i := rfl

/-- The four-vertex set `{(0, 0), (1, 0), (0, 1), (1, 1)}` of the unit square in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def unitSquareVertices : Set (EuclideanSpace ℝ (Fin 2)) :=
  {planarPt 0 0, planarPt 1 0, planarPt 0 1, planarPt 1 1}

theorem unitSquareVertices_def :
    unitSquareVertices = {planarPt 0 0, planarPt 1 0, planarPt 0 1, planarPt 1 1} := rfl

@[simp, grind =]
theorem mem_unitSquareVertices_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ unitSquareVertices ↔
      z = planarPt 0 0 ∨ z = planarPt 1 0 ∨ z = planarPt 0 1 ∨ z = planarPt 1 1 := Iff.rfl

/-- `unitSquareVertices` is a finite set. -/
theorem finite_unitSquareVertices : unitSquareVertices.Finite := by
  rw [unitSquareVertices_def]
  exact (((finite_singleton _).insert _).insert _).insert _

private lemma affineIndependent_planar_triple {p q r : EuclideanSpace ℝ (Fin 2)}
    (hdet : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0) :
    AffineIndependent ℝ ((↑) : ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) →
      EuclideanSpace ℝ (Fin 2)) := by
  classical
  have hpq : p ≠ q := by rintro rfl; simp at hdet
  have hpr : p ≠ r := by rintro rfl; simp at hdet
  have hqr : q ≠ r := by rintro rfl; apply hdet; ring
  rw [affineIndependent_iff]
  intro s w hw_sum hw_vec i hi
  let wp : ℝ := if ⟨p, by simp⟩ ∈ s then w ⟨p, by simp⟩ else 0
  let wq : ℝ := if ⟨q, by simp⟩ ∈ s then w ⟨q, by simp⟩ else 0
  let wr : ℝ := if ⟨r, by simp⟩ ∈ s then w ⟨r, by simp⟩ else 0
  have hcases : ∀ j : ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))),
      j = ⟨p, by simp⟩ ∨ j = ⟨q, by simp⟩ ∨ j = ⟨r, by simp⟩ := fun j ↦ by
    rcases j.property with h | h | h
    exacts [.inl (Subtype.ext h), .inr (.inl (Subtype.ext h)), .inr (.inr (Subtype.ext h))]
  let U : Finset ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) :=
    {⟨p, by simp⟩, ⟨q, by simp⟩, ⟨r, by simp⟩}
  have hsU : s ⊆ U := fun j _ ↦ by rcases hcases j with rfl | rfl | rfl <;> simp [U]
  have hne_pq : (⟨p, by simp⟩ : ({p, q, r} : Set _)) ≠ ⟨q, by simp⟩ :=
    fun h ↦ hpq (congrArg Subtype.val h)
  have hne_pr : (⟨p, by simp⟩ : ({p, q, r} : Set _)) ≠ ⟨r, by simp⟩ :=
    fun h ↦ hpr (congrArg Subtype.val h)
  have hne_qr : (⟨q, by simp⟩ : ({p, q, r} : Set _)) ≠ ⟨r, by simp⟩ :=
    fun h ↦ hqr (congrArg Subtype.val h)
  have hsum_U : wp + wq + wr = 0 := by
    have h1 : ∑ j ∈ U, (if j ∈ s then w j else 0) = 0 := by
      rw [← Finset.sum_subset hsU fun _ _ hnot ↦ by simp [hnot]]
      exact (Finset.sum_congr rfl fun j hj ↦ by simp [hj]).trans hw_sum
    rw [Finset.sum_insert (by simp [hne_pq, hne_pr]), Finset.sum_pair hne_qr] at h1
    dsimp [wp, wq, wr]; linarith
  have hvec_U : wp • p + wq • q + wr • r = 0 := by
    have h1 : ∑ j ∈ U, (if j ∈ s then w j else 0) • (j : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [← Finset.sum_subset hsU fun _ _ hnot ↦ by simp [hnot]]
      exact (Finset.sum_congr rfl fun j hj ↦ by simp [hj]).trans hw_vec
    rw [Finset.sum_insert (by simp [hne_pq, hne_pr]), Finset.sum_pair hne_qr] at h1
    simpa [wp, wq, wr, add_assoc] using h1
  have hc0 : wp * p 0 + wq * q 0 + wr * r 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec_U
  have hc1 : wp * p 1 + wq * q 1 + wr * r 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec_U
  have hwp : wp = -wq - wr := by linarith
  have eq0 : wq * (q 0 - p 0) + wr * (r 0 - p 0) = 0 := by rw [hwp] at hc0; linarith
  have eq1 : wq * (q 1 - p 1) + wr * (r 1 - p 1) = 0 := by rw [hwp] at hc1; linarith
  have hwq0 : wq = 0 := by
    have hmul : wq * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) =
        (wq * (q 0 - p 0) + wr * (r 0 - p 0)) * (r 1 - p 1) -
          (wq * (q 1 - p 1) + wr * (r 1 - p 1)) * (r 0 - p 0) := by ring
    rw [eq0, eq1, zero_mul, zero_mul, sub_self] at hmul
    exact (mul_eq_zero.1 hmul).resolve_right hdet
  have hwr0 : wr = 0 := by
    have hmul : wr * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) =
        (wq * (q 1 - p 1) + wr * (r 1 - p 1)) * (q 0 - p 0) -
          (wq * (q 0 - p 0) + wr * (r 0 - p 0)) * (q 1 - p 1) := by ring
    rw [eq0, eq1, zero_mul, zero_mul, sub_self] at hmul
    exact (mul_eq_zero.1 hmul).resolve_right hdet
  have hwp0 : wp = 0 := by linarith
  rcases hcases i with rfl | rfl | rfl
  exacts [by simpa [wp, hi] using hwp0, by simpa [wq, hi] using hwq0, by simpa [wr, hi] using hwr0]

private lemma affineIndependent_lowerSquare :
    AffineIndependent ℝ
      ((↑) : ({planarPt 0 0, planarPt 1 0, planarPt 1 1} : Set (EuclideanSpace ℝ (Fin 2))) →
        EuclideanSpace ℝ (Fin 2)) :=
  affineIndependent_planar_triple (by norm_num)

private lemma affineIndependent_upperSquare :
    AffineIndependent ℝ
      ((↑) : ({planarPt 0 0, planarPt 0 1, planarPt 1 1} : Set (EuclideanSpace ℝ (Fin 2))) →
        EuclideanSpace ℝ (Fin 2)) :=
  affineIndependent_planar_triple (by norm_num)

private def diagLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := planarCoord 0 - planarCoord 1

private lemma diagLin_ne_zero : diagLin ≠ 0 := fun h ↦ by
  simpa [diagLin] using LinearMap.congr_fun h (planarPt 1 0)

/-- The explicit two-triangle geometric simplicial complex triangulating the unit square
`[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)` along the main diagonal from `(0, 0)` to `(1, 1)`.
-/
@[expose]
def unitSquareTriangulation : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) where
  faces := {s | s.Nonempty ∧
    ((s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {planarPt 0 0, planarPt 1 0, planarPt 1 1} ∨
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {planarPt 0 0, planarPt 0 1, planarPt 1 1})}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hsub⟩
    exact ⟨hs, fun t hts ht ↦ ⟨ht, hsub.imp (fun h ↦ (Finset.coe_subset.2 hts).trans h)
      (fun h ↦ (Finset.coe_subset.2 hts).trans h)⟩⟩
  indep := by
    rintro s ⟨-, hsub | hsub⟩
    exacts [affineIndependent_finset_of_subset affineIndependent_lowerSquare hsub,
      affineIndependent_finset_of_subset affineIndependent_upperSquare hsub]
  inter_subset_convexHull := by
    rintro s t ⟨-, hs⟩ ⟨-, ht⟩
    have cross : ∀ {u v : Set (EuclideanSpace ℝ (Fin 2))},
        u ⊆ {planarPt 0 0, planarPt 1 0, planarPt 1 1} →
        v ⊆ {planarPt 0 0, planarPt 0 1, planarPt 1 1} →
        convexHull ℝ u ∩ convexHull ℝ v ⊆ convexHull ℝ (u ∩ v) := by
      intro u v hu hv z ⟨hzu, hzv⟩
      set D : Set (EuclideanSpace ℝ (Fin 2)) := {w | diagLin w = 0}
      have hu_half : convexHull ℝ u ⊆ {w | 0 ≤ diagLin w} := by
        refine convexHull_min (hu.trans ?_) ((convex_Ici 0).linear_preimage diagLin)
        rintro w (rfl | rfl | rfl) <;> simp [diagLin]
      have hv_half : convexHull ℝ v ⊆ {w | diagLin w ≤ 0} := by
        refine convexHull_min (hv.trans ?_) ((convex_Iic 0).linear_preimage diagLin)
        rintro w (rfl | rfl | rfl) <;> simp [diagLin]
      have hzD : z ∈ D := le_antisymm (hv_half hzv) (hu_half hzu)
      have hzu' := (isClosedHalfspaceOf_ge diagLin_ne_zero 0).isExtreme.convexHull_inter_subset
        hu_half ⟨hzu, hzD⟩
      have hzv' := (isClosedHalfspaceOf_le diagLin_ne_zero 0).isExtreme.convexHull_inter_subset
        hv_half ⟨hzv, hzD⟩
      have hvD_sub : v ∩ D ⊆ {planarPt 0 0, planarPt 1 0, planarPt 1 1} := by
        rintro w ⟨hwv, hwD⟩
        rcases hv hwv with rfl | rfl | rfl
        exacts [.inl rfl, by simp [D, diagLin] at hwD, .inr (.inr rfl)]
      have hsub_uv : (u ∩ D) ∩ (v ∩ D) ⊆ u ∩ v := fun _ hw ↦ ⟨hw.1.1, hw.2.1⟩
      exact convexHull_mono hsub_uv
        (convexHull_inter_convexHull_subset_of_affineIndependent affineIndependent_lowerSquare
          (inter_subset_left.trans hu) hvD_sub ⟨hzu', hzv'⟩)
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact convexHull_inter_convexHull_subset_of_affineIndependent affineIndependent_lowerSquare
        hs ht
    · exact cross hs ht
    · intro z ⟨hzs, hzt⟩
      have hts_sub : (t : Set (EuclideanSpace ℝ (Fin 2))) ∩ (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          (s : Set (EuclideanSpace ℝ (Fin 2))) ∩ (t : Set (EuclideanSpace ℝ (Fin 2))) :=
        fun _ ⟨hwt, hws⟩ ↦ ⟨hws, hwt⟩
      exact convexHull_mono hts_sub (cross ht hs ⟨hzt, hzs⟩)
    · exact convexHull_inter_convexHull_subset_of_affineIndependent affineIndependent_upperSquare
        hs ht

/-- Definitional face characterization of `unitSquareTriangulation`. -/
theorem unitSquareTriangulation_def :
    unitSquareTriangulation.faces = {s : Finset (EuclideanSpace ℝ (Fin 2)) | s.Nonempty ∧
      ((s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {planarPt 0 0, planarPt 1 0, planarPt 1 1} ∨
        (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {planarPt 0 0, planarPt 0 1, planarPt 1 1})} :=
  rfl

/-- Simp characterization of the faces of `unitSquareTriangulation`. -/
@[simp, grind =]
theorem faces_unitSquareTriangulation :
    unitSquareTriangulation.faces = {s : Finset (EuclideanSpace ℝ (Fin 2)) | s.Nonempty ∧
      ((s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {planarPt 0 0, planarPt 1 0, planarPt 1 1} ∨
        (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {planarPt 0 0, planarPt 0 1, planarPt 1 1})} :=
  rfl

private lemma combo3_mem_convexHull {s : Set (EuclideanSpace ℝ (Fin 2))}
    {p q r : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ s := by
  have hsum := (convex_convexHull ℝ s).sum_mem (t := Finset.univ)
    (w := ![a, b, c]) (z := ![p, q, r])
    (fun i _ ↦ by fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three, add_assoc] using habc)
    (fun i _ ↦ subset_convexHull ℝ s (by fin_cases i <;> assumption))
  simpa [Fin.sum_univ_three, add_assoc] using hsum

/-- `unitSquareTriangulation` is a point-set triangulation of `unitSquareVertices`. -/
theorem isPointTriangulation_unitSquareTriangulation :
    SimplicialComplex.IsPointTriangulation unitSquareTriangulation unitSquareVertices := by
  rw [SimplicialComplex.isPointTriangulation_iff_of_finite finite_unitSquareVertices]
  have hvert : unitSquareTriangulation.vertices = unitSquareVertices := by
    ext z
    simp only [_root_.Geometry.SimplicialComplex.mem_vertices, faces_unitSquareTriangulation,
      Set.mem_ofPred_eq, Finset.singleton_nonempty, Finset.coe_singleton, singleton_subset_iff,
      true_and, mem_insert_iff, mem_singleton_iff, mem_unitSquareVertices_iff]
    tauto
  refine ⟨hvert, Subset.antisymm ?_ ?_⟩
  · refine iUnion₂_subset fun s hs ↦ convexHull_mono ?_
    rw [← hvert, unitSquareTriangulation.vertices_eq]
    exact subset_biUnion_of_mem hs
  · have hbox : convexHull ℝ unitSquareVertices ⊆
        {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1} := by
      refine convexHull_min (by rintro z (rfl | rfl | rfl | rfl) <;> simp) ?_
      rintro x ⟨hx0, hx1, hx2, hx3⟩ y ⟨hy0, hy1, hy2, hy3⟩ a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩
    intro z hz
    obtain ⟨hx0, hx1, hy0, hy1⟩ := hbox hz
    classical
    rcases le_total (z 1) (z 0) with hyx | hxy
    · let s : Finset (EuclideanSpace ℝ (Fin 2)) := {planarPt 0 0, planarPt 1 0, planarPt 1 1}
      refine _root_.Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, ⟨by simp [s], .inl fun w hw ↦ by
        simpa [s] using hw⟩, ?_⟩
      have hcomb : (1 - z 0) • planarPt 0 0 + (z 0 - z 1) • planarPt 1 0 + z 1 • planarPt 1 1 =
          z := by ext i; fin_cases i <;> simp
      rw [← hcomb]
      exact combo3_mem_convexHull (by simp [s]) (by simp [s]) (by simp [s])
        (by linarith) (by linarith) hy0 (by ring)
    · let s : Finset (EuclideanSpace ℝ (Fin 2)) := {planarPt 0 0, planarPt 0 1, planarPt 1 1}
      refine _root_.Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, ⟨by simp [s], .inr fun w hw ↦ by
        simpa [s] using hw⟩, ?_⟩
      have hcomb : (1 - z 1) • planarPt 0 0 + (z 1 - z 0) • planarPt 0 1 + z 0 • planarPt 1 1 =
          z := by ext i; fin_cases i <;> simp
      rw [← hcomb]
      exact combo3_mem_convexHull (by simp [s]) (by simp [s]) (by simp [s])
        (by linarith) (by linarith) hx0 (by ring)

/-- The `x`-axis `{z | z 1 = 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def planarXAxis : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 1 = 0}

theorem planarXAxis_def : planarXAxis = {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0} := rfl

@[simp, grind =]
theorem mem_planarXAxis_iff {z : EuclideanSpace ℝ (Fin 2)} : z ∈ planarXAxis ↔ z 1 = 0 := Iff.rfl

/-- The closed upper halfplane `{z | 0 ≤ z 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def planarUpperClosedHalfspace : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 1}

theorem planarUpperClosedHalfspace_def :
    planarUpperClosedHalfspace = {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} := rfl

@[simp, grind =]
theorem mem_planarUpperClosedHalfspace_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ planarUpperClosedHalfspace ↔ 0 ≤ z 1 := Iff.rfl

/-- The open upper halfplane `{z | 0 < z 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def planarUpperOpenHalfspace : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 1}

theorem planarUpperOpenHalfspace_def :
    planarUpperOpenHalfspace = {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} := rfl

@[simp, grind =]
theorem mem_planarUpperOpenHalfspace_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ planarUpperOpenHalfspace ↔ 0 < z 1 := Iff.rfl

/-- The open lower halfplane `{z | z 1 < 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def planarLowerOpenHalfspace : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 1 < 0}

theorem planarLowerOpenHalfspace_def :
    planarLowerOpenHalfspace = {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} := rfl

@[simp, grind =]
theorem mem_planarLowerOpenHalfspace_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ planarLowerOpenHalfspace ↔ z 1 < 0 := Iff.rfl

private lemma planarCoord_one_ne_zero : planarCoord 1 ≠ 0 := fun h ↦ by
  simpa using LinearMap.congr_fun h (planarPt 0 1)

/-- `planarXAxis` is an affine hyperplane in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isAffineHyperplane_planarXAxis : IsAffineHyperplane planarXAxis :=
  ⟨planarCoord 1, 0, planarCoord_one_ne_zero, rfl⟩

/-- `planarUpperClosedHalfspace` is a closed halfspace bounded by `planarXAxis`. -/
theorem isClosedHalfspaceOf_planarXAxis_upper :
    IsClosedHalfspaceOf planarXAxis planarUpperClosedHalfspace :=
  isClosedHalfspaceOf_ge planarCoord_one_ne_zero 0

/-- `planarUpperOpenHalfspace` is an open halfspace bounded by `planarXAxis`. -/
theorem isOpenHalfspaceOf_planarXAxis_upper :
    IsOpenHalfspaceOf planarXAxis planarUpperOpenHalfspace :=
  isOpenHalfspaceOf_gt planarCoord_one_ne_zero 0

/-- `planarLowerOpenHalfspace` is an open halfspace bounded by `planarXAxis`. -/
theorem isOpenHalfspaceOf_planarXAxis_lower :
    IsOpenHalfspaceOf planarXAxis planarLowerOpenHalfspace :=
  isOpenHalfspaceOf_lt planarCoord_one_ne_zero 0

/-- The intersection of `unitSquareVertices` with `planarXAxis` is `{(0, 0), (1, 0)}`. -/
theorem unitSquareVertices_inter_planarXAxis :
    unitSquareVertices ∩ planarXAxis = {planarPt 0 0, planarPt 1 0} := by
  ext z
  simp only [mem_inter_iff, mem_unitSquareVertices_iff, mem_planarXAxis_iff, mem_insert_iff,
    mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, hz⟩ <;> simp at hz ⊢, by rintro (rfl | rfl) <;> simp⟩

/-- **Supporting-hyperplane restriction witness**: restricting `unitSquareTriangulation` to
`unitSquareVertices ∩ planarXAxis` yields a point-set triangulation of `{(0, 0), (1, 0)}`. -/
theorem isPointTriangulation_restrict_unitSquareTriangulation_planarXAxis :
    SimplicialComplex.IsPointTriangulation
      (unitSquareTriangulation.restrict (unitSquareVertices ∩ planarXAxis))
      {planarPt 0 0, planarPt 1 0} := by
  have hsub : unitSquareVertices ⊆ planarUpperClosedHalfspace := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp
  simpa [unitSquareVertices_inter_planarXAxis] using
    SimplicialComplex.IsPointTriangulation.restrict_inter_hyperplane
      isPointTriangulation_unitSquareTriangulation
      isClosedHalfspaceOf_planarXAxis_upper hsub

/-- The embedded `1`-simplex `[(0, 0), (1, 0)]` lying in `planarXAxis`. -/
@[expose]
def unitXSegment : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {planarPt 0 0, planarPt 1 0}

theorem unitXSegment_def :
    unitXSegment = convexHull ℝ ({planarPt 0 0, planarPt 1 0} : Set (EuclideanSpace ℝ (Fin 2))) :=
  rfl

private lemma affineIndependent_unitXPair :
    AffineIndependent ℝ ((↑) : ({planarPt 0 0, planarPt 1 0} : Set (EuclideanSpace ℝ (Fin 2))) →
      EuclideanSpace ℝ (Fin 2)) :=
  affineIndependent_lowerSquare.mono fun x hx ↦ by
    rcases hx with rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl)]

/-- `unitXSegment` is an embedded simplex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isEmbeddedSimplex_unitXSegment : IsEmbeddedSimplex unitXSegment := by
  classical
  exact ⟨{planarPt 0 0, planarPt 1 0},
    affineIndependent_finset_of_subset affineIndependent_unitXPair (by simp),
    by simp [unitXSegment]⟩

/-- The extreme points of `unitXSegment` are `(0, 0)` and `(1, 0)`. -/
theorem extremePoints_unitXSegment :
    unitXSegment.extremePoints ℝ = {planarPt 0 0, planarPt 1 0} := by
  classical
  simpa [unitXSegment] using extremePoints_convexHull_of_affineIndependent
    (s := ({planarPt 0 0, planarPt 1 0} : Finset (EuclideanSpace ℝ (Fin 2))))
    (affineIndependent_finset_of_subset affineIndependent_unitXPair (by simp))

/-- `unitXSegment` has `2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))` extreme points. -/
theorem ncard_extremePoints_unitXSegment :
    (unitXSegment.extremePoints ℝ).ncard = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [extremePoints_unitXSegment, Set.ncard_pair (by simp), finrank_euclideanSpace_fin]

/-- **Positive planar witness for `nonempty_inter_intrinsicInterior_convexHull_insert`**: the
points `(0, 1)` and `(1, 1)` lie in the common open upper halfplane `planarUpperOpenHalfspace` of
`planarXAxis`, so the relative interiors of the two triangles over `unitXSegment` intersect. -/
theorem nonempty_inter_intrinsicInterior_planar_same_halfspace :
    (intrinsicInterior ℝ (convexHull ℝ (insert (planarPt 0 1) (unitXSegment.extremePoints ℝ))) ∩
      intrinsicInterior ℝ
        (convexHull ℝ (insert (planarPt 1 1) (unitXSegment.extremePoints ℝ)))).Nonempty := by
  have hsub : unitXSegment ⊆ planarXAxis :=
    convexHull_min (by rintro z (rfl | rfl) <;> simp) isAffineHyperplane_planarXAxis.convex
  exact nonempty_inter_intrinsicInterior_convexHull_insert isAffineHyperplane_planarXAxis
    isEmbeddedSimplex_unitXSegment hsub ncard_extremePoints_unitXSegment
    ⟨planarUpperOpenHalfspace, isOpenHalfspaceOf_planarXAxis_upper, by simp, by simp⟩

/-- `(0, 1)` and `(0, -1)` lie in opposite open halfspaces of `planarXAxis`, hence no open
halfspace of `planarXAxis` contains both. -/
theorem not_exists_isOpenHalfspaceOf_planarXAxis_opposite :
    ¬ ∃ S, IsOpenHalfspaceOf planarXAxis S ∧ planarPt 0 1 ∈ S ∧ planarPt 0 (-1) ∈ S := by
  have hiff := exists_isOpenHalfspaceOf_setOf_eq_iff_mul_pos planarCoord_one_ne_zero (c := 0)
    (x₁ := planarPt 0 1) (x₂ := planarPt 0 (-1))
  rw [show {x : EuclideanSpace ℝ (Fin 2) | planarCoord 1 x = 0} = planarXAxis from rfl] at hiff
  rw [hiff]; norm_num

/-- **Opposite-halfspace sharpness witness for
`nonempty_inter_intrinsicInterior_convexHull_insert`**: when `x₁ = (0, 1)` and `x₂ = (0, -1)` lie
in opposite open halfspaces of `planarXAxis`, the relative interiors of the two triangles over
`unitXSegment` are disjoint. -/
theorem disjoint_intrinsicInterior_planar_opposite_halfspaces :
    Disjoint
      (intrinsicInterior ℝ (convexHull ℝ (insert (planarPt 0 1) (unitXSegment.extremePoints ℝ))))
      (intrinsicInterior ℝ
        (convexHull ℝ (insert (planarPt 0 (-1)) (unitXSegment.extremePoints ℝ)))) := by
  classical
  rw [extremePoints_unitXSegment]
  refine Set.disjoint_left.2 fun z hz₁ hz₂ ↦ ?_
  let s₁ : Finset (EuclideanSpace ℝ (Fin 2)) := {planarPt 0 1, planarPt 0 0, planarPt 1 0}
  let s₂ : Finset (EuclideanSpace ℝ (Fin 2)) := {planarPt 0 (-1), planarPt 0 0, planarPt 1 0}
  have hind₁ : AffineIndependent ℝ ((↑) : s₁ → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_finset_of_subset
      (affineIndependent_planar_triple
        (p := planarPt 0 1) (q := planarPt 0 0) (r := planarPt 1 0) (by norm_num)) (by simp [s₁])
  have hind₂ : AffineIndependent ℝ ((↑) : s₂ → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_finset_of_subset
      (affineIndependent_planar_triple
        (p := planarPt 0 (-1)) (q := planarPt 0 0) (r := planarPt 1 0) (by norm_num)) (by simp [s₂])
  have hz₁' : z ∈ intrinsicInterior ℝ (convexHull ℝ (s₁ : Set _)) := by simpa [s₁] using hz₁
  have hz₂' : z ∈ intrinsicInterior ℝ (convexHull ℝ (s₂ : Set _)) := by simpa [s₂] using hz₂
  obtain ⟨w₁, hw₁_pos, -, hw₁_vec⟩ := (mem_intrinsicInterior_convexHull_finset_iff hind₁).1 hz₁'
  obtain ⟨w₂, hw₂_pos, -, hw₂_vec⟩ := (mem_intrinsicInterior_convexHull_finset_iff hind₂).1 hz₂'
  have hy₁ : 0 < z 1 := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw₁_vec
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one, mul_one, mul_zero,
      add_zero] at hc
    linarith [hw₁_pos (planarPt 0 1) (by simp [s₁])]
  have hy₂ : z 1 < 0 := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw₂_vec
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one, mul_neg, mul_one,
      mul_zero, add_zero] at hc
    linarith [hw₂_pos (planarPt 0 (-1)) (by simp [s₂])]
  linarith

end PlanarBenchmarks

end PaperLib.Geometry

module

public import PaperLib.Geometry.DiscreteConformal.VertexScaling
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
public import TauCeti.Analysis.Green.Affine.Triangle

import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Green.Polygonal.Basic

/-!
# Geodesic Embeddings of Triangulated Surfaces

This module develops the geometry of straight-line geodesic embeddings and geodesic
homeomorphisms $\varphi : |T| \to E$ of abstract simplicial complexes into real inner product
spaces $E$, including realized open/closed simplices and stars, affine independence of triangles,
induced piecewise-linear metrics, planar triangle convex hulls and interiors, and 2D Lebesgue area.

Local star geometry, interior flatness, degree bounds, and global properties of planar geodesic
homeomorphisms are developed in `PaperLib.Geometry.DiscreteConformal.GeodesicStar`.

## Main declarations

- `DiscreteConformal.openSimplex`, `DiscreteConformal.closedStar`,
  `DiscreteConformal.isCompact_closedStar`,
  `DiscreteConformal.closedStar_eq_iUnion_closedSimplex`,
  `DiscreteConformal.connected_oneSkeleton_of_connectedSpace`.
- `DiscreteConformal.IsGeodesicEmbedding`, `DiscreteConformal.IsGeodesicHomeomorphism`,
  `DiscreteConformal.IsGeodesicHomeomorphism.toHomeomorph`, `DiscreteConformal.inducedMetric`.
- `DiscreteConformal.IsGeodesicEmbedding.affineIndependent_triangle`,
  `DiscreteConformal.IsGeodesicEmbedding.isPLMetric_inducedMetric`.
- `DiscreteConformal.triBaryPoint`, `DiscreteConformal.triBaryPoint_apply`,
  `DiscreteConformal.continuous_triBaryPoint`,
  `DiscreteConformal.IsGeodesicEmbedding.triangleDet_ne_zero`,
  `DiscreteConformal.IsGeodesicEmbedding.half_abs_triangleDet_eq_triArea`.
- `DiscreteConformal.IsGeodesicEmbedding.image_openSimplex_eq_interior_convexHull`,
  `DiscreteConformal.IsGeodesicEmbedding.image_closedSimplex_eq_convexHull`,
  `DiscreteConformal.IsGeodesicEmbedding.disjoint_interior_convexHull_of_ne`,
  `DiscreteConformal.IsGeodesicEmbedding.volume_image_closedSimplex`,
  `DiscreteConformal.IsGeodesicEmbedding.volume_image_edge_eq_zero`.
-/

@[expose] public section

namespace DiscreteConformal

open PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Real

/-! ### 1. Open Simplices, Vertex Stars, Geodesic Embeddings, and Induced Metrics -/

section StarsAndEmbeddings

variable {V : Type*}

/-- The realized open simplex in `T.Realization` consisting of points with exact barycentric
support `σ`. -/
def openSimplex (T : AbstractSimplicialComplex V) (σ : Finset V) : Set T.Realization :=
  {x : T.Realization | x.val.support = σ}

lemma openSimplex_def (T : AbstractSimplicialComplex V) (σ : Finset V) :
    openSimplex T σ = {x : T.Realization | x.val.support = σ} := rfl

@[simp, grind =] lemma mem_openSimplex_iff {T : AbstractSimplicialComplex V} {σ : Finset V}
    {x : T.Realization} : x ∈ openSimplex T σ ↔ x.val.support = σ := Iff.rfl

lemma openSimplex_subset_closedSimplex (T : AbstractSimplicialComplex V) (σ : Finset V) :
    openSimplex T σ ⊆ closedSimplex T σ := fun _ hx ↦ hx.subset

lemma disjoint_openSimplex_of_ne (T : AbstractSimplicialComplex V) {σ τ : Finset V} (h : σ ≠ τ) :
    Disjoint (openSimplex T σ) (openSimplex T τ) :=
  Set.disjoint_left.mpr fun _ hxσ hxτ ↦ h (hxσ.symm.trans hxτ)

/-- The geometric closed star of vertex `i` in `T.Realization`, defined without `[DecidableEq V]`.
-/
def closedStar (T : AbstractSimplicialComplex V) (i : V) : Set T.Realization :=
  {x : T.Realization | ∃ σ ∈ T, i ∈ σ ∧ x.val.support ⊆ σ}

lemma closedStar_def (T : AbstractSimplicialComplex V) (i : V) :
    closedStar T i = {x : T.Realization | ∃ σ ∈ T, i ∈ σ ∧ x.val.support ⊆ σ} := rfl

@[simp, grind =] lemma mem_closedStar_iff {T : AbstractSimplicialComplex V} {i : V}
    {x : T.Realization} : x ∈ closedStar T i ↔ ∃ σ ∈ T, i ∈ σ ∧ x.val.support ⊆ σ := Iff.rfl

/-- Every point of `T.openStarRealization i` lies in `closedStar T i`. -/
theorem openStarRealization_subset_closedStar (T : AbstractSimplicialComplex V) (i : V) :
    T.openStarRealization i ⊆ closedStar T i := fun x hx ↦
  ⟨x.val.support, support_mem T x, T.mem_openStarRealization_iff_mem_support.mp hx,
    Finset.Subset.rfl⟩

lemma vertex_mem_openStarRealization (T : AbstractSimplicialComplex V) (i : V) :
    T.vertex i ∈ T.openStarRealization i := by simp [T.mem_openStarRealization]

lemma vertex_mem_closedStar (T : AbstractSimplicialComplex V) (i : V) :
    T.vertex i ∈ closedStar T i :=
  openStarRealization_subset_closedStar T i (vertex_mem_openStarRealization T i)

/-- The closed star of `i` is the union of all closed simplices of faces containing `i`. -/
theorem closedStar_eq_iUnion_closedSimplex (T : AbstractSimplicialComplex V) (i : V) :
    closedStar T i = ⋃ σ : {σ : Finset V // σ ∈ T ∧ i ∈ σ}, closedSimplex T σ.val := by
  ext x; simp [mem_closedStar_iff, mem_closedSimplex_iff, and_assoc]

/-- The closed star of a vertex with finite link is compact in `T.Realization`. -/
theorem isCompact_closedStar {T : AbstractSimplicialComplex V} {i : V}
    (hfin : (T.vertexLink i).IsFinite) : IsCompact (closedStar T i) := by
  classical
  have hsub : {σ : Finset V | σ ∈ T ∧ i ∈ σ} ⊆
      ((insert i hfin.toFinset).powerset : Set (Finset V)) := by
    intro σ ⟨hσ, hi⟩; rw [Finset.mem_coe, Finset.mem_powerset]; intro v hv
    rcases eq_or_ne v i with rfl | hvi
    · exact Finset.mem_insert_self v _
    · refine Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ?_)
      rw [T.mem_vertices_vertexLink_iff, AbstractSimplicialComplex.oneSkeleton_adj]
      exact ⟨hvi.symm, (T.isRelLowerSet_faces hσ).2 (by simp [Finset.insert_subset_iff, hi, hv])
        (Finset.insert_nonempty _ _)⟩
  have hSfin : {σ : Finset V | σ ∈ T ∧ i ∈ σ}.Finite :=
    ((insert i hfin.toFinset).powerset.finite_toSet).subset hsub
  have _ : Finite {σ : Finset V // σ ∈ T ∧ i ∈ σ} := hSfin.to_subtype
  rw [closedStar_eq_iUnion_closedSimplex]
  exact isCompact_iUnion fun σ ↦ isCompact_closedSimplex σ.property.1

/-- If the weak geometric realization `T.Realization` is connected, then the $1$-skeleton
`T.oneSkeleton` is a connected graph. -/
theorem connected_oneSkeleton_of_connectedSpace {T : AbstractSimplicialComplex V}
    [ConnectedSpace T.Realization] : T.oneSkeleton.Connected := by
  classical
  have hne : Nonempty V := by
    obtain ⟨x⟩ := (inferInstance : Nonempty T.Realization)
    obtain ⟨v, -⟩ := T.exists_mem_openStarRealization x
    exact ⟨v⟩
  refine ⟨fun u v ↦ ?_⟩
  let C : Set V := {w : V | T.oneSkeleton.Reachable u w}
  let U₁ : Set T.Realization := ⋃ w ∈ C, T.openStarRealization w
  let U₂ : Set T.Realization := ⋃ w ∈ Cᶜ, T.openStarRealization w
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun w _ ↦ T.isOpen_openStarRealization w
  have hU₂_open : IsOpen U₂ := isOpen_biUnion fun w _ ↦ T.isOpen_openStarRealization w
  have hU₁_ne : U₁.Nonempty :=
    ⟨T.vertex u,
      Set.mem_biUnion (SimpleGraph.Reachable.refl u) (vertex_mem_openStarRealization T u)⟩
  have hcover : U₁ ∪ U₂ = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨w, hw⟩ := T.exists_mem_openStarRealization x
    by_cases hwC : w ∈ C
    · exact Or.inl (Set.mem_biUnion hwC hw)
    · exact Or.inr (Set.mem_biUnion hwC hw)
  have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨w₁, hw₁C, hxw₁⟩ := Set.mem_iUnion₂.mp hx₁
    obtain ⟨w₂, hw₂C, hxw₂⟩ := Set.mem_iUnion₂.mp hx₂
    have hne12 : w₁ ≠ w₂ := fun h ↦ hw₂C (h ▸ hw₁C)
    have hsub : ({w₁, w₂} : Finset V) ⊆ x.val.support := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact T.mem_openStarRealization_iff_mem_support.mp hxw₁
      · exact T.mem_openStarRealization_iff_mem_support.mp hxw₂
    have hadj : T.oneSkeleton.Adj w₁ w₂ := AbstractSimplicialComplex.oneSkeleton_adj.mpr
      ⟨hne12, (T.isRelLowerSet_faces (support_mem T x)).2 hsub (Finset.insert_nonempty _ _)⟩
    exact hw₂C (hw₁C.trans hadj.reachable)
  have hU₂_empty : U₂ = ∅ := by
    by_contra hne2
    have hsub : (Set.univ : Set T.Realization) ⊆ U₁ ∪ U₂ := hcover.symm.subset
    have hleft := isPreconnected_univ.subset_left_of_subset_union hU₁_open hU₂_open hdisj hsub
      (by simpa [Set.univ_inter] using hU₁_ne)
    obtain ⟨x, hx₂⟩ := Set.ne_empty_iff_nonempty.mp hne2
    exact Set.disjoint_left.mp hdisj (hleft (Set.mem_univ x)) hx₂
  by_contra hv
  have hvU₂ : T.vertex v ∈ U₂ := Set.mem_biUnion hv (vertex_mem_openStarRealization T v)
  rw [hU₂_empty] at hvU₂; exact hvU₂

/-- A map `φ : T.Realization → E` is a geodesic embedding if it is a topological embedding sending
every closed $1$-simplex `{i, j}` onto the closed line segment `[φ(v_i), φ(v_j)]`. -/
def IsGeodesicEmbedding {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (T : AbstractSimplicialComplex V) (φ : T.Realization → E) : Prop :=
  Topology.IsEmbedding φ ∧
    ∀ (i j : V) (σ : Finset V), i ≠ j → σ ∈ T → (σ : Set V) = {i, j} →
      φ '' closedSimplex T σ = segment ℝ (φ (T.vertex i)) (φ (T.vertex j))

lemma isGeodesicEmbedding_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (T : AbstractSimplicialComplex V) (φ : T.Realization → E) :
    IsGeodesicEmbedding T φ ↔ Topology.IsEmbedding φ ∧
      ∀ (i j : V) (σ : Finset V), i ≠ j → σ ∈ T → (σ : Set V) = {i, j} →
        φ '' closedSimplex T σ = segment ℝ (φ (T.vertex i)) (φ (T.vertex j)) := Iff.rfl

@[simp, grind =]
lemma isGeodesicEmbedding_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → E} :
    IsGeodesicEmbedding T φ ↔ Topology.IsEmbedding φ ∧
      ∀ (i j : V) (σ : Finset V), i ≠ j → σ ∈ T → (σ : Set V) = {i, j} →
        φ '' closedSimplex T σ = segment ℝ (φ (T.vertex i)) (φ (T.vertex j)) := Iff.rfl

section GeodesicEmbeddingAPI
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable {T : AbstractSimplicialComplex V} {φ : T.Realization → E}

lemma IsGeodesicEmbedding.isEmbedding (hφ : IsGeodesicEmbedding T φ) :
    Topology.IsEmbedding φ := hφ.1

lemma IsGeodesicEmbedding.continuous (hφ : IsGeodesicEmbedding T φ) : Continuous φ :=
  hφ.1.continuous

lemma IsGeodesicEmbedding.injective (hφ : IsGeodesicEmbedding T φ) : Function.Injective φ :=
  hφ.1.injective

lemma IsGeodesicEmbedding.image_closedSimplex_edge (hφ : IsGeodesicEmbedding T φ)
    {i j : V} {σ : Finset V} (hij : i ≠ j) (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j}) :
    φ '' closedSimplex T σ = segment ℝ (φ (T.vertex i)) (φ (T.vertex j)) :=
  hφ.2 i j σ hij hσ hσ_eq

lemma IsGeodesicEmbedding.image_closedSimplex_pair [DecidableEq V] (hφ : IsGeodesicEmbedding T φ)
    {i j : V} (hij : i ≠ j) (hmem : ({i, j} : Finset V) ∈ T) :
    φ '' closedSimplex T {i, j} = segment ℝ (φ (T.vertex i)) (φ (T.vertex j)) :=
  hφ.2 i j {i, j} hij hmem (by simp)

lemma IsGeodesicEmbedding.image_closedSimplex_of_adj [DecidableEq V]
    (hφ : IsGeodesicEmbedding T φ) {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    φ '' closedSimplex T {i, j} = segment ℝ (φ (T.vertex i)) (φ (T.vertex j)) := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj] at hadj
  exact hφ.image_closedSimplex_pair hadj.1 hadj.2

/-- A surjective geodesic embedding `φ : T.Realization → E`. -/
def IsGeodesicHomeomorphism (T : AbstractSimplicialComplex V) (φ : T.Realization → E) : Prop :=
  IsGeodesicEmbedding T φ ∧ Function.Surjective φ

lemma isGeodesicHomeomorphism_def (T : AbstractSimplicialComplex V) (φ : T.Realization → E) :
    IsGeodesicHomeomorphism T φ ↔ IsGeodesicEmbedding T φ ∧ Function.Surjective φ := Iff.rfl

@[simp, grind =] lemma isGeodesicHomeomorphism_iff :
    IsGeodesicHomeomorphism T φ ↔ IsGeodesicEmbedding T φ ∧ Function.Surjective φ := Iff.rfl

lemma IsGeodesicHomeomorphism.isGeodesicEmbedding (hφ : IsGeodesicHomeomorphism T φ) :
    IsGeodesicEmbedding T φ := hφ.1

lemma IsGeodesicHomeomorphism.surjective (hφ : IsGeodesicHomeomorphism T φ) :
    Function.Surjective φ := hφ.2

lemma IsGeodesicHomeomorphism.bijective (hφ : IsGeodesicHomeomorphism T φ) :
    Function.Bijective φ := ⟨hφ.1.injective, hφ.2⟩

/-- The canonical homeomorphism `T.Realization ≃ₜ E` associated to a geodesic homeomorphism. -/
noncomputable def IsGeodesicHomeomorphism.toHomeomorph (hφ : IsGeodesicHomeomorphism T φ) :
    T.Realization ≃ₜ E :=
  hφ.1.isEmbedding.toHomeomorphOfSurjective hφ.2

@[simp, grind =] lemma IsGeodesicHomeomorphism.coe_toHomeomorph
    (hφ : IsGeodesicHomeomorphism T φ) : (hφ.toHomeomorph : T.Realization → E) = φ := rfl

@[simp, grind =] lemma IsGeodesicHomeomorphism.toHomeomorph_apply
    (hφ : IsGeodesicHomeomorphism T φ) (x : T.Realization) : hφ.toHomeomorph x = φ x := rfl

lemma IsGeodesicHomeomorphism.toHomeomorph_symm_apply_apply
    (hφ : IsGeodesicHomeomorphism T φ) (x : T.Realization) : hφ.toHomeomorph.symm (φ x) = x :=
  hφ.toHomeomorph.symm_apply_apply x

lemma IsGeodesicHomeomorphism.apply_toHomeomorph_symm_apply
    (hφ : IsGeodesicHomeomorphism T φ) (y : E) : φ (hφ.toHomeomorph.symm y) = y :=
  hφ.toHomeomorph.apply_symm_apply y

end GeodesicEmbeddingAPI

/-- The induced Euclidean edge-length function `‖φ (T.vertex i) - φ (T.vertex j)‖`. -/
noncomputable def inducedMetric {E : Type*} [SeminormedAddCommGroup E]
    (T : AbstractSimplicialComplex V) (φ : T.Realization → E) (i j : V) : ℝ :=
  ‖φ (T.vertex i) - φ (T.vertex j)‖

lemma inducedMetric_def {E : Type*} [SeminormedAddCommGroup E]
    (T : AbstractSimplicialComplex V) (φ : T.Realization → E) :
    inducedMetric T φ = fun i j ↦ ‖φ (T.vertex i) - φ (T.vertex j)‖ := rfl

@[simp, grind =] lemma inducedMetric_apply {E : Type*} [SeminormedAddCommGroup E]
    (T : AbstractSimplicialComplex V) (φ : T.Realization → E) (i j : V) :
    inducedMetric T φ i j = ‖φ (T.vertex i) - φ (T.vertex j)‖ := rfl

lemma inducedMetric_symm {E : Type*} [SeminormedAddCommGroup E]
    (T : AbstractSimplicialComplex V) (φ : T.Realization → E) (i j : V) :
    inducedMetric T φ i j = inducedMetric T φ j i := norm_sub_rev _ _

lemma inducedMetric_self {E : Type*} [SeminormedAddCommGroup E]
    (T : AbstractSimplicialComplex V) (φ : T.Realization → E) (i : V) :
    inducedMetric T φ i i = 0 := by simp [inducedMetric_apply]

lemma inducedMetric_nonneg {E : Type*} [SeminormedAddCommGroup E]
    (T : AbstractSimplicialComplex V) (φ : T.Realization → E) (i j : V) :
    0 ≤ inducedMetric T φ i j := norm_nonneg _

lemma IsGeodesicEmbedding.inducedMetric_pos_of_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i j : V} (hij : i ≠ j) : 0 < inducedMetric T φ i j :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hφ.injective.ne ((T.vertex_injective).ne hij)))

lemma IsGeodesicEmbedding.inducedMetric_pos_of_adj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    0 < inducedMetric T φ i j := hφ.inducedMetric_pos_of_ne hadj.ne

lemma IsGeodesicEmbedding.comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) (e : E ≃ₗᵢ[ℝ] F) : IsGeodesicEmbedding T (e ∘ φ) := by
  refine ⟨e.toHomeomorph.isEmbedding.comp hφ.isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  rw [Set.image_comp, hφ.image_closedSimplex_edge hij hσ hσ_eq]
  ext y; simp only [Set.mem_image, segment_eq_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by simp [map_add, map_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(1 - t) • φ (T.vertex i) + t • φ (T.vertex j), ⟨t, ht, rfl⟩, by simp [map_add, map_smul]⟩

lemma IsGeodesicHomeomorphism.comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) (e : E ≃ₗᵢ[ℝ] F) : IsGeodesicHomeomorphism T (e ∘ φ) :=
  ⟨hφ.1.comp_linearIsometryEquiv e, e.surjective.comp hφ.2⟩

lemma inducedMetric_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : AbstractSimplicialComplex V) (φ : T.Realization → E) (e : E ≃ₗᵢ[ℝ] F) :
    inducedMetric T (e ∘ φ) = inducedMetric T φ := by
  ext i j; simp only [inducedMetric_apply, Function.comp_apply, ← map_sub, e.norm_map]

end StarsAndEmbeddings

/-! ### 2. Affine Independence of Triangles and Induced PL Metrics -/

section AffineIndependenceAndPLMetric

variable {V : Type*}

private lemma not_mem_segment_of_geodesicEmbedding {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i j k : V} (htri : IsTriangle T i j k) :
    φ (T.vertex k) ∉ segment ℝ (φ (T.vertex i)) (φ (T.vertex j)) := by
  classical
  intro hmem
  rw [← hφ.image_closedSimplex_of_adj htri.adj_12] at hmem
  obtain ⟨x, hx, hfx⟩ := hmem
  have hxk : x = T.vertex k := hφ.injective hfx
  subst hxk
  have hk : k ∈ ({i, j} : Finset V) := (vertex_mem_closedSimplex_iff (T := T)).mp hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact htri.2.2.1 rfl
  · exact htri.2.1 rfl

/-- Under any geodesic embedding, the three vertices of every combinatorial triangle of `T` are
affinely independent over `ℝ`. -/
theorem IsGeodesicEmbedding.affineIndependent_triangle {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i j k : V} (htri : IsTriangle T i j k) :
    AffineIndependent ℝ ![φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg
  have hpair : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [hpair, Finset.sum_pair (by decide)] at hg
  set a := g ⟨1, by decide⟩; set b := g ⟨2, by decide⟩
  have hsum : a • (φ (T.vertex j) - φ (T.vertex i)) +
      b • (φ (T.vertex k) - φ (T.vertex i)) = 0 := hg
  have hij_ne : φ (T.vertex j) - φ (T.vertex i) ≠ 0 :=
    sub_ne_zero.mpr (hφ.injective.ne (T.vertex_injective.ne htri.1.symm))
  have hik_ne : φ (T.vertex k) - φ (T.vertex i) ≠ 0 :=
    sub_ne_zero.mpr (hφ.injective.ne (T.vertex_injective.ne htri.2.2.1))
  have ha0 : a = 0 := by
    by_contra ha
    have hb : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, zero_smul, add_zero] at hsum
      exact ha ((smul_eq_zero.mp hsum).resolve_right hij_ne)
    set t : ℝ := -a / b
    have ht_eq : φ (T.vertex k) - φ (T.vertex i) = t • (φ (T.vertex j) - φ (T.vertex i)) := by
      have h1 : b • (φ (T.vertex k) - φ (T.vertex i)) =
          (-a) • (φ (T.vertex j) - φ (T.vertex i)) := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
      calc φ (T.vertex k) - φ (T.vertex i)
          = b⁻¹ • (b • (φ (T.vertex k) - φ (T.vertex i))) := by rw [inv_smul_smul₀ hb]
        _ = t • (φ (T.vertex j) - φ (T.vertex i)) := by
            rw [h1, smul_smul]; congr 1; simp [t, div_eq_inv_mul]
    have ht0 : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
    have ht1 : t ≠ 1 := fun h1 ↦ by
      rw [h1, one_smul] at ht_eq
      exact htri.2.1 (T.vertex_injective (hφ.injective (sub_left_inj.mp ht_eq.symm)))
    have hk_eq : φ (T.vertex k) = φ (T.vertex i) + t • (φ (T.vertex j) - φ (T.vertex i)) := by
      rw [← ht_eq]; abel
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · have hden : 0 < 1 - t := by linarith
      refine not_mem_segment_of_geodesicEmbedding hφ htri.rot
        ⟨-t / (1 - t), 1 / (1 - t), div_nonneg (by linarith) hden.le,
          div_nonneg zero_le_one hden.le, by field_simp; ring, ?_⟩
      rw [hk_eq, smul_add, smul_smul, show 1 / (1 - t) * t = -(-t / (1 - t)) by field_simp,
        neg_smul]
      calc (-t / (1 - t)) • φ (T.vertex j) + ((1 / (1 - t)) • φ (T.vertex i) +
              -((-t / (1 - t)) • (φ (T.vertex j) - φ (T.vertex i))))
          = (1 / (1 - t) + -t / (1 - t)) • φ (T.vertex i) := by module
        _ = φ (T.vertex i) := by
            rw [show 1 / (1 - t) + -t / (1 - t) = 1 by field_simp; ring, one_smul]
    · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
      · refine not_mem_segment_of_geodesicEmbedding hφ htri
          ⟨1 - t, t, by linarith, ht_pos.le, by ring, ?_⟩
        rw [hk_eq]; module
      · refine not_mem_segment_of_geodesicEmbedding hφ htri.swap_23
          ⟨1 - t⁻¹, t⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ ht_gt1.le),
            inv_nonneg.mpr ht_pos.le, by ring, ?_⟩
        have hj_eq : φ (T.vertex j) =
            φ (T.vertex i) + t⁻¹ • (φ (T.vertex k) - φ (T.vertex i)) := by
          rw [ht_eq, inv_smul_smul₀ ht0]; abel
        rw [hj_eq]; module
  have hb0 : b = 0 := by
    rw [ha0, zero_smul, zero_add] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hik_ne
  rintro ⟨m, hm⟩; fin_cases m
  · exact absurd rfl hm
  · exact ha0
  · exact hb0

/-- The induced Euclidean edge-length function of any geodesic embedding into a real inner product
space is a piecewise-linear metric on `T`. -/
theorem IsGeodesicEmbedding.isPLMetric_inducedMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) : IsPLMetric T (inducedMetric T φ) := by
  refine ⟨inducedMetric_symm T φ, fun _ _ hadj ↦ hφ.inducedMetric_pos_of_adj hadj, ?_⟩
  intro i j k htri
  have haff := hφ.affineIndependent_triangle htri
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
    at haff
  set u : E := φ (T.vertex j) - φ (T.vertex i)
  set v : E := φ (T.vertex k) - φ (T.vertex i)
  have hu_pos : 0 < ‖u‖ := hφ.inducedMetric_pos_of_adj htri.adj_12.symm
  have hv_pos : 0 < ‖v‖ := hφ.inducedMetric_pos_of_adj htri.adj_13.symm
  have hcomb_ne : ‖v‖ • u + ‖u‖ • v ≠ 0 := by
    intro h0
    have h1 : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have := haff (fun m ↦ if m.val = 1 then ‖v‖ else ‖u‖)
      (by rw [h1, Finset.sum_pair (by decide)]; simpa [u, v, vsub_eq_sub] using h0) ⟨1, by decide⟩
    exact hv_pos.ne' (by simpa using this)
  have hsq_pos : 0 < ‖‖v‖ • u + ‖u‖ • v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcomb_ne)
  have hexp : ‖‖v‖ • u + ‖u‖ • v‖ ^ 2 = 2 * ‖u‖ * ‖v‖ * (‖u‖ * ‖v‖ + inner ℝ u v) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hv_pos.le,
      Real.norm_of_nonneg hu_pos.le, real_inner_smul_left, real_inner_smul_right]; ring
  have hinner : 0 < ‖u‖ * ‖v‖ + inner ℝ u v := by
    rw [hexp] at hsq_pos; nlinarith [mul_pos hu_pos hv_pos]
  have hsub_sq : ‖u - v‖ ^ 2 < (‖u‖ + ‖v‖) ^ 2 := by rw [norm_sub_sq_real]; linarith
  have hlt : ‖u - v‖ < ‖u‖ + ‖v‖ := by nlinarith [norm_nonneg (u - v), add_pos hu_pos hv_pos]
  rw [show inducedMetric T φ j k = ‖u - v‖ by simp only [inducedMetric_apply, u, v]; congr 1; abel,
    show inducedMetric T φ i j = ‖u‖ by rw [inducedMetric_symm, inducedMetric_apply],
    show inducedMetric T φ i k = ‖v‖ by rw [inducedMetric_symm, inducedMetric_apply]]
  exact hlt

end AffineIndependenceAndPLMetric

/-! ### 3. Planar Triangle Convex Hulls, Interiors, and Lebesgue Area -/

section PlanarTriangles

open MeasureTheory TauCeti.Green

variable {V : Type*}

private noncomputable def linearIsometryEquivComplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2) :
    E ≃ₗᵢ[ℝ] ℂ :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).equiv
    Complex.orthonormalBasisOneI (Equiv.refl _)

/-- Barycentric point in `T.Realization` on a combinatorial triangle `{i, j, k}` with weights
`(1 - a - b, a, b)`. -/
noncomputable def triBaryPoint {T : AbstractSimplicialComplex V}
    {i j k : V} (htri : IsTriangle T i j k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) : T.Realization := by
  classical
  have hσ : ({i, j, k} : Finset V) ∈ T := (isTriangle_iff.mp htri).2.2.2
  let f : V →₀ ℝ := (1 - a - b) • Finsupp.single i 1 + a • Finsupp.single j 1 +
    b • Finsupp.single k 1
  have hf_apply (v : V) : f v = (if i = v then 1 - a - b else 0) + (if j = v then a else 0) +
      (if k = v then b else 0) := by
    simp only [f, add_apply, smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, eq_comm (a := v) (b := i), eq_comm (a := v) (b := j),
      eq_comm (a := v) (b := k)]
  have hf_supp : f.support ⊆ {i, j, k} := fun v hv ↦ by
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact Finsupp.mem_support_iff.mp hv (by simp [hf_apply, Ne.symm hnot.1, Ne.symm hnot.2.1,
      Ne.symm hnot.2.2])
  have hf_mem : f ∈ convexHull ℝ
      ((({i, j, k} : Finset V).image (fun v ↦ Finsupp.single v (1 : ℝ))) : Set (V →₀ ℝ)) := by
    rw [Finset.coe_image, mem_standardSimplex_iff]
    refine ⟨fun v ↦ ?_, ?_, hf_supp⟩
    · rw [hf_apply]; split_ifs <;> linarith
    · rw [Finsupp.sum, Finset.sum_subset hf_supp (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_insert (by simp [htri.1, htri.2.2.1.symm]),
        Finset.sum_insert (by simp [htri.2.1]), Finset.sum_singleton]
      simp [hf_apply, htri.1, htri.1.symm, htri.2.1, htri.2.1.symm, htri.2.2.1, htri.2.2.1.symm]
  exact T.faceInclusion ⟨{i, j, k}, hσ⟩ ⟨f, hf_mem⟩

@[simp, grind =]
lemma triBaryPoint_apply [DecidableEq V] {T : AbstractSimplicialComplex V} {i j k : V}
    (htri : IsTriangle T i j k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (v : V) :
    (triBaryPoint htri ha hb hab).val v =
      (if i = v then 1 - a - b else 0) + (if j = v then a else 0) + (if k = v then b else 0) := by
  simp only [triBaryPoint, faceInclusion_val, add_apply, smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm (a := v) (b := i),
    eq_comm (a := v) (b := j), eq_comm (a := v) (b := k)]

/-- Continuity of `triBaryPoint` in continuous barycentric weight functions `(a, b)`. -/
theorem continuous_triBaryPoint {T : AbstractSimplicialComplex V} {i j k : V}
    (htri : IsTriangle T i j k) {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha_c : Continuous a) (hb_c : Continuous b) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hab : ∀ x, a x + b x ≤ 1) :
    Continuous (fun x ↦ triBaryPoint htri (ha x) (hb x) (hab x)) := by
  classical
  have hσ : ({i, j, k} : Finset V) ∈ T := (isTriangle_iff.mp htri).2.2.2
  refine (T.continuous_faceInclusion ⟨{i, j, k}, hσ⟩).comp ?_
  rw [continuous_induced_rng]; refine continuous_pi fun v ↦ ?_
  simp only [Function.comp_def, add_apply, smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  fun_prop

private lemma interior_standardTriangle_eq :
    interior standardTriangle = {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  refine Set.Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal (fun z hz ↦ mem_standardTriangle.mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hU_open)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hmem (w : ℂ) (hw : ‖w‖ < r) : z + w ∈ standardTriangle :=
    interior_subset (hr_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hw))
  have hr2 : 0 < r / 2 := half_pos hr_pos
  have h1 := (mem_standardTriangle.mp (hmem (-(r / 2 : ℝ) : ℂ) (by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr2.le]; linarith))).1
  have h2 := (mem_standardTriangle.mp (hmem (-(r / 2 : ℝ) * Complex.I) (by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr2.le, Complex.norm_I, mul_one]
    linarith))).2.1
  have h3 := (mem_standardTriangle.mp (hmem ((r / 2 : ℝ) : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hr2.le]; linarith))).2.2
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma standardTriangle_diff_interior :
    standardTriangle \ interior standardTriangle =
      segment ℝ (0 : ℂ) 1 ∪ segment ℝ (1 : ℂ) Complex.I ∪ segment ℝ Complex.I 0 := by
  ext z
  rw [Set.mem_sdiff, mem_standardTriangle, interior_standardTriangle_eq, Set.mem_ofPred_eq]
  simp only [Set.mem_union, segment_eq_image, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hre, him, hsum⟩, hnot⟩
    by_cases h1 : z.im = 0
    · exact Or.inl (Or.inl ⟨z.re, ⟨hre, by linarith⟩, Complex.ext (by simp) (by simp [h1])⟩)
    · by_cases h2 : z.re = 0
      · exact Or.inr ⟨1 - z.im, ⟨by linarith, by linarith⟩, Complex.ext (by simp [h2]) (by simp)⟩
      · have h3 : z.re + z.im = 1 := by
          by_contra hne
          exact hnot ⟨lt_of_le_of_ne hre (Ne.symm h2), lt_of_le_of_ne him (Ne.symm h1),
            lt_of_le_of_ne hsum hne⟩
        exact Or.inl (Or.inr ⟨z.im, ⟨him, by linarith⟩,
          Complex.ext (by simp [show 1 - z.im = z.re by linarith]) (by simp)⟩)
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨⟨by simp [ht.1], by simp, by simp [ht.2]⟩, fun h ↦ by simp at h⟩
    · exact ⟨⟨by simp [ht.2], by simp [ht.1], by simp⟩, fun h ↦ by simp at h⟩
    · exact ⟨⟨by simp, by simp [ht.2], by simp [ht.1]⟩, fun h ↦ by simp at h⟩

private lemma isPreconnected_compl_standardTriangle :
    IsPreconnected (standardTriangleᶜ : Set ℂ) := by
  have heq : (standardTriangleᶜ : Set ℂ) =
      {z : ℂ | z.re < 0} ∪ {z : ℂ | z.im < 0} ∪ {z : ℂ | 1 < z.re + z.im} := by
    ext z; simp only [Set.mem_compl_iff, mem_standardTriangle, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h; by_contra h'; push Not at h'; exact h ⟨h'.1.1, h'.1.2, h'.2⟩
    · rintro ((h | h) | h) ⟨h1, h2, h3⟩ <;> linarith
  rw [heq]
  have hconv (f : ℂ →ₗ[ℝ] ℝ) (c : ℝ) : IsPreconnected {z : ℂ | f z < c} :=
    ((convex_Iio c).linear_preimage f).isPreconnected
  have hc1 : IsPreconnected {z : ℂ | z.re < 0} := hconv Complex.reLm 0
  have hc2 : IsPreconnected {z : ℂ | z.im < 0} := hconv Complex.imLm 0
  have hc3 : IsPreconnected {z : ℂ | 1 < z.re + z.im} :=
    show IsPreconnected ((Complex.reLm + Complex.imLm) ⁻¹' Set.Ioi (1 : ℝ)) from
      ((convex_Ioi (1 : ℝ)).linear_preimage (Complex.reLm + Complex.imLm)).isPreconnected
  exact (hc1.union (-1 - Complex.I) (by simp) (by simp) hc2).union
    (-1 + 3 * Complex.I) (Or.inl (by simp)) (by norm_num) hc3

private lemma triangleDet_ne_zero_of_affineIndependent {a b c : ℂ}
    (haff : AffineIndependent ℝ ![a, b, c]) : triangleDet a b c ≠ 0 := by
  intro hdet
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
    at haff
  set u := b - a; set v := c - a
  have h1 : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [triangleDet_def] at hdet
  by_cases hure : u.re = 0
  · by_cases huim : u.im = 0
    · have hu : u = 0 := Complex.ext hure huim
      have := haff (fun m ↦ if m.val = 1 then 1 else 0)
        (by rw [h1, Finset.sum_pair (by decide)]; simp [u, hu, vsub_eq_sub]) ⟨1, by decide⟩
      simp at this
    · have hvre : v.re = 0 := by
        rw [hure, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left huim
      have := haff (fun m ↦ if m.val = 1 then v.im else -u.im)
        (by rw [h1, Finset.sum_pair (by decide)]
            apply Complex.ext <;> simp [u, v, hure, hvre, vsub_eq_sub]; ring) ⟨2, by decide⟩
      exact huim (by simpa using this)
  · have := haff (fun m ↦ if m.val = 1 then v.re else -u.re)
      (by rw [h1, Finset.sum_pair (by decide)]
          apply Complex.ext
          · simp [u, v, vsub_eq_sub]; ring
          · simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero,
              Matrix.cons_val, vsub_eq_sub, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im,
              Complex.sub_re, Complex.sub_im, u, v]
            simp only [Complex.sub_re, Complex.sub_im] at hdet
            linarith) ⟨2, by decide⟩
    exact hure (by simpa using this)

/-- Under a planar geodesic embedding into `ℂ`, the oriented triangle determinant of any
combinatorial triangle is nonzero. -/
theorem IsGeodesicEmbedding.triangleDet_ne_zero {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j k : V}
    (htri : IsTriangle T i j k) :
    triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) ≠ 0 :=
  triangleDet_ne_zero_of_affineIndependent (hφ.affineIndependent_triangle htri)

private lemma eq_of_clopen_in_preconnected {X : Type*} [TopologicalSpace X] {W S C : Set X}
    (hS : IsPreconnected S) (hW_sub : W ⊆ S) (hW_ne : W.Nonempty) (hW_open : IsOpen W)
    (hC_closed : IsClosed C) (hinter : W ∩ S = C ∩ S) : W = S := by
  have _ : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.mp hS
  have hopen : IsOpen (Subtype.val ⁻¹' W : Set ↥S) := hW_open.preimage continuous_subtypeVal
  have hclosed : IsClosed (Subtype.val ⁻¹' W : Set ↥S) := by
    have : (Subtype.val ⁻¹' W : Set ↥S) = Subtype.val ⁻¹' C := by
      ext ⟨y, hy⟩; change y ∈ W ↔ y ∈ C; simpa [hy] using Set.ext_iff.mp hinter y
    rw [this]; exact hC_closed.preimage continuous_subtypeVal
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
    (let ⟨y, hy⟩ := hW_ne; ⟨⟨y, hW_sub hy⟩, hy⟩)
  exact Set.Subset.antisymm hW_sub fun y hy ↦ by
    have : (⟨y, hy⟩ : ↥S) ∈ Set.univ := trivial; rwa [← huniv] at this

private lemma closedSimplex_sdiff_openSimplex_triangle [DecidableEq V]
    {T : AbstractSimplicialComplex V} {i j k : V} (htri : IsTriangle T i j k) :
    closedSimplex T {i, j, k} \ openSimplex T {i, j, k} =
      closedSimplex T {i, j} ∪ closedSimplex T {j, k} ∪ closedSimplex T {k, i} := by
  ext x; simp only [Set.mem_sdiff, mem_closedSimplex_iff, mem_openSimplex_iff, Set.mem_union]
  refine ⟨fun ⟨hsub, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · have ⟨v, hv, hvn⟩ := Finset.not_subset.mp fun h ↦ hne (Finset.Subset.antisymm hsub h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl (Or.inr fun w hw ↦ by
        have := hsub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact absurd hw hvn
        · exact Or.inl rfl
        · exact Or.inr rfl)
    · exact Or.inr fun w hw ↦ by
        have := hsub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact absurd hw hvn
        · exact Or.inl rfl
    · exact Or.inl (Or.inl fun w hw ↦ by
        have := hsub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hw hvn)
  · rcases h with (h | h) | h
    · exact ⟨h.trans fun v hv ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto,
        fun heq ↦ by have := h (heq ▸ by simp : k ∈ x.val.support)
                     simp [htri.2.2.1, htri.2.1.symm] at this⟩
    · exact ⟨h.trans fun v hv ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto,
        fun heq ↦ by have := h (heq ▸ by simp : i ∈ x.val.support)
                     simp [htri.1, htri.2.2.1.symm] at this⟩
    · exact ⟨h.trans fun v hv ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto,
        fun heq ↦ by have := h (heq ▸ by simp : j ∈ x.val.support)
                     simp [htri.2.1, htri.1.symm] at this⟩

private lemma image_openSimplex_and_closedSimplex_complex {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j k : V}
    (htri : IsTriangle T i j k) {σ : Finset V} (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j, k}) :
    φ '' openSimplex T σ =
        interior (convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set ℂ)) ∧
      φ '' closedSimplex T σ =
        convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set ℂ) := by
  classical
  have hσ_fin : σ = {i, j, k} := Finset.coe_inj.mp (by simpa using hσ_eq); subst hσ_fin
  have hdet : triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) ≠ 0 :=
    triangleDet_ne_zero_of_affineIndependent (hφ.affineIndependent_triangle htri)
  set A : ℂ ≃L[ℝ] ℂ := triangleCoordinates (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) hdet
  set aff : ℂ → ℂ := affineMap A.toContinuousLinearMap (φ (T.vertex i))
  let haff_homeo : ℂ ≃ₜ ℂ := A.toHomeomorph.trans (Homeomorph.addRight (φ (T.vertex i)))
  have haff_eq : (haff_homeo : ℂ → ℂ) = aff := funext fun z ↦ by
    simp [haff_homeo, aff, affineMap_apply]
  have haff_std : aff '' standardTriangle =
      convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set ℂ) :=
    affineMap_image_standardTriangle (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) hdet
  have haff_int : aff '' interior standardTriangle =
      interior (convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set ℂ)) :=
    affineMap_image_interior_standardTriangle (φ (T.vertex i)) (φ (T.vertex j))
      (φ (T.vertex k)) hdet
  let ψ : ↥standardTriangle → T.Realization := fun z ↦
    triBaryPoint htri (mem_standardTriangle.mp z.property).1
        (mem_standardTriangle.mp z.property).2.1
      (mem_standardTriangle.mp z.property).2.2
  have hψ_cont : Continuous ψ := continuous_triBaryPoint htri
    (Complex.continuous_re.comp continuous_subtypeVal)
    (Complex.continuous_im.comp continuous_subtypeVal)
    (fun z ↦ (mem_standardTriangle.mp z.property).1) (fun z ↦
        (mem_standardTriangle.mp z.property).2.1)
    (fun z ↦ (mem_standardTriangle.mp z.property).2.2)
  have hψ_inj : Function.Injective ψ := fun z₁ z₂ heq ↦ Subtype.ext (Complex.ext
    (by have := congrArg (fun x : T.Realization ↦ x.val j) heq
        simpa [ψ, triBaryPoint_apply, htri.1, htri.2.1.symm] using this)
    (by have := congrArg (fun x : T.Realization ↦ x.val k) heq
        simpa [ψ, triBaryPoint_apply, htri.2.2.1.symm, htri.2.1] using this))
  have hψ_open : ∀ z : ↥standardTriangle,
      z.val ∈ interior standardTriangle ↔ ψ z ∈ openSimplex T {i, j, k} := fun z ↦ by
    rw [interior_standardTriangle_eq, Set.mem_ofPred_eq, mem_openSimplex_iff]
    obtain ⟨hre, him, hsum⟩ := mem_standardTriangle.mp z.property
    have hsub : (ψ z).val.support ⊆ {i, j, k} := fun v hv ↦ by
      by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact Finsupp.mem_support_iff.mp hv (by simp [ψ, triBaryPoint_apply, Ne.symm hn.1,
        Ne.symm hn.2.1, Ne.symm hn.2.2])
    refine ⟨fun ⟨hr, hi, hs⟩ ↦ Finset.Subset.antisymm hsub fun v hv ↦ ?_, fun heq ↦ ?_⟩
    · rw [Finsupp.mem_support_iff]; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · simp [ψ, triBaryPoint_apply, htri.1.symm, htri.2.2.1]; linarith
      · simp [ψ, triBaryPoint_apply, htri.1, htri.2.1.symm, hr.ne']
      · simp [ψ, triBaryPoint_apply, htri.2.2.1.symm, htri.2.1, hi.ne']
    · have hi' : (ψ z).val i ≠ 0 := Finsupp.mem_support_iff.mp (heq ▸ by simp)
      have hj' : (ψ z).val j ≠ 0 := Finsupp.mem_support_iff.mp (heq ▸ by simp)
      have hk' : (ψ z).val k ≠ 0 := Finsupp.mem_support_iff.mp (heq ▸ by simp)
      simp only [ψ, triBaryPoint_apply, htri.1, htri.1.symm, htri.2.1, htri.2.1.symm, htri.2.2.1,
        htri.2.2.1.symm, ↓reduceIte, add_zero, zero_add] at hi' hj' hk'
      exact ⟨lt_of_le_of_ne hre (Ne.symm hj'), lt_of_le_of_ne him (Ne.symm hk'),
        lt_of_le_of_ne hsum fun h ↦ hi' (by linarith)⟩
  have hψ_range : Set.range ψ = closedSimplex T {i, j, k} := by
    ext x; simp only [Set.mem_range, mem_closedSimplex_iff]
    refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ fun v hv ↦ by
      by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact Finsupp.mem_support_iff.mp hv (by simp [ψ, triBaryPoint_apply, Ne.symm hn.1,
        Ne.symm hn.2.1, Ne.symm hn.2.2]), fun hx ↦ ?_⟩
    have hsum1 : x.val i + x.val j + x.val k = 1 := by
      have hs := Realization.sum_eq_one T x
      rw [Finsupp.sum, Finset.sum_subset hx (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_insert (by simp [htri.1, htri.2.2.1.symm]),
        Finset.sum_insert (by simp [htri.2.1]), Finset.sum_singleton] at hs; linarith
    refine ⟨⟨⟨x.val j, x.val k⟩, mem_standardTriangle.mpr ⟨Realization.nonneg T x j,
      Realization.nonneg T x k, by linarith [Realization.nonneg T x i]⟩⟩,
      Subtype.ext (Finsupp.ext fun v ↦ ?_)⟩
    simp only [ψ, triBaryPoint_apply]
    by_cases hvi : v = i
    · subst hvi; simp [htri.1.symm, htri.2.2.1]; linarith
    · by_cases hvj : v = j
      · subst hvj; simp [htri.1, htri.2.1.symm]
      · by_cases hvk : v = k
        · subst hvk; simp [htri.2.2.1.symm, htri.2.1]
        · simp [Ne.symm hvi, Ne.symm hvj, Ne.symm hvk]
          exact (Finsupp.notMem_support_iff.mp fun h ↦ by
            have := hx h; simp [hvi, hvj, hvk] at this).symm
  let G : ↥(interior standardTriangle) → ℂ := fun z ↦ φ (ψ ⟨z.val, interior_subset z.property⟩)
  have hG_range : Set.range G = φ '' openSimplex T {i, j, k} := by
    ext y; simp only [Set.mem_range, Set.mem_image, G]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨_, (hψ_open _).mp z.property, hz⟩, fun ⟨x, hx, hy⟩ ↦ by
      obtain ⟨z, rfl⟩ := hψ_range.symm.subset (openSimplex_subset_closedSimplex T _ hx)
      exact ⟨⟨z.val, (hψ_open z).mpr hx⟩, hy⟩⟩
  set W : Set ℂ := φ '' openSimplex T {i, j, k}
  have hW_open : IsOpen W := hG_range ▸ isOpen_range_of_continuous_injective_subtype isOpen_interior
    (hφ.continuous.comp (hψ_cont.comp (continuous_subtypeVal.subtype_mk _)))
    (hφ.injective.comp (hψ_inj.comp fun (_ _ : ↥(interior standardTriangle)) h ↦
      Subtype.ext (congrArg (Subtype.val : ↥standardTriangle → ℂ) h)))
  set Δ : Set ℂ := convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set ℂ)
  set B : Set T.Realization := closedSimplex T {i, j, k} \ openSimplex T {i, j, k}
  have hB_eq : B = closedSimplex T {i, j} ∪ closedSimplex T {j, k} ∪ closedSimplex T {k, i} :=
    closedSimplex_sdiff_openSimplex_triangle htri
  have hφB_eq : φ '' B = Δ \ interior Δ := by
    rw [hB_eq, Set.image_union, Set.image_union, hφ.image_closedSimplex_of_adj htri.adj_12,
      hφ.image_closedSimplex_of_adj htri.adj_23, hφ.image_closedSimplex_of_adj htri.adj_13.symm,
      ← haff_int, ← haff_std, ← Set.image_sdiff (haff_eq ▸ haff_homeo.injective),
      standardTriangle_diff_interior, Set.image_union, Set.image_union]
    have hseg (p q : ℂ) : aff '' segment ℝ p q = segment ℝ (aff p) (aff q) := by
      ext y; simp only [Set.mem_image, segment_eq_image, aff, affineMap_apply]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp only [map_add, map_smul]; module⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(1 - t) • p + t • q, ⟨t, ht, rfl⟩, by simp only [map_add, map_smul]; module⟩
    rw [hseg, hseg, hseg]
    simp only [aff, affineMap_apply, ContinuousLinearEquiv.coe_coe, map_zero, zero_add, A,
      triangleCoordinates_one, triangleCoordinates_I, sub_add_cancel]
  have hW_ne : W.Nonempty := hG_range ▸ ⟨G ⟨(1 / 3 : ℝ) + (1 / 3 : ℝ) * Complex.I, by
    rw [interior_standardTriangle_eq]; norm_num⟩, Set.mem_range_self _⟩
  have hW_conn : IsPreconnected W := hG_range ▸ by
    have hstd_conn : IsPreconnected (interior standardTriangle) := by
      rw [standardTriangle_def]; exact (convex_convexHull ℝ _).interior.isPreconnected
    have _ : PreconnectedSpace ↥(interior standardTriangle) :=
      isPreconnected_iff_preconnectedSpace.mp hstd_conn
    simpa [Set.image_univ] using isPreconnected_univ.image G
      (hφ.continuous.comp (hψ_cont.comp (continuous_subtypeVal.subtype_mk _))).continuousOn
  have hΔ_cpct : IsCompact Δ := by
    rw [← haff_std, ← haff_eq]; exact isCompact_standardTriangle.image haff_homeo.continuous
  have hΔ_closed : IsClosed Δ := hΔ_cpct.isClosed
  have hcl_closed : IsClosed (φ '' closedSimplex T {i, j, k}) :=
    ((isCompact_closedSimplex hσ).image hφ.continuous).isClosed
  have hW_inter (S : Set ℂ) (hS : Disjoint S (Δ \ interior Δ)) :
      W ∩ S = (φ '' closedSimplex T {i, j, k}) ∩ S := by
    refine Set.Subset.antisymm (Set.inter_subset_inter_left S
      (Set.image_mono (openSimplex_subset_closedSimplex T _))) ?_
    rintro y ⟨⟨x, hx, rfl⟩, hyS⟩
    by_cases hxo : x ∈ openSimplex T {i, j, k}
    · exact ⟨⟨x, hxo, rfl⟩, hyS⟩
    · exact absurd (hφB_eq ▸ Set.mem_image_of_mem φ ⟨hx, hxo⟩) (Set.disjoint_left.mp hS hyS)
  have hW_disj : Disjoint W (Δ \ interior Δ) := by
    rw [← hφB_eq]; exact Set.disjoint_image_of_injective hφ.injective disjoint_sdiff_self_right
  have hW_sub_union : W ⊆ interior Δ ∪ Δᶜ := fun y hy ↦ by
    by_cases h : y ∈ Δ
    · left; by_contra hni; exact Set.disjoint_left.mp hW_disj hy ⟨h, hni⟩
    · exact Or.inr h
  have hW_not_compl : ¬ W ⊆ Δᶜ := fun hsub ↦ by
    have hcompl_conn : IsPreconnected (Δᶜ : Set ℂ) := by
      have : Δᶜ = aff '' (standardTriangleᶜ : Set ℂ) := by
        rw [← haff_std, Set.image_compl_eq (haff_eq ▸ haff_homeo.bijective)]
      rw [this]; exact isPreconnected_compl_standardTriangle.image aff
        (haff_eq ▸ haff_homeo.continuous).continuousOn
    have hWeq : W = Δᶜ := eq_of_clopen_in_preconnected hcompl_conn hsub hW_ne hW_open hcl_closed
      (hW_inter Δᶜ (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2.1))
    obtain ⟨R, hR⟩ :=
      ((isCompact_closedSimplex hσ).image hφ.continuous).isBounded.subset_closedBall 0
    obtain ⟨R', hR'⟩ := hΔ_cpct.isBounded.subset_closedBall 0
    set M : ℝ := max (max R R') 0 + 1
    have hM_out : (M : ℂ) ∉ Δ := fun hM ↦ by
      have := hR' hM; rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at this
      linarith [le_max_right R R', le_max_left (max R R') 0]
    have hM_in := hR (Set.image_mono (openSimplex_subset_closedSimplex T _)
      (hWeq.symm.subset hM_out))
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hM_in
    linarith [le_max_left R R', le_max_left (max R R') 0]
  have hW_sub_int : W ⊆ interior Δ := by
    by_contra hnot
    have hdisj : W ∩ interior Δ = ∅ := by
      by_contra hne
      exact hnot (hW_conn.subset_left_of_subset_union isOpen_interior hΔ_closed.isOpen_compl
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (interior_subset h1)) hW_sub_union
        (Set.ne_empty_iff_nonempty.mp hne))
    exact hW_not_compl fun y hy ↦ (hW_sub_union hy).resolve_left fun hi ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hy, hi⟩
  have hW_eq_int : W = interior Δ := eq_of_clopen_in_preconnected
    (convex_convexHull ℝ _).interior.isPreconnected hW_sub_int hW_ne hW_open hcl_closed
    (hW_inter (interior Δ) (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1))
  refine ⟨hW_eq_int, ?_⟩
  rw [← Set.union_sdiff_cancel (openSimplex_subset_closedSimplex T {i, j, k}), Set.image_union]
  change W ∪ φ '' B = Δ
  rw [hW_eq_int, hφB_eq, Set.union_sdiff_cancel interior_subset]

/-- Under a planar geodesic embedding (`dim_ℝ E = 2`), the image of the open $2$-simplex on
`{i, j, k}` equals the topological interior of the convex hull of its vertex images. -/
theorem IsGeodesicEmbedding.image_openSimplex_eq_interior_convexHull {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i j k : V} (htri : IsTriangle T i j k) {σ : Finset V}
    (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j, k}) :
    φ '' openSimplex T σ =
      interior (convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set E)) := by
  let e : E ≃ₗᵢ[ℝ] ℂ := linearIsometryEquivComplex hdim
  have h := (image_openSimplex_and_closedSimplex_complex (hφ.comp_linearIsometryEquiv e)
    htri hσ hσ_eq).1
  rw [Set.image_comp] at h
  have hconv : convexHull ℝ ({(e ∘ φ) (T.vertex i), (e ∘ φ) (T.vertex j),
      (e ∘ φ) (T.vertex k)} : Set ℂ) = e.toHomeomorph ''
        convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set E) := by
    have hcoe : (e.toHomeomorph : E → ℂ) = e.toLinearEquiv.toLinearMap := rfl
    rw [hcoe, e.toLinearEquiv.toLinearMap.image_convexHull]
    simp [Set.image_insert_eq, Function.comp_apply]
  rw [hconv, ← e.toHomeomorph.image_interior] at h
  exact Set.image_injective.mpr e.injective h

/-- Under a planar geodesic embedding (`dim_ℝ E = 2`), the image of the closed $2$-simplex on
`{i, j, k}` equals the convex hull of its three vertex images. -/
theorem IsGeodesicEmbedding.image_closedSimplex_eq_convexHull {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i j k : V} (htri : IsTriangle T i j k) {σ : Finset V}
    (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j, k}) :
    φ '' closedSimplex T σ =
      convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set E) := by
  let e : E ≃ₗᵢ[ℝ] ℂ := linearIsometryEquivComplex hdim
  have h := (image_openSimplex_and_closedSimplex_complex (hφ.comp_linearIsometryEquiv e)
    htri hσ hσ_eq).2
  rw [Set.image_comp] at h
  have hconv : convexHull ℝ ({(e ∘ φ) (T.vertex i), (e ∘ φ) (T.vertex j),
      (e ∘ φ) (T.vertex k)} : Set ℂ) =
      e '' convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set E) := by
    have hcoe : (e : E → ℂ) = e.toLinearEquiv.toLinearMap := rfl
    rw [hcoe, e.toLinearEquiv.toLinearMap.image_convexHull]
    simp [Set.image_insert_eq, Function.comp_apply]
  rw [hconv] at h
  exact Set.image_injective.mpr e.injective h

/-- Under a planar geodesic embedding (`dim_ℝ E = 2`), distinct $2$-simplices have pairwise disjoint
open triangle interiors. -/
theorem IsGeodesicEmbedding.disjoint_interior_convexHull_of_ne {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i₁ j₁ k₁ i₂ j₂ k₂ : V} {σ₁ σ₂ : Finset V}
    (hne : σ₁ ≠ σ₂) (h1 : IsTriangle T i₁ j₁ k₁) (h2 : IsTriangle T i₂ j₂ k₂)
    (hσ₁ : σ₁ ∈ T) (hσ₂ : σ₂ ∈ T) (heq₁ : (σ₁ : Set V) = {i₁, j₁, k₁})
    (heq₂ : (σ₂ : Set V) = {i₂, j₂, k₂}) :
    Disjoint
      (interior (convexHull ℝ ({φ (T.vertex i₁), φ (T.vertex j₁), φ (T.vertex k₁)} : Set E)))
      (interior (convexHull ℝ ({φ (T.vertex i₂), φ (T.vertex j₂), φ (T.vertex k₂)} : Set E))) := by
  rw [← hφ.image_openSimplex_eq_interior_convexHull hdim h1 hσ₁ heq₁,
    ← hφ.image_openSimplex_eq_interior_convexHull hdim h2 hσ₂ heq₂]
  exact Set.disjoint_image_of_injective hφ.injective (disjoint_openSimplex_of_ne T hne)

private lemma volume_standardTriangle :
    volume (standardTriangle : Set ℂ) = ENNReal.ofReal (1 / 2) := by
  let f : ℂ → ℂ := fun z ↦ (1 + Complex.I) - z
  have hf_img : f '' standardTriangle =
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ 1 ∧ 1 ≤ z.re + z.im} := by
    ext w; simp only [Set.mem_image, mem_standardTriangle, Set.mem_ofPred_eq, f]
    refine ⟨fun ⟨z, ⟨hre, him, hsum⟩, hz⟩ ↦ by
        subst hz
        simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
          Complex.sub_im, Complex.add_im, Complex.one_im, Complex.I_im, zero_add]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨(1 + Complex.I) - w, ⟨?_, ?_, ?_⟩, by ring⟩⟩ <;>
      · simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
          Complex.sub_im, Complex.add_im, Complex.one_im, Complex.I_im, zero_add]
        linarith
  have hunion : standardTriangle ∪ f '' standardTriangle =
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext z; simp only [Set.mem_union, mem_standardTriangle, hf_img, Set.mem_ofPred_eq,
      Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩)
      (fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩), fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
      if hs : z.re + z.im ≤ 1 then Or.inl ⟨h1, h3, hs⟩ else Or.inr ⟨h1, h2, h3, h4, by linarith⟩⟩
  have hinter_vol : volume (standardTriangle ∩ f '' standardTriangle) = 0 :=
    measure_mono_null (fun z ⟨h1, h2⟩ ↦ by
      rw [mem_standardTriangle] at h1; rw [hf_img, Set.mem_ofPred_eq] at h2
      left; right; rw [segment_eq_image]
      exact ⟨z.im, ⟨h1.2.1, h2.2.2.2.1⟩, Complex.ext (by simp [show 1 - z.im = z.re by linarith])
        (by simp)⟩) (volume_triangle_edges 0 1 Complex.I)
  have hf_vol : volume (f '' standardTriangle) = volume standardTriangle := by
    let negCLE : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun z ↦ -z, invFun := fun z ↦ -z, left_inv := neg_neg, right_inv := neg_neg,
        map_add' := neg_add, map_smul' := fun r z ↦ by simp }
    have hf_eq : f = affineMap negCLE.toContinuousLinearMap (1 + Complex.I) := by
      ext z; simp [f, negCLE, affineMap_apply]; ring
    rw [hf_eq, volume_affineMap_image _ _ _,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
    have hdet : negCLE.toLinearEquiv.toLinearMap.det = 1 := by
      have hlm : negCLE.toLinearEquiv.toLinearMap = (-1 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
        ext z; simp [negCLE]
      rw [hlm, LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]; norm_num
    rw [hdet, abs_one, ENNReal.ofReal_one, one_mul]
  have hsq_vol : volume (Complex.measurableEquivRealProd ⁻¹'
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      mul_one]
  have hadd := measure_union_add_inter (μ := volume) standardTriangle
    (isCompact_standardTriangle.image (by fun_prop : Continuous f)).measurableSet
  rw [hunion, hsq_vol, hf_vol, hinter_vol, add_zero, ← two_mul] at hadd
  calc volume (standardTriangle : Set ℂ)
      = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * volume standardTriangle) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = ENNReal.ofReal (1 / 2) := by
          rw [← hadd, mul_one, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- Under a planar geodesic embedding `φ : T.Realization → ℂ`, half the absolute value of the
oriented triangle determinant equals the Euclidean triangle area of the induced PL metric. -/
theorem IsGeodesicEmbedding.half_abs_triangleDet_eq_triArea {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j k : V}
    (htri : IsTriangle T i j k) :
    (1 / 2 : ℝ) * |triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))| =
      triArea (inducedMetric T φ) i j k := by
  have hnormSq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  set u : ℂ := φ (T.vertex j) - φ (T.vertex i)
  set v : ℂ := φ (T.vertex k) - φ (T.vertex i)
  have hu : 0 < ‖u‖ := hφ.inducedMetric_pos_of_adj htri.adj_12.symm
  have hv : 0 < ‖v‖ := hφ.inducedMetric_pos_of_adj htri.adj_13.symm
  have hij : inducedMetric T φ i j = ‖u‖ := by rw [inducedMetric_symm, inducedMetric_apply]
  have hik : inducedMetric T φ i k = ‖v‖ := by rw [inducedMetric_symm, inducedMetric_apply]
  have hjk : inducedMetric T φ j k = ‖u - v‖ := by
    simp only [inducedMetric_apply, u, v]; congr 1; abel
  have hcos : Real.cos (triAngle (inducedMetric T φ) i j k) =
      (u.re * v.re + u.im * v.im) / (‖u‖ * ‖v‖) := by
    have huv : ‖u - v‖ ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
      rw [hnormSq, Complex.sub_re, Complex.sub_im]
    rw [cos_triAngle hφ.isPLMetric_inducedMetric htri, triCosAngle_def, hij, hik, hjk,
      huv, hnormSq u, hnormSq v]
    have hne : ‖u‖ * ‖v‖ ≠ 0 := (mul_pos hu hv).ne'
    field_simp; ring
  have hsin_sq : Real.sin (triAngle (inducedMetric T φ) i j k) ^ 2 =
      (|triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))| / (‖u‖ * ‖v‖)) ^ 2 := by
    rw [Real.sin_sq, hcos, div_pow, div_pow, sq_abs]
    have hpos : (‖u‖ * ‖v‖) ^ 2 ≠ 0 := (pow_pos (mul_pos hu hv) 2).ne'
    rw [one_sub_div hpos, div_eq_div_iff hpos hpos, mul_pow, hnormSq u, hnormSq v, triangleDet_def]
    change ((u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) - (u.re * v.re + u.im * v.im) ^ 2) * _ =
      (u.re * v.im - u.im * v.re) ^ 2 * _
    ring
  have hsin_pos : 0 < Real.sin (triAngle (inducedMetric T φ) i j k) :=
    Real.sin_pos_of_pos_of_lt_pi (triAngle_pos hφ.isPLMetric_inducedMetric htri)
      (triAngle_lt_pi hφ.isPLMetric_inducedMetric htri)
  have hsin_eq : Real.sin (triAngle (inducedMetric T φ) i j k) =
      |triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))| / (‖u‖ * ‖v‖) := by
    have hnn : 0 ≤ |triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))| /
        (‖u‖ * ‖v‖) := div_nonneg (abs_nonneg _) (mul_pos hu hv).le
    nlinarith
  rw [triArea_def, hij, hik, hsin_eq]
  have hne : ‖u‖ * ‖v‖ ≠ 0 := (mul_pos hu hv).ne'
  field_simp

/-- Under a planar geodesic embedding `φ : T.Realization → ℂ`, the 2D Lebesgue measure of any
embedded closed triangle equals `ENNReal.ofReal (triArea (inducedMetric T φ) i j k)`. -/
theorem IsGeodesicEmbedding.volume_image_closedSimplex {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j k : V}
    (htri : IsTriangle T i j k) {σ : Finset V} (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j, k}) :
    volume (φ '' closedSimplex T σ) = ENNReal.ofReal (triArea (inducedMetric T φ) i j k) := by
  rw [hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri hσ hσ_eq,
    volume_convexHull_triangle, volume_standardTriangle,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, hφ.half_abs_triangleDet_eq_triArea htri]

/-- Under a planar geodesic embedding `φ : T.Realization → ℂ`, every embedded closed edge has
2D Lebesgue measure zero. -/
theorem IsGeodesicEmbedding.volume_image_edge_eq_zero {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j : V} {σ : Finset V}
    (hij : i ≠ j) (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j}) :
    volume (φ '' closedSimplex T σ) = 0 := by
  rw [hφ.image_closedSimplex_edge hij hσ hσ_eq]
  exact measure_mono_null (Set.subset_union_of_subset_left Set.subset_union_left _)
    (volume_triangle_edges (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex i)))

end PlanarTriangles

end DiscreteConformal

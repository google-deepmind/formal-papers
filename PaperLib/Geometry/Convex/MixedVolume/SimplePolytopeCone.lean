module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Connected.Clopen
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Simple Polytope Support-Vector Cone and Facet Reduction

Core support-vector geometry of **simple convex polytopes of fixed combinatorial type** in
`EuclideanSpace ℝ (Fin n)` (Schneider, *Convex Bodies*, §2.4 & §7.3):

- **Halfspace polytopes and translations**: `Convex.halfspacePolytope`, `Convex.facetSet`,
  `Convex.translationVec`, `Convex.translationVecLM`, `Convex.translationSubspace`.
- **Simple polytope combinatorial type (`Convex.SimplePolytopeType`)**: unit outer normals,
  `n`-element linearly independent vertex sets, linear vertex solver `vertexPoint`, open convex
  realization cone `cone`, Minkowski linearity `halfspacePolytope_smul_add_smul`, and
  `convexBodyOfCone`.
- **Facet reduction (`2 ≤ n`)**: `(n - 1)`-dimensional facet simple polytope type `facetType` and
  linear height map `facetHeightMap` preserving the realization cone, `(n - 1)`-dimensional facet
  measure (`euclideanHausdorffMeasure_real_facetSet`, `volume_real_facetSection_eq`), and
  translation subspace (`facetHeightMap_translationVecLM_mem`).
-/

public section

noncomputable section

open Set Finset MeasureTheory Module
open scoped RealInnerProductSpace Pointwise Topology ENNReal

namespace Convex

/-! ### Halfspace polytopes, facets, and translations -/

section HalfspaceDefs

/-- The convex polyhedron `{x | ∀ i, ⟪x, u i⟫ ≤ h i}` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def halfspacePolytope {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin N, ⟪x, u i⟫ ≤ h i}

theorem halfspacePolytope_def {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ) :
    halfspacePolytope u h = {x | ∀ i : Fin N, ⟪x, u i⟫ ≤ h i} := rfl

@[simp, grind =]
theorem mem_halfspacePolytope_iff {n N : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin n)} {h : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfspacePolytope u h ↔ ∀ i : Fin N, ⟪x, u i⟫ ≤ h i := Iff.rfl

/-- The `i`-th exposed facet `{x ∈ halfspacePolytope u h | ⟪x, u i⟫ = h i}`. -/
@[expose] def facetSet {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ)
    (i : Fin N) : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ halfspacePolytope u h | ⟪x, u i⟫ = h i}

theorem facetSet_def {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ)
    (i : Fin N) : facetSet u h i = {x ∈ halfspacePolytope u h | ⟪x, u i⟫ = h i} := rfl

@[simp, grind =]
theorem mem_facetSet_iff {n N : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin n)} {h : Fin N → ℝ}
    {i : Fin N} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ facetSet u h i ↔ x ∈ halfspacePolytope u h ∧ ⟪x, u i⟫ = h i := Iff.rfl

/-- The support-height shift `i ↦ ⟪x, u i⟫` induced by translating a polytope by `x`. -/
@[expose] def translationVec {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Fin N → ℝ := fun i ↦ ⟪x, u i⟫

theorem translationVec_def {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : translationVec u x = fun i ↦ ⟪x, u i⟫ := rfl

@[simp, grind =]
theorem translationVec_apply {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) : translationVec u x i = ⟪x, u i⟫ := rfl

/-- The linear map `x ↦ (i ↦ ⟪x, u i⟫)` embedding translations into support-height space. -/
@[expose] def translationVecLM {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := translationVec u
  map_add' x y := funext fun i ↦ inner_add_left x y (u i)
  map_smul' c x := funext fun i ↦ real_inner_smul_left x (u i) c

theorem translationVecLM_def {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    (translationVecLM u : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) = translationVec u := rfl

@[simp, grind =]
theorem translationVecLM_apply {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) : translationVecLM u x i = ⟪x, u i⟫ := rfl

/-- The linear subspace of support-height vectors arising from translations of `ℝ^n`. -/
@[expose] def translationSubspace {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (Fin N → ℝ) := LinearMap.range (translationVecLM u)

theorem translationSubspace_def {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    translationSubspace u = LinearMap.range (translationVecLM u) := rfl

@[simp, grind =]
theorem mem_translationSubspace_iff {n N : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin n)}
    {h : Fin N → ℝ} :
    h ∈ translationSubspace u ↔ ∃ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin N, ⟪x, u i⟫ = h i := by
  simp [translationSubspace, funext_iff]

theorem isClosed_halfspacePolytope {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n))
    (h : Fin N → ℝ) : IsClosed (halfspacePolytope u h) := by
  rw [show halfspacePolytope u h = ⋂ i : Fin N, {x | ⟪x, u i⟫ ≤ h i} by ext; simp]
  exact isClosed_iInter fun _ ↦ isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem convex_halfspacePolytope {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n))
    (h : Fin N → ℝ) : Convex ℝ (halfspacePolytope u h) := fun x hx y hy a b ha hb hab i ↦ by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪x, u i⟫ + b * ⟪y, u i⟫ ≤ a * h i + b * h i := by gcongr; exacts [hx i, hy i]
    _ = h i := by rw [← add_mul, hab, one_mul]

theorem convex_facetSet {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ)
    (i : Fin N) : Convex ℝ (facetSet u h i) := fun x hx y hy a b ha hb hab ↦
  ⟨convex_halfspacePolytope u h hx.1 hy.1 ha hb hab, by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx.2, hy.2, ← add_mul, hab,
      one_mul]⟩

theorem isClosed_facetSet {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ)
    (i : Fin N) : IsClosed (facetSet u h i) :=
  (isClosed_halfspacePolytope u h).inter
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

theorem halfspacePolytope_add_translationVecLM {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n))
    (h : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    halfspacePolytope u (h + translationVecLM u v) = v +ᵥ halfspacePolytope u h := by
  ext x; simp only [mem_halfspacePolytope_iff, Pi.add_apply, translationVecLM_apply,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, inner_add_left, inner_neg_left]
  exact ⟨fun hx i ↦ by linarith [hx i], fun hx i ↦ by linarith [hx i]⟩

theorem halfspacePolytope_smul {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ)
    {c : ℝ} (hc : 0 < c) : halfspacePolytope u (c • h) = c • halfspacePolytope u h := by
  ext x; simp only [mem_halfspacePolytope_iff, Pi.smul_apply, smul_eq_mul,
    Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', real_inner_smul_left, inv_mul_le_iff₀ hc]

theorem add_halfspacePolytope_subset {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n))
    (h₁ h₂ : Fin N → ℝ) :
    halfspacePolytope u h₁ + halfspacePolytope u h₂ ⊆ halfspacePolytope u (h₁ + h₂) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩ i; rw [inner_add_left]; exact add_le_add (hx i) (hy i)

/-- A closed linear half-space `{x | ⟪x, c⟫ ≤ r}` is convex. -/
theorem convex_inner_le {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | ⟪x, c⟫ ≤ r} := fun x hx y hy a b ha hb hab ↦ by
  change ⟪a • x + b • y, c⟫ ≤ r
  have hx' : ⟪x, c⟫ ≤ r := hx; have hy' : ⟪y, c⟫ ≤ r := hy
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪x, c⟫ + b * ⟪y, c⟫ ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

/-- An open linear half-space `{x | ⟪x, c⟫ < r}` is convex. -/
theorem convex_inner_lt {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | ⟪x, c⟫ < r} := fun x hx y hy a b ha hb hab ↦ by
  change ⟪a • x + b • y, c⟫ < r
  have hx' : ⟪x, c⟫ < r := hx; have hy' : ⟪y, c⟫ < r := hy
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [show b = 1 by linarith, hy']
  · linarith [mul_lt_mul_of_pos_left hx' ha', mul_le_mul_of_nonneg_left hy'.le hb,
      show a * r + b * r = r by rw [← add_mul, hab, one_mul]]

end HalfspaceDefs

/-! ### Simple polytope combinatorial types and their support-vector cone -/

/-- A combinatorial type of a simple `n`-dimensional convex polytope with `N` facets in
`EuclideanSpace ℝ (Fin n)`. -/
structure SimplePolytopeType (n N : ℕ) where
  /-- The unit outer normal vectors of the `N` facets. -/
  normals : Fin N → EuclideanSpace ℝ (Fin n)
  /-- Each facet normal has unit Euclidean norm. -/
  norm_normals : ∀ i : Fin N, ‖normals i‖ = 1
  /-- The set of vertices, each represented by the `n`-element set of facets containing it. -/
  vertices : Finset (Finset (Fin N))
  /-- There is at least one vertex. -/
  vertices_nonempty : vertices.Nonempty
  /-- Every vertex lies on exactly `n` facets. -/
  card_vertex : ∀ I ∈ vertices, I.card = n
  /-- The `n` facet normals incident to any vertex are linearly independent. -/
  linIndep_vertex : ∀ I ∈ vertices, LinearIndependent ℝ (fun i : I ↦ normals i.val)
  /-- Every facet is incident to at least one vertex. -/
  incident_facet : ∀ i : Fin N, ∃ I ∈ vertices, i ∈ I

namespace SimplePolytopeType

section VertexSolver

variable {n N : ℕ} (T : SimplePolytopeType n N)

/-- For `I ∈ T.vertices`, the basis of `EuclideanSpace ℝ (Fin n)` formed by `T.normals` on `I`. -/
def vertexBasis {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    Basis I ℝ (EuclideanSpace ℝ (Fin n)) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i : I ↦ T.normals i.val) (T.linIndep_vertex I hI)
    (by rw [Fintype.card_coe, T.card_vertex I hI, finrank_euclideanSpace_fin])

@[simp]
theorem vertexBasis_apply {I : Finset (Fin N)} (hI : I ∈ T.vertices) (i : I) :
    T.vertexBasis hI i = T.normals i.val := by simp [vertexBasis]

/-- The linear isomorphism `x ↦ (i : I ↦ ⟪x, T.normals i⟫)` for `I ∈ T.vertices`. -/
@[expose] def vertexInnerEquiv {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (I → ℝ) :=
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x i ↦ ⟪x, T.normals i.val⟫
      map_add' := fun x y ↦ funext fun i ↦ inner_add_left x y (T.normals i.val)
      map_smul' := fun c x ↦ funext fun i ↦ real_inner_smul_left x (T.normals i.val) c }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have hzero : ∀ i : I, ⟪x, T.vertexBasis hI i⟫ = 0 := fun i ↦ by
      simpa [φ, vertexBasis_apply] using congr_fun hx i
    have hspan : ⟪x, x⟫ = 0 := by
      conv_lhs => rhs; rw [← (T.vertexBasis hI).sum_repr x]
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_right, hzero i, mul_zero]
    exact inner_self_eq_zero.mp hspan
  LinearEquiv.ofInjective φ hinj |>.trans <| LinearEquiv.ofTop (LinearMap.range φ) <|
    Submodule.eq_top_of_finrank_eq <| by
      rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe, T.card_vertex I hI]

@[simp]
theorem vertexInnerEquiv_apply {I : Finset (Fin N)} (hI : I ∈ T.vertices)
    (x : EuclideanSpace ℝ (Fin n)) (i : I) : T.vertexInnerEquiv hI x i = ⟪x, T.normals i.val⟫ := rfl

/-- The linear map solving `⟪v_I(h), T.normals i⟫ = h i` for `i ∈ I` when `I ∈ T.vertices`
(and `0` if `I ∉ T.vertices`). -/
def vertexPoint (I : Finset (Fin N)) : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := by
  classical
  let res : (Fin N → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun h i ↦ h i.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact if hI : I ∈ T.vertices then (T.vertexInnerEquiv hI).symm.toLinearMap.comp res else 0

theorem inner_vertexPoint_eq {I : Finset (Fin N)} (hI : I ∈ T.vertices) (h : Fin N → ℝ)
    {i : Fin N} (hi : i ∈ I) : ⟪T.vertexPoint I h, T.normals i⟫ = h i := by
  classical
  simpa [vertexPoint, hI] using
    congr_fun ((T.vertexInnerEquiv hI).apply_symm_apply (fun j : I ↦ h j.val)) ⟨i, hi⟩

theorem eq_vertexPoint_of_inner_eq {I : Finset (Fin N)} (hI : I ∈ T.vertices) {h : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i ∈ I, ⟪x, T.normals i⟫ = h i) :
    x = T.vertexPoint I h :=
  (T.vertexInnerEquiv hI).injective <| funext fun ⟨i, hi⟩ ↦ by
    rw [vertexInnerEquiv_apply, vertexInnerEquiv_apply, T.inner_vertexPoint_eq hI h hi, hx i hi]

theorem vertexPoint_translationVecLM {I : Finset (Fin N)} (hI : I ∈ T.vertices)
    (x : EuclideanSpace ℝ (Fin n)) : T.vertexPoint I (translationVecLM T.normals x) = x :=
  (T.eq_vertexPoint_of_inner_eq hI fun _ _ ↦ rfl).symm

theorem continuous_vertexPoint (I : Finset (Fin N)) : Continuous (T.vertexPoint I) :=
  (T.vertexPoint I).continuous_of_finiteDimensional

end VertexSolver

/-! ### Support-vector cone and normal-fan completeness -/

section ConeDefs

variable {n N : ℕ} (T : SimplePolytopeType n N)

/-- A support vector `h : Fin N → ℝ` lies in the realization cone of `T` if every vertex satisfies
strict slack inequalities for `j ∉ I`, `halfspacePolytope` equals the convex hull of the vertices,
and its interior is nonempty. -/
@[expose] def IsInCone (h : Fin N → ℝ) : Prop :=
  (∀ I ∈ T.vertices, ∀ j : Fin N, j ∉ I → ⟪T.vertexPoint I h, T.normals j⟫ < h j) ∧
  halfspacePolytope T.normals h =
    convexHull ℝ ((fun I ↦ T.vertexPoint I h) '' (T.vertices : Set (Finset (Fin N)))) ∧
  (interior (halfspacePolytope T.normals h)).Nonempty

theorem isInCone_def (h : Fin N → ℝ) :
    T.IsInCone h =
      ((∀ I ∈ T.vertices, ∀ j : Fin N, j ∉ I → ⟪T.vertexPoint I h, T.normals j⟫ < h j) ∧
      halfspacePolytope T.normals h =
        convexHull ℝ ((fun I ↦ T.vertexPoint I h) '' (T.vertices : Set (Finset (Fin N)))) ∧
      (interior (halfspacePolytope T.normals h)).Nonempty) := rfl

@[simp, grind =]
theorem isInCone_iff {h : Fin N → ℝ} :
    T.IsInCone h ↔
      (∀ I ∈ T.vertices, ∀ j : Fin N, j ∉ I → ⟪T.vertexPoint I h, T.normals j⟫ < h j) ∧
      halfspacePolytope T.normals h =
        convexHull ℝ ((fun I ↦ T.vertexPoint I h) '' (T.vertices : Set (Finset (Fin N)))) ∧
      (interior (halfspacePolytope T.normals h)).Nonempty := Iff.rfl

/-- The support-vector cone `{h | T.IsInCone h}` of the simple polytope type `T`. -/
@[expose] def cone : Set (Fin N → ℝ) := {h | T.IsInCone h}

theorem cone_def : T.cone = {h | T.IsInCone h} := rfl

@[simp, grind =]
theorem mem_cone_iff {h : Fin N → ℝ} : h ∈ T.cone ↔ T.IsInCone h := Iff.rfl

/-- Completeness of the normal fan of `T`: every direction `c ∈ ℝ^n` is a nonnegative linear
combination of the facet normals at some vertex `I ∈ T.vertices`. -/
@[expose] def IsCompleteNormalFan : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin n), ∃ I ∈ T.vertices, ∃ w : Fin N → ℝ,
    (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ I → w i = 0) ∧ c = ∑ i ∈ I, w i • T.normals i

theorem vertexPoint_mem_halfspacePolytope {h : Fin N → ℝ} (hh : h ∈ T.cone)
    {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    T.vertexPoint I h ∈ halfspacePolytope T.normals h := fun j ↦
  if hj : j ∈ I then (T.inner_vertexPoint_eq hI h hj).le else (hh.1 I hI j hj).le

theorem inner_le_vertexPoint_of_normalCone {I : Finset (Fin N)} (hI : I ∈ T.vertices)
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) {c : EuclideanSpace ℝ (Fin n)}
    (hc : c = ∑ i ∈ I, w i • T.normals i) {h : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ halfspacePolytope T.normals h) : ⟪x, c⟫ ≤ ⟪T.vertexPoint I h, c⟫ := by
  rw [hc, inner_sum, inner_sum]
  exact Finset.sum_le_sum fun i hi ↦ by
    rw [real_inner_smul_right, real_inner_smul_right, T.inner_vertexPoint_eq hI h hi]
    exact mul_le_mul_of_nonneg_left (hx i) (hw i)

private lemma exists_pos_mul_lt_of_forall_pos {S : Finset (Fin N)} {a s : Fin N → ℝ}
    (hs : ∀ j ∈ S, 0 < s j) : ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ S, ε * a j < s j := by
  by_cases hS : S.Nonempty
  · let M : ℝ := S.sup' hS (fun j ↦ |a j|) + 1; let δ : ℝ := S.inf' hS s
    have hM : 0 < M := by
      obtain ⟨j₀, hj₀⟩ := hS; linarith [abs_nonneg (a j₀), Finset.le_sup' (fun j ↦ |a j|) hj₀]
    have hδ : 0 < δ := (Finset.lt_inf'_iff hS).mpr hs
    refine ⟨δ / (2 * M), by positivity, fun j hj ↦ ?_⟩
    have h1 : a j ≤ M := by linarith [le_abs_self (a j), Finset.le_sup' (fun j ↦ |a j|) hj]
    have h2 : (δ / (2 * M)) * a j ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp)
    linarith [Finset.inf'_le s hj]
  · exact ⟨1, zero_lt_one, fun j hj ↦ absurd ⟨j, hj⟩ hS⟩

/-- Dual basis vector at vertex `I ∈ T.vertices` paired with `T.normals` and `c`. -/
theorem inner_dual_neg_basis {I : Finset (Fin N)} (hI : I ∈ T.vertices) {i : Fin N}
    (hi : i ∈ I) (c : EuclideanSpace ℝ (Fin n)) :
    let d := (T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1))
    (∀ k ∈ I, ⟪d, T.normals k⟫ = if k = i then -1 else 0) ∧
      ⟪d, c⟫ = -(T.vertexBasis hI).repr c ⟨i, hi⟩ := by
  intro d
  have hd : ∀ k ∈ I, ⟪d, T.normals k⟫ = if k = i then -1 else 0 := fun k hk ↦ by
    simpa [d, Pi.single_apply] using
      congr_fun ((T.vertexInnerEquiv hI).apply_symm_apply (Pi.single ⟨i, hi⟩ (-1))) ⟨k, hk⟩
  refine ⟨hd, ?_⟩
  conv_lhs => rw [← (T.vertexBasis hI).sum_repr c]
  rw [inner_sum, Finset.sum_eq_single ⟨i, hi⟩]
  · rw [real_inner_smul_right, vertexBasis_apply, hd i hi]; simp
  · intro j _ hj; rw [real_inner_smul_right, vertexBasis_apply, hd j.val j.property]
    simp [Subtype.ext_iff.not.mp hj]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Every point of the polytope has `⟪x, u i⟫ < h i` at interior points, and conversely. -/
theorem mem_interior_halfspacePolytope_iff {h : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (halfspacePolytope T.normals h) ↔ ∀ i : Fin N, ⟪x, T.normals i⟫ < h i := by
  refine ⟨fun hx i ↦ ?_, fun hstrict ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hle := (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, T.norm_normals i,
        mul_one, Real.norm_of_nonneg (by positivity)]; linarith) :
      x + (r / 2) • T.normals i ∈ halfspacePolytope T.normals h) i
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, T.norm_normals i] at hle
    linarith
  · let U : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i : Fin N, {y | ⟪y, T.normals i⟫ < h i}
    have hU : IsOpen U := isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hU_sub : U ⊆ halfspacePolytope T.normals h := fun y hy i ↦
      le_of_lt (by simpa [U] using Set.mem_iInter.mp hy i)
    exact interior_mono hU_sub (by rw [hU.interior_eq]; simpa [U] using hstrict)

private lemma nonempty_interior_of_strictSlack {h : Fin N → ℝ}
    (hslack : ∀ I ∈ T.vertices, ∀ j : Fin N, j ∉ I → ⟪T.vertexPoint I h, T.normals j⟫ < h j) :
    (interior (halfspacePolytope T.normals h)).Nonempty := by
  obtain ⟨I, hI⟩ := T.vertices_nonempty; classical
  let d := (T.vertexInnerEquiv hI).symm (fun _ ↦ -1)
  have hd : ∀ i ∈ I, ⟪d, T.normals i⟫ = -1 := fun i hi ↦ by
    simpa [d] using
      congr_fun ((T.vertexInnerEquiv hI).apply_symm_apply fun _ : I ↦ (-1 : ℝ)) ⟨i, hi⟩
  obtain ⟨ε, hε, hε_lt⟩ := exists_pos_mul_lt_of_forall_pos (S := Finset.univ.filter (· ∉ I))
    (a := fun j ↦ ⟪d, T.normals j⟫) (s := fun j ↦ h j - ⟪T.vertexPoint I h, T.normals j⟫)
    fun j hj ↦ sub_pos.mpr (hslack I hI j (Finset.mem_filter.mp hj).2)
  refine ⟨T.vertexPoint I h + ε • d, T.mem_interior_halfspacePolytope_iff.mpr fun j ↦ ?_⟩
  rw [inner_add_left, real_inner_smul_left]
  by_cases hj : j ∈ I
  · rw [T.inner_vertexPoint_eq hI h hj, hd j hj]; linarith
  · linarith [hε_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]

/-- If `T.cone` is nonempty, then the normal fan of `T` is complete. -/
theorem normalFan_complete (hne : T.cone.Nonempty) : T.IsCompleteNormalFan := by
  obtain ⟨h, hh⟩ := hne; intro c; classical
  obtain ⟨I, hI, hmax⟩ := T.vertices.exists_max_image (fun J ↦ ⟪T.vertexPoint J h, c⟫)
    T.vertices_nonempty
  let b := T.vertexBasis hI
  let w : Fin N → ℝ := fun i ↦ if hi : i ∈ I then b.repr c ⟨i, hi⟩ else 0
  refine ⟨I, hI, w, fun i ↦ ?_, fun i hi ↦ by simp [w, hi], ?_⟩
  · by_cases hi : i ∈ I
    · simp only [w, hi, ↓reduceDIte]; by_contra hneg; push Not at hneg
      obtain ⟨hd_in, hdc_eq⟩ := T.inner_dual_neg_basis hI hi c
      let d := (T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1))
      obtain ⟨ε, hε, hε_lt⟩ := exists_pos_mul_lt_of_forall_pos (S := Finset.univ.filter (· ∉ I))
        (a := fun j ↦ ⟪d, T.normals j⟫) (s := fun j ↦ h j - ⟪T.vertexPoint I h, T.normals j⟫)
        fun j hj ↦ sub_pos.mpr (hh.1 I hI j (Finset.mem_filter.mp hj).2)
      have hmem : T.vertexPoint I h + ε • d ∈ halfspacePolytope T.normals h := fun j ↦ by
        rw [inner_add_left, real_inner_smul_left]
        by_cases hj : j ∈ I
        · rw [T.inner_vertexPoint_eq hI h hj, hd_in j hj]; split_ifs <;> linarith
        · linarith [hε_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
      have hcontra := convexHull_min (by rintro _ ⟨J, hJ, rfl⟩; exact hmax J hJ)
        (convex_inner_le c ⟪T.vertexPoint I h, c⟫) (hh.2.1 ▸ hmem)
      change ⟪T.vertexPoint I h + ε • d, c⟫ ≤ ⟪T.vertexPoint I h, c⟫ at hcontra
      rw [inner_add_left, real_inner_smul_left] at hcontra
      linarith [mul_pos hε (show 0 < ⟪d, c⟫ by linarith)]
    · simp [w, hi]
  · rw [← b.sum_repr c, ← Finset.sum_coe_sort I (fun i ↦ w i • T.normals i)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w, j.property, b, vertexBasis_apply]

/-- Complete normal fan plus strict vertex slacks implies `h ∈ T.cone`. -/
theorem isInCone_of_strictSlack (hfan : T.IsCompleteNormalFan) {h : Fin N → ℝ}
    (hslack : ∀ I ∈ T.vertices, ∀ j : Fin N, j ∉ I → ⟪T.vertexPoint I h, T.normals j⟫ < h j) :
    h ∈ T.cone := by
  refine ⟨hslack, Set.Subset.antisymm (fun x hx ↦ ?_)
    (convexHull_min (by rintro _ ⟨I, hI, rfl⟩ j
                        exact if hj : j ∈ I then (T.inner_vertexPoint_eq hI h hj).le
                          else (hslack I hI j hj).le)
      (convex_halfspacePolytope T.normals h)), T.nonempty_interior_of_strictSlack hslack⟩
  by_contra hxnot
  obtain ⟨f, u, hfx, hf_gt⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((T.vertices.finite_toSet.image _).isCompact_convexHull ℝ).isClosed hxnot
  let c : EuclideanSpace ℝ (Fin n) := -((InnerProductSpace.toDual ℝ _).symm f)
  have hc_apply : ∀ y, ⟪y, c⟫ = -f y := fun y ↦ by
    rw [show c = -((InnerProductSpace.toDual ℝ _).symm f) from rfl, inner_neg_right,
      real_inner_comm, InnerProductSpace.toDual_symm_apply]
  obtain ⟨I, hI, w, hw, _, hc_sum⟩ := hfan c
  have hle := T.inner_le_vertexPoint_of_normalCone hI hw hc_sum hx
  rw [hc_apply, hc_apply] at hle; linarith [hfx, hf_gt _ (subset_convexHull ℝ _ ⟨I, hI, rfl⟩)]

/-- The support-vector cone `T.cone` is open in `Fin N → ℝ`. -/
theorem isOpen_cone : IsOpen T.cone := by
  by_cases hne : T.cone.Nonempty
  · have hfan := T.normalFan_complete hne
    rw [show T.cone = ⋂ I ∈ T.vertices, ⋂ j ∈ (Finset.univ.filter (· ∉ I)),
        {h : Fin N → ℝ | ⟪T.vertexPoint I h, T.normals j⟫ < h j} by
      ext h; simp only [mem_cone_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq]
      exact ⟨fun hh I hI j hj ↦ hh.1 I hI j hj, T.isInCone_of_strictSlack hfan⟩]
    exact isOpen_biInter_finset fun I _ ↦ isOpen_biInter_finset fun j _ ↦
      isOpen_lt ((T.continuous_vertexPoint I).inner continuous_const) (continuous_apply j)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isOpen_empty

theorem smul_mem_cone {h : Fin N → ℝ} (hh : h ∈ T.cone) {c : ℝ} (hc : 0 < c) : c • h ∈ T.cone :=
  T.isInCone_of_strictSlack (T.normalFan_complete ⟨h, hh⟩) fun I hI j hj ↦ by
    rw [map_smul, real_inner_smul_left, Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hh.1 I hI j hj) hc

theorem add_mem_cone {h₁ h₂ : Fin N → ℝ} (hh₁ : h₁ ∈ T.cone) (hh₂ : h₂ ∈ T.cone) :
    h₁ + h₂ ∈ T.cone :=
  T.isInCone_of_strictSlack (T.normalFan_complete ⟨h₁, hh₁⟩) fun I hI j hj ↦ by
    rw [map_add, inner_add_left, Pi.add_apply]; exact add_lt_add (hh₁.1 I hI j hj) (hh₂.1 I hI j hj)

theorem add_translationVecLM_mem_cone {h : Fin N → ℝ} (hh : h ∈ T.cone)
    (v : EuclideanSpace ℝ (Fin n)) : h + translationVecLM T.normals v ∈ T.cone :=
  T.isInCone_of_strictSlack (T.normalFan_complete ⟨h, hh⟩) fun I hI j hj ↦ by
    rw [map_add, T.vertexPoint_translationVecLM hI v, inner_add_left, Pi.add_apply,
      translationVecLM_apply]; linarith [hh.1 I hI j hj]

/-- The support-vector cone `T.cone` is convex. -/
theorem convex_cone : Convex ℝ T.cone := fun _ hh₁ _ hh₂ a b ha hb hab ↦ by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [show b = 1 by linarith, hh₂]
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp [show a = 1 by linarith, hh₁]
    · exact T.add_mem_cone (T.smul_mem_cone hh₁ ha') (T.smul_mem_cone hh₂ hb')

theorem halfspacePolytope_add {h₁ h₂ : Fin N → ℝ} (hh₁ : h₁ ∈ T.cone) (hh₂ : h₂ ∈ T.cone) :
    halfspacePolytope T.normals (h₁ + h₂) =
      halfspacePolytope T.normals h₁ + halfspacePolytope T.normals h₂ := by
  refine Set.Subset.antisymm ?_ (add_halfspacePolytope_subset T.normals h₁ h₂)
  rw [(T.add_mem_cone hh₁ hh₂).2.1]
  refine convexHull_min ?_
    ((convex_halfspacePolytope T.normals h₁).add (convex_halfspacePolytope T.normals h₂))
  rintro _ ⟨I, hI, rfl⟩; dsimp only; rw [map_add]
  exact Set.add_mem_add (T.vertexPoint_mem_halfspacePolytope hh₁ hI)
    (T.vertexPoint_mem_halfspacePolytope hh₂ hI)

/-- Minkowski linearity on `T.cone`: for `h₁, h₂ ∈ T.cone` and `s, t > 0`,
`P(s • h₁ + t • h₂) = s • P(h₁) + t • P(h₂)`. -/
theorem halfspacePolytope_smul_add_smul {h₁ h₂ : Fin N → ℝ} (hh₁ : h₁ ∈ T.cone)
    (hh₂ : h₂ ∈ T.cone) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    halfspacePolytope T.normals (s • h₁ + t • h₂) =
      s • halfspacePolytope T.normals h₁ + t • halfspacePolytope T.normals h₂ := by
  rw [T.halfspacePolytope_add (T.smul_mem_cone hh₁ hs) (T.smul_mem_cone hh₂ ht),
    halfspacePolytope_smul T.normals h₁ hs, halfspacePolytope_smul T.normals h₂ ht]

theorem isCompact_halfspacePolytope {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    IsCompact (halfspacePolytope T.normals h) := by
  rw [hh.2.1]; exact (T.vertices.finite_toSet.image _).isCompact_convexHull ℝ

theorem nonempty_halfspacePolytope {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    (halfspacePolytope T.normals h).Nonempty :=
  let ⟨I, hI⟩ := T.vertices_nonempty
  ⟨T.vertexPoint I h, T.vertexPoint_mem_halfspacePolytope hh hI⟩

/-- The `ConvexBody` associated to `h ∈ T.cone`. -/
@[expose] def convexBodyOfCone {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := halfspacePolytope T.normals h
  convex' := convex_halfspacePolytope T.normals h
  isCompact' := T.isCompact_halfspacePolytope hh
  nonempty' := T.nonempty_halfspacePolytope hh

@[simp, norm_cast]
theorem coe_convexBodyOfCone {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    ((T.convexBodyOfCone hh : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = halfspacePolytope T.normals h := rfl

/-- The convex body `T.convexBodyOfCone hh` has nonempty interior. -/
theorem nonempty_interior_convexBodyOfCone {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    (interior ((T.convexBodyOfCone hh : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))).Nonempty := hh.2.2

/-- If a convex combination of vertices of `P(h)` lies on facet `i`, then every vertex receiving
nonzero weight is incident to facet `i`. -/
theorem mem_vertex_of_centerMass_tight {h : Fin N → ℝ} (hh : h ∈ T.cone)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw0 : ∀ z ∈ T.vertices.image (fun I ↦ T.vertexPoint I h), 0 ≤ w z)
    (hw1 : ∑ z ∈ T.vertices.image (fun I ↦ T.vertexPoint I h), w z = 1)
    {I : Finset (Fin N)} (hI : I ∈ T.vertices) (hwI : w (T.vertexPoint I h) ≠ 0)
    {i : Fin N} (hi : ⟪(T.vertices.image (fun J ↦ T.vertexPoint J h)).centerMass w id,
      T.normals i⟫ = h i) : i ∈ I := by
  let S := T.vertices.image (fun J ↦ T.vertexPoint J h)
  have hsum_eq : ∑ z ∈ S, w z * (h i - ⟪z, T.normals i⟫) = 0 := by
    have h1 : ∑ z ∈ S, w z * ⟪z, T.normals i⟫ = h i := by
      simpa [S, Finset.centerMass_eq_of_sum_1 _ _ hw1, sum_inner, real_inner_smul_left] using hi
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [hw1, h1]; ring
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦ mul_nonneg (hw0 z hz) (sub_nonneg.mpr
    (by obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hz
        exact T.vertexPoint_mem_halfspacePolytope hh hJ i))).mp hsum_eq (T.vertexPoint I h)
    (Finset.mem_image_of_mem _ hI)
  by_contra hni
  rcases mul_eq_zero.mp hterm with h0 | h0
  · exact hwI h0
  · linarith [hh.1 I hI i hni]

/-- A facet `facetSet T.normals h i` equals the convex hull of the vertices incident to `i`. -/
theorem facetSet_eq_convexHull {h : Fin N → ℝ} (hh : h ∈ T.cone) (i : Fin N) :
    facetSet T.normals h i =
      convexHull ℝ ((fun I ↦ T.vertexPoint I h) ''
        ((T.vertices.filter fun I ↦ i ∈ I) : Set (Finset (Fin N)))) := by
  apply Set.Subset.antisymm _ (convexHull_min (by
    rintro _ ⟨I, hI, rfl⟩; obtain ⟨hIv, hiI⟩ := Finset.mem_filter.mp hI
    exact ⟨T.vertexPoint_mem_halfspacePolytope hh hIv, T.inner_vertexPoint_eq hIv h hiI⟩)
    (convex_facetSet T.normals h i))
  rintro x ⟨hxP, hxi⟩
  rw [hh.2.1, ← Finset.coe_image, Finset.convexHull_eq] at hxP
  obtain ⟨w, hw0, hw1, rfl⟩ := hxP; classical
  let S := T.vertices.image (fun I ↦ T.vertexPoint I h)
  let S' := S.filter (fun y ↦ w y ≠ 0)
  have hsum1 : ∑ y ∈ S', w y = 1 := by
    rw [← hw1, Finset.sum_filter_of_ne]; exact fun _ _ hne ↦ hne
  have hcm : S.centerMass w id = S'.centerMass w id := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun y hy hyS' ↦ by
      simp only [Finset.mem_filter, not_and, not_not] at hyS'; simp [hyS' hy]).symm
  rw [show S.centerMass w id = S'.centerMass w id from hcm]
  refine Finset.centerMass_mem_convexHull S' (fun y hy ↦ hw0 y (Finset.mem_filter.mp hy).1)
    (by linarith) fun y hy ↦ ?_
  obtain ⟨hyS, hwy⟩ := Finset.mem_filter.mp hy; obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hyS
  exact ⟨I, Finset.mem_filter.mpr ⟨hI, T.mem_vertex_of_centerMass_tight hh hw0 hw1 hI hwy hxi⟩, rfl⟩

/-- Distinct facet indices have distinct outer unit normals whenever `T.cone` is nonempty. -/
theorem normals_injective (hne : T.cone.Nonempty) : Function.Injective T.normals := by
  obtain ⟨h, hh⟩ := hne; intro i j hij; by_contra hne_ij
  obtain ⟨I, hI, hiI⟩ := T.incident_facet i; obtain ⟨J, hJ, hjJ⟩ := T.incident_facet j
  by_cases hjI : j ∈ I
  · exact hne_ij (congrArg Subtype.val ((T.linIndep_vertex I hI).injective (a₁ := ⟨i, hiI⟩)
      (a₂ := ⟨j, hjI⟩) hij))
  · by_cases hiJ : i ∈ J
    · exact hne_ij (congrArg Subtype.val ((T.linIndep_vertex J hJ).injective (a₁ := ⟨i, hiJ⟩)
        (a₂ := ⟨j, hjJ⟩) hij))
    · have h1 := hh.1 I hI j hjI; have h2 := hh.1 J hJ i hiJ
      rw [← hij, T.inner_vertexPoint_eq hI h hiI] at h1
      rw [hij, T.inner_vertexPoint_eq hJ h hjJ] at h2; linarith

end ConeDefs

/-! ### Facet reduction (`2 ≤ n`) -/

section FacetReduction

variable {n N : ℕ} (T : SimplePolytopeType n N)

/-- The set of facets `j ≠ i` that share a vertex of `T` with facet `i`. -/
@[expose] def neighborFinset (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ j ≠ i ∧ ∃ I ∈ T.vertices, i ∈ I ∧ j ∈ I)

/-- The number of neighbor facets incident to facet `i`. -/
@[expose] def neighborCount (i : Fin N) : ℕ := (T.neighborFinset i).card

/-- Canonical order-preserving bijection `Fin (T.neighborCount i) ≃ T.neighborFinset i`. -/
def neighborEquiv (i : Fin N) : Fin (T.neighborCount i) ≃ T.neighborFinset i :=
  (T.neighborFinset i).orderIsoOfFin rfl |>.toEquiv

/-- The ambient facet index of the `k`-th neighbor of facet `i`. -/
@[expose] def neighborIdx (i : Fin N) (k : Fin (T.neighborCount i)) : Fin N :=
  (T.neighborEquiv i k).val

@[simp]
theorem neighborIdx_symm_apply (i : Fin N) (j : T.neighborFinset i) :
    T.neighborIdx i ((T.neighborEquiv i).symm j) = j.val := by
  simp [neighborIdx]

theorem neighborIdx_mem (i : Fin N) (k : Fin (T.neighborCount i)) :
    T.neighborIdx i k ∈ T.neighborFinset i := (T.neighborEquiv i k).property

theorem neighborIdx_ne (i : Fin N) (k : Fin (T.neighborCount i)) : T.neighborIdx i k ≠ i :=
  (Finset.mem_filter.mp (T.neighborIdx_mem i k)).2.1

theorem neighborIdx_injective (i : Fin N) : Function.Injective (T.neighborIdx i) :=
  Subtype.val_injective.comp (T.neighborEquiv i).injective

/-- For any neighbor `j` of `i`, `u j - ⟪u j, u i⟫ u i ≠ 0` by vertex linear independence. -/
theorem facetProj_ne_zero (i : Fin N) (k : Fin (T.neighborCount i)) :
    T.normals (T.neighborIdx i k) -
      ⟪T.normals (T.neighborIdx i k), T.normals i⟫ • T.normals i ≠ 0 := by
  obtain ⟨_, hne, I, hI, hiI, hjI⟩ := Finset.mem_filter.mp (T.neighborIdx_mem i k)
  intro hzero
  have hsub : (⟨T.neighborIdx i k, hjI⟩ : I) ≠ ⟨i, hiI⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
  let c : I → ℝ := fun x ↦
    if x = ⟨T.neighborIdx i k, hjI⟩ then 1 else -⟪T.normals (T.neighborIdx i k), T.normals i⟫
  have hsum : ∑ x ∈ ({⟨T.neighborIdx i k, hjI⟩, ⟨i, hiI⟩} : Finset I), c x • T.normals x.val =
    0 := by
    rw [Finset.sum_pair hsub]
    simpa only [c, ↓reduceIte, hsub.symm, one_smul, neg_smul, ← sub_eq_add_neg] using hzero
  have hdep := linearIndependent_iff'.mp (T.linIndep_vertex I hI)
    {⟨T.neighborIdx i k, hjI⟩, ⟨i, hiI⟩} c hsum ⟨T.neighborIdx i k, hjI⟩ (by simp)
  simp [c] at hdep

/-- The positive normalization factor `‖u j - ⟪u j, u i⟫ u i‖` for projecting neighbor `k`. -/
@[expose] def facetNormalScale (i : Fin N) (k : Fin (T.neighborCount i)) : ℝ :=
  ‖T.normals (T.neighborIdx i k) - ⟪T.normals (T.neighborIdx i k), T.normals i⟫ • T.normals i‖

theorem facetNormalScale_pos (i : Fin N) (k : Fin (T.neighborCount i)) :
    0 < T.facetNormalScale i k := norm_pos_iff.mpr (T.facetProj_ne_zero i k)

/-- Linear isometry equivalence `(ℝ ∙ T.normals i)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1))`. -/
def facetSpaceEquiv (hn : 2 ≤ n) (i : Fin N) :
    (ℝ ∙ T.normals i)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) := by
  have hne : T.normals i ≠ 0 := fun h0 ↦ by have := T.norm_normals i; simp [h0] at this
  have hdim : finrank ℝ (ℝ ∙ T.normals i)ᗮ = n - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ T.normals i)
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at h1; omega
  exact ((stdOrthonormalBasis ℝ (ℝ ∙ T.normals i)ᗮ).reindex (finCongr hdim)).repr

/-- The orthogonal projection `T.normals j - ⟪T.normals j, T.normals i⟫ • T.normals i` in
`(ℝ ∙ T.normals i)ᗮ`. -/
def facetProjVec (i : Fin N) (k : Fin (T.neighborCount i)) : (ℝ ∙ T.normals i)ᗮ :=
  ⟨T.normals (T.neighborIdx i k) - ⟪T.normals (T.neighborIdx i k), T.normals i⟫ • T.normals i, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, T.norm_normals i]; ring⟩

/-- Key inner-product identity for any `y ∈ (ℝ ∙ u_i)ᗮ` and height `t : ℝ`. -/
theorem inner_add_smul_neighborIdx (i : Fin N) (k : Fin (T.neighborCount i))
    (y : (ℝ ∙ T.normals i)ᗮ) (t : ℝ) :
    ⟪(y : EuclideanSpace ℝ (Fin n)) + t • T.normals i, T.normals (T.neighborIdx i k)⟫ =
      ⟪y, T.facetProjVec i k⟫ + t * ⟪T.normals (T.neighborIdx i k), T.normals i⟫ := by
  have hy := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
  rw [inner_add_left, real_inner_smul_left, real_inner_comm (T.normals i)]
  congr 1
  change ⟪(y : EuclideanSpace ℝ (Fin n)), _⟫ = ⟪(y : EuclideanSpace ℝ (Fin n)), _ - _ • _⟫
  rw [inner_sub_right, real_inner_smul_right, hy, mul_zero, sub_zero]

/-- The unit outer normals of the `(n - 1)`-dimensional facet polytope for facet `i`. -/
def facetNormals (hn : 2 ≤ n) (i : Fin N) (k : Fin (T.neighborCount i)) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  (T.facetNormalScale i k)⁻¹ • T.facetSpaceEquiv hn i (T.facetProjVec i k)

theorem norm_facetNormals (hn : 2 ≤ n) (i : Fin N) (k : Fin (T.neighborCount i)) :
    ‖T.facetNormals hn i k‖ = 1 := by
  have hpos := T.facetNormalScale_pos i k
  rw [facetNormals, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    LinearIsometryEquiv.norm_map]; exact inv_mul_cancel₀ hpos.ne'

/-- The vertex index set in `Fin (T.neighborCount i)` corresponding to `I ∈ T.vertices`. -/
def facetVertexSet (i : Fin N) (I : Finset (Fin N)) : Finset (Fin (T.neighborCount i)) :=
  Finset.univ.filter (fun k ↦ T.neighborIdx i k ∈ I)

/-- Every vertex `I ∈ T.vertices` with `i ∈ I` induces an `(n - 1)`-element vertex set of facet
`i`. -/
theorem card_facetVertexSet (i : Fin N) {I : Finset (Fin N)} (hI : I ∈ T.vertices) (hi : i ∈ I) :
    (T.facetVertexSet i I).card = n - 1 := by
  have himg : (T.facetVertexSet i I).image (T.neighborIdx i) = I.erase i := by
    ext j; simp only [Finset.mem_image, facetVertexSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase]
    refine ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ ⟨T.neighborIdx_ne i k, hk⟩, fun ⟨hne, hjI⟩ ↦ ?_⟩
    exact ⟨(T.neighborEquiv i).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, I, hI, hi,
      hjI⟩⟩, by simpa [neighborIdx] using hjI, by simp [neighborIdx]⟩
  rw [← Finset.card_image_of_injective _ (T.neighborIdx_injective i), himg,
    Finset.card_erase_of_mem hi, T.card_vertex I hI]

/-- The `(n - 1)` facet normals at any vertex `I ∈ T.vertices` incident to `i` are linearly
independent. -/
theorem linIndep_facetVertexSet (hn : 2 ≤ n) (i : Fin N) {I : Finset (Fin N)}
    (hI : I ∈ T.vertices) (hi : i ∈ I) :
    LinearIndependent ℝ (fun k : T.facetVertexSet i I ↦ T.facetNormals hn i k.val) := by
  rw [Fintype.linearIndependent_iff]; intro g hsum k
  let f_in : T.facetVertexSet i I → ℝ := fun m ↦ g m * (T.facetNormalScale i m.val)⁻¹
  have hsum_proj : ∑ m : T.facetVertexSet i I,
      f_in m • (T.facetProjVec i m.val : EuclideanSpace ℝ (Fin n)) = 0 := by
    have h2 : ∑ m, f_in m • T.facetProjVec i m.val = 0 :=
      (T.facetSpaceEquiv hn i).injective (by
        rw [map_sum, map_zero]; simpa [f_in, facetNormals, mul_smul] using hsum)
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h2
  have hkI : T.neighborIdx i k.val ∈ I := (Finset.mem_filter.mp k.property).2
  let d := (T.vertexInnerEquiv hI).symm (Pi.single ⟨T.neighborIdx i k.val, hkI⟩ (-1))
  have hd := (T.inner_dual_neg_basis hI hkI 0).1
  have hdi : ⟪d, T.normals i⟫ = 0 := by simpa [(T.neighborIdx_ne i k.val).symm] using hd i hi
  have h0 : ∑ m : T.facetVertexSet i I,
      ⟪d, f_in m • (T.facetProjVec i m.val : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
    rw [← inner_sum, hsum_proj, inner_zero_right]
  rw [Finset.sum_eq_single k] at h0
  · rw [real_inner_smul_right] at h0; change f_in k * ⟪d, _ - _ • _⟫ = 0 at h0
    rw [inner_sub_right, real_inner_smul_right, hd _ hkI, hdi, mul_zero, sub_zero] at h0
    simp only [↓reduceIte, mul_neg, mul_one, neg_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (T.facetNormalScale_pos i k.val).ne')
  · intro m _ hmk
    have hmI : T.neighborIdx i m.val ∈ I := (Finset.mem_filter.mp m.property).2
    have hne := (T.neighborIdx_injective i).ne (Subtype.ext_iff.not.mp hmk)
    rw [real_inner_smul_right]; change f_in m * ⟪d, _ - _ • _⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, hd _ hmI, hdi, mul_zero, sub_zero]; simp [hne]
  · exact fun hm ↦ absurd (Finset.mem_univ k) hm

/-- The `(n - 1)`-dimensional simple polytope type of the `i`-th facet of `T` (`2 ≤ n`). -/
def facetType (hn : 2 ≤ n) (i : Fin N) : SimplePolytopeType (n - 1) (T.neighborCount i) where
  normals := T.facetNormals hn i
  norm_normals := T.norm_facetNormals hn i
  vertices := (T.vertices.filter (fun I ↦ i ∈ I)).image (T.facetVertexSet i)
  vertices_nonempty := by
    obtain ⟨I, hI, hiI⟩ := T.incident_facet i
    exact ⟨T.facetVertexSet i I, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hI, hiI⟩)⟩
  card_vertex := by
    intro J hJ; obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
    exact T.card_facetVertexSet i (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hI).2
  linIndep_vertex := by
    intro J hJ; obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
    exact T.linIndep_facetVertexSet hn i (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hI).2
  incident_facet := by
    intro k; obtain ⟨_, _, I, hI, hiI, hkI⟩ := Finset.mem_filter.mp (T.neighborIdx_mem i k)
    exact ⟨T.facetVertexSet i I, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hI, hiI⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkI⟩⟩

/-- The linear height map sending ambient support vectors `h : Fin N → ℝ` to support vectors of
the `i`-th facet polytope `T.facetType hn i`. -/
@[expose] def facetHeightMap (_hn : 2 ≤ n) (i : Fin N) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin (T.neighborCount i) → ℝ) where
  toFun h k :=
    (T.facetNormalScale i k)⁻¹ *
      (h (T.neighborIdx i k) - h i * ⟪T.normals (T.neighborIdx i k), T.normals i⟫)
  map_add' h₁ h₂ := funext fun k ↦ by simp only [Pi.add_apply]; ring
  map_smul' c h := funext fun k ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =]
theorem facetHeightMap_apply (hn : 2 ≤ n) (i : Fin N) (h : Fin N → ℝ)
    (k : Fin (T.neighborCount i)) :
    T.facetHeightMap hn i h k =
      (T.facetNormalScale i k)⁻¹ *
        (h (T.neighborIdx i k) - h i * ⟪T.normals (T.neighborIdx i k), T.normals i⟫) := rfl

/-- The affine isometry embedding `EuclideanSpace ℝ (Fin (n - 1))` onto the hyperplane
`{x | ⟪x, T.normals i⟫ = h i}`. -/
def facetEmbed (hn : 2 ≤ n) (i : Fin N) (h : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  ((T.facetSpaceEquiv hn i).symm y : EuclideanSpace ℝ (Fin n)) + h i • T.normals i

private def facetEmbedAffine (hn : 2 ≤ n) (i : Fin N) (h : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (n - 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((Submodule.subtype (ℝ ∙ T.normals i)ᗮ).comp
    (T.facetSpaceEquiv hn i).symm.toLinearMap).toAffineMap +
    AffineMap.const ℝ _ (h i • T.normals i)

theorem isometry_facetEmbed (hn : 2 ≤ n) (i : Fin N) (h : Fin N → ℝ) :
    Isometry (T.facetEmbed hn i h) :=
  (isometry_add_right (h i • T.normals i)).comp
    (isometry_subtypeVal.comp (T.facetSpaceEquiv hn i).symm.isometry)

theorem inner_facetEmbed_self (hn : 2 ≤ n) (i : Fin N) (h : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin (n - 1))) : ⟪T.facetEmbed hn i h y, T.normals i⟫ = h i := by
  have hy :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp ((T.facetSpaceEquiv hn i).symm y).property
  rw [facetEmbed, inner_add_left, hy, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
    T.norm_normals i, one_pow, mul_one]

/-- Key inner-product identity connecting `T.normals (T.neighborIdx i k)` on the facet hyperplane
with `(T.facetType hn i).normals k`. -/
theorem inner_facetEmbed_neighborIdx (hn : 2 ≤ n) (i : Fin N) (h : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (k : Fin (T.neighborCount i)) :
    ⟪T.facetEmbed hn i h y, T.normals (T.neighborIdx i k)⟫ - h (T.neighborIdx i k) =
      T.facetNormalScale i k *
        (⟪y, (T.facetType hn i).normals k⟫ - T.facetHeightMap hn i h k) := by
  have hpos := (T.facetNormalScale_pos i k).ne'
  rw [facetEmbed, T.inner_add_smul_neighborIdx i k ((T.facetSpaceEquiv hn i).symm y) (h i)]
  have hinner : ⟪y, (T.facetType hn i).normals k⟫ =
      (T.facetNormalScale i k)⁻¹ * ⟪(T.facetSpaceEquiv hn i).symm y, T.facetProjVec i k⟫ := by
    change ⟪y, (T.facetNormalScale i k)⁻¹ • T.facetSpaceEquiv hn i (T.facetProjVec i k)⟫ = _
    rw [real_inner_smul_right, ← (T.facetSpaceEquiv hn i).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hinner, facetHeightMap_apply]; field_simp; ring

/-- `T.facetEmbed hn i h` maps the facet vertex point at `T.facetVertexSet i I` to
`T.vertexPoint I h`. -/
theorem facetEmbed_vertexPoint (hn : 2 ≤ n) (i : Fin N) {I : Finset (Fin N)}
    (hI : I ∈ T.vertices) (hi : i ∈ I) (h : Fin N → ℝ) :
    T.facetEmbed hn i h
        ((T.facetType hn i).vertexPoint (T.facetVertexSet i I) (T.facetHeightMap hn i h)) =
      T.vertexPoint I h := by
  have hJv : T.facetVertexSet i I ∈ (T.facetType hn i).vertices :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hI, hi⟩)
  refine T.eq_vertexPoint_of_inner_eq hI fun j hj ↦ ?_
  by_cases hji : j = i
  · rw [hji]; exact T.inner_facetEmbed_self hn i h _
  · let k := (T.neighborEquiv i).symm
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, I, hI, hi, hj⟩⟩
    have hkj : T.neighborIdx i k = j := T.neighborIdx_symm_apply i _
    have hdiff := T.inner_facetEmbed_neighborIdx hn i h
      ((T.facetType hn i).vertexPoint (T.facetVertexSet i I) (T.facetHeightMap hn i h)) k
    rw [(T.facetType hn i).inner_vertexPoint_eq hJv _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj.symm ▸ hj⟩), sub_self, mul_zero, hkj] at hdiff
    linarith

/-- For `h ∈ T.cone`, `T.facetEmbed hn i h` maps `halfspacePolytope (T.facetType hn i).normals
(T.facetHeightMap hn i h)` onto `facetSet T.normals h i`. -/
theorem facetEmbed_image_halfspacePolytope (hn : 2 ≤ n) (i : Fin N) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) :
    T.facetEmbed hn i h ''
        halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h) =
      facetSet T.normals h i := by
  have hA : ⇑(T.facetEmbedAffine hn i h) = T.facetEmbed hn i h := funext fun _ ↦ rfl
  have hsub_right : facetSet T.normals h i ⊆ T.facetEmbed hn i h ''
      halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h) := by
    rw [T.facetSet_eq_convexHull hh i]
    refine convexHull_min ?_ (hA ▸ (convex_halfspacePolytope _ _).affine_image _)
    rintro _ ⟨I, hI, rfl⟩; obtain ⟨hIv, hiI⟩ := Finset.mem_filter.mp hI
    refine ⟨_, fun k ↦ ?_, T.facetEmbed_vertexPoint hn i hIv hiI h⟩
    have hdiff := T.inner_facetEmbed_neighborIdx hn i h
      ((T.facetType hn i).vertexPoint (T.facetVertexSet i I) (T.facetHeightMap hn i h)) k
    rw [T.facetEmbed_vertexPoint hn i hIv hiI h] at hdiff
    nlinarith [T.facetNormalScale_pos i k,
      T.vertexPoint_mem_halfspacePolytope hh hIv (T.neighborIdx i k)]
  apply Set.Subset.antisymm _ hsub_right; rintro x ⟨y, hy, rfl⟩
  have hx_nb : ∀ k, ⟪T.facetEmbed hn i h y, T.normals (T.neighborIdx i k)⟫ ≤
      h (T.neighborIdx i k) := fun k ↦ by
    nlinarith [T.facetNormalScale_pos i k, T.inner_facetEmbed_neighborIdx hn i h y k, hy k]
  obtain ⟨I₀, hI₀, hiI₀⟩ := T.incident_facet i
  let x₀ := T.vertexPoint I₀ h; let x₁ := T.facetEmbed hn i h y
  have hx₀_mem : x₀ ∈ facetSet T.normals h i :=
    ⟨T.vertexPoint_mem_halfspacePolytope hh hI₀, T.inner_vertexPoint_eq hI₀ h hiI₀⟩
  have hnonnb_strict : ∀ z ∈ facetSet T.normals h i, ∀ j : Fin N,
      j ≠ i → j ∉ T.neighborFinset i → ⟪z, T.normals j⟫ < h j := fun z hz j hji hjnb ↦ by
    rw [T.facetSet_eq_convexHull hh i] at hz
    refine (convexHull_min (t := {w | ⟪w, T.normals j⟫ < h j}) ?_ (convex_inner_lt _ _)) hz
    rintro _ ⟨I, hI, rfl⟩; obtain ⟨hIv, hiI⟩ := Finset.mem_filter.mp hI
    exact hh.1 I hIv j fun hm ↦
      hjnb (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, I, hIv, hiI, hm⟩)
  have hxt_i : ∀ t : ℝ, ⟪(1 - t) • x₀ + t • x₁, T.normals i⟫ = h i := fun t ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx₀_mem.2,
      T.inner_facetEmbed_self hn i h y]; ring
  let Aset : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x₁ ∈ facetSet T.normals h i}
  have hA_closed : IsClosed Aset :=
    isClosed_Icc.inter ((isClosed_facetSet T.normals h i).preimage (by fun_prop))
  have hB_closed : IsClosed (Set.Icc (0 : ℝ) 1 \ Aset) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro t ht
    by_cases htI : t ∈ Set.Icc (0 : ℝ) 1
    · have htF : (1 - t) • x₀ + t • x₁ ∈ facetSet T.normals h i :=
        (by by_contra hnot; exact ht ⟨htI, hnot⟩ : t ∈ Aset).2
      classical
      let S : Finset (Fin N) := Finset.univ.filter (fun j ↦ j ≠ i ∧ j ∉ T.neighborFinset i)
      obtain ⟨ε, hε, hε_lt⟩ := exists_pos_mul_lt_of_forall_pos (S := S)
        (a := fun j ↦ |⟪x₁ - x₀, T.normals j⟫|)
        (s := fun j ↦ h j - ⟪(1 - t) • x₀ + t • x₁, T.normals j⟫) fun j hj ↦
          sub_pos.mpr (hnonnb_strict _ htF j (Finset.mem_filter.mp hj).2.1
            (Finset.mem_filter.mp hj).2.2)
      refine ⟨Metric.ball t ε, fun s hs hB ↦ hB.2 ⟨hB.1, fun j ↦ ?_, hxt_i s⟩,
        Metric.isOpen_ball, Metric.mem_ball_self hε⟩
      by_cases hji : j = i
      · rw [hji]; exact (hxt_i s).le
      · by_cases hjnb : j ∈ T.neighborFinset i
        · let k := (T.neighborEquiv i).symm ⟨j, hjnb⟩
          have hkj : T.neighborIdx i k = j := T.neighborIdx_symm_apply i _
          rw [← hkj, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          nlinarith [hB.1.1, hB.1.2, hx₀_mem.1 (T.neighborIdx i k), hx_nb k]
        · have hst : |s - t| < ε := by simpa [Real.dist_eq] using hs
          have hid : ⟪(1 - s) • x₀ + s • x₁, T.normals j⟫ - ⟪(1 - t) • x₀ + t • x₁, T.normals j⟫ =
              (s - t) * ⟪x₁ - x₀, T.normals j⟫ := by
            rw [← inner_sub_left, show ((1 - s) • x₀ + s • x₁) - ((1 - t) • x₀ + t • x₁) =
              (s - t) • (x₁ - x₀) by module, real_inner_smul_left]
          have hb : (s - t) * ⟪x₁ - x₀, T.normals j⟫ ≤ ε * |⟪x₁ - x₀, T.normals j⟫| :=
            (le_abs_self _).trans <| by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right hst.le (abs_nonneg _)
          linarith [hε_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hjnb⟩)]
    · exact ⟨(Set.Icc (0 : ℝ) 1)ᶜ, fun s hs hB ↦ hs hB.1, isClosed_Icc.isOpen_compl, htI⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc Aset
    (Set.Icc (0 : ℝ) 1 \ Aset) hA_closed hB_closed
    (fun t ht ↦ by by_cases hA : t ∈ Aset; exacts [Or.inl hA, Or.inr ⟨ht, hA⟩])
    (by ext t; simp) with hsubA | hsubB
  · simpa [Aset, x₁] using (hsubA ⟨zero_le_one, le_rfl⟩).2
  · exact absurd ⟨⟨le_rfl, zero_le_one⟩, by simpa using hx₀_mem⟩ (hsubB ⟨le_rfl, zero_le_one⟩).2

/-- If `h ∈ T.cone`, then `T.facetHeightMap hn i h ∈ (T.facetType hn i).cone`. -/
theorem facetHeightMap_mem_cone (hn : 2 ≤ n) (i : Fin N) {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    T.facetHeightMap hn i h ∈ (T.facetType hn i).cone := by
  have h1 : ∀ J ∈ (T.facetType hn i).vertices, ∀ k : Fin (T.neighborCount i), k ∉ J →
      ⟪(T.facetType hn i).vertexPoint J (T.facetHeightMap hn i h),
        (T.facetType hn i).normals k⟫ < T.facetHeightMap hn i h k := by
    intro J hJ k hkJ
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ; obtain ⟨hIv, hiI⟩ := Finset.mem_filter.mp hI
    have hdiff := T.inner_facetEmbed_neighborIdx hn i h
      ((T.facetType hn i).vertexPoint (T.facetVertexSet i I) (T.facetHeightMap hn i h)) k
    rw [T.facetEmbed_vertexPoint hn i hIv hiI h] at hdiff
    nlinarith [hh.1 I hIv (T.neighborIdx i k) fun hm ↦
      hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hm⟩), T.facetNormalScale_pos i k]
  refine ⟨h1, ?_, (T.facetType hn i).nonempty_interior_of_strictSlack h1⟩
  apply Set.image_injective.mpr (T.isometry_facetEmbed hn i h).injective
  have hA_eq : ⇑(T.facetEmbedAffine hn i h) = T.facetEmbed hn i h := funext fun _ ↦ rfl
  rw [T.facetEmbed_image_halfspacePolytope hn i hh, T.facetSet_eq_convexHull hh i,
    ← hA_eq, AffineMap.image_convexHull, hA_eq]; congr 1; ext x
  simp only [Set.mem_image, Finset.mem_coe, facetType, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨I, ⟨hIv, hiI⟩, hx⟩ ↦ ⟨_, ⟨T.facetVertexSet i I, ⟨I, ⟨hIv, hiI⟩, rfl⟩, rfl⟩,
    (T.facetEmbed_vertexPoint hn i hIv hiI h).trans hx⟩,
    fun ⟨_, ⟨_, ⟨I, ⟨hIv, hiI⟩, rfl⟩, rfl⟩, hx⟩ ↦
      ⟨I, ⟨hIv, hiI⟩, (T.facetEmbed_vertexPoint hn i hIv hiI h).symm.trans hx⟩⟩

/-- `T.facetHeightMap hn i` sends ambient translation vectors into the facet translation
subspace. -/
theorem facetHeightMap_translationVecLM_mem (hn : 2 ≤ n) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin n)) :
    T.facetHeightMap hn i (translationVecLM T.normals x) ∈
      translationSubspace (T.facetType hn i).normals := by
  rw [mem_translationSubspace_iff]
  let y : (ℝ ∙ T.normals i)ᗮ := ⟨x - ⟪x, T.normals i⟫ • T.normals i, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, T.norm_normals i]; ring⟩
  refine ⟨T.facetSpaceEquiv hn i y, fun k ↦ ?_⟩
  change ⟪T.facetSpaceEquiv hn i y,
    (T.facetNormalScale i k)⁻¹ • T.facetSpaceEquiv hn i (T.facetProjVec i k)⟫ = _
  rw [real_inner_smul_right, LinearIsometryEquiv.inner_map_map, facetHeightMap_apply,
    translationVecLM_apply, translationVecLM_apply]; congr 1
  change ⟪(y : EuclideanSpace ℝ (Fin n)), (T.facetProjVec i k : EuclideanSpace ℝ (Fin n))⟫ = _
  have hy_ortho := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
  simp only [facetProjVec, inner_sub_right, real_inner_smul_right, hy_ortho, mul_zero, sub_zero]
  simp only [y, inner_sub_left, real_inner_smul_left, real_inner_comm (T.normals i)]

/-- Shifting `h` by an ambient translation leaves the `(n - 1)`-dimensional volume of the reduced
facet polytope invariant. -/
theorem volume_real_facetHeightMap_add_translationVecLM (hn : 2 ≤ n) (i : Fin N) (h : Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    volume.real (halfspacePolytope (T.facetType hn i).normals
        (T.facetHeightMap hn i (h + translationVecLM T.normals v))) =
      volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h)) := by
  obtain ⟨w, hw⟩ := mem_translationSubspace_iff.mp (T.facetHeightMap_translationVecLM_mem hn i v)
  have heq : T.facetHeightMap hn i (h + translationVecLM T.normals v) =
      T.facetHeightMap hn i h + translationVecLM (T.facetType hn i).normals w := by
    rw [map_add]; ext k; simp [hw k]
  rw [heq, halfspacePolytope_add_translationVecLM, Measure.real_def, measure_vadd,
    ← Measure.real_def]

/-- The `(n - 1)`-dimensional Euclidean Hausdorff measure `μHE[n - 1].real` of `facetSet` equals
the `(n - 1)`-dimensional Lebesgue volume of the reduced facet polytope. -/
theorem euclideanHausdorffMeasure_real_facetSet (hn : 2 ≤ n) (i : Fin N) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) :
    μHE[n - 1].real (facetSet T.normals h i) =
      volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h)) := by
  rw [← T.facetEmbed_image_halfspacePolytope hn i hh, Measure.real_def,
    (T.isometry_facetEmbed hn i h).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← Measure.real_def]

/-- The `(n - 1)`-dimensional hyperplane section `{y ∈ (ℝ ∙ u_i)ᗮ | y + h i • u_i ∈ P(h)}`
has the same `(n - 1)`-dimensional volume as the reduced facet polytope. -/
theorem volume_real_facetSection_eq (hn : 2 ≤ n) (i : Fin N) {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    volume.real {y : (ℝ ∙ T.normals i)ᗮ |
        (y : EuclideanSpace ℝ (Fin n)) + h i • T.normals i ∈ halfspacePolytope T.normals h} =
      volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h)) := by
  have himg := T.facetEmbed_image_halfspacePolytope hn i hh
  have hpre : (T.facetSpaceEquiv hn i) ⁻¹'
      halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h) =
      {y : (ℝ ∙ T.normals i)ᗮ |
        (y : EuclideanSpace ℝ (Fin n)) + h i • T.normals i ∈ halfspacePolytope T.normals h} := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hmem : T.facetEmbed hn i h (T.facetSpaceEquiv hn i y) ∈ facetSet T.normals h i :=
        himg ▸ ⟨_, hy, rfl⟩
      simpa [facetEmbed] using hmem.1
    · have ho := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      have hmem : (y : EuclideanSpace ℝ (Fin n)) + h i • T.normals i ∈ facetSet T.normals h i :=
        ⟨hy, by rw [inner_add_left, ho, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
          T.norm_normals i, one_pow, mul_one]⟩
      rw [← himg] at hmem; obtain ⟨z, hz, hzy⟩ := hmem
      have hz_eq : z = T.facetSpaceEquiv hn i y := (T.facetSpaceEquiv hn i).symm.injective
        (Subtype.ext (by simpa [facetEmbed] using add_right_cancel hzy))
      rwa [← hz_eq]
  rw [← hpre, Measure.real_def, Measure.real_def]; congr 1
  exact (T.facetSpaceEquiv hn i).measurePreserving.measure_preimage
    (isClosed_halfspacePolytope _ _).measurableSet.nullMeasurableSet

end FacetReduction

end SimplePolytopeType

end Convex

module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import PaperLib.NumericalAnalysis.FiniteElement.RedGreenRefinement
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Prod
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm

/-!
# Homogeneous Dirichlet Scalar Solver, $P_1$ Nodal Basis, Trapezoidal Quadrature, and Weak IBP

This module extends `ConformingMesh` with the scalar Dirichlet subspace and $P_1$ nodal
infrastructure on `(σ, Q)`-conforming simplicial meshes (`IsConformingMesh Ω mesh σ Q`),
providing the finite element foundation for:

1. **Homogeneous Dirichlet scalar subspace & Lax–Milgram solver**:
   `mem_zeroOnFacetsScalarSubmodule_allDirichlet_iff`,
   `pressureGradNormSq_eq_zero_iff_zero_of_zeroOnFacets`, and
   `existsUnique_homDirichlet_scalarPoisson` via Poincaré on `TauCeti.w1p0Submodule` and
   `existsUnique_bilinear_eq_of_definite`.
2. **Mesh vertices, interior vertices, vertex star area, and nodal $P_1$ hat basis**:
   `meshVertices`, `interiorVertices`, `vertexStarArea`, `IsTriangulationSimplicialComplex`
   (bridging `mesh` to `Geometry.SimplicialComplex ℝ Euc[2]` with maximal 2-faces
   `Finset.univ.image T.points` and `K.space = closure Ω`), `p1NodalHat`, Kronecker delta and
   zero-trace lemmas, expansion formulas `eq_sum_p1NodalHat` / `eq_sum_p1NodalHat_zeroOnFacets`,
   `p1NodalBasis`, `p1NodalBasisZero`, and exact `finrank` formulas.
3. **2D simplex trapezoidal quadrature & lumped-mass inner product**:
   `simplexTrapezoidalIntegral`, `trapezoidalIntegral`, `trapezoidalInner`, the vertex-star
   rearrangement `trapezoidalIntegral_eq_sum_vertexStarArea`, positive definiteness on $V_h$ and
   $V_{0h}$ (`k = 1`), and exactness `setIntegral_affine_eq_simplexTrapezoidalIntegral` on affine
   functions.
4. **Weak second-derivative integration by parts `(49)`–`(50)`**:
   `integral_weakLineDeriv_mul_of_mem_w1p0`, diagonal identity
   `integral_iteratedGradient_one_diag_mul_eq_of_mem_w1p0`, and symmetrized mixed-derivative
   identity `integral_iteratedGradient_one_offdiag_mul_eq_of_mem_w1p0`.

## Main declarations

* `FiniteElement.mem_zeroOnFacetsScalarSubmodule_allDirichlet_iff`,
  `FiniteElement.pressureGradNormSq_eq_zero_iff_zero_of_zeroOnFacets`,
  `FiniteElement.existsUnique_homDirichlet_scalarPoisson`.
* `FiniteElement.meshVertices`, `FiniteElement.interiorVertices`,
  `FiniteElement.vertexStarArea`, `FiniteElement.IsTriangulationSimplicialComplex`,
  `FiniteElement.simplicialComplexOfMesh`, `FiniteElement.p1NodalHat`,
  `FiniteElement.p1NodalHat_mem_zeroOnFacets`, `FiniteElement.p1NodalHat_apply_vertex`,
  `FiniteElement.eq_sum_p1NodalHat`, `FiniteElement.eq_sum_p1NodalHat_zeroOnFacets`,
  `FiniteElement.finrank_conformingScalarFE_one`,
  `FiniteElement.finrank_zeroOnFacetsScalarSubmodule_one`.
* `FiniteElement.simplexTrapezoidalIntegral`, `FiniteElement.trapezoidalIntegral`,
  `FiniteElement.trapezoidalInner`, `FiniteElement.trapezoidalIntegral_eq_sum_vertexStarArea`,
  `FiniteElement.trapezoidalInner_self_eq_zero_iff`,
  `FiniteElement.trapezoidalInner_self_eq_zero_iff_zeroOnFacets`,
  `FiniteElement.setIntegral_affine_eq_simplexTrapezoidalIntegral`.
* `FiniteElement.integral_weakLineDeriv_mul_of_mem_w1p0`,
  `FiniteElement.integral_iteratedGradient_one_diag_mul_eq_of_mem_w1p0`,
  `FiniteElement.integral_iteratedGradient_one_offdiag_mul_eq_of_mem_w1p0`.

## References

* Fethi Ben Belgacem, *Optimisation approach for the Monge-Ampere equation*, arXiv:1701.05388
  (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace RealInnerProductSpace
  Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

private lemma conformingFE_sum_apply {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q} {V : Submodule ℝ (Euc[d] → ℝ)}
    {ι : Type*} (s : Finset ι) (f : ι → ConformingFE hmesh V) (x : Euc[d]) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a + ∑ i ∈ s, f i) x = _
    rw [← ih]
    rfl

/-! ### 1. Homogeneous Dirichlet Scalar Subspace and Lax–Milgram Solver -/

section ScalarDirichletPoisson

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Vanishing on `boundaryMeshFacets Ω mesh` for a scalar finite element coincides with vanishing
everywhere on `frontier Ω`. -/
theorem mem_zeroOnFacetsScalarSubmodule_allDirichlet_iff
    {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ} {v : ConformingScalarFE hmesh k} :
    v ∈ zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh) ↔
      ∀ x ∈ frontier Ω, (v : Euc[d] → ℝ) x = 0 := by
  refine ⟨fun hv x hx ↦ ?_, fun hv b hb x hx ↦ hv x ((mem_boundaryMeshFacets_iff.mp hb).2 hx)⟩
  rw [hmesh.frontier_eq] at hx
  rcases mem_iUnion₂.mp hx with ⟨T, hT, h⟩
  rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
  exact hv (T, i) (mem_boundaryMeshFacets_iff.mpr ⟨hT, hsub⟩) x hxF

/-- On `zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh)`, the `H^1` gradient
seminorm `pressureGradNormSq` is strictly positive-definite via Poincaré on
`TauCeti.w1p0Submodule`. -/
theorem pressureGradNormSq_eq_zero_iff_zero_of_zeroOnFacets [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} {v : ConformingScalarFE hmesh k}
    (hv : v ∈ zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh)) :
    pressureGradNormSq hmesh k v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, pressureGradNormSq_zero]⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hw1p0 : scalarFEToW1p hmesh v ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 :=
    scalarFEToW1p_mem_w1p0Submodule hmesh
      (mem_zeroOnFacetsScalarSubmodule_allDirichlet_iff.mp hv)
  have hgrad0 : ‖TauCeti.W1p.gradient (scalarFEToW1p hmesh v)‖ = 0 :=
    sq_eq_zero_iff.mp ((pressureGradNormSq_eq_w1p hmesh v).symm.trans h0)
  obtain ⟨R, hsub⟩ := hmesh.isBounded.subset_ball (0 : Euc[n + 1])
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (Omega := ⟨Ω, hmesh.isOpen⟩) hsub hw1p0
  rw [hgrad0, mul_zero] at hpoinc
  have hval0 : ‖TauCeti.W1p.value (scalarFEToW1p hmesh v)‖ = 0 :=
    le_antisymm hpoinc (norm_nonneg _)
  have hv_sq : ‖v‖ ^ 2 = 0 := by
    rw [← norm_value_scalarFEToW1p_sq, hval0, sq, mul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)

/-- **Unique solvability of the discrete homogeneous Dirichlet Poisson problem** in
`zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh)`. -/
theorem existsUnique_homDirichlet_scalarPoisson [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (ℓ : ConformingScalarFE hmesh k →ₗ[ℝ] ℝ) :
    ∃! u : zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh),
      ∀ v : zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh),
        pressureGradInner hmesh k u v = ℓ v := by
  let V := zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh)
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ pressureGradInner hmesh k u v
          map_add' := fun v₁ v₂ ↦ by simp only [Submodule.coe_add, map_add]
          map_smul' := fun r v ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, map_add,
          LinearMap.add_apply]
      map_smul' := fun r u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, map_smul,
          LinearMap.smul_apply, RingHom.id_apply] }
  have hdef : ∀ v : V, v ≠ 0 → B v v ≠ 0 := fun v hv heq ↦ hv <| Subtype.ext <|
    (pressureGradNormSq_eq_zero_iff_zero_of_zeroOnFacets hmesh v.property).mp heq
  exact existsUnique_bilinear_eq_of_definite B hdef (ℓ.comp V.subtype)

end ScalarDirichletPoisson

/-! ### 2. Mesh Vertices, Interior Vertices, Vertex Star Area, and Nodal $P_1$ Basis -/

section MeshVerticesAndP1Nodal

variable {d : ℕ}

/-- Finite set of all simplex vertices `T.points i` occurring in `mesh`. -/
def meshVertices (mesh : Finset MeshSimplex[d]) : Finset Euc[d] := by
  classical
  exact mesh.biUnion fun T ↦ Finset.univ.image T.points

@[simp, grind =]
theorem mem_meshVertices_iff {mesh : Finset MeshSimplex[d]} {P : Euc[d]} :
    P ∈ meshVertices mesh ↔ ∃ T ∈ mesh, P ∈ Set.range T.points := by
  classical
  simp only [meshVertices, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_range]

theorem mem_meshVertices_of_point {mesh : Finset MeshSimplex[d]} {T : MeshSimplex[d]}
    (hT : T ∈ mesh) (i : Fin (d + 1)) : T.points i ∈ meshVertices mesh :=
  mem_meshVertices_iff.mpr ⟨T, hT, i, rfl⟩

theorem meshVertices_subset_closure {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {P : Euc[d]}
    (hP : P ∈ meshVertices mesh) : P ∈ closure Ω := by
  obtain ⟨T, hT, i, rfl⟩ := mem_meshVertices_iff.mp hP
  exact hmesh.closedInterior_subset_closure hT (T.point_mem_closedInterior i)

/-- Finite set of mesh vertices lying strictly away from `frontier Ω` (equivalently inside `Ω`
when `IsConformingMesh Ω mesh σ Q`). -/
def interiorVertices (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) : Finset Euc[d] := by
  classical
  exact (meshVertices mesh).filter fun P ↦ P ∉ frontier Ω

@[simp, grind =]
theorem mem_interiorVertices_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {P : Euc[d]} :
    P ∈ interiorVertices Ω mesh ↔ P ∈ meshVertices mesh ∧ P ∉ frontier Ω := by
  classical
  simp [interiorVertices]

theorem mem_interiorVertices_iff_mem_domain {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {P : Euc[d]} :
    P ∈ interiorVertices Ω mesh ↔ P ∈ meshVertices mesh ∧ P ∈ Ω := by
  rw [mem_interiorVertices_iff]
  refine ⟨fun ⟨hP, hnf⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, hΩ⟩ ↦ ⟨hP, ?_⟩⟩
  · have hcl : P ∈ closure Ω := meshVertices_subset_closure hmesh hP
    rw [closure_eq_interior_union_frontier, hmesh.isOpen.interior_eq] at hcl
    exact hcl.elim id fun h ↦ (hnf h).elim
  · rw [hmesh.isOpen.frontier_eq]
    exact fun h ↦ h.2 hΩ

theorem volume_real_closedInterior_pos [NeZero d] (T : MeshSimplex[d]) :
    0 < volume.real T.closedInterior := by
  have hlt : volume T.closedInterior < ⊤ := (isCompact_closedInterior T).measure_lt_top
  have hne : (interior T.closedInterior).Nonempty := nonempty_interior_closedInterior T
  have hpos : 0 < volume T.closedInterior :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hne) (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-- Area of the vertex star around `P` in a 2D triangulation: sum of `volume.real T.closedInterior`
over all triangles `T ∈ mesh` having `P` as a vertex. -/
def vertexStarArea (mesh : Finset MeshSimplex[2]) (P : Euc[2]) : ℝ := by
  classical
  exact ∑ T ∈ mesh, if P ∈ Set.range T.points then volume.real T.closedInterior else 0

theorem vertexStarArea_nonneg (mesh : Finset MeshSimplex[2]) (P : Euc[2]) :
    0 ≤ vertexStarArea mesh P := by
  classical
  rw [vertexStarArea]
  refine Finset.sum_nonneg fun T _ ↦ ?_
  split_ifs
  · exact MeasureTheory.measureReal_nonneg
  · exact le_rfl

theorem vertexStarArea_pos {mesh : Finset MeshSimplex[2]} {P : Euc[2]}
    (hP : P ∈ meshVertices mesh) : 0 < vertexStarArea mesh P := by
  classical
  obtain ⟨T, hT, hPT⟩ := mem_meshVertices_iff.mp hP
  rw [vertexStarArea]
  refine Finset.sum_pos' (fun T _ ↦ by
    split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl])
    ⟨T, hT, by simp [hPT, volume_real_closedInterior_pos T]⟩

/-- Compatibility of a simplicial mesh `mesh : Finset MeshSimplex[d]` with an embedded
`Geometry.SimplicialComplex ℝ Euc[d]` realizing `closure Ω` whose maximal faces are the vertex
sets `Finset.univ.image T.points` (`T ∈ mesh`) and whose vertex set is `meshVertices mesh`. -/
def IsTriangulationSimplicialComplex (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) : Prop :=
  ∃ K : Geometry.SimplicialComplex ℝ Euc[d],
    K.space = closure Ω ∧
    K.vertices = (meshVertices mesh : Set Euc[d]) ∧
    (∀ T ∈ mesh, Finset.univ.image T.points ∈ K.faces) ∧
    ∀ s ∈ K.faces, ∃ T ∈ mesh, s ⊆ Finset.univ.image T.points

private noncomputable def ofSimplicialFacets [DecidableEq Euc[d]]
    (F : Finset (Finset Euc[d])) (hind : ∀ s ∈ F, AffineIndepOn ℝ id (s : Set Euc[d]))
    (hinter : ∀ s₁ ∈ F, ∀ s₂ ∈ F,
      convexHull ℝ (s₁ : Set Euc[d]) ∩ convexHull ℝ (s₂ : Set Euc[d]) ⊆
        convexHull ℝ ((s₁ ∩ s₂ : Finset Euc[d]) : Set Euc[d])) :
    Geometry.SimplicialComplex ℝ Euc[d] where
  faces := {s : Finset Euc[d] | s.Nonempty ∧ ∃ T ∈ F, s ⊆ T}
  isRelLowerSet_faces := by
    rintro s ⟨hsne, T, hTF, hsT⟩
    exact ⟨hsne, fun t hts htne ↦ ⟨htne, T, hTF, hts.trans hsT⟩⟩
  indep := by
    rintro s ⟨_, T, hTF, hsT⟩
    exact (hind T hTF).mono (Finset.coe_subset.mpr hsT)
  inter_subset_convexHull := by
    rintro s₁ s₂ ⟨_, T₁, hT₁, hs₁⟩ ⟨_, T₂, hT₂, hs₂⟩ x ⟨hx₁, hx₂⟩
    have hxT := hinter T₁ hT₁ T₂ hT₂
      ⟨convexHull_mono (Finset.coe_subset.mpr hs₁) hx₁,
       convexHull_mono (Finset.coe_subset.mpr hs₂) hx₂⟩
    have hind_int : AffineIndepOn ℝ id ((T₁ ∩ T₂ : Finset Euc[d]) : Set Euc[d]) :=
      (hind T₁ hT₁).mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    have h1 : convexHull ℝ (s₁ : Set Euc[d]) ∩
          convexHull ℝ ((T₁ ∩ T₂ : Finset Euc[d]) : Set Euc[d]) =
        convexHull ℝ ((s₁ ∩ (T₁ ∩ T₂) : Finset Euc[d]) : Set Euc[d]) := by
      rw [Finset.coe_inter (s₁ := s₁)]
      exact ((hind T₁ hT₁).convexHull_inter hs₁ Finset.inter_subset_left).symm
    have h2 : convexHull ℝ (s₂ : Set Euc[d]) ∩
          convexHull ℝ ((T₁ ∩ T₂ : Finset Euc[d]) : Set Euc[d]) =
        convexHull ℝ ((s₂ ∩ (T₁ ∩ T₂) : Finset Euc[d]) : Set Euc[d]) := by
      rw [Finset.coe_inter (s₁ := s₂)]
      exact ((hind T₂ hT₂).convexHull_inter hs₂ Finset.inter_subset_right).symm
    have hgl := hind_int.convexHull_inter (s := T₁ ∩ T₂) (t₁ := s₁ ∩ (T₁ ∩ T₂))
      (t₂ := s₂ ∩ (T₁ ∩ T₂)) Finset.inter_subset_right Finset.inter_subset_right
    have hxeq : x ∈ convexHull ℝ (((s₁ ∩ (T₁ ∩ T₂)) ∩
        (s₂ ∩ (T₁ ∩ T₂)) : Finset Euc[d]) : Set Euc[d]) := by
      rw [Finset.coe_inter (s₁ := s₁ ∩ (T₁ ∩ T₂)), hgl]
      exact ⟨h1 ▸ ⟨hx₁, hxT⟩, h2 ▸ ⟨hx₂, hxT⟩⟩
    refine convexHull_mono ?_ hxeq
    rw [← Finset.coe_inter]
    exact Finset.coe_subset.mpr fun z hz ↦ by
      simp only [Finset.mem_inter] at hz ⊢; exact ⟨hz.1.1, hz.2.1⟩

/-- Vertex-to-vertex closed-simplex intersection compatibility on a conforming mesh guarantees
`IsTriangulationSimplicialComplex Ω mesh`. -/
theorem isTriangulationSimplicialComplex_of_inter_subset
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (hinter : ∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh,
      T₁.closedInterior ∩ T₂.closedInterior ⊆
        convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points)) :
    IsTriangulationSimplicialComplex Ω mesh := by
  classical
  let F : Finset (Finset Euc[d]) := mesh.image fun T ↦ Finset.univ.image T.points
  have hrange : ∀ T : MeshSimplex[d],
      ((Finset.univ.image T.points : Finset Euc[d]) : Set Euc[d]) = Set.range T.points :=
    fun T ↦ by ext x; simp
  have hind : ∀ s ∈ F, AffineIndepOn ℝ id (s : Set Euc[d]) := fun s hs ↦ by
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hs; rw [hrange T]; exact T.independent.range
  have hinterF : ∀ s₁ ∈ F, ∀ s₂ ∈ F,
      convexHull ℝ (s₁ : Set Euc[d]) ∩ convexHull ℝ (s₂ : Set Euc[d]) ⊆
        convexHull ℝ ((s₁ ∩ s₂ : Finset Euc[d]) : Set Euc[d]) := by
    rintro s₁ hs₁ s₂ hs₂
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hs₂
    rw [Finset.coe_inter, hrange T₁, hrange T₂,
      T₁.convexHull_eq_closedInterior, T₂.convexHull_eq_closedInterior]
    exact hinter T₁ hT₁ T₂ hT₂
  let K := ofSimplicialFacets F hind hinterF
  have hfaces_iff : ∀ s : Finset Euc[d],
      s ∈ K.faces ↔ s.Nonempty ∧ ∃ T ∈ mesh, s ⊆ Finset.univ.image T.points := fun s ↦ by
    refine ⟨fun ⟨hne, t, htF, hst⟩ ↦ ?_, fun ⟨hne, T, hT, hsub⟩ ↦
      ⟨hne, Finset.univ.image T.points, Finset.mem_image_of_mem _ hT, hsub⟩⟩
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp htF; exact ⟨hne, T, hT, hst⟩
  refine ⟨K, ?_, ?_, fun T hT ↦ (hfaces_iff _).mpr ⟨⟨T.points 0, by simp⟩, T, hT, Subset.rfl⟩,
    fun s hs ↦ ((hfaces_iff s).mp hs).2⟩
  · ext x; rw [K.mem_space_iff, ← hmesh.iUnion_closedInterior]
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨s, hs, hxs⟩ ↦ ?_, fun ⟨T, hT, hxT⟩ ↦ ?_⟩
    · obtain ⟨_, T, hT, hsub⟩ := (hfaces_iff s).mp hs
      refine ⟨T, hT, T.convexHull_eq_closedInterior ▸ convexHull_mono ?_ hxs⟩
      intro y hy; simpa using hsub hy
    · refine ⟨Finset.univ.image T.points,
        (hfaces_iff _).mpr ⟨⟨T.points 0, by simp⟩, T, hT, Subset.rfl⟩, ?_⟩
      rwa [hrange T, T.convexHull_eq_closedInterior]
  · ext P
    simp only [Geometry.SimplicialComplex.mem_vertices, Finset.mem_coe, mem_meshVertices_iff,
      Set.mem_range, hfaces_iff]
    refine ⟨fun ⟨_, T, hT, hsub⟩ ↦ ⟨T, hT, ?_⟩, fun ⟨T, hT, i, hi⟩ ↦ ?_⟩
    · have := hsub (Finset.mem_singleton_self P); simpa using this
    · refine ⟨Finset.singleton_nonempty P, T, hT, Finset.singleton_subset_iff.mpr ?_⟩
      simpa using ⟨i, hi⟩

/-- Canonical `Geometry.SimplicialComplex ℝ Euc[d]` extracted from
`IsTriangulationSimplicialComplex Ω mesh`. -/
def simplicialComplexOfMesh {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (htri : IsTriangulationSimplicialComplex Ω mesh) : Geometry.SimplicialComplex ℝ Euc[d] :=
  htri.choose

theorem simplicialComplexOfMesh_space {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (htri : IsTriangulationSimplicialComplex Ω mesh) :
    (simplicialComplexOfMesh htri).space = closure Ω := htri.choose_spec.1

theorem simplicialComplexOfMesh_vertices {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (htri : IsTriangulationSimplicialComplex Ω mesh) :
    (simplicialComplexOfMesh htri).vertices = (meshVertices mesh : Set Euc[d]) :=
  htri.choose_spec.2.1

theorem simplicialComplexOfMesh_mem_faces_of_mem {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (htri : IsTriangulationSimplicialComplex Ω mesh) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    Finset.univ.image T.points ∈ (simplicialComplexOfMesh htri).faces :=
  htri.choose_spec.2.2.1 T hT

/-- On each simplex `T ∈ mesh`, `K.nodalP1Basis Q` evaluates to `barycentricCoord T i` if
`Q = T.points i`, and to `0` if `Q ∉ Set.range T.points`. -/
theorem nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} (htri : IsTriangulationSimplicialComplex Ω mesh)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (Q x : Euc[d]) (hx : x ∈ T.closedInterior) :
    (simplicialComplexOfMesh htri).nodalP1Basis Q x =
      if h : Q ∈ Set.range T.points then barycentricCoord T h.choose x else 0 := by
  classical
  let sT : Finset Euc[d] := Finset.univ.image T.points
  have hcoe : (sT : Set Euc[d]) = Set.range T.points := by ext z; simp [sT]
  let w : Euc[d] → ℝ := fun z ↦
    if h : z ∈ Set.range T.points then barycentricCoord T h.choose x else 0
  have hw0 : ∀ z ∉ sT, w z = 0 := fun z hz ↦ by
    have hz' : z ∉ Set.range T.points := by rwa [← hcoe]
    dsimp only [w]; rw [dite_eq_right_of_eq_false (eq_false hz')]
  have hw_pt : ∀ i : Fin (d + 1), w (T.points i) = barycentricCoord T i x := fun i ↦ by
    have hi : T.points i ∈ Set.range T.points := ⟨i, rfl⟩
    dsimp only [w]
    rw [dite_eq_left_of_eq_true (eq_true hi), T.independent.injective hi.choose_spec]
  have hw1 : ∑ z ∈ sT, w z = 1 := by
    rw [show sT = Finset.univ.image T.points from rfl,
      Finset.sum_image (fun i _ j _ hij ↦ T.independent.injective hij)]
    simp_rw [hw_pt]; exact sum_barycentricCoord T x
  have hwx : ∑ z ∈ sT, w z • z = x := by
    rw [show sT = Finset.univ.image T.points from rfl,
      Finset.sum_image (fun i _ j _ hij ↦ T.independent.injective hij)]
    simp_rw [hw_pt]
    have hcomb := (simplexAffineBasis T).affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis T).sum_coord_apply_eq_one x)] at hcomb
    simpa only [barycentricCoord_def, simplexAffineBasis_apply] using hcomb
  exact (simplicialComplexOfMesh htri).nodalP1Basis_eq_of_mem_convexHull
    (simplicialComplexOfMesh_mem_faces_of_mem htri hT)
    (by rwa [hcoe, T.convexHull_eq_closedInterior]) hw0 hw1 hwx Q

private lemma continuousOn_finset_biUnion_of_isClosed {ι E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {s : Finset ι} {C : ι → Set E} {f : E → F}
    (hC : ∀ i ∈ s, IsClosed (C i)) (hf : ∀ i ∈ s, ContinuousOn f (C i)) :
    ContinuousOn f (⋃ i ∈ s, C i) := by
  rw [continuousOn_iff_isClosed]; intro K hK
  refine ⟨⋃ i ∈ s, (C i ∩ f ⁻¹' K),
    isClosed_biUnion_finset fun i hi ↦ (hf i hi).preimage_isClosed_of_isClosed (hC i hi) hK, ?_⟩
  ext x; constructor
  · rintro ⟨hfx, hx⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨i, hi, hxi, hfx⟩, hx⟩
  · rintro ⟨hx, hxC⟩
    obtain ⟨i, hi, _, hfx⟩ := mem_iUnion₂.mp hx
    exact ⟨hfx, hxC⟩

private lemma barycentricCoord_mem_polyFunSubmodule (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (barycentricCoord T i : Euc[d] → ℝ) ∈ Module.polyFunSubmodule Euc[d] 1 := by
  let c₀ : ℝ := barycentricCoord T i 0
  let L : Euc[d] →ₗ[ℝ] ℝ := (barycentricCoord T i).linear
  have heq : (barycentricCoord T i : Euc[d] → ℝ) = fun x ↦ c₀ + L x := funext fun x ↦ by
    have h := (barycentricCoord T i).map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    dsimp only [c₀, L]; linarith [h]
  rw [heq]
  refine Submodule.add_mem _ (Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C c₀,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), fun _ ↦ by simp⟩)
    (Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨∑ j : Fin d, MvPolynomial.C (L (EuclideanSpace.single j 1)) * MvPolynomial.X j, ?_,
        fun x ↦ ?_⟩)
  · rw [MvPolynomial.mem_restrictTotalDegree]
    exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · simp only [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hx_rep : x = ∑ j : Fin d, (x j) • EuclideanSpace.single j (1 : ℝ) := by
      have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        starRingEnd_apply, star_one, one_mul] at h
      exact h.symm
    conv_lhs => rw [hx_rep]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Piecewise-affine $P_1$ nodal hat function `w_P ∈ ConformingScalarFE hmesh 1` associated with
vertex `P : Euc[d]` on a simplicial triangulation `htri : IsTriangulationSimplicialComplex Ω mesh`.
-/
def p1NodalHat {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (P : Euc[d]) :
    ConformingScalarFE hmesh 1 where
  toFun := (simplicialComplexOfMesh htri).nodalP1Basis P
  mem_submodule' := by
    have hcont_cell : ∀ T ∈ mesh, ContinuousOn ((simplicialComplexOfMesh htri).nodalP1Basis P)
        T.closedInterior := fun T hT ↦ by
      by_cases hP : P ∈ Set.range T.points
      · refine (barycentricCoord T hP.choose).continuous_of_finiteDimensional.continuousOn.congr
          fun x hx ↦ ?_
        rw [nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT P x hx,
          dite_eq_left_of_eq_true (eq_true hP)]
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
        rw [nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT P x hx,
          dite_eq_right_of_eq_false (eq_false hP)]
    refine ⟨(hmesh.iUnion_closedInterior ▸ continuousOn_finset_biUnion_of_isClosed
      (fun T _ ↦ isClosed_closedInterior T) hcont_cell), fun T hT ↦ ?_⟩
    by_cases hP : P ∈ Set.range T.points
    · refine ⟨barycentricCoord T hP.choose, barycentricCoord_mem_polyFunSubmodule T _,
        fun x hx ↦ ?_⟩
      rw [nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT P x hx,
        dite_eq_left_of_eq_true (eq_true hP)]
    · exact ⟨0, Submodule.zero_mem _, fun x hx ↦ by
        rw [nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT P x hx,
          dite_eq_right_of_eq_false (eq_false hP)]; rfl⟩
  eq_zero_of_notMem' := fun x hx ↦
    (simplicialComplexOfMesh htri).nodalP1Basis_of_notMem_space
      (by rwa [simplicialComplexOfMesh_space htri])

@[simp, grind =]
theorem p1NodalHat_apply {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (P x : Euc[d]) :
    p1NodalHat hmesh htri P x = (simplicialComplexOfMesh htri).nodalP1Basis P x := rfl

theorem p1NodalHat_apply_vertex {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (P : Euc[d]) {R : Euc[d]} (hR : R ∈ meshVertices mesh) :
    p1NodalHat hmesh htri P R = if R = P then 1 else 0 := by
  classical
  rw [p1NodalHat_apply]
  exact (simplicialComplexOfMesh htri).nodalP1Basis_eq_ite_of_mem_vertices
    (simplicialComplexOfMesh_vertices htri ▸ hR) P

theorem p1NodalHat_mem_zeroOnFacets {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {P : Euc[d]} (hP : P ∈ interiorVertices Ω mesh) :
    p1NodalHat hmesh htri P ∈ zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh) := by
  classical
  rw [mem_zeroOnFacetsScalarSubmodule_iff]
  intro ⟨T, i⟩ hb x hx
  have hT : T ∈ mesh := (mem_boundaryMeshFacets_iff.mp hb).1
  have hsub : simplexFace T i ⊆ frontier Ω := (mem_boundaryMeshFacets_iff.mp hb).2
  have hnf : P ∉ frontier Ω := (mem_interiorVertices_iff.mp hP).2
  rw [p1NodalHat_apply, nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT P x hx.1]
  split_ifs with hPr
  · have hidx : hPr.choose = i := by
      by_contra hne
      have hmf : T.points hPr.choose ∈ simplexFace T i := by
        refine ⟨T.point_mem_closedInterior _, ?_⟩
        change barycentricCoord T i (T.points hPr.choose) = 0
        rw [barycentricCoord_apply_vertex, ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim]
      exact hnf (hsub (hPr.choose_spec ▸ hmf))
    rw [hidx]; exact hx.2
  · rfl

private lemma principalNode_mem_range_points_deg_one (T : MeshSimplex[d])
    (α : MvPolynomial.PrincipalLattice d 1) : T.principalNode α ∈ Set.range T.points := by
  have hsum_le : ∑ j : Fin d, α.val j ≤ 1 := by
    simpa [MvPolynomial.mem_principalLatticeFinset_iff] using α.property
  by_cases hzero : ∀ j : Fin d, α.val j = 0
  · refine ⟨Fin.last d, ?_⟩
    rw [Affine.Simplex.principalNode_eq_sum_smul]
    have hslack : MvPolynomial.barycentricSlack α = 1 := by
      have h := MvPolynomial.sum_add_barycentricSlack α
      simp only [hzero, Finset.sum_const_zero, zero_add] at h
      exact h
    have hw : ∀ i : Fin (d + 1), Affine.Simplex.principalWeights d 1 α i =
        if i = Fin.last d then 1 else 0 := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Affine.Simplex.principalWeights_last_of_pos Nat.one_pos, hslack]
      · simp [Fin.castSucc_ne_last j,
          Affine.Simplex.principalWeights_castSucc_of_pos Nat.one_pos, hzero j]
    simp_rw [hw, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]; simp
  · push Not at hzero
    obtain ⟨j₀, hj₀⟩ := hzero
    have hj₀_eq : α.val j₀ = 1 := le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)).trans hsum_le)
      (Nat.pos_of_ne_zero hj₀)
    have hother : ∀ j : Fin d, j ≠ j₀ → α.val j = 0 := fun j hj ↦ by
      have h2 := Finset.add_sum_erase Finset.univ α.val (Finset.mem_univ j₀)
      have hle : α.val j ≤ ∑ r ∈ Finset.univ.erase j₀, α.val r := Finset.single_le_sum
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      omega
    have hslack : MvPolynomial.barycentricSlack α = 0 := by
      have h := MvPolynomial.sum_add_barycentricSlack α
      have hsum1 : ∑ j : Fin d, α.val j = 1 := by
        rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ hother j hj)
          (fun hn ↦ (hn (Finset.mem_univ j₀)).elim), hj₀_eq]
      omega
    refine ⟨Fin.castSucc j₀, ?_⟩
    rw [Affine.Simplex.principalNode_eq_sum_smul]
    have hw : ∀ i : Fin (d + 1), Affine.Simplex.principalWeights d 1 α i =
        if i = Fin.castSucc j₀ then 1 else 0 := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [(Fin.castSucc_ne_last j₀).symm,
          Affine.Simplex.principalWeights_last_of_pos Nat.one_pos, hslack]
      · rw [Affine.Simplex.principalWeights_castSucc_of_pos Nat.one_pos]
        by_cases hj : j = j₀
        · subst hj; simp [hj₀_eq]
        · simp [Fin.castSucc_inj, hj, hother j hj]
    simp_rw [hw, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]; simp

/-- **Exact nodal $P_1$ expansion** on `V_h = ConformingScalarFE hmesh 1`. -/
theorem eq_sum_p1NodalHat {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (v : ConformingScalarFE hmesh 1) :
    v = ∑ P ∈ meshVertices mesh, v P • p1NodalHat hmesh htri P := by
  classical
  refine ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ ?_
  obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
  obtain ⟨pT, hpT, heq_p⟩ := (ConformingFE.toSubmoduleLM v).property.2 T hT
  have hpoly_val : ∀ z : Euc[d],
      pT z = ∑ i : Fin (d + 1), barycentricCoord T i z * pT (T.points i) := by
    let q : Euc[d] → ℝ :=
      ∑ i : Fin (d + 1), pT (T.points i) • (barycentricCoord T i : Euc[d] → ℝ)
    have hq_mem : q ∈ Module.polyFunSubmodule Euc[d] 1 :=
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (barycentricCoord_mem_polyFunSubmodule T i)
    have hq_apply : ∀ z : Euc[d],
        q z = ∑ i : Fin (d + 1), barycentricCoord T i z * pT (T.points i) := fun z ↦ by
      simp [q, Finset.sum_apply, mul_comm]
    have hdiff := T.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero (k := 1)
      (Submodule.sub_mem _ hpT hq_mem) fun α ↦ by
      obtain ⟨i, hi⟩ := principalNode_mem_range_points_deg_one T α
      rw [← hi, Pi.sub_apply, sub_eq_zero, hq_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [barycentricCoord_apply_vertex, ite_eq_right_iff.mpr fun h ↦ (hji h).elim, zero_mul])
        (fun hn ↦ (hn (Finset.mem_univ i)).elim)]
      rw [barycentricCoord_apply_vertex]; split_ifs with h
      · exact (one_mul _).symm
      · exact (h rfl).elim
    exact fun z ↦ by rw [← hq_apply z]; exact sub_eq_zero.mp (congrFun hdiff z)
  have hv_aff : (v : Euc[d] → ℝ) x =
      ∑ i : Fin (d + 1), barycentricCoord T i x * v (T.points i) := by
    change (ConformingFE.toSubmoduleLM v : Euc[d] → ℝ) x = _
    rw [heq_p hxT, hpoly_val x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = _ * (ConformingFE.toSubmoduleLM v : Euc[d] → ℝ) (T.points i)
    rw [heq_p (T.point_mem_closedInterior i)]
  have hsum_rhs : (∑ P ∈ meshVertices mesh, v P • p1NodalHat hmesh htri P :
      ConformingScalarFE hmesh 1) x =
      ∑ i : Fin (d + 1), barycentricCoord T i x * v (T.points i) := by
    rw [conformingFE_sum_apply]
    have hterm : ∀ P : Euc[d], (v P • p1NodalHat hmesh htri P) x =
        v P * (simplicialComplexOfMesh htri).nodalP1Basis P x := fun _ ↦ rfl
    simp_rw [hterm]
    have hsub : Finset.univ.image T.points ⊆ meshVertices mesh := fun P hP ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP; exact mem_meshVertices_of_point hT i
    rw [← Finset.sum_subset hsub fun P _ hPnot ↦ by
      have hPr : P ∉ Set.range T.points := fun ⟨i, hi⟩ ↦
        hPnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      rw [nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT P x hxT,
        dite_eq_right_of_eq_false (eq_false hPr), mul_zero]]
    rw [Finset.sum_image (fun i _ j _ hij ↦ T.independent.injective hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : T.points i ∈ Set.range T.points := ⟨i, rfl⟩
    rw [nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT (T.points i) x hxT,
      dite_eq_left_of_eq_true (eq_true hi), T.independent.injective hi.choose_spec, mul_comm]
  exact hv_aff.trans hsum_rhs.symm

/-- **Exact interior nodal $P_1$ expansion** on
`V_{0h} = zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh)`. -/
theorem eq_sum_p1NodalHat_zeroOnFacets {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) {v : ConformingScalarFE hmesh 1}
    (hv : v ∈ zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh)) :
    v = ∑ P ∈ interiorVertices Ω mesh, v P • p1NodalHat hmesh htri P := by
  classical
  have hsub : interiorVertices Ω mesh ⊆ meshVertices mesh := Finset.filter_subset _ _
  have hzero : ∀ P ∈ meshVertices mesh, P ∉ interiorVertices Ω mesh →
      v P • p1NodalHat hmesh htri P = 0 := fun P hPm hPnot ↦ by
    have hfr : P ∈ frontier Ω := by
      by_contra hnf; exact hPnot (mem_interiorVertices_iff.mpr ⟨hPm, hnf⟩)
    rw [mem_zeroOnFacetsScalarSubmodule_allDirichlet_iff.mp hv P hfr, zero_smul]
  exact (eq_sum_p1NodalHat hmesh htri v).trans (Finset.sum_subset hsub hzero).symm

theorem linearIndependent_p1NodalHat {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh) :
    LinearIndependent ℝ (fun P : meshVertices mesh ↦ p1NodalHat hmesh htri P.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc P
  have hval := congrArg (fun u : ConformingScalarFE hmesh 1 ↦ u P.val) hc
  rw [conformingFE_sum_apply] at hval
  change ∑ Q : meshVertices mesh, c Q * p1NodalHat hmesh htri Q.val P.val = 0 at hval
  rw [Finset.sum_eq_single P] at hval
  · rw [p1NodalHat_apply_vertex hmesh htri P.val P.property] at hval
    split_ifs at hval with h
    · simpa using hval
    · exact (h rfl).elim
  · intro Q _ hQP
    rw [p1NodalHat_apply_vertex hmesh htri Q.val P.property]
    split_ifs with h
    · exact (hQP (Subtype.ext h.symm)).elim
    · exact mul_zero _
  · intro hn; exact (hn (Finset.mem_univ P)).elim

/-- Nodal $P_1$ hat basis of `ConformingScalarFE hmesh 1` indexed by `meshVertices mesh`. -/
def p1NodalBasis {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh) :
    Module.Basis (meshVertices mesh) ℝ (ConformingScalarFE hmesh 1) :=
  Module.Basis.mk (linearIndependent_p1NodalHat hmesh htri) fun v _ ↦ by
    have hv : v = ∑ P : meshVertices mesh, v P.val • p1NodalHat hmesh htri P.val := by
      have h := eq_sum_p1NodalHat hmesh htri v
      rwa [← Finset.sum_attach (meshVertices mesh)
        (fun P ↦ v P • p1NodalHat hmesh htri P)] at h
    rw [hv]
    exact Submodule.sum_mem _ fun P _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩)

/-- Exact dimension formula `finrank ℝ (ConformingScalarFE hmesh 1) = (meshVertices mesh).card`. -/
theorem finrank_conformingScalarFE_one {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) :
    Module.finrank ℝ (ConformingScalarFE hmesh 1) = (meshVertices mesh).card := by
  rw [Module.finrank_eq_card_basis (p1NodalBasis hmesh htri), Fintype.card_coe]

/-- Interior nodal $P_1$ hat basis of `zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω
mesh)` indexed by `interiorVertices Ω mesh`. -/
def p1NodalBasisZero {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh) :
    Module.Basis (interiorVertices Ω mesh) ℝ
      (zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh)) :=
  Module.Basis.mk
    (v := fun P : interiorVertices Ω mesh ↦
      (⟨p1NodalHat hmesh htri P.val, p1NodalHat_mem_zeroOnFacets hmesh htri P.property⟩ :
        zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh)))
    (by
      classical
      rw [Fintype.linearIndependent_iff]
      intro c hc P
      have hc' : ∑ Q : interiorVertices Ω mesh, c Q • p1NodalHat hmesh htri Q.val = 0 := by
        simpa using congrArg Subtype.val hc
      have hval := congrArg (fun u : ConformingScalarFE hmesh 1 ↦ u P.val) hc'
      rw [conformingFE_sum_apply] at hval
      change ∑ Q : interiorVertices Ω mesh, c Q * p1NodalHat hmesh htri Q.val P.val = 0 at hval
      have hPm : P.val ∈ meshVertices mesh := (Finset.filter_subset _ _) P.property
      rw [Finset.sum_eq_single P] at hval
      · rw [p1NodalHat_apply_vertex hmesh htri P.val hPm] at hval
        split_ifs at hval with h
        · simpa using hval
        · exact (h rfl).elim
      · intro Q _ hQP
        rw [p1NodalHat_apply_vertex hmesh htri Q.val hPm]
        split_ifs with h
        · exact (hQP (Subtype.ext h.symm)).elim
        · exact mul_zero _
      · intro hn; exact (hn (Finset.mem_univ P)).elim)
    (by
      classical
      rintro ⟨v, hv⟩ _
      have hv_sum : (⟨v, hv⟩ : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh)) =
          ∑ P : interiorVertices Ω mesh, v P.val • ⟨p1NodalHat hmesh htri P.val,
            p1NodalHat_mem_zeroOnFacets hmesh htri P.property⟩ := by
        apply Subtype.ext
        have h := eq_sum_p1NodalHat_zeroOnFacets hmesh htri hv
        rw [← Finset.sum_attach (interiorVertices Ω mesh)
          (fun P ↦ v P • p1NodalHat hmesh htri P)] at h
        simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.univ_eq_attach] using h
      rw [hv_sum]
      exact Submodule.sum_mem _ fun P _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩))

/-- Exact interior DOF dimension formula
`finrank ℝ (zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh)) =
(interiorVertices Ω mesh).card`. -/
theorem finrank_zeroOnFacetsScalarSubmodule_one {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) :
    Module.finrank ℝ (zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh)) =
      (interiorVertices Ω mesh).card := by
  rw [Module.finrank_eq_card_basis (p1NodalBasisZero hmesh htri), Fintype.card_coe]

end MeshVerticesAndP1Nodal

/-! ### 3. 2D Simplex Trapezoidal Quadrature and Lumped-Mass Inner Product -/

section TrapezoidalQuadrature

/-- Local 2D simplex vertex-trapezoidal quadrature rule
`(|T| / 3) * (f(v_0) + f(v_1) + f(v_2))`. -/
def simplexTrapezoidalIntegral (T : MeshSimplex[2]) (f : Euc[2] → ℝ) : ℝ :=
  (volume.real T.closedInterior / 3) * ∑ i : Fin 3, f (T.points i)

theorem simplexTrapezoidalIntegral_def (T : MeshSimplex[2]) (f : Euc[2] → ℝ) :
    simplexTrapezoidalIntegral T f =
      (volume.real T.closedInterior / 3) * ∑ i : Fin 3, f (T.points i) := rfl

/-- Global mesh vertex-trapezoidal quadrature rule `∑_{T ∈ mesh} simplexTrapezoidalIntegral T f`.
-/
def trapezoidalIntegral (mesh : Finset MeshSimplex[2]) (f : Euc[2] → ℝ) : ℝ :=
  ∑ T ∈ mesh, simplexTrapezoidalIntegral T f

theorem trapezoidalIntegral_def (mesh : Finset MeshSimplex[2]) (f : Euc[2] → ℝ) :
    trapezoidalIntegral mesh f = ∑ T ∈ mesh, simplexTrapezoidalIntegral T f := rfl

/-- Exact vertex-star rearrangement:
`trapezoidalIntegral mesh f = (1 / 3) * ∑ P ∈ meshVertices mesh, vertexStarArea mesh P * f P`. -/
theorem trapezoidalIntegral_eq_sum_vertexStarArea (mesh : Finset MeshSimplex[2])
    (f : Euc[2] → ℝ) :
    trapezoidalIntegral mesh f =
      (1 / 3 : ℝ) * ∑ P ∈ meshVertices mesh, vertexStarArea mesh P * f P := by
  classical
  have h1 : trapezoidalIntegral mesh f =
      (1 / 3 : ℝ) * ∑ T ∈ mesh, ∑ P ∈ Finset.univ.image T.points,
        volume.real T.closedInterior * f P := by
    rw [trapezoidalIntegral_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [simplexTrapezoidalIntegral_def,
      Finset.sum_image (fun i _ j _ hij ↦ T.independent.injective hij), ← Finset.mul_sum]
    ring
  have hsplit : ∀ T ∈ mesh, ∑ P ∈ Finset.univ.image T.points,
      volume.real T.closedInterior * f P =
      ∑ P ∈ meshVertices mesh,
        if P ∈ Set.range T.points then volume.real T.closedInterior * f P else 0 := by
    intro T hT
    have hsub : Finset.univ.image T.points ⊆ meshVertices mesh := fun P hP ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP; exact mem_meshVertices_of_point hT i
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun P hP ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      exact (ite_eq_left_iff.mpr fun hn ↦ (hn ⟨i, rfl⟩).elim).symm
    · intro P _ hPn
      have hnr : P ∉ Set.range T.points := fun ⟨i, hi⟩ ↦
        hPn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      exact ite_eq_right_iff.mpr fun h ↦ (hnr h).elim
  rw [h1, Finset.sum_congr rfl hsplit, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [vertexStarArea, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  split_ifs <;> ring

/-- Bilinear lumped-mass inner product `trapezoidalIntegral mesh (fun x ↦ u x * v x)` on
`ConformingScalarFE hmesh k`. -/
def trapezoidalInner {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    ConformingScalarFE hmesh k →ₗ[ℝ] ConformingScalarFE hmesh k →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ trapezoidalIntegral mesh fun x ↦ u x * v x
      map_add' := fun v₁ v₂ ↦ by
        simp only [trapezoidalIntegral_def, simplexTrapezoidalIntegral_def, ConformingFE.coe_add,
          Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_add]
      map_smul' := fun r v ↦ by
        simp only [trapezoidalIntegral_def, simplexTrapezoidalIntegral_def, ConformingFE.coe_smul,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, trapezoidalIntegral_def,
      simplexTrapezoidalIntegral_def, ConformingFE.coe_add, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp_rw [add_mul, Finset.sum_add_distrib, ← mul_add]
  map_smul' r u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, trapezoidalIntegral_def, simplexTrapezoidalIntegral_def, ConformingFE.coe_smul,
      Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem trapezoidalInner_def {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u v : ConformingScalarFE hmesh k) :
    trapezoidalInner hmesh k u v = trapezoidalIntegral mesh fun x ↦ u x * v x := rfl

theorem trapezoidalInner_comm {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (u v : ConformingScalarFE hmesh k) :
    trapezoidalInner hmesh k u v = trapezoidalInner hmesh k v u := by
  simp only [trapezoidalInner_def, trapezoidalIntegral_def, simplexTrapezoidalIntegral_def,
    mul_comm]

theorem trapezoidalInner_self_nonneg {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (u : ConformingScalarFE hmesh k) :
    0 ≤ trapezoidalInner hmesh k u u := by
  rw [trapezoidalInner_def, trapezoidalIntegral_eq_sum_vertexStarArea]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun P _ ↦
    mul_nonneg (vertexStarArea_nonneg mesh P) (mul_self_nonneg _))

/-- Positive definiteness of `trapezoidalInner` on `V_h = ConformingScalarFE hmesh 1`. -/
theorem trapezoidalInner_self_eq_zero_iff {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (u : ConformingScalarFE hmesh 1) :
    trapezoidalInner hmesh 1 u u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; simp⟩
  rw [trapezoidalInner_def, trapezoidalIntegral_eq_sum_vertexStarArea] at h0
  have hsum0 : ∑ P ∈ meshVertices mesh, vertexStarArea mesh P * (u P * u P) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hterm : ∀ P ∈ meshVertices mesh, vertexStarArea mesh P * (u P * u P) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun P _ ↦
      mul_nonneg (vertexStarArea_nonneg mesh P) (mul_self_nonneg _)).mp hsum0
  have huP : ∀ P ∈ meshVertices mesh, u P = 0 := fun P hP ↦
    mul_self_eq_zero.mp ((mul_eq_zero.mp (hterm P hP)).resolve_left (vertexStarArea_pos hP).ne')
  rw [eq_sum_p1NodalHat hmesh htri u]
  exact Finset.sum_eq_zero fun P hP ↦ by rw [huP P hP, zero_smul]

/-- Positive definiteness of `trapezoidalInner` on `V_{0h}`. -/
theorem trapezoidalInner_self_eq_zero_iff_zeroOnFacets {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh)
    (u : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh)) :
    trapezoidalInner hmesh 1 u u = 0 ↔ u = 0 := by
  rw [trapezoidalInner_self_eq_zero_iff hmesh htri (u : ConformingScalarFE hmesh 1)]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by subst h; rfl⟩

private def refTriangleCycle : Euc[2] ≃ᵃ[ℝ] Euc[2] where
  toFun u := WithLp.toLp 2 ![1 - u 0 - u 1, u 0]
  invFun v := WithLp.toLp 2 ![v 1, 1 - v 0 - v 1]
  left_inv u := by
    ext i; fin_cases i
    · simp
    · simp; ring
  right_inv v := by
    ext i; fin_cases i <;> simp
  linear :=
    { toFun := fun u ↦ WithLp.toLp 2 ![-u 0 - u 1, u 0]
      invFun := fun v ↦ WithLp.toLp 2 ![v 1, -v 0 - v 1]
      map_add' := fun u₁ u₂ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp; ring
      left_inv := fun u ↦ by
        ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp }
  map_vadd' p v := by ext i; fin_cases i <;> simp; ring

private lemma abs_det_refTriangleCycle :
    |LinearMap.det refTriangleCycle.linear.toLinearMap| = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis refTriangleCycle.linear.toLinearMap =
      !![-1, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, refTriangleCycle, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_fin_two]
  norm_num

private lemma refSimplex_two_points :
    (refSimplex 2).points 0 = (0 : Euc[2]) ∧
      (refSimplex 2).points 1 = EuclideanSpace.single 0 (1 : ℝ) ∧
      (refSimplex 2).points 2 = EuclideanSpace.single 1 (1 : ℝ) := by
  refine ⟨refSimplex_points_zero 2, ?_, ?_⟩
  · simpa using refSimplex_points_succ 2 0
  · simpa using refSimplex_points_succ 2 1

private lemma image_closedInterior_refTriangleCycle :
    refTriangleCycle '' (refSimplex 2).closedInterior = (refSimplex 2).closedInterior := by
  obtain ⟨hp0, hp1, hp2⟩ := refSimplex_two_points
  have hsymm : ∀ v : Euc[2], refTriangleCycle.symm v = WithLp.toLp 2 ![v 1, 1 - v 0 - v 1] :=
    fun _ ↦ rfl
  have hpts : ∀ i : Fin 3,
      refTriangleCycle ((refSimplex 2).points i) ∈ Set.range (refSimplex 2).points := fun i ↦ by
    fin_cases i
    · refine ⟨1, ?_⟩; change _ = refTriangleCycle ((refSimplex 2).points 0)
      rw [hp0, hp1]; ext r; fin_cases r <;> simp [refTriangleCycle]
    · refine ⟨2, ?_⟩; change _ = refTriangleCycle ((refSimplex 2).points 1)
      rw [hp1, hp2]; ext r; fin_cases r <;> simp [refTriangleCycle]
    · refine ⟨0, ?_⟩; change _ = refTriangleCycle ((refSimplex 2).points 2)
      rw [hp2, hp0]; ext r; fin_cases r <;> simp [refTriangleCycle]
  have hpts_symm : ∀ i : Fin 3,
      refTriangleCycle.symm ((refSimplex 2).points i) ∈ Set.range (refSimplex 2).points :=
    fun i ↦ by
      fin_cases i
      · refine ⟨2, ?_⟩; change _ = refTriangleCycle.symm ((refSimplex 2).points 0)
        rw [hp0, hp2, hsymm]; ext r; fin_cases r <;> simp
      · refine ⟨0, ?_⟩; change _ = refTriangleCycle.symm ((refSimplex 2).points 1)
        rw [hp1, hp0, hsymm]; ext r; fin_cases r <;> simp
      · refine ⟨1, ?_⟩; change _ = refTriangleCycle.symm ((refSimplex 2).points 2)
        rw [hp2, hp1, hsymm]; ext r; fin_cases r <;> simp
  have hsub : refTriangleCycle '' (refSimplex 2).closedInterior ⊆
      (refSimplex 2).closedInterior := by
    calc refTriangleCycle '' (refSimplex 2).closedInterior
        = refTriangleCycle.toAffineMap '' convexHull ℝ (Set.range (refSimplex 2).points) := by
          rw [(refSimplex 2).convexHull_eq_closedInterior]; rfl
      _ = convexHull ℝ (refTriangleCycle '' Set.range (refSimplex 2).points) :=
          AffineMap.image_convexHull _ _
      _ ⊆ convexHull ℝ (Set.range (refSimplex 2).points) :=
          convexHull_mono (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hpts i)
      _ = (refSimplex 2).closedInterior := (refSimplex 2).convexHull_eq_closedInterior
  have hsub_symm : refTriangleCycle.symm '' (refSimplex 2).closedInterior ⊆
      (refSimplex 2).closedInterior := by
    calc refTriangleCycle.symm '' (refSimplex 2).closedInterior
        = refTriangleCycle.symm.toAffineMap ''
            convexHull ℝ (Set.range (refSimplex 2).points) := by
          rw [(refSimplex 2).convexHull_eq_closedInterior]; rfl
      _ = convexHull ℝ (refTriangleCycle.symm '' Set.range (refSimplex 2).points) :=
          AffineMap.image_convexHull _ _
      _ ⊆ convexHull ℝ (Set.range (refSimplex 2).points) :=
          convexHull_mono (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hpts_symm i)
      _ = (refSimplex 2).closedInterior := (refSimplex 2).convexHull_eq_closedInterior
  exact Subset.antisymm hsub fun y hy ↦
    ⟨refTriangleCycle.symm y, hsub_symm ⟨y, hy, rfl⟩, refTriangleCycle.apply_symm_apply y⟩

/-- **Exactness of the 2D simplex trapezoidal rule on affine functions**: for every triangle
`T : MeshSimplex[2]` and every affine map `L : Euc[2] →ᵃ[ℝ] ℝ`,
`∫ x in T.closedInterior, L x = simplexTrapezoidalIntegral T L`. -/
theorem setIntegral_affine_eq_simplexTrapezoidalIntegral (T : MeshSimplex[2])
    (L : Euc[2] →ᵃ[ℝ] ℝ) :
    ∫ x in T.closedInterior, L x = simplexTrapezoidalIntegral T L := by
  let L₀ : Euc[2] →ᵃ[ℝ] ℝ := L.comp (simplexChart T).toAffineMap
  have hvol : volume.real T.closedInterior =
      |LinearMap.det (simplexChart T).linear.toLinearMap| *
        volume.real (refSimplex 2).closedInterior := by
    simpa [Measure.real_def, Measure.restrict_apply_univ] using
      setIntegral_closedInterior_eq_det_simplexChart_mul T (fun _ ↦ (1 : ℝ))
  have hL : ∫ x in T.closedInterior, L x =
      |LinearMap.det (simplexChart T).linear.toLinearMap| *
        ∫ u in (refSimplex 2).closedInterior, L₀ u :=
    setIntegral_closedInterior_eq_det_simplexChart_mul T L
  have hcyc : ∀ M : Euc[2] →ᵃ[ℝ] ℝ,
      ∫ u in (refSimplex 2).closedInterior, M (refTriangleCycle u) =
        ∫ u in (refSimplex 2).closedInterior, M u := fun M ↦ by
    let Ac : Euc[2] →ᴬ[ℝ] Euc[2] := refTriangleCycle.toContinuousAffineEquiv.toContinuousAffineMap
    have hAc : (Ac : Euc[2] → Euc[2]) = refTriangleCycle := rfl
    have himg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (isClosed_closedInterior (refSimplex 2)).measurableSet
      (fun u _ ↦ Ac.hasFDerivWithinAt) refTriangleCycle.injective.injOn M
    rw [hAc, image_closedInterior_refTriangleCycle] at himg
    simp_rw [show |Ac.contLinear.det| = 1 from abs_det_refTriangleCycle, one_smul] at himg
    exact himg.symm
  have hc₁ := hcyc L₀
  have hc₂ : ∫ u in (refSimplex 2).closedInterior, L₀ (refTriangleCycle (refTriangleCycle u)) =
      ∫ u in (refSimplex 2).closedInterior, L₀ u :=
    (hcyc (L₀.comp refTriangleCycle.toAffineMap)).trans hc₁
  have hint_cyc : ∀ (f : Euc[2] → ℝ), Continuous f →
      IntegrableOn f (refSimplex 2).closedInterior volume := fun f hf ↦
    hf.continuousOn.integrableOn_compact (isCompact_closedInterior (refSimplex 2))
  obtain ⟨hp0, hp1, hp2⟩ := refSimplex_two_points
  have hsum_pt : ∀ u : Euc[2],
      L₀ u + L₀ (refTriangleCycle u) + L₀ (refTriangleCycle (refTriangleCycle u)) =
        ∑ i : Fin 3, L₀ ((refSimplex 2).points i) := fun u ↦ by
    let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
    have hw : ∑ i : Fin 3, w i = 1 := by norm_num [w]
    have hlhs : Finset.univ.affineCombination ℝ
        ![u, refTriangleCycle u, refTriangleCycle (refTriangleCycle u)] w =
        Finset.univ.affineCombination ℝ (refSimplex 2).points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
        Finset.affineCombination_eq_linear_combination _ _ _ hw,
        Fin.sum_univ_three, Fin.sum_univ_three, hp0, hp1, hp2]
      ext r; fin_cases r <;>
        simp [refTriangleCycle, show w 0 = 1 / 3 from rfl,
          show w 1 = 1 / 3 from rfl, show w 2 = 1 / 3 from rfl] <;> ring
    have hmap := congrArg L₀ hlhs
    rw [Finset.map_affineCombination Finset.univ _ w hw L₀,
      Finset.map_affineCombination Finset.univ _ w hw L₀,
      Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Fin.sum_univ_three, Fin.sum_univ_three] at hmap
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      w, smul_eq_mul] at hmap
    rw [Fin.sum_univ_three]; linarith
  have h1 := hint_cyc L₀ L₀.continuous_of_finiteDimensional
  have h2 := hint_cyc (fun u ↦ L₀ (refTriangleCycle u))
    (L₀.continuous_of_finiteDimensional.comp refTriangleCycle.toContinuousAffineEquiv.continuous)
  have h3 := hint_cyc (fun u ↦ L₀ (refTriangleCycle (refTriangleCycle u)))
    (L₀.continuous_of_finiteDimensional.comp
      (refTriangleCycle.toContinuousAffineEquiv.continuous.comp
        refTriangleCycle.toContinuousAffineEquiv.continuous))
  have hsum_int : 3 * ∫ u in (refSimplex 2).closedInterior, L₀ u =
      volume.real (refSimplex 2).closedInterior * ∑ i : Fin 3, L₀ ((refSimplex 2).points i) := by
    have h12 : (∫ u in (refSimplex 2).closedInterior, L₀ u) +
        (∫ u in (refSimplex 2).closedInterior, L₀ (refTriangleCycle u)) =
        ∫ u in (refSimplex 2).closedInterior, (L₀ u + L₀ (refTriangleCycle u)) := by
      simpa using (integral_add h1 h2).symm
    have h123 : (∫ u in (refSimplex 2).closedInterior, (L₀ u + L₀ (refTriangleCycle u))) +
        (∫ u in (refSimplex 2).closedInterior, L₀ (refTriangleCycle (refTriangleCycle u))) =
        ∫ u in (refSimplex 2).closedInterior,
          (L₀ u + L₀ (refTriangleCycle u) + L₀ (refTriangleCycle (refTriangleCycle u))) := by
      simpa using (integral_add (h1.add h2) h3).symm
    calc 3 * ∫ u in (refSimplex 2).closedInterior, L₀ u
        = ((∫ u in (refSimplex 2).closedInterior, L₀ u) +
            (∫ u in (refSimplex 2).closedInterior, L₀ (refTriangleCycle u))) +
            (∫ u in (refSimplex 2).closedInterior,
              L₀ (refTriangleCycle (refTriangleCycle u))) := by rw [hc₁, hc₂]; ring
      _ = ∫ u in (refSimplex 2).closedInterior,
            (L₀ u + L₀ (refTriangleCycle u) + L₀ (refTriangleCycle (refTriangleCycle u))) := by
          rw [h12, h123]
      _ = ∫ _ in (refSimplex 2).closedInterior, ∑ i : Fin 3, L₀ ((refSimplex 2).points i) :=
          setIntegral_congr_fun (isClosed_closedInterior (refSimplex 2)).measurableSet
            fun u _ ↦ hsum_pt u
      _ = volume.real (refSimplex 2).closedInterior *
            ∑ i : Fin 3, L₀ ((refSimplex 2).points i) := by rw [setIntegral_const, smul_eq_mul]
  rw [hL, show ∫ u in (refSimplex 2).closedInterior, L₀ u =
      (volume.real (refSimplex 2).closedInterior / 3) *
        ∑ i : Fin 3, L₀ ((refSimplex 2).points i) by linarith,
    simplexTrapezoidalIntegral_def, hvol]
  have hpts : ∀ i : Fin 3, L₀ ((refSimplex 2).points i) = L (T.points i) := fun i ↦
    congrArg L (simplexChart_apply_vertex T i)
  simp_rw [hpts]; ring

end TrapezoidalQuadrature

/-! ### 4. Weak Second-Derivative Integration by Parts `(49)`–`(50)` -/

section WeakSecondDerivIBP

variable {d : ℕ} {Ω : Opens Euc[d]}

/-- **Weak integration by parts** against `v ∈ TauCeti.w1p0Submodule volume Ω 2`: if
`HasWeakLineDerivOn volume Ω g h w` with `g, h ∈ L^2(Ω)`, then
`∫ x in Ω, h x * v(x) = - ∫ x in Ω, g x * ⟪∇v(x), w⟫`. -/
theorem integral_weakLineDeriv_mul_of_mem_w1p0 {g h : Euc[d] → ℝ} {w : Euc[d]}
    (hderiv : TauCeti.HasWeakLineDerivOn volume Ω g h w)
    (hg : MemLp g 2 (volume.restrict (Ω : Set Euc[d])))
    (hh : MemLp h 2 (volume.restrict (Ω : Set Euc[d])))
    {v : TauCeti.W1p volume Ω 2} (hv : v ∈ TauCeti.w1p0Submodule volume Ω 2) :
    ∫ x in (Ω : Set Euc[d]), h x * TauCeti.W1p.value v x =
      - ∫ x in (Ω : Set Euc[d]), g x * ⟪TauCeti.W1p.gradient v x, w⟫ := by
  let ν := volume.restrict (Ω : Set Euc[d])
  let gLp : Lp ℝ 2 ν := hg.toLp g
  let hLp : Lp ℝ 2 ν := hh.toLp h
  let wGradLp : TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 ν :=
    ((innerSL ℝ w).compLpL 2 ν).comp
      (TauCeti.W1p.gradient (mu := volume) (Omega := Ω) (p := 2))
  let F : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
    ((innerSL ℝ hLp).comp (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2))) +
      ((innerSL ℝ gLp).comp wGradLp)
  have hF_apply : ∀ z : TauCeti.W1p volume Ω 2,
      F z = (∫ x in (Ω : Set Euc[d]), h x * TauCeti.W1p.value z x) +
        ∫ x in (Ω : Set Euc[d]), g x * ⟪TauCeti.W1p.gradient z x, w⟫ := fun z ↦ by
    change ((innerSL ℝ hLp) (TauCeti.W1p.value z)) + ((innerSL ℝ gLp) (wGradLp z)) = _
    rw [innerSL_apply_apply, innerSL_apply_apply, L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp,
        (innerSL ℝ w).coeFn_compLpL (TauCeti.W1p.gradient z)] with x hxg hxw
      have hcomp : (wGradLp z : Euc[d] → ℝ) x = ⟪TauCeti.W1p.gradient z x, w⟫ := by
        change ((innerSL ℝ w).compLpL 2 ν (TauCeti.W1p.gradient z) : Euc[d] → ℝ) x = _
        rw [hxw, innerSL_apply_apply, real_inner_comm]
      rw [RCLike.inner_apply, conj_trivial, hcomp, hxg, mul_comm]
  have hclosed : IsClosed {z : TauCeti.W1p volume Ω 2 | F z = 0} :=
    isClosed_singleton.preimage F.continuous
  have htest : ∀ φ : 𝓓(Ω, ℝ), F (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := fun φ ↦ by
    rw [hF_apply]
    have hval := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
    have hgrad : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) :
        Euc[d] → Euc[d]) =ᵐ[ν] _root_.gradient (φ : Euc[d] → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
    have hi₁ : ∫ x in (Ω : Set Euc[d]), h x *
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x =
        ∫ x, (φ : Euc[d] → ℝ) x • h x := by
      rw [← TauCeti.setIntegral_smul_eq_integral_smul φ]
      refine integral_congr_ae ?_
      filter_upwards [hval] with x hx; rw [hx, smul_eq_mul, mul_comm]
    have hi₂ : ∫ x in (Ω : Set Euc[d]), g x *
        ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x, w⟫ =
        ∫ x, lineDeriv ℝ (φ : Euc[d] → ℝ) x w • g x := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ w]
      refine integral_congr_ae ?_
      filter_upwards [hgrad] with x hx
      rw [hx, inner_gradient_left, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        smul_eq_mul, mul_comm]
    rw [hi₁, hi₂, hderiv.integral_lineDeriv_smul_eq_neg_integral_smul φ, add_neg_cancel]
  exact eq_neg_of_add_eq_zero_left ((hF_apply v).symm.trans
    (TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest hv))

private lemma memLp_inner_wkpGrad {Ω : Opens Euc[d]} (u : TauCeti.Wkp volume Ω 2 2) (e : Euc[d]) :
    MemLp (fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, e⟫) 2
      (volume.restrict (Ω : Set Euc[d])) := by
  let g := TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)
  refine ((Lp.memLp g).norm.const_mul ‖e‖).mono'
    ((Lp.aestronglyMeasurable g).inner aestronglyMeasurable_const) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, mul_comm]
  exact norm_inner_le_norm (𝕜 := ℝ) (g x) e

private lemma integral_iteratedGradient_one_comp_mul_eq_of_mem_w1p0 {Ω : Opens Euc[d]}
    (u : TauCeti.Wkp volume Ω 2 2) {v : TauCeti.W1p volume Ω 2}
    (hv : v ∈ TauCeti.w1p0Submodule volume Ω 2) (i j : Fin d) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    ∫ x in (Ω : Set Euc[d]),
        ⟪TauCeti.Wkp.iteratedGradient 1 u x ei, ej⟫ * TauCeti.W1p.value v x =
      - ∫ x in (Ω : Set Euc[d]),
        ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, ej⟫ *
          ⟪TauCeti.W1p.gradient v x, ei⟫ := by
  intro ei ej
  let h : Euc[d] → ℝ := fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 u x ei, ej⟫
  have hderiv : TauCeti.HasWeakLineDerivOn volume Ω
      (fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, ej⟫) h ei := by
    simpa only [h, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm ej] using
      ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp
        (innerSL ℝ ej)).hasWeakLineDerivOn ei
  have hh : MemLp h 2 (volume.restrict (Ω : Set Euc[d])) := by
    let g₁ := TauCeti.Wkp.iteratedGradient 1 u
    have hmeas : AEStronglyMeasurable h (volume.restrict (Ω : Set Euc[d])) :=
      (((ContinuousLinearMap.apply ℝ Euc[d] ei).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g₁)).inner aestronglyMeasurable_const)
    refine (((Lp.memLp g₁).norm.const_mul ‖ei‖).const_mul ‖ej‖).mono' hmeas
      (.of_forall fun x ↦ ?_)
    nlinarith [norm_nonneg ej, norm_inner_le_norm (𝕜 := ℝ) (g₁ x ei) ej,
      ContinuousLinearMap.le_opNorm (g₁ x) ei]
  exact integral_weakLineDeriv_mul_of_mem_w1p0 hderiv (memLp_inner_wkpGrad u ej) hh hv

/-- **Weak second-derivative integration by parts `(49)`** for pure coordinate derivatives
`∂²u/∂x_i²` (`i : Fin d`) against `v ∈ W^{1,2}_0(Ω)`. -/
theorem integral_iteratedGradient_one_diag_mul_eq_of_mem_w1p0 {Ω : Opens Euc[d]}
    (u : TauCeti.Wkp volume Ω 2 2) {v : TauCeti.W1p volume Ω 2}
    (hv : v ∈ TauCeti.w1p0Submodule volume Ω 2) (i : Fin d) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    ∫ x in (Ω : Set Euc[d]),
        ⟪TauCeti.Wkp.iteratedGradient 1 u x ei, ei⟫ * TauCeti.W1p.value v x =
      - ∫ x in (Ω : Set Euc[d]),
        ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, ei⟫ *
          ⟪TauCeti.W1p.gradient v x, ei⟫ :=
  integral_iteratedGradient_one_comp_mul_eq_of_mem_w1p0 u hv i i

/-- **Weak second-derivative symmetrized integration by parts `(50)`** for mixed coordinate
derivatives `∂²u/(∂x_0 ∂x_1)` against `v ∈ W^{1,2}_0(Ω)`. -/
theorem integral_iteratedGradient_one_offdiag_mul_eq_of_mem_w1p0 {Ω : Opens Euc[d]}
    (u : TauCeti.Wkp volume Ω 2 2) {v : TauCeti.W1p volume Ω 2}
    (hv : v ∈ TauCeti.w1p0Submodule volume Ω 2) (i j : Fin d) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    ∫ x in (Ω : Set Euc[d]),
        ⟪TauCeti.Wkp.iteratedGradient 1 u x ei, ej⟫ * TauCeti.W1p.value v x =
      -(1 / 2 : ℝ) * ∫ x in (Ω : Set Euc[d]),
        (⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, ei⟫ *
            ⟪TauCeti.W1p.gradient v x, ej⟫ +
          ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, ej⟫ *
            ⟪TauCeti.W1p.gradient v x, ei⟫) := by
  intro ei ej
  have hsymm : (fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 u x ei, ej⟫ * TauCeti.W1p.value v x)
      =ᵐ[volume.restrict (Ω : Set Euc[d])]
      fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 u x ej, ei⟫ * TauCeti.W1p.value v x := by
    filter_upwards [TauCeti.Wkp.inner_iteratedGradient_one_apply_ae_eq u ei ej] with x hx
    rw [hx]
  have h1 := integral_iteratedGradient_one_comp_mul_eq_of_mem_w1p0 u hv i j
  have h2 := integral_iteratedGradient_one_comp_mul_eq_of_mem_w1p0 u hv j i
  have heq2 : ∫ x in (Ω : Set Euc[d]),
      ⟪TauCeti.Wkp.iteratedGradient 1 u x ei, ej⟫ * TauCeti.W1p.value v x =
      ∫ x in (Ω : Set Euc[d]),
        ⟪TauCeti.Wkp.iteratedGradient 1 u x ej, ei⟫ * TauCeti.W1p.value v x :=
    integral_congr_ae hsymm
  have memV : ∀ e : Euc[d], MemLp (fun x ↦ ⟪TauCeti.W1p.gradient v x, e⟫) 2
      (volume.restrict (Ω : Set Euc[d])) := fun e ↦
    ((Lp.memLp (TauCeti.W1p.gradient v)).norm.const_mul ‖e‖).mono'
      (((Lp.aestronglyMeasurable _).inner aestronglyMeasurable_const))
      (.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs, mul_comm] using
          norm_inner_le_norm (𝕜 := ℝ) (TauCeti.W1p.gradient v x) e)
  have hi_int := (memLp_inner_wkpGrad u ei).integrable_mul (memV ej)
  have hj_int := (memLp_inner_wkpGrad u ej).integrable_mul (memV ei)
  have hint := integral_add hi_int hj_int
  have hint' : (∫ x in (Ω : Set Euc[d]),
      ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, ei⟫ *
        ⟪TauCeti.W1p.gradient v x, ej⟫) +
      (∫ x in (Ω : Set Euc[d]),
        ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, ej⟫ *
          ⟪TauCeti.W1p.gradient v x, ei⟫) =
      ∫ x in (Ω : Set Euc[d]),
        (⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, ei⟫ *
            ⟪TauCeti.W1p.gradient v x, ej⟫ +
          ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x, ej⟫ *
            ⟪TauCeti.W1p.gradient v x, ei⟫) := by
    simpa only [Pi.mul_apply, Pi.add_apply] using hint.symm
  rw [← hint']
  linarith

end WeakSecondDerivIBP

end FiniteElement

end

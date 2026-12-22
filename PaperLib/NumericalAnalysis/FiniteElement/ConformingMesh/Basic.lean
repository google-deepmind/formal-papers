module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import PaperLib.NumericalAnalysis.FiniteElement.SobolevDivergence

import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Conforming Simplicial Meshes, Lagrange Finite Element Carriers, and Sobolev Embeddings

This module develops conforming, shape-regular, quasi-uniform simplicial meshes on open domains
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), finite-dimensional `L^2(Ω)` Hilbert carriers for
degree-`k` scalar and vector conforming Lagrange finite elements, and their canonical embeddings
into `TauCeti.W1p`, `TauCeti.w1p0Submodule`, and `Lp _ ⊤`:

1. **Simplicial mesh geometry and similarity invariance**: `simplexMeshDiam`, `IsConformingMesh`,
   `isConformingMesh_singleton`, `boundaryMeshFacets`, `interiorMeshFacets`,
   `simplexOutwardNormal_eq_neg_of_simplexFace_eq`, and Euclidean similarity scaling of
   `simplexInradius`, `Metric.diam`, and `IsShapeRegularSimplex`.
2. **Volume sum, unique interior-facet involution, and boundary-facet sum**: compactness of
   `closure Ω`, volume sum over `mesh`, unique opposite-normal interior-facet partner with normal
   flux cancellation, `μHE[d - 1]`-almost-disjointness of boundary facets, and frontier integral
   decomposition.
3. **Conforming Lagrange spaces and `L^2(Ω)` Hilbert carriers**: `lagrangeSimplexSubmodule`,
   `lagrangeVecSubmodule`, bundled linear operators `localPolyRep`, `piecewiseGrad`, `piecewiseDiv`,
   and finite-dimensional `InnerProductSpace ℝ` carriers `ConformingFE`, `ConformingScalarFE`, and
   `ConformingVecFE` supported in `closure Ω`.
4. **Canonical `W^{1,2}(Ω)`, `W^{1,2}_0(Ω)`, and `L^∞(Ω)` embeddings**: `hasWeakFDerivOn_lagrange`,
   `lagrangeToW1p`, `scalarFEToW1p`, `vecFEToW1p`, `lagrangeToW1p_mem_w1p0Submodule`, and
   `vecFEToLpTop`.

## Main declarations

* `FiniteElement.simplexMeshDiam`, `FiniteElement.IsConformingMesh`,
  `FiniteElement.isConformingMesh_singleton`, `FiniteElement.boundaryMeshFacets`,
  `FiniteElement.interiorMeshFacets`, `FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq`,
  `FiniteElement.simplexInradius_of_similarity`, `FiniteElement.diam_closedInterior_of_similarity`,
  `FiniteElement.isShapeRegularSimplex_iff_of_similarity`.
* `FiniteElement.IsConformingMesh.setIntegral_eq_sum_closedInterior`,
  `FiniteElement.IsConformingMesh.existsUnique_interiorPartner`,
  `FiniteElement.IsConformingMesh.sum_interiorMeshFacets_inner_normal_eq_zero`,
  `FiniteElement.IsConformingMesh.aeDisjoint_boundaryMeshFacets`,
  `FiniteElement.IsConformingMesh.setIntegral_frontier_eq_sum_boundaryMeshFacets`.
* `FiniteElement.lagrangeSimplexSubmodule`, `FiniteElement.lagrangeVecSubmodule`,
  `FiniteElement.localPolyRep`, `FiniteElement.piecewiseGrad`, `FiniteElement.piecewiseDiv`,
  `FiniteElement.ConformingFE`, `FiniteElement.ConformingScalarFE`, `FiniteElement.ConformingVecFE`,
  `FiniteElement.toConformingScalarFE`, `FiniteElement.toConformingVecFE`.
* `FiniteElement.hasWeakFDerivOn_lagrange`, `FiniteElement.lagrangeToW1p`,
  `FiniteElement.scalarFEToW1p`, `FiniteElement.vecFEToW1p`,
  `FiniteElement.lagrangeToW1p_mem_w1p0Submodule`, `FiniteElement.vecFEToLpTop`.

## References

* Douglas R. Q. Pacheco, *Consistent splitting SAV schemes for finite element approximations of
  incompressible flows*, arXiv:2503.20474 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Simplicial Mesh Geometry and Similarity Helpers -/

section MeshGeometry

variable {d : ℕ}

/-- Maximum cell diameter `max_{T ∈ mesh} diam(T.closedInterior)` (defaulting to `0` on `∅`). -/
def simplexMeshDiam (mesh : Finset MeshSimplex[d]) : ℝ :=
  if h : mesh.Nonempty then mesh.sup' h (fun T ↦ Metric.diam T.closedInterior) else 0

theorem simplexMeshDiam_def (mesh : Finset MeshSimplex[d]) : simplexMeshDiam mesh =
    if h : mesh.Nonempty then mesh.sup' h (fun T ↦ Metric.diam T.closedInterior) else 0 := rfl

@[simp, grind =]
theorem simplexMeshDiam_empty : simplexMeshDiam (∅ : Finset MeshSimplex[d]) = 0 := by
  simp [simplexMeshDiam_def]

theorem simplexMeshDiam_eq_sup' {mesh : Finset MeshSimplex[d]} (h : mesh.Nonempty) :
    simplexMeshDiam mesh = mesh.sup' h (fun T ↦ Metric.diam T.closedInterior) := by
  rw [simplexMeshDiam_def, dite_eq_left h]

theorem le_simplexMeshDiam {mesh : Finset MeshSimplex[d]} {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    Metric.diam T.closedInterior ≤ simplexMeshDiam mesh := by
  rw [simplexMeshDiam_eq_sup' ⟨T, hT⟩]
  exact Finset.le_sup' (fun S : MeshSimplex[d] ↦ Metric.diam S.closedInterior) hT

theorem simplexMeshDiam_nonneg (mesh : Finset MeshSimplex[d]) : 0 ≤ simplexMeshDiam mesh := by
  by_cases h : mesh.Nonempty
  · obtain ⟨T, hT⟩ := h; exact Metric.diam_nonneg.trans (le_simplexMeshDiam hT)
  · simp [simplexMeshDiam_def, h]

theorem simplexMeshDiam_le_iff {mesh : Finset MeshSimplex[d]} (h : mesh.Nonempty) {c : ℝ} :
    simplexMeshDiam mesh ≤ c ↔ ∀ T ∈ mesh, Metric.diam T.closedInterior ≤ c := by
  rw [simplexMeshDiam_eq_sup' h, Finset.sup'_le_iff]

theorem simplexMeshDiam_pos [NeZero d] {mesh : Finset MeshSimplex[d]} (h : mesh.Nonempty) :
    0 < simplexMeshDiam mesh :=
  let ⟨T, hT⟩ := h; (diam_closedInterior_pos T).trans_le (le_simplexMeshDiam hT)

/-- `(σ, Q)`-conforming, shape-regular, quasi-uniform simplicial mesh predicate on `Ω ⊆ ℝ^d`. -/
structure IsConformingMesh (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) (σ Q : ℝ) : Prop where
  /-- `Ω` is open. -/
  isOpen : IsOpen Ω
  /-- `mesh` is nonempty. -/
  nonempty : mesh.Nonempty
  /-- Quasi-uniformity constant satisfies `1 ≤ Q`. -/
  one_le_Q : 1 ≤ Q
  /-- Closed cells cover `closure Ω`. -/
  iUnion_closedInterior : (⋃ T ∈ mesh, T.closedInterior) = closure Ω
  /-- Open cell interiors lie inside `Ω`. -/
  interior_subset : ∀ {T}, T ∈ mesh → interior T.closedInterior ⊆ Ω
  /-- `Ω` is regular open (`interior (closure Ω) = Ω`), preventing internal slits/cracks. -/
  interior_closure : interior (closure Ω) = Ω
  /-- Distinct mesh cells have disjoint open interiors. -/
  disjoint_interior : ∀ {T₁}, T₁ ∈ mesh → ∀ {T₂}, T₂ ∈ mesh → T₁ ≠ T₂ →
    Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior)
  /-- Every cell is `σ`-shape-regular. -/
  isShapeRegularSimplex : ∀ {T}, T ∈ mesh → IsShapeRegularSimplex T σ
  /-- Global quasi-uniformity `h ≤ Q * diam(T)`. -/
  simplexMeshDiam_le_mul_diam : ∀ {T}, T ∈ mesh →
    simplexMeshDiam mesh ≤ Q * Metric.diam T.closedInterior
  /-- `frontier Ω` is covered by the boundary facets of `mesh`. -/
  frontier_eq : frontier Ω = ⋃ T ∈ mesh, ⋃ (i : Fin (d + 1)) (_ : simplexFace T i ⊆ frontier Ω),
    simplexFace T i
  /-- Conforming facet dichotomy: boundary facet in `frontier Ω` or shared interior facet in `Ω`. -/
  facet_dichotomy : ∀ {T}, T ∈ mesh → ∀ i : Fin (d + 1), simplexFace T i ⊆ frontier Ω ∨
    (openSimplexFace T i ⊆ Ω ∧ ∃ T' ∈ mesh, ∃ i' : Fin (d + 1),
      simplexFace T i = simplexFace T' i' ∧ simplexOutwardNormal T' i' = -simplexOutwardNormal T i)

/-- Every nondegenerate `d`-simplex `T` (`d ≥ 1`) forms a `(diam(T)/ρ_T, 1)`-conforming singleton
mesh `{T}` on its open interior `interior T.closedInterior`. -/
theorem isConformingMesh_singleton [NeZero d] (T : MeshSimplex[d]) :
    IsConformingMesh (interior T.closedInterior) {T}
      (Metric.diam T.closedInterior / simplexInradius T) 1 where
  isOpen := isOpen_interior
  nonempty := Finset.singleton_nonempty T
  one_le_Q := le_rfl
  iUnion_closedInterior := by simp [closure_interior_closedInterior T]
  interior_subset hT := by rw [Finset.mem_singleton.mp hT]
  interior_closure := congrArg interior (closure_interior_closedInterior T)
  disjoint_interior h₁ _ h₂ hne :=
    (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
  isShapeRegularSimplex hT := by
    rw [Finset.mem_singleton.mp hT, isShapeRegularSimplex_iff]
    exact (div_mul_cancel₀ _ (simplexInradius_pos T).ne').ge
  simplexMeshDiam_le_mul_diam hT := by
    rw [Finset.mem_singleton.mp hT, one_mul]
    exact (simplexMeshDiam_le_iff (Finset.singleton_nonempty T)).mpr (by simp)
  frontier_eq := by
    have hfr : frontier (interior T.closedInterior) = frontier T.closedInterior := by
      rw [frontier, frontier, closure_interior_closedInterior, interior_interior,
        (isClosed_closedInterior T).closure_eq]
    ext x; simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
    rw [hfr, frontier_closedInterior_eq_iUnion_simplexFace]
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨i, subset_iUnion _ i, hx⟩, fun ⟨i, _, hx⟩ ↦ ⟨i, hx⟩⟩
  facet_dichotomy hT i := by
    rw [Finset.mem_singleton.mp hT]
    have hfr : frontier (interior T.closedInterior) = frontier T.closedInterior := by
      rw [frontier, frontier, closure_interior_closedInterior, interior_interior,
        (isClosed_closedInterior T).closure_eq]
    exact Or.inl (hfr ▸ frontier_closedInterior_eq_iUnion_simplexFace T ▸ subset_iUnion _ i)

namespace IsConformingMesh

variable {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

theorem Q_pos (h : IsConformingMesh Ω mesh σ Q) : 0 < Q := by linarith [h.one_le_Q]

theorem closedInterior_subset_closure (h : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[d]}
    (hT : T ∈ mesh) : T.closedInterior ⊆ closure Ω :=
  h.iUnion_closedInterior ▸ subset_biUnion_of_mem hT

theorem two_le_σ [NeZero d] (h : IsConformingMesh Ω mesh σ Q) : 2 ≤ σ :=
  let ⟨_, hT⟩ := h.nonempty; two_le_of_isShapeRegularSimplex (h.isShapeRegularSimplex hT)

theorem diam_inv_le_Q_mul_inv [NeZero d] (h : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[d]}
    (hT : T ∈ mesh) : (Metric.diam T.closedInterior)⁻¹ ≤ Q * (simplexMeshDiam mesh)⁻¹ := by
  have hd := diam_closedInterior_pos T; have hh := FiniteElement.simplexMeshDiam_pos h.nonempty
  rw [inv_le_iff_one_le_mul₀ hd]
  calc 1 = (simplexMeshDiam mesh)⁻¹ * simplexMeshDiam mesh := (inv_mul_cancel₀ hh.ne').symm
    _ ≤ (simplexMeshDiam mesh)⁻¹ * (Q * Metric.diam T.closedInterior) :=
        mul_le_mul_of_nonneg_left (h.simplexMeshDiam_le_mul_diam hT) (inv_nonneg.mpr hh.le)
    _ = Q * (simplexMeshDiam mesh)⁻¹ * Metric.diam T.closedInterior := by ring

end IsConformingMesh

/-- Boundary facet index set `{(T, i) ∈ mesh × univ | simplexFace T i ⊆ frontier Ω}`. -/
def boundaryMeshFacets (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) :
    Finset (MeshSimplex[d] × Fin (d + 1)) :=
  @Finset.filter _ (fun p ↦ simplexFace p.1 p.2 ⊆ frontier Ω) (Classical.decPred _)
    (mesh ×ˢ Finset.univ)

@[simp, grind =]
theorem mem_boundaryMeshFacets_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {p : MeshSimplex[d] × Fin (d + 1)} :
    p ∈ boundaryMeshFacets Ω mesh ↔ p.1 ∈ mesh ∧ simplexFace p.1 p.2 ⊆ frontier Ω := by
  simp [boundaryMeshFacets]

/-- Interior facet index set `{(T, i) ∈ mesh × univ | ¬ simplexFace T i ⊆ frontier Ω}`. -/
def interiorMeshFacets (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) :
    Finset (MeshSimplex[d] × Fin (d + 1)) :=
  @Finset.filter _ (fun p ↦ ¬ simplexFace p.1 p.2 ⊆ frontier Ω) (Classical.decPred _)
    (mesh ×ˢ Finset.univ)

@[simp, grind =]
theorem mem_interiorMeshFacets_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {p : MeshSimplex[d] × Fin (d + 1)} :
    p ∈ interiorMeshFacets Ω mesh ↔ p.1 ∈ mesh ∧ ¬ simplexFace p.1 p.2 ⊆ frontier Ω := by
  simp [interiorMeshFacets]

theorem disjoint_boundaryMeshFacets_interiorMeshFacets (Ω : Set Euc[d])
    (mesh : Finset MeshSimplex[d]) :
    Disjoint (boundaryMeshFacets Ω mesh) (interiorMeshFacets Ω mesh) :=
  Finset.disjoint_left.mpr fun _ hb hi ↦
    (mem_interiorMeshFacets_iff.mp hi).2 (mem_boundaryMeshFacets_iff.mp hb).2

@[simp]
theorem disjUnion_boundaryMeshFacets_interiorMeshFacets (Ω : Set Euc[d])
    (mesh : Finset MeshSimplex[d]) :
    (boundaryMeshFacets Ω mesh).disjUnion (interiorMeshFacets Ω mesh)
      (disjoint_boundaryMeshFacets_interiorMeshFacets Ω mesh) = mesh ×ˢ Finset.univ := by
  ext p; simp only [Finset.mem_disjUnion, mem_boundaryMeshFacets_iff, mem_interiorMeshFacets_iff,
    Finset.mem_product, Finset.mem_univ, and_true]; tauto

theorem sum_mesh_facets_eq_boundary_add_interior {M : Type*} [AddCommMonoid M] (Ω : Set Euc[d])
    (mesh : Finset MeshSimplex[d]) (f : MeshSimplex[d] × Fin (d + 1) → M) :
    (∑ T ∈ mesh, ∑ i : Fin (d + 1), f (T, i)) =
      (∑ p ∈ boundaryMeshFacets Ω mesh, f p) + ∑ p ∈ interiorMeshFacets Ω mesh, f p := by
  rw [← Finset.sum_product', ← disjUnion_boundaryMeshFacets_interiorMeshFacets Ω mesh,
    Finset.sum_disjUnion]

/-- Every closed facet `simplexFace T i` (`d ≥ 1`) has strictly positive `μHE[d - 1]`-measure. -/
theorem euclideanHausdorffMeasure_simplexFace_pos [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) : 0 < μHE[d - 1] (simplexFace T i) := by
  have hpos_vol : 0 < volume.real T.closedInterior := ENNReal.toReal_pos
    ((Metric.measure_ball_pos volume (simplexIncenter T) (simplexInradius_pos T)).trans_le
      (measure_mono (Metric.ball_subset_closedBall.trans
        (closedBall_simplexIncenter_subset_closedInterior T)))).ne'
    (isCompact_closedInterior T).measure_lt_top.ne
  have hrad := simplexAltitude_mul_setIntegral_simplexFace_sq T i (contDiff_const (c := (1 : ℝ)))
  simp_rw [show ∀ x : Euc[d], fderiv ℝ (fun _ : Euc[d] ↦ (1 : ℝ)) x = 0 from
    fun _ ↦ fderiv_const_apply 1] at hrad
  simp only [one_pow, mul_one, zero_apply, mul_zero, add_zero, setIntegral_const,
    smul_eq_mul] at hrad
  have hreal := pos_of_mul_pos_right
    (hrad.symm ▸ mul_pos hpos_vol (Nat.cast_pos.mpr (NeZero.pos d))) (simplexAltitude_pos T i).le
  exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [Measure.real, h0] at hreal

private lemma nonempty_inter_openSimplexFace_of_measure_ne_zero [NeZero d]
    {T₁ T₂ : MeshSimplex[d]} {i₁ i₂ : Fin (d + 1)}
    (h : μHE[d - 1] (simplexFace T₁ i₁ ∩ simplexFace T₂ i₂) ≠ 0) :
    (openSimplexFace T₁ i₁ ∩ openSimplexFace T₂ i₂).Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  refine h (measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (measure_union_null
    (euclideanHausdorffMeasure_simplexFace_diff_openSimplexFace_eq_zero T₁ i₁)
    (euclideanHausdorffMeasure_simplexFace_diff_openSimplexFace_eq_zero T₂ i₂)))
  by_cases ho₁ : x ∈ openSimplexFace T₁ i₁
  · exact Or.inr ⟨hx₂, fun ho₂ ↦ Set.eq_empty_iff_forall_notMem.mp hempty x ⟨ho₁, ho₂⟩⟩
  · exact Or.inl ⟨hx₁, ho₁⟩

private lemma exists_ball_halfSpace_of_mem_openSimplexFace [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) {x₀ : Euc[d]} (hx₀ : x₀ ∈ openSimplexFace T i) :
    ∃ δ > 0, (∀ z ∈ Metric.ball x₀ δ,
        ⟪z, simplexOutwardNormal T i⟫ < ⟪x₀, simplexOutwardNormal T i⟫ →
          z ∈ interior T.closedInterior) ∧
      (∀ z ∈ Metric.ball x₀ δ,
        ⟪z, simplexOutwardNormal T i⟫ ≤ ⟪x₀, simplexOutwardNormal T i⟫ → z ∈ T.closedInterior) := by
  have hx₀_p : x₀ ∈ TauCeti.openPolyhedronFacet (simplexOutwardNormal T)
      (simplexFacetThreshold T) i := openSimplexFace_eq_openPolyhedronFacet T i ▸ hx₀
  obtain ⟨δ, hδ, hopen, hfront⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace
    (norm_simplexOutwardNormal T) (simplexFacetThreshold T) hx₀_p
  have hxc : ⟪x₀, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i := hx₀_p.2.1
  refine ⟨δ, hδ, fun z hz hlt ↦ ?_, fun z hz hle ↦ ?_⟩
  · rw [interior_closedInterior_eq_openPolyhedron]
    exact ((Set.ext_iff.mp hopen z).mpr ⟨hxc ▸ hlt, hz⟩).1
  · rcases hle.lt_or_eq with hlt | heq
    · exact interior_subset ((interior_closedInterior_eq_openPolyhedron T).symm ▸
        ((Set.ext_iff.mp hopen z).mpr ⟨hxc ▸ hlt, hz⟩).1)
    · rw [← closure_interior_closedInterior T, interior_closedInterior_eq_openPolyhedron]
      exact frontier_subset_closure (((Set.ext_iff.mp hfront z).mpr
        ⟨TauCeti.mem_polyhedronHyperplane_iff.mpr (heq.trans hxc), hz⟩).1)

private lemma exists_mem_inter_interior_of_same_normal [NeZero d] {T₁ T₂ : MeshSimplex[d]}
    {i₁ i₂ : Fin (d + 1)} {x₀ : Euc[d]} (hx₁ : x₀ ∈ openSimplexFace T₁ i₁)
    (hx₂ : x₀ ∈ openSimplexFace T₂ i₂)
    (heq : simplexOutwardNormal T₁ i₁ = simplexOutwardNormal T₂ i₂) :
    (interior T₁.closedInterior ∩ interior T₂.closedInterior).Nonempty := by
  obtain ⟨δ₁, hδ₁, hb₁, -⟩ := exists_ball_halfSpace_of_mem_openSimplexFace T₁ i₁ hx₁
  obtain ⟨δ₂, hδ₂, hb₂, -⟩ := exists_ball_halfSpace_of_mem_openSimplexFace T₂ i₂ hx₂
  let ε := min δ₁ δ₂ / 2; have hε0 : 0 < ε := half_pos (lt_min hδ₁ hδ₂)
  have hmem : ∀ (T : MeshSimplex[d]) (i : Fin (d + 1)) {δ : ℝ}, ε < δ →
      (∀ z ∈ Metric.ball x₀ δ, ⟪z, simplexOutwardNormal T i⟫ < ⟪x₀, simplexOutwardNormal T i⟫ →
        z ∈ interior T.closedInterior) →
      x₀ - ε • simplexOutwardNormal T i ∈ interior T.closedInterior := fun T i _ hεδ hb ↦
    hb _ (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        norm_simplexOutwardNormal, mul_one, Real.norm_of_nonneg hε0.le]; exact hεδ)
      (by rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_simplexOutwardNormal]; linarith)
  refine ⟨x₀ - ε • simplexOutwardNormal T₁ i₁,
    hmem T₁ i₁ ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)) hb₁, ?_⟩
  rw [heq]; exact hmem T₂ i₂ ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)) hb₂

private lemma outwardNormal_eq_or_eq_neg_of_inter_measure_ne_zero [NeZero d]
    {T₁ T₂ : MeshSimplex[d]} {i₁ i₂ : Fin (d + 1)}
    (h : μHE[d - 1] (simplexFace T₁ i₁ ∩ simplexFace T₂ i₂) ≠ 0) :
    simplexOutwardNormal T₁ i₁ = simplexOutwardNormal T₂ i₂ ∨
      simplexOutwardNormal T₁ i₁ = -simplexOutwardNormal T₂ i₂ := by
  by_contra hnot; push Not at hnot
  have hthr : ∀ (T : MeshSimplex[d]) (i : Fin (d + 1)) (x),
      barycentricCoord T i x = 0 → ⟪x, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i := by
    intro T i x hx; have hb := barycentricCoord_apply_eq_norm_mul_sub T i x
    rw [hx, eq_comm, mul_eq_zero,
      or_iff_right (norm_ne_zero_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)),
      sub_eq_zero] at hb; exact hb.symm
  have hnull := TauCeti.euclideanHausdorffMeasure_inter_hyperplanes_eq_zero
    (norm_simplexOutwardNormal T₁ i₁) (norm_simplexOutwardNormal T₂ i₂) hnot.1 hnot.2
    (simplexFacetThreshold T₁ i₁) (simplexFacetThreshold T₂ i₂)
  rw [finrank_euclideanSpace_fin] at hnull
  have hsub : simplexFace T₁ i₁ ∩ simplexFace T₂ i₂ ⊆
      {x | ⟪x, simplexOutwardNormal T₁ i₁⟫ = simplexFacetThreshold T₁ i₁} ∩
        {x | ⟪x, simplexOutwardNormal T₂ i₂⟫ = simplexFacetThreshold T₂ i₂} :=
    fun x ⟨hx₁, hx₂⟩ ↦ ⟨hthr T₁ i₁ x hx₁.2, hthr T₂ i₂ x hx₂.2⟩
  exact h (measure_mono_null hsub hnull)

/-- Two simplices with disjoint open interiors sharing a closed facet have opposite normals. -/
theorem simplexOutwardNormal_eq_neg_of_simplexFace_eq [NeZero d] {T₁ T₂ : MeshSimplex[d]}
    {i₁ i₂ : Fin (d + 1)} (hdisj : Disjoint (interior T₁.closedInterior)
      (interior T₂.closedInterior)) (hface : simplexFace T₁ i₁ = simplexFace T₂ i₂) :
    simplexOutwardNormal T₁ i₁ = -simplexOutwardNormal T₂ i₂ := by
  have hmeas : μHE[d - 1] (simplexFace T₁ i₁ ∩ simplexFace T₂ i₂) ≠ 0 := by
    rw [← hface, Set.inter_self]; exact (euclideanHausdorffMeasure_simplexFace_pos T₁ i₁).ne'
  obtain ⟨x₀, hx₁, hx₂⟩ := nonempty_inter_openSimplexFace_of_measure_ne_zero hmeas
  refine (outwardNormal_eq_or_eq_neg_of_inter_measure_ne_zero hmeas).resolve_left fun heq ↦ ?_
  obtain ⟨z, hz₁, hz₂⟩ := exists_mem_inter_interior_of_same_normal hx₁ hx₂ heq
  exact Set.disjoint_left.mp hdisj hz₁ hz₂

/-- Euclidean diameter of `T'.closedInterior` scales by `c` under `x ↦ p₀ + c • U x` (`0 < c`). -/
theorem diam_closedInterior_of_similarity {T T' : MeshSimplex[d]} {p₀ : Euc[d]} {c : ℝ}
    (hc : 0 < c) {U : Euc[d] ≃ₗᵢ[ℝ] Euc[d]}
    (hpts : ∀ i : Fin (d + 1), T'.points i = p₀ + c • U (T.points i)) :
    Metric.diam T'.closedInterior = c * Metric.diam T.closedInterior := by
  let Φ : Euc[d] ≃ᵃ[ℝ] Euc[d] :=
    U.toLinearEquiv.toAffineEquiv.trans (homothetyAffineEquiv p₀ hc.ne')
  have hΦ : ∀ x, Φ x = p₀ + c • U x := fun x ↦ by simp [Φ]
  have hmap : T.map Φ.toAffineMap Φ.injective = T' :=
    Affine.Simplex.ext fun i ↦ (hΦ (T.points i)).trans (hpts i).symm
  have himg : T'.closedInterior = Φ '' T.closedInterior := by
    simpa [hmap] using (T.closedInterior_map (f := Φ.toAffineMap) Φ.injective)
  have hdist : ∀ x y, dist (Φ x) (Φ y) = c * dist x y := fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, hΦ, hΦ, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hc.le, ← U.map_sub, U.norm_map]
  refine le_antisymm ?_ ((le_inv_mul_iff₀ hc).mp <|
    Metric.diam_le_of_forall_dist_le (mul_nonneg (inv_nonneg.mpr hc.le) Metric.diam_nonneg)
      fun x hx y hy ↦ (le_inv_mul_iff₀ hc).mpr <| hdist x y ▸
        Metric.dist_le_diam_of_mem (isBounded_closedInterior T')
          (himg.symm ▸ mem_image_of_mem Φ hx) (himg.symm ▸ mem_image_of_mem Φ hy))
  rw [himg]; refine Metric.diam_le_of_forall_dist_le (mul_nonneg hc.le Metric.diam_nonneg) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [hdist]
  exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx hy)
    hc.le

/-- Exact Ciarlet inradius `simplexInradius` scales by `c` under `x ↦ p₀ + c • U x` (`0 < c`). -/
theorem simplexInradius_of_similarity {T T' : MeshSimplex[d]} {p₀ : Euc[d]} {c : ℝ} (hc : 0 < c)
    {U : Euc[d] ≃ₗᵢ[ℝ] Euc[d]} (hpts : ∀ i : Fin (d + 1), T'.points i = p₀ + c • U (T.points i)) :
    simplexInradius T' = c * simplexInradius T := by
  let Φ : Euc[d] ≃ᵃ[ℝ] Euc[d] :=
    U.toLinearEquiv.toAffineEquiv.trans (homothetyAffineEquiv p₀ hc.ne')
  have hΦ : ∀ x, Φ x = p₀ + c • U x := fun x ↦ by simp [Φ]
  have hbary : ∀ i x, barycentricCoord T' i (Φ x) = barycentricCoord T i x := fun i x ↦ by
    have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
    have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
    have hf := Finset.univ.map_affineCombination (simplexAffineBasis T)
      (fun j ↦ (simplexAffineBasis T).coord j x) hw ((barycentricCoord T' i).comp Φ.toAffineMap)
    have hg := Finset.univ.map_affineCombination (simplexAffineBasis T)
      (fun j ↦ (simplexAffineBasis T).coord j x) hw (barycentricCoord T i)
    rw [hx] at hf hg; change ((barycentricCoord T' i).comp Φ.toAffineMap) x = barycentricCoord T i x
    rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv : ((barycentricCoord T' i).comp Φ.toAffineMap) (T.points j) =
        barycentricCoord T i (T.points j) := by
      change barycentricCoord T' i (Φ (T.points j)) = barycentricCoord T i (T.points j)
      rw [hΦ, ← hpts j, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex]
    simp only [comp_apply, simplexAffineBasis_apply, hv]
  have hnorm : ∀ i : Fin (d + 1),
      ‖affineGrad (barycentricCoord T' i)‖ = c⁻¹ * ‖affineGrad (barycentricCoord T i)‖ := fun i ↦ by
    have hgrad : affineGrad (barycentricCoord T i) =
        c • U.symm (affineGrad (barycentricCoord T' i)) := by
      apply ext_inner_right ℝ; intro v
      have hsub := inner_affineGrad_sub (barycentricCoord T i) 0 v
      have hsub' := inner_affineGrad_sub (barycentricCoord T' i) (Φ 0) (Φ v)
      have hdiff : Φ v - Φ 0 = c • U v := by
        rw [hΦ, hΦ, add_sub_add_left_eq_sub, ← smul_sub, map_zero, sub_zero]
      rw [sub_zero] at hsub; rw [hdiff, hbary, hbary, real_inner_smul_right] at hsub'
      rw [hsub, ← hsub', real_inner_smul_left, ← U.inner_map_map (U.symm _) v, U.apply_symm_apply]
    have hgrad' : affineGrad (barycentricCoord T' i) =
        c⁻¹ • U (affineGrad (barycentricCoord T i)) := by
      rw [hgrad, map_smul, U.apply_symm_apply, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [hgrad', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), U.norm_map]
  rw [simplexInradius_def, simplexInradius_def]; simp_rw [hnorm, ← Finset.mul_sum, mul_inv, inv_inv]

/-- `IsShapeRegularSimplex` is invariant under similarities `x ↦ p₀ + c • U x` (`0 < c`). -/
theorem isShapeRegularSimplex_iff_of_similarity {T T' : MeshSimplex[d]} {p₀ : Euc[d]} {c : ℝ}
    (hc : 0 < c) {U : Euc[d] ≃ₗᵢ[ℝ] Euc[d]}
    (hpts : ∀ i : Fin (d + 1), T'.points i = p₀ + c • U (T.points i)) {σ : ℝ} :
    IsShapeRegularSimplex T' σ ↔ IsShapeRegularSimplex T σ := by
  rw [isShapeRegularSimplex_iff, isShapeRegularSimplex_iff,
    diam_closedInterior_of_similarity hc hpts, simplexInradius_of_similarity hc hpts,
    ← mul_assoc σ c, mul_comm σ c, mul_assoc, mul_le_mul_iff_right₀ hc]

end MeshGeometry

/-! ### 2. Volume Sum, Unique Interior-Facet Involution, and Boundary-Facet Sum -/

section MeshDecomposition

private lemma setIntegral_biUnion_finset_ae {ι X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} (t : Finset ι) {s : ι → Set X}
    (hs : ∀ i ∈ t, MeasurableSet (s i)) (hd : Set.Pairwise (↑t) (AEDisjoint μ on s))
    {f : X → F} (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hs hd hf ⊢
    have hdisj : AEDisjoint μ (s a) (⋃ i ∈ t, s i) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        (hd.2 i hi fun h ↦ hat (h ▸ hi)).1
    rw [setIntegral_union₀ hdisj (Finset.measurableSet_biUnion t hs.2).nullMeasurableSet hf.1
      (integrableOn_finset_iUnion.mpr hf.2), Finset.sum_insert hat, ih hs.2 hd.1 hf.2]

namespace IsConformingMesh

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

theorem isCompact_closure (hmesh : IsConformingMesh Ω mesh σ Q) : IsCompact (closure Ω) :=
  hmesh.iUnion_closedInterior ▸ mesh.isCompact_biUnion fun T _ ↦ isCompact_closedInterior T

theorem isBounded (hmesh : IsConformingMesh Ω mesh σ Q) : IsBounded Ω :=
  hmesh.isCompact_closure.isBounded.subset subset_closure

variable [NeZero d]

theorem nonempty_domain (hmesh : IsConformingMesh Ω mesh σ Q) : Ω.Nonempty :=
  let ⟨T, hT⟩ := hmesh.nonempty
  (nonempty_interior_closedInterior T).mono (hmesh.interior_subset hT)

theorem simplexMeshDiam_pos (hmesh : IsConformingMesh Ω mesh σ Q) : 0 < simplexMeshDiam mesh :=
  FiniteElement.simplexMeshDiam_pos hmesh.nonempty

theorem ae_eq_closure (hmesh : IsConformingMesh Ω mesh σ Q) : Ω =ᵐ[volume] closure Ω := by
  refine ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr subset_closure], ?_⟩
  rw [← hmesh.isOpen.frontier_eq]
  refine measure_mono_null (t := ⋃ T ∈ mesh, frontier T.closedInterior) (fun x hx ↦ ?_)
    ((measure_biUnion_null_iff mesh.countable_toSet).mpr
      fun T _ ↦ volume_frontier_closedInterior_eq_zero T)
  rw [hmesh.isOpen.frontier_eq] at hx
  obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx.1)
  exact mem_iUnion₂.mpr ⟨T, hT, (isClosed_closedInterior T).frontier_eq ▸
    ⟨hxT, fun hxi ↦ hx.2 (hmesh.interior_subset hT hxi)⟩⟩

/-- **Volume decomposition over `Ω`**: `∫ x in Ω, g x = ∑ T ∈ mesh, ∫ x in T.closedInterior, g x`.
-/
theorem setIntegral_eq_sum_closedInterior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hmesh : IsConformingMesh Ω mesh σ Q) {g : Euc[d] → F} (hg : IntegrableOn g Ω volume) :
    ∫ x in Ω, g x = ∑ T ∈ mesh, ∫ x in T.closedInterior, g x := by
  have hgc := (integrableOn_congr_set_ae hmesh.ae_eq_closure).mp hg
  have hd : Set.Pairwise (mesh : Set MeshSimplex[d])
      (AEDisjoint volume on fun T ↦ T.closedInterior) := fun T₁ h₁ T₂ h₂ hne ↦ by
    refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (measure_union_null
      (volume_frontier_closedInterior_eq_zero T₁) (volume_frontier_closedInterior_eq_zero T₂))
    by_cases hi₁ : x ∈ interior T₁.closedInterior
    · exact Or.inr ((isClosed_closedInterior T₂).frontier_eq ▸
        ⟨hx₂, Set.disjoint_left.mp (hmesh.disjoint_interior h₁ h₂ hne) hi₁⟩)
    · exact Or.inl ((isClosed_closedInterior T₁).frontier_eq ▸ ⟨hx₁, hi₁⟩)
  rw [setIntegral_congr_set hmesh.ae_eq_closure, ← hmesh.iUnion_closedInterior]
  exact setIntegral_biUnion_finset_ae mesh (fun T _ ↦ (isClosed_closedInterior T).measurableSet) hd
    fun T hT ↦ hgc.mono_set (hmesh.closedInterior_subset_closure hT)

/-- **Unique opposite-normal interior-facet partner** on `interiorMeshFacets Ω mesh`. -/
theorem existsUnique_interiorPartner (hmesh : IsConformingMesh Ω mesh σ Q)
    {p : MeshSimplex[d] × Fin (d + 1)} (hp : p ∈ interiorMeshFacets Ω mesh) :
    ∃! q, q ∈ interiorMeshFacets Ω mesh ∧ simplexFace p.1 p.2 = simplexFace q.1 q.2 ∧
      simplexOutwardNormal q.1 q.2 = -simplexOutwardNormal p.1 p.2 := by
  obtain ⟨hp_mesh, hp_nfr⟩ := mem_interiorMeshFacets_iff.mp hp
  rcases hmesh.facet_dichotomy hp_mesh p.2 with hfr | ⟨_, T', hT', i', hface, hnorm⟩
  · exact (hp_nfr hfr).elim
  · refine ⟨(T', i'), ⟨mem_interiorMeshFacets_iff.mpr ⟨hT', hface ▸ hp_nfr⟩, hface, hnorm⟩,
      fun ⟨T₂, i₂⟩ ⟨hq_mem, hq_face, hq_norm⟩ ↦ ?_⟩
    have hn_eq := hq_norm.trans hnorm.symm
    have hT : T₂ = T' := by_contra fun hne ↦ by
      have hneg := simplexOutwardNormal_eq_neg_of_simplexFace_eq
        (hmesh.disjoint_interior (mem_interiorMeshFacets_iff.mp hq_mem).1 hT' hne)
        (hq_face.symm.trans hface)
      have hn := congrArg norm (show (2 : ℝ) • simplexOutwardNormal T' i' = 0 by
        rw [two_smul]; nth_rw 1 [← hn_eq]; rw [hneg, neg_add_cancel])
      simp only [norm_smul, norm_simplexOutwardNormal, norm_zero, Real.norm_ofNat] at hn
      norm_num at hn
    subst hT; exact Prod.ext rfl (by_contra fun hij ↦ pairwise_ne_simplexOutwardNormal T₂ hij hn_eq)

/-- Opposite-normal partner involution on mesh facets (fixing boundary/external facets). -/
def interiorPartner (hmesh : IsConformingMesh Ω mesh σ Q) (p : MeshSimplex[d] × Fin (d + 1)) :
    MeshSimplex[d] × Fin (d + 1) :=
  @dite _ (p ∈ interiorMeshFacets Ω mesh) (Classical.dec _)
    (fun hp ↦ (hmesh.existsUnique_interiorPartner hp).choose) (fun _ ↦ p)

theorem interiorPartner_spec (hmesh : IsConformingMesh Ω mesh σ Q)
    {p : MeshSimplex[d] × Fin (d + 1)} (hp : p ∈ interiorMeshFacets Ω mesh) :
    hmesh.interiorPartner p ∈ interiorMeshFacets Ω mesh ∧
      simplexFace p.1 p.2 = simplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2 ∧
      simplexOutwardNormal (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2 =
        -simplexOutwardNormal p.1 p.2 := by
  dsimp [interiorPartner]; rw [dite_eq_left hp]
  exact (hmesh.existsUnique_interiorPartner hp).choose_spec.1

@[simp]
theorem interiorPartner_interiorPartner (hmesh : IsConformingMesh Ω mesh σ Q)
    {p : MeshSimplex[d] × Fin (d + 1)} (hp : p ∈ interiorMeshFacets Ω mesh) :
    hmesh.interiorPartner (hmesh.interiorPartner p) = p := by
  obtain ⟨hq, hface, hnorm⟩ := hmesh.interiorPartner_spec hp
  exact (hmesh.existsUnique_interiorPartner hq).unique
    (hmesh.interiorPartner_spec hq) ⟨hp, hface.symm, by rw [hnorm, neg_neg]⟩

/-- **Interior-facet normal flux cancellation** for vector fields continuous on `closure Ω`. -/
theorem sum_interiorMeshFacets_inner_normal_eq_zero (hmesh : IsConformingMesh Ω mesh σ Q)
    {F : Euc[d] → Euc[d]} (hF : ContinuousOn F (closure Ω)) :
    ∑ p ∈ interiorMeshFacets Ω mesh,
      ∫ x in simplexFace p.1 p.2, ⟪F x, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1] = 0 := by
  have hint_face : ∀ (T : MeshSimplex[d]) (i : Fin (d + 1)) (v : Euc[d]),
      simplexFace T i ⊆ closure Ω →
      IntegrableOn (fun x ↦ ⟪F x, v⟫) (simplexFace T i) μHE[d - 1] := fun T i v hsub ↦ by
    have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace T i)) :=
      ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
    have hc : ContinuousOn (fun x ↦ ⟪F x, v⟫) (simplexFace T i) :=
      (hF.mono hsub).inner continuousOn_const
    obtain ⟨M, hM⟩ := (isCompact_simplexFace T i).exists_bound_of_continuousOn hc
    exact (memLp_top_of_bound (hc.aestronglyMeasurable_of_subset_isCompact
        (isCompact_simplexFace T i) (measurableSet_simplexFace T i) Subset.rfl) M
      ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall hM))).integrable le_top
  set S := ∑ p ∈ interiorMeshFacets Ω mesh,
    ∫ x in simplexFace p.1 p.2, ⟪F x, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1]
  have hbij : ∑ p ∈ interiorMeshFacets Ω mesh,
      (∫ x in simplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2,
        ⟪F x, simplexOutwardNormal (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2⟫
          ∂μHE[d - 1]) = S :=
    Finset.sum_nbij hmesh.interiorPartner (fun _ hp ↦ (hmesh.interiorPartner_spec hp).1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have := congrArg hmesh.interiorPartner heq
        rwa [hmesh.interiorPartner_interiorPartner hp₁,
          hmesh.interiorPartner_interiorPartner hp₂] at this)
      (fun q hq ↦ ⟨hmesh.interiorPartner q, (hmesh.interiorPartner_spec hq).1,
        hmesh.interiorPartner_interiorPartner hq⟩) fun _ _ ↦ rfl
  have h2S : S + S = 0 := by
    nth_rw 1 [← hbij]; rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨_, hface, hnorm⟩ := hmesh.interiorPartner_spec hp
    have hsub : simplexFace p.1 p.2 ⊆ closure Ω := inter_subset_left.trans
      (hmesh.closedInterior_subset_closure (mem_interiorMeshFacets_iff.mp hp).1)
    rw [← hface, hnorm, ← integral_add (hint_face _ _ _ hsub) (hint_face _ _ _ hsub)]
    simp [inner_neg_right]
  linarith

/-- **Almost-disjointness of distinct boundary facets** with respect to `μHE[d - 1]`. -/
theorem aeDisjoint_boundaryMeshFacets (hmesh : IsConformingMesh Ω mesh σ Q)
    {p₁ p₂ : MeshSimplex[d] × Fin (d + 1)} (hp₁ : p₁ ∈ boundaryMeshFacets Ω mesh)
    (hp₂ : p₂ ∈ boundaryMeshFacets Ω mesh) (hne : p₁ ≠ p₂) :
    μHE[d - 1] (simplexFace p₁.1 p₁.2 ∩ simplexFace p₂.1 p₂.2) = 0 := by
  by_contra hmeas
  obtain ⟨x₀, hx₁, hx₂⟩ := nonempty_inter_openSimplexFace_of_measure_ne_zero hmeas
  obtain ⟨hT₁, hfr₁⟩ := mem_boundaryMeshFacets_iff.mp hp₁
  obtain ⟨hT₂, _⟩ := mem_boundaryMeshFacets_iff.mp hp₂
  rcases outwardNormal_eq_or_eq_neg_of_inter_measure_ne_zero hmeas with heq | hneg
  · obtain ⟨z, hz₁, hz₂⟩ := exists_mem_inter_interior_of_same_normal hx₁ hx₂ heq
    have hTeq : p₁.1 = p₂.1 := by_contra fun hTne ↦
      Set.disjoint_left.mp (hmesh.disjoint_interior hT₁ hT₂ hTne) hz₁ hz₂
    rcases p₁ with ⟨T₁, i₁⟩; rcases p₂ with ⟨T₂, i₂⟩; dsimp only at hTeq heq; subst hTeq
    exact pairwise_ne_simplexOutwardNormal T₁ (fun hi ↦ hne (Prod.ext rfl hi)) heq
  · obtain ⟨δ₁, hδ₁, -, hc₁⟩ := exists_ball_halfSpace_of_mem_openSimplexFace p₁.1 p₁.2 hx₁
    obtain ⟨δ₂, hδ₂, -, hc₂⟩ := exists_ball_halfSpace_of_mem_openSimplexFace p₂.1 p₂.2 hx₂
    have hball_sub : Metric.ball x₀ (min δ₁ δ₂) ⊆ closure Ω := fun z hz ↦ by
      rcases le_or_gt ⟪z, simplexOutwardNormal p₁.1 p₁.2⟫
          ⟪x₀, simplexOutwardNormal p₁.1 p₁.2⟫ with hle | hgt
      · exact hmesh.closedInterior_subset_closure hT₁
          (hc₁ z (Metric.ball_subset_ball (min_le_left _ _) hz) hle)
      · have hn : simplexOutwardNormal p₂.1 p₂.2 = -simplexOutwardNormal p₁.1 p₁.2 := by
          rw [hneg, neg_neg]
        exact hmesh.closedInterior_subset_closure hT₂
          (hc₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)
            (by rw [hn, inner_neg_right, inner_neg_right]; linarith))
    have hx₀_int : x₀ ∈ Ω := hmesh.interior_closure ▸ mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds x₀ (lt_min hδ₁ hδ₂)) hball_sub)
    have hx₀_face : x₀ ∈ simplexFace p₁.1 p₁.2 :=
      ⟨(mem_closedInterior_iff_barycentricCoord_nonneg p₁.1 x₀).mpr fun j ↦
        if hj : j = p₁.2 then hj ▸ hx₁.1.ge else (hx₁.2 j hj).le, hx₁.1⟩
    exact (hmesh.isOpen.frontier_eq ▸ hfr₁ hx₀_face).2 hx₀_int

/-- **Boundary surface integral decomposition** over `boundaryMeshFacets Ω mesh`. -/
theorem setIntegral_frontier_eq_sum_boundaryMeshFacets {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hmesh : IsConformingMesh Ω mesh σ Q) {g : Euc[d] → F}
    (hg : IntegrableOn g (frontier Ω) μHE[d - 1]) :
    ∫ x in frontier Ω, g x ∂μHE[d - 1] =
      ∑ p ∈ boundaryMeshFacets Ω mesh, ∫ x in simplexFace p.1 p.2, g x ∂μHE[d - 1] := by
  have hcov : frontier Ω = ⋃ p ∈ boundaryMeshFacets Ω mesh, simplexFace p.1 p.2 := by
    ext x; rw [hmesh.frontier_eq]; simp only [mem_iUnion, Prod.exists, mem_boundaryMeshFacets_iff]
    exact ⟨fun ⟨T, hT, i, hsub, hx⟩ ↦ ⟨T, i, ⟨hT, hsub⟩, hx⟩,
      fun ⟨T, i, ⟨hT, hsub⟩, hx⟩ ↦ ⟨T, hT, i, hsub, hx⟩⟩
  conv_lhs => rw [hcov]
  exact setIntegral_biUnion_finset_ae (boundaryMeshFacets Ω mesh)
    (fun p _ ↦ measurableSet_simplexFace p.1 p.2)
    (fun _ hp₁ _ hp₂ hne ↦ hmesh.aeDisjoint_boundaryMeshFacets hp₁ hp₂ hne)
    fun p hp ↦ hg.mono_set (mem_boundaryMeshFacets_iff.mp hp).2

end IsConformingMesh

end MeshDecomposition

/-! ### 3. Conforming Scalar and Vector Lagrange Spaces and Finite-Dimensional `L^2(Ω)` Carriers -/

section LagrangeSpaces

variable {d : ℕ}

/-- Conforming scalar degree-`k` Lagrange submodule on `(Ω, mesh)`. -/
def lagrangeSimplexSubmodule (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) (k : ℕ) :
    Submodule ℝ (Euc[d] → ℝ) where
  carrier := {q | ContinuousOn q (closure Ω) ∧
    ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule Euc[d] k, EqOn q p T.closedInterior}
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, fun T hT ↦
    let ⟨p₁, hp₁, e₁⟩ := h₁.2 T hT; let ⟨p₂, hp₂, e₂⟩ := h₂.2 T hT
    ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, fun x hx ↦ by simp [e₁ hx, e₂ hx]⟩⟩
  smul_mem' c _ h := ⟨continuousOn_const.smul h.1, fun T hT ↦
    let ⟨p, hp, e⟩ := h.2 T hT; ⟨c • p, Submodule.smul_mem _ c hp, fun x hx ↦ by simp [e hx]⟩⟩

@[simp, grind =]
theorem mem_lagrangeSimplexSubmodule_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {k : ℕ}
    {q : Euc[d] → ℝ} : q ∈ lagrangeSimplexSubmodule Ω mesh k ↔ ContinuousOn q (closure Ω) ∧
      ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule Euc[d] k, EqOn q p T.closedInterior := Iff.rfl

/-- Conforming vector degree-`k` Lagrange submodule on `(Ω, mesh)`. -/
def lagrangeVecSubmodule (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) (k : ℕ) :
    Submodule ℝ (Euc[d] → Euc[d]) where
  carrier := {u | ∀ c : Fin d, (fun x ↦ (u x).ofLp c) ∈ lagrangeSimplexSubmodule Ω mesh k}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' h₁ h₂ c := Submodule.add_mem _ (h₁ c) (h₂ c)
  smul_mem' r _ h c := Submodule.smul_mem _ r (h c)

@[simp, grind =]
theorem mem_lagrangeVecSubmodule_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {k : ℕ}
    {u : Euc[d] → Euc[d]} : u ∈ lagrangeVecSubmodule Ω mesh k ↔
      ∀ c : Fin d, (fun x ↦ (u x).ofLp c) ∈ lagrangeSimplexSubmodule Ω mesh k := Iff.rfl

theorem continuousOn_of_mem_lagrangeVecSubmodule {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {k : ℕ} {u : Euc[d] → Euc[d]} (hu : u ∈ lagrangeVecSubmodule Ω mesh k) :
    ContinuousOn u (closure Ω) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun c ↦ (hu c).1)

/-- Coordinate projection `lagrangeVecSubmodule Ω mesh k →ₗ[ℝ] lagrangeSimplexSubmodule Ω mesh k`.
-/
def lagrangeVecCoordLM (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) (k : ℕ) (c : Fin d) :
    lagrangeVecSubmodule Ω mesh k →ₗ[ℝ] lagrangeSimplexSubmodule Ω mesh k :=
  { toFun := fun u ↦ ⟨fun x ↦ (u.val x).ofLp c, u.property c⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma gradient_polyFun_add {k : ℕ} (p₁ p₂ : Module.polyFunSubmodule Euc[d] k) (x : Euc[d]) :
    gradient (((p₁ + p₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ)) x =
      gradient (p₁ : Euc[d] → ℝ) x + gradient (p₂ : Euc[d] → ℝ) x := by
  have hd₁ := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p₁.property).1 x
  have hd₂ := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p₂.property).1 x
  apply ext_inner_right ℝ; intro v
  rw [inner_add_left, inner_gradient_left, inner_gradient_left, inner_gradient_left]
  change fderiv ℝ ((p₁ : _ → ℝ) + (p₂ : _ → ℝ)) x v = _
  rw [(hd₁.hasFDerivAt.add hd₂.hasFDerivAt).fderiv, add_apply]

private lemma gradient_polyFun_smul {k : ℕ} (r : ℝ) (p : Module.polyFunSubmodule Euc[d] k)
    (x : Euc[d]) : gradient (((r • p : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ)) x =
      r • gradient (p : Euc[d] → ℝ) x := by
  have hd := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.property).1 x
  apply ext_inner_right ℝ; intro v
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  change fderiv ℝ (r • (p : _ → ℝ)) x v = _
  rw [(hd.hasFDerivAt.const_smul r).fderiv, smul_apply, smul_eq_mul]

section LocalPolyAndPiecewiseOps

variable [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {k : ℕ}

theorem existsUnique_localPolyRep {T : MeshSimplex[d]} (hT : T ∈ mesh)
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    ∃! p : Module.polyFunSubmodule Euc[d] k,
      EqOn (q : Euc[d] → ℝ) (p : Euc[d] → ℝ) T.closedInterior := by
  obtain ⟨p, hp, heq⟩ := q.property.2 T hT
  refine ⟨⟨p, hp⟩, heq, fun r hr ↦ Subtype.ext <| sub_eq_zero.mp ?_⟩
  exact polyFunSubmodule_eq_zero_of_eqOn_zero (nonempty_interior_closedInterior T)
    (Submodule.sub_mem _ r.property hp) fun x hx ↦ sub_eq_zero.mpr ((hr hx).symm.trans (heq hx))

/-- Bundled linear map extracting the unique degree-`≤ k` polynomial representative on `T ∈ mesh`.
-/
def localPolyRep {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    lagrangeSimplexSubmodule Ω mesh k →ₗ[ℝ] Module.polyFunSubmodule Euc[d] k where
  toFun q := (existsUnique_localPolyRep hT q).choose
  map_add' q₁ q₂ := ((existsUnique_localPolyRep hT (q₁ + q₂)).choose_spec.2 _ fun x hx ↦ by
    simp [(existsUnique_localPolyRep hT q₁).choose_spec.1 hx,
      (existsUnique_localPolyRep hT q₂).choose_spec.1 hx]).symm
  map_smul' c q := ((existsUnique_localPolyRep hT (c • q)).choose_spec.2 _ fun x hx ↦ by
    simp [(existsUnique_localPolyRep hT q).choose_spec.1 hx]).symm

theorem eqOn_localPolyRep {T : MeshSimplex[d]} (hT : T ∈ mesh)
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    EqOn (q : Euc[d] → ℝ) (localPolyRep hT q : Euc[d] → ℝ) T.closedInterior :=
  (existsUnique_localPolyRep hT q).choose_spec.1

theorem localPolyRep_eq_of_eqOn {T : MeshSimplex[d]} (hT : T ∈ mesh)
    {q : lagrangeSimplexSubmodule Ω mesh k} {p : Module.polyFunSubmodule Euc[d] k}
    (hp : EqOn (q : Euc[d] → ℝ) (p : Euc[d] → ℝ) T.closedInterior) : localPolyRep hT q = p :=
  ((existsUnique_localPolyRep hT q).choose_spec.2 p hp).symm

/-- Bundled linear piecewise Euclidean gradient `∇_h` on open cell interiors (`0` elsewhere). -/
def piecewiseGrad : lagrangeSimplexSubmodule Ω mesh k →ₗ[ℝ] (Euc[d] → Euc[d]) where
  toFun q x := ∑ T ∈ mesh.attach,
    (interior T.val.closedInterior).indicator (gradient (localPolyRep T.property q : Euc[d] → ℝ)) x
  map_add' q₁ q₂ := by
    ext x c; simp only [Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hx : x ∈ interior T.val.closedInterior
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        map_add, gradient_polyFun_add, WithLp.ofLp_add, Pi.add_apply]
    · simp [hx]
  map_smul' r q := by
    ext x c; simp only [Pi.smul_apply, RingHom.id_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hx : x ∈ interior T.val.closedInterior
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, map_smul, gradient_polyFun_smul,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    · simp [hx]

theorem piecewiseGrad_def (q : lagrangeSimplexSubmodule Ω mesh k) (x : Euc[d]) :
    piecewiseGrad q x = ∑ T ∈ mesh.attach,
      (interior T.val.closedInterior).indicator (gradient (localPolyRep T.property q : Euc[d] →
          ℝ)) x := rfl

theorem piecewiseGrad_eq_zero_of_notMem {q : lagrangeSimplexSubmodule Ω mesh k} {x : Euc[d]}
    (hx : x ∉ ⋃ T ∈ mesh, interior T.closedInterior) : piecewiseGrad q x = 0 :=
  Finset.sum_eq_zero fun T _ ↦
    Set.indicator_of_notMem (fun hm ↦ hx (mem_iUnion₂.mpr ⟨T.val, T.property, hm⟩)) _

theorem IsConformingMesh.piecewiseGrad_eq_of_mem_interior {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[d]} (hT : T ∈ mesh)
    (q : lagrangeSimplexSubmodule Ω mesh k) {x : Euc[d]} (hx : x ∈ interior T.closedInterior) :
    piecewiseGrad q x = gradient (localPolyRep hT q : Euc[d] → ℝ) x := by
  rw [piecewiseGrad_def, Finset.sum_eq_single ⟨T, hT⟩]
  · exact Set.indicator_of_mem hx _
  · intro S _ hne
    exact Set.indicator_of_notMem
      (Set.disjoint_right.mp (hmesh.disjoint_interior S.property hT fun h ↦ hne
          (Subtype.ext h)) hx) _
  · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim

theorem IsConformingMesh.piecewiseGrad_ae_eq_on_closedInterior {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[d]} (hT : T ∈ mesh)
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    piecewiseGrad q =ᵐ[volume.restrict T.closedInterior]
      gradient (localPolyRep hT q : Euc[d] → ℝ) :=
  (Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)).symm ▸
    (ae_restrict_iff' isOpen_interior.measurableSet).mpr
      (.of_forall fun _ hx ↦ hmesh.piecewiseGrad_eq_of_mem_interior hT q hx)

/-- Bundled linear piecewise divergence `div_h u(x) = ∑ c, (∇_h u_c(x))_c`. -/
def piecewiseDiv : lagrangeVecSubmodule Ω mesh k →ₗ[ℝ] (Euc[d] → ℝ) where
  toFun u x := ∑ c : Fin d, (piecewiseGrad (lagrangeVecCoordLM Ω mesh k c u) x).ofLp c
  map_add' _ _ := by
    ext x; simp only [map_add, Pi.add_apply, WithLp.ofLp_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext x; simp only [map_smul, Pi.smul_apply, WithLp.ofLp_smul, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]

theorem piecewiseDiv_def (u : lagrangeVecSubmodule Ω mesh k) (x : Euc[d]) :
    piecewiseDiv u x = ∑ c : Fin d, (piecewiseGrad (lagrangeVecCoordLM Ω mesh k c u) x).ofLp c :=
  rfl

end LocalPolyAndPiecewiseOps

/-- Submodules of `(ℝ^d → G)` whose members are continuous on `closure Ω`. -/
class IsContinuousOnClosureSubmodule (Ω : Set Euc[d]) {G : Type*} [TopologicalSpace G]
    [AddCommGroup G] [Module ℝ G] (V : Submodule ℝ (Euc[d] → G)) : Prop where
  /-- Continuity on `closure Ω`. -/
  continuousOn_closure : ∀ f ∈ V, ContinuousOn f (closure Ω)

instance instIsContinuousScalar (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) (k : ℕ) :
    IsContinuousOnClosureSubmodule Ω (lagrangeSimplexSubmodule Ω mesh k) := ⟨fun _ hf ↦ hf.1⟩

instance instIsContinuousVec (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) (k : ℕ) :
    IsContinuousOnClosureSubmodule Ω (lagrangeVecSubmodule Ω mesh k) :=
  ⟨fun _ hu ↦ continuousOn_of_mem_lagrangeVecSubmodule hu⟩

/-- `L^2(Ω)` Hilbert space carrier of functions in `V` vanishing identically outside `closure Ω`. -/
@[ext]
structure ConformingFE {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (_hmesh : IsConformingMesh Ω mesh σ Q) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (V : Submodule ℝ (Euc[d] → G)) where
  /-- Underlying function `ℝ^d → G`. -/
  toFun : Euc[d] → G
  /-- Membership in `V`. -/
  mem_submodule' : toFun ∈ V
  /-- Identical vanishing outside `closure Ω`. -/
  eq_zero_of_notMem' : ∀ x ∉ closure Ω, toFun x = 0

/-- Finite-dimensional `L^2(Ω)` Hilbert carrier of degree-`k` conforming scalar Lagrange functions.
-/
abbrev ConformingScalarFE {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :=
  ConformingFE hmesh (lagrangeSimplexSubmodule Ω mesh k)

/-- Finite-dimensional `L^2(Ω)` Hilbert carrier of degree-`k` conforming vector Lagrange fields. -/
abbrev ConformingVecFE {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :=
  ConformingFE hmesh (lagrangeVecSubmodule Ω mesh k)

namespace ConformingFE

section Algebraic

variable {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : IsConformingMesh Ω mesh σ Q} {G : Type*} [AddCommGroup G] [Module ℝ G]
  {V : Submodule ℝ (Euc[d] → G)}

instance instFunLike : FunLike (ConformingFE hmesh V) Euc[d] G where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe (f : ConformingFE hmesh V) : f.toFun = ⇑f := rfl

@[simp, grind =] theorem coe_mk (f : Euc[d] → G) (hf : f ∈ V) (hz : ∀ x ∉ closure Ω, f x = 0) :
    ⇑(⟨f, hf, hz⟩ : ConformingFE hmesh V) = f := rfl

theorem mem_submodule (f : ConformingFE hmesh V) : (f : Euc[d] → G) ∈ V := f.mem_submodule'

theorem apply_eq_zero_of_notMem_closure (f : ConformingFE hmesh V) {x : Euc[d]}
    (hx : x ∉ closure Ω) : f x = 0 := f.eq_zero_of_notMem' x hx

instance instZero : Zero (ConformingFE hmesh V) := ⟨⟨0, V.zero_mem, fun _ _ ↦ rfl⟩⟩

instance instAdd : Add (ConformingFE hmesh V) :=
    ⟨fun f g ↦ ⟨f + g, V.add_mem f.mem_submodule' g.mem_submodule',
  fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx, g.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instNeg : Neg (ConformingFE hmesh V) := ⟨fun f ↦
  ⟨-f, V.neg_mem f.mem_submodule', fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instSub : Sub (ConformingFE hmesh V) :=
    ⟨fun f g ↦ ⟨f - g, V.sub_mem f.mem_submodule' g.mem_submodule',
  fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx, g.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instSMulNat : SMul ℕ (ConformingFE hmesh V) := ⟨fun n f ↦ ⟨n • f,
  AddSubmonoid.nsmul_mem V.toAddSubmonoid f.mem_submodule' n,
  fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instSMulInt : SMul ℤ (ConformingFE hmesh V) := ⟨fun n f ↦ ⟨n • f,
  AddSubgroup.zsmul_mem V.toAddSubgroup f.mem_submodule' n,
  fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instSMulReal : SMul ℝ (ConformingFE hmesh V) := ⟨fun c f ↦
  ⟨c • f, V.smul_mem c f.mem_submodule', fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instAddCommGroup : AddCommGroup (ConformingFE hmesh V) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (ConformingFE hmesh V) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

@[simp, grind =] theorem coe_zero : ⇑(0 : ConformingFE hmesh V) = 0 := rfl

@[simp, grind =] theorem coe_add (f g : ConformingFE hmesh V) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp, grind =] theorem coe_neg (f : ConformingFE hmesh V) : ⇑(-f) = -⇑f := rfl

@[simp, grind =] theorem coe_sub (f g : ConformingFE hmesh V) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp, grind =] theorem coe_smul (c : ℝ) (f : ConformingFE hmesh V) : ⇑(c • f) = c • ⇑f := rfl

/-- Forgetful linear map `ConformingFE hmesh V →ₗ[ℝ] V`. -/
def toSubmoduleLM : ConformingFE hmesh V →ₗ[ℝ] V :=
  { toFun := fun f ↦ ⟨f, f.mem_submodule'⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem ext_iff_eqOn_closure {f g : ConformingFE hmesh V} :
    f = g ↔ EqOn (f : Euc[d] → G) g (closure Ω) := by
  refine ⟨fun h ↦ h ▸ eqOn_refl _ _, fun h ↦ DFunLike.ext f g fun x ↦ ?_⟩
  by_cases hx : x ∈ closure Ω
  · exact h hx
  · rw [f.apply_eq_zero_of_notMem_closure hx, g.apply_eq_zero_of_notMem_closure hx]

end Algebraic

section TopologicalAndHilbert

variable {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : IsConformingMesh Ω mesh σ Q} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {V : Submodule ℝ (Euc[d] → G)} [IsContinuousOnClosureSubmodule Ω V]

theorem continuousOn_closure (f : ConformingFE hmesh V) :
    ContinuousOn (f : Euc[d] → G) (closure Ω) :=
  IsContinuousOnClosureSubmodule.continuousOn_closure f f.mem_submodule'

theorem ext_iff_eqOn_domain {f g : ConformingFE hmesh V} : f = g ↔ EqOn (f : Euc[d] → G) g Ω := by
  refine ext_iff_eqOn_closure.trans ⟨fun h ↦ h.mono subset_closure, fun h x hx ↦ ?_⟩
  have : (nhdsWithin x Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique
    ((f.continuousOn_closure x hx).mono_left (nhdsWithin_mono x subset_closure))
    (((g.continuousOn_closure x hx).mono_left (nhdsWithin_mono x subset_closure)).congr'
      (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun _ hy ↦ (h hy).symm)))

/-- `InnerProductSpace.Core` on `ConformingFE hmesh V` with `L^2(Ω)` inner product. -/
@[instance_reducible]
def innerProductCore : InnerProductSpace.Core ℝ (ConformingFE hmesh V) where
  inner f g := ∫ x in Ω, ⟪f x, g x⟫
  conj_inner_symm f g := by
    simp only [conj_trivial]
    exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ real_inner_comm (f x) (g x)
  re_inner_nonneg _ := integral_nonneg fun _ ↦ real_inner_self_nonneg
  add_left f₁ f₂ g := by
    have h₁ : IntegrableOn (fun x ↦ ⟪f₁ x, g x⟫) Ω volume :=
      ((f₁.continuousOn_closure.inner g.continuousOn_closure).integrableOn_compact
        hmesh.isCompact_closure).mono_set subset_closure
    have h₂ : IntegrableOn (fun x ↦ ⟪f₂ x, g x⟫) Ω volume :=
      ((f₂.continuousOn_closure.inner g.continuousOn_closure).integrableOn_compact
        hmesh.isCompact_closure).mono_set subset_closure
    simp_rw [coe_add, Pi.add_apply, inner_add_left]; exact integral_add h₁ h₂
  smul_left f g r := by
    simp_rw [coe_smul, Pi.smul_apply, real_inner_smul_left, conj_trivial]
    exact integral_const_mul r _
  definite f hf := ext_iff_eqOn_domain.mpr fun x hx ↦ inner_self_eq_zero (𝕜 := ℝ) |>.mp <| by
    have hint : IntegrableOn (fun y ↦ ⟪f y, f y⟫) Ω volume :=
      ((f.continuousOn_closure.inner f.continuousOn_closure).integrableOn_compact
        hmesh.isCompact_closure).mono_set subset_closure
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ real_inner_self_nonneg)
      hint).mp hf
    exact Measure.eqOn_open_of_ae_eq hae hmesh.isOpen
      (f.continuousOn_closure.inner f.continuousOn_closure |>.mono subset_closure)
      continuousOn_const hx

instance instNormedAddCommGroup : NormedAddCommGroup (ConformingFE hmesh V) :=
  innerProductCore.toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (ConformingFE hmesh V) :=
  InnerProductSpace.ofCore innerProductCore.toCore

theorem inner_def (f g : ConformingFE hmesh V) : ⟪f, g⟫ = ∫ x in Ω, ⟪f x, g x⟫ := rfl

theorem norm_def (f : ConformingFE hmesh V) : ‖f‖ = Real.sqrt (∫ x in Ω, ‖f x‖ ^ 2) := by
  change Real.sqrt (RCLike.re (∫ x in Ω, ⟪f x, f x⟫)) = _
  simp_rw [RCLike.re_to_real, real_inner_self_eq_norm_sq]

@[simp]
theorem norm_sq_eq_setIntegral (f : ConformingFE hmesh V) : ‖f‖ ^ 2 = ∫ x in Ω, ‖f x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ)]; change RCLike.re (∫ x in Ω, ⟪f x, f x⟫) = _
  simp_rw [RCLike.re_to_real, real_inner_self_eq_norm_sq]

instance instCompleteSpace [FiniteDimensional ℝ (ConformingFE hmesh V)] :
    CompleteSpace (ConformingFE hmesh V) := FiniteDimensional.completeSpace ℝ (ConformingFE hmesh V)

end TopologicalAndHilbert

section ScalarAndVecAPI

variable {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}

/-- `c`-th scalar component of `u : ConformingVecFE hmesh k`. -/
def coord (u : ConformingVecFE hmesh k) (c : Fin d) : ConformingScalarFE hmesh k :=
  ⟨fun x ↦ (u x).ofLp c, u.mem_submodule c, fun x hx ↦ by
    dsimp only; rw [u.apply_eq_zero_of_notMem_closure hx]; rfl⟩

@[simp, grind =]
theorem coord_apply (u : ConformingVecFE hmesh k) (c : Fin d) (x : Euc[d]) :
    u.coord c x = (u x).ofLp c := rfl

/-- Linear equivalence `ConformingVecFE hmesh k ≃ₗ[ℝ] (Fin d → ConformingScalarFE hmesh k)`. -/
def coordEquiv : ConformingVecFE hmesh k ≃ₗ[ℝ] (Fin d → ConformingScalarFE hmesh k) where
  toFun u c := u.coord c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun x ↦ WithLp.toLp 2 (fun c ↦ f c x), fun c ↦ (f c).mem_submodule,
    fun x hx ↦ by ext c; exact (f c).apply_eq_zero_of_notMem_closure hx⟩
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext _ _; rfl

@[simp, grind =]
theorem coordEquiv_apply (u : ConformingVecFE hmesh k) (c : Fin d) : coordEquiv u c = u.coord c :=
  rfl

variable [NeZero d]

/-- Bundled linear piecewise gradient `gradLM` on `ConformingScalarFE hmesh k`. -/
def gradLM : ConformingScalarFE hmesh k →ₗ[ℝ] (Euc[d] → Euc[d]) := piecewiseGrad.comp toSubmoduleLM

/-- Piecewise gradient `q.grad` of `q : ConformingScalarFE hmesh k`. -/
def grad (q : ConformingScalarFE hmesh k) : Euc[d] → Euc[d] := gradLM q

@[simp, grind =]
theorem gradLM_apply (q : ConformingScalarFE hmesh k) (x : Euc[d]) : gradLM q x = q.grad x := rfl

instance instFiniteDimensionalScalar : FiniteDimensional ℝ (ConformingScalarFE hmesh k) := by
  refine FiniteDimensional.of_injective
    (LinearMap.pi fun T : mesh ↦ (localPolyRep T.property).comp toSubmoduleLM) <|
    LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun q hq ↦
      ext_iff_eqOn_closure.mpr fun x hx ↦ ?_
  obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
  have hT0 : localPolyRep hT (toSubmoduleLM q) = 0 := congrFun (LinearMap.mem_ker.mp hq) ⟨T, hT⟩
  exact (eqOn_localPolyRep hT (toSubmoduleLM q) hxT).trans (by simp [hT0])

instance instFiniteDimensionalVec : FiniteDimensional ℝ (ConformingVecFE hmesh k) :=
  (coordEquiv (hmesh := hmesh) (k := k)).symm.finiteDimensional

/-- Piecewise gradient `u.compGrad c` of coordinate `c` of `u : ConformingVecFE hmesh k`. -/
def compGrad (u : ConformingVecFE hmesh k) (c : Fin d) : Euc[d] → Euc[d] := (u.coord c).grad

/-- Bundled linear map `compGradLM c` on `ConformingVecFE hmesh k`. -/
def compGradLM (c : Fin d) : ConformingVecFE hmesh k →ₗ[ℝ] (Euc[d] → Euc[d]) :=
  gradLM.comp ((LinearMap.proj c).comp coordEquiv.toLinearMap)

@[simp, grind =]
theorem compGradLM_apply (c : Fin d) (u : ConformingVecFE hmesh k) (x : Euc[d]) :
    compGradLM c u x = u.compGrad c x := rfl

/-- Bundled linear map `divLM` on `ConformingVecFE hmesh k`. -/
def divLM : ConformingVecFE hmesh k →ₗ[ℝ] (Euc[d] → ℝ) := piecewiseDiv.comp toSubmoduleLM

/-- Piecewise divergence `u.div` of `u : ConformingVecFE hmesh k`. -/
def div (u : ConformingVecFE hmesh k) : Euc[d] → ℝ := divLM u

@[simp, grind =]
theorem div_apply (u : ConformingVecFE hmesh k) (x : Euc[d]) :
    u.div x = ∑ c : Fin d, (u.compGrad c x).ofLp c := rfl

@[simp, grind =]
theorem divLM_apply (u : ConformingVecFE hmesh k) (x : Euc[d]) : divLM u x = u.div x := rfl

end ScalarAndVecAPI

end ConformingFE

section RestrictionMaps

variable {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Restriction linear map `lagrangeSimplexSubmodule Ω mesh k →ₗ[ℝ] ConformingScalarFE hmesh k`. -/
def toConformingScalarFE (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} :
    lagrangeSimplexSubmodule Ω mesh k →ₗ[ℝ] ConformingScalarFE hmesh k where
  toFun q := ⟨(closure Ω).indicator q.val,
    ⟨q.property.1.congr fun _ hx ↦ Set.indicator_of_mem hx q.val, fun T hT ↦
      let ⟨p, hp, heq⟩ := q.property.2 T hT
      ⟨p, hp, fun _ hx ↦ (Set.indicator_of_mem (hmesh.closedInterior_subset_closure hT hx)
        q.val).trans (heq hx)⟩⟩,
    fun _ hx ↦ Set.indicator_of_notMem hx q.val⟩
  map_add' q₁ q₂ := ConformingFE.ext (Set.indicator_add' (closure Ω) q₁.val q₂.val)
  map_smul' c q := ConformingFE.ext (Set.indicator_const_smul (closure Ω) c q.val)

@[simp, grind =]
theorem toConformingScalarFE_apply_of_mem_closure (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : lagrangeSimplexSubmodule Ω mesh k) {x : Euc[d]} (hx : x ∈ closure Ω) :
    toConformingScalarFE hmesh q x = q.val x := Set.indicator_of_mem hx q.val

@[simp, grind =]
theorem toConformingScalarFE_apply_of_notMem_closure (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : lagrangeSimplexSubmodule Ω mesh k) {x : Euc[d]} (hx : x ∉ closure Ω) :
    toConformingScalarFE hmesh q x = 0 := Set.indicator_of_notMem hx q.val

/-- Restriction linear map `lagrangeVecSubmodule Ω mesh k →ₗ[ℝ] ConformingVecFE hmesh k`. -/
def toConformingVecFE (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} :
    lagrangeVecSubmodule Ω mesh k →ₗ[ℝ] ConformingVecFE hmesh k where
  toFun u := ⟨(closure Ω).indicator u.val, fun c ↦ by
      have hc : (fun x ↦ ((closure Ω).indicator u.val x).ofLp c) =
          ⇑(toConformingScalarFE hmesh (lagrangeVecCoordLM Ω mesh k c u)) := by
        ext x; by_cases hx : x ∈ closure Ω
        · rw [Set.indicator_of_mem hx, toConformingScalarFE_apply_of_mem_closure hmesh _ hx]; rfl
        · simp [hx]
      rw [hc]; exact (toConformingScalarFE hmesh _).mem_submodule,
    fun _ hx ↦ Set.indicator_of_notMem hx u.val⟩
  map_add' u₁ u₂ := ConformingFE.ext (Set.indicator_add' (closure Ω) u₁.val u₂.val)
  map_smul' r u := ConformingFE.ext (Set.indicator_const_smul (closure Ω) r u.val)

@[simp, grind =]
theorem toConformingVecFE_apply_of_mem_closure (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : lagrangeVecSubmodule Ω mesh k) {x : Euc[d]} (hx : x ∈ closure Ω) :
    toConformingVecFE hmesh u x = u.val x := Set.indicator_of_mem hx u.val

@[simp, grind =]
theorem toConformingVecFE_apply_of_notMem_closure (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : lagrangeVecSubmodule Ω mesh k) {x : Euc[d]} (hx : x ∉ closure Ω) :
    toConformingVecFE hmesh u x = 0 := Set.indicator_of_notMem hx u.val

end RestrictionMaps

end LagrangeSpaces

/-! ### 4. Canonical `W^{1,2}(Ω)`, `W^{1,2}_0(Ω)`, and `L^∞(Ω)` Embeddings -/

section SobolevEmbeddings

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Canonical linear `L^∞(Ω)` embedding of `ConformingVecFE hmesh k`. -/
def vecFEToLpTop (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} :
    ConformingVecFE hmesh k →ₗ[ℝ] Lp Euc[d] ⊤ (volume.restrict Ω) where
  toFun u := (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
    hmesh.isBounded u.continuousOn_closure).toLp u
  map_add' u₁ u₂ := by
    rw [← (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
        hmesh.isBounded u₁.continuousOn_closure).toLp_add
      (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
        hmesh.isBounded u₂.continuousOn_closure), MemLp.toLp_eq_toLp_iff]; rfl
  map_smul' r u := by
    rw [RingHom.id_apply, ← (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩)
      volume hmesh.isBounded u.continuousOn_closure).toLp_const_smul r,
      MemLp.toLp_eq_toLp_iff]; rfl

theorem coeFn_vecFEToLpTop_ae (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) :
    (vecFEToLpTop hmesh u : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] u :=
  (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
    hmesh.isBounded u.continuousOn_closure).coeFn_toLp

/-- Every `q ∈ lagrangeSimplexSubmodule Ω mesh k` lies in `L^2(Ω)` on a conforming mesh. -/
theorem memLp_lagrange_value (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    MemLp (q : Euc[d] → ℝ) 2 (volume.restrict (⟨Ω, hmesh.isOpen⟩ : Opens Euc[d])) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
    hmesh.isBounded q.property.1).mono_exponent le_top

variable [NeZero d]

/-- For every `q ∈ lagrangeSimplexSubmodule Ω mesh k`, `piecewiseGrad q` lies in `L^2(Ω)`. -/
theorem memLp_piecewiseGrad (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    MemLp (piecewiseGrad q) 2 (volume.restrict (⟨Ω, hmesh.isOpen⟩ : Opens Euc[d])) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  refine memLp_finsetSum mesh.attach fun T _ ↦ ?_
  have hcont : Continuous (gradient (localPolyRep T.property q : Euc[d] → ℝ)) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (localPolyRep T.property q).property).2
  obtain ⟨C, hC⟩ := (isCompact_closedInterior T.val).exists_bound_of_continuousOn hcont.continuousOn
  refine (memLp_top_of_bound (hcont.aestronglyMeasurable.indicator isOpen_interior.measurableSet)
    (max C 0) (.of_forall fun x ↦ ?_)).mono_exponent le_top
  by_cases hx : x ∈ interior T.val.closedInterior
  · rw [Set.indicator_of_mem hx]; exact (hC x (interior_subset hx)).trans (le_max_left C 0)
  · simp [hx]

/-- **Weak Fréchet differentiability of conforming Lagrange elements** on `(Ω, mesh)`. -/
theorem hasWeakFDerivOn_lagrange (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    TauCeti.HasWeakFDerivOn volume ⟨Ω, hmesh.isOpen⟩ (q : Euc[d] → ℝ)
      (fun x ↦ innerSL ℝ (piecewiseGrad q x)) := by
  let Ωo : Opens Euc[d] := ⟨Ω, hmesh.isOpen⟩
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  rw [TauCeti.hasWeakFDerivOn_iff]; intro v; rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have hu_int : IntegrableOn (q : Euc[d] → ℝ) Ω volume :=
    (memLp_lagrange_value hmesh q).integrable one_le_two
  have hdu_int : IntegrableOn (fun x ↦ innerSL ℝ (piecewiseGrad q x) v) Ω volume :=
    (((memLp_piecewiseGrad hmesh q).const_inner v).integrable one_le_two).congr
      (.of_forall fun x ↦ by simp [innerSL_apply_apply, real_inner_comm])
  refine ⟨inferInstance, hu_int.locallyIntegrableOn, hdu_int.locallyIntegrableOn, fun φ ↦ ?_⟩
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← TauCeti.setIntegral_smul_eq_integral_smul]
  have hφ_c1 : ContDiff ℝ 1 (φ : _ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_int : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v • (q : _ → ℝ) x) Ω volume := by
    have hc : Continuous (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v) := by
      convert (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (hφ_c1.continuous_fderiv one_ne_zero) using 1
      ext x; exact (hφ_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    exact ((hc.continuousOn.smul q.property.1).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hφ_grad_int : IntegrableOn
      (fun x ↦ (φ : _ → ℝ) x • innerSL ℝ (piecewiseGrad q x) v) Ω volume :=
    ((TauCeti.memLp_testFunction (mu := volume) (Omega := Ωo) 2 φ).integrable_mul
      ((memLp_piecewiseGrad hmesh q).const_inner v)).congr
      (.of_forall fun x ↦ by simp [innerSL_apply_apply, real_inner_comm])
  have hcomb : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v • (q : _ → ℝ) x +
      (φ : _ → ℝ) x • innerSL ℝ (piecewiseGrad q x) v) Ω volume := hφ_int.add hφ_grad_int
  suffices hsum0 : ∫ x in Ω, (lineDeriv ℝ (φ : _ → ℝ) x v • (q : _ → ℝ) x +
      (φ : _ → ℝ) x • innerSL ℝ (piecewiseGrad q x) v) = 0 by
    rw [integral_add hφ_int hφ_grad_int] at hsum0; exact eq_neg_of_add_eq_zero_left hsum0
  rw [hmesh.setIntegral_eq_sum_closedInterior hcomb, ← Finset.sum_attach]
  have hcell : ∀ T : {S // S ∈ mesh},
      ∫ x in T.val.closedInterior, (lineDeriv ℝ (φ : _ → ℝ) x v • (q : _ → ℝ) x +
          (φ : _ → ℝ) x • innerSL ℝ (piecewiseGrad q x) v) =
        ∑ i : Fin (d + 1), ∫ x in simplexFace T.val i,
          ⟪((q : _ → ℝ) x * (φ : _ → ℝ) x) • v, simplexOutwardNormal T.val i⟫ ∂μHE[d - 1] := by
    intro ⟨T, hT⟩; let p : Euc[d] → ℝ := localPolyRep hT q
    have hp_c1 : ContDiff ℝ 1 p :=
      (analyticOnNhd_of_mem_polyFunSubmodule (localPolyRep hT q).property).contDiff.of_le (m :=
          1) le_top
    have hae : (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v • (q : _ → ℝ) x +
          (φ : _ → ℝ) x • innerSL ℝ (piecewiseGrad q x) v) =ᵐ[volume.restrict T.closedInterior]
        fun x ↦ fderiv ℝ (fun y ↦ p y * (φ : _ → ℝ) y) x v := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)]
      refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
      dsimp only
      rw [(((hp_c1.differentiable one_ne_zero x).hasFDerivAt.fun_mul
          (hφ_c1.differentiable one_ne_zero x).hasFDerivAt).fderiv), add_apply, smul_apply,
        smul_apply, (hφ_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv,
        eqOn_localPolyRep hT q (interior_subset hx), hmesh.piecewiseGrad_eq_of_mem_interior hT q hx,
        innerSL_apply_apply, inner_gradient_left]
      simp only [smul_eq_mul, p]; ring
    rw [integral_congr_ae hae, setIntegral_simplex_closedInterior_fderiv_apply T (hp_c1.mul hφ_c1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_simplexFace T i) fun x hx ↦ ?_
    rw [eqOn_localPolyRep hT q hx.1, real_inner_smul_left]; simp only [p]; ring
  simp_rw [hcell]
  have hF_cont : ContinuousOn (fun x ↦ ((q : _ → ℝ) x * (φ : _ → ℝ) x) • v) (closure Ω) :=
    (q.property.1.mul φ.contDiff.continuous.continuousOn).smul continuousOn_const
  rw [Finset.sum_attach mesh fun T ↦ ∑ i : Fin (d + 1), ∫ x in simplexFace T i,
      ⟪((q : _ → ℝ) x * (φ : _ → ℝ) x) • v, simplexOutwardNormal T i⟫ ∂μHE[d - 1],
    sum_mesh_facets_eq_boundary_add_interior Ω mesh (fun p ↦ ∫ x in simplexFace p.1 p.2,
      ⟪((q : _ → ℝ) x * (φ : _ → ℝ) x) • v, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1]),
    hmesh.sum_interiorMeshFacets_inner_normal_eq_zero hF_cont, add_zero]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) (g := 0) fun x hx ↦ ?_]; · simp
  have hx_not_Ω : x ∉ Ω := (hmesh.isOpen.frontier_eq ▸ (mem_boundaryMeshFacets_iff.mp hp).2 hx).2
  have hφ0 := image_eq_zero_of_notMem_tsupport (f := (φ : _ → ℝ))
    fun hs ↦ hx_not_Ω (φ.tsupport_subset hs)
  simp [hφ0]

/-- Canonical linear Sobolev embedding `lagrangeSimplexSubmodule Ω mesh k →ₗ[ℝ] W^{1,2}(Ω)`. -/
def lagrangeToW1p (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} :
    lagrangeSimplexSubmodule Ω mesh k →ₗ[ℝ] TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 where
  toFun q := TauCeti.W1p.mk ((memLp_lagrange_value hmesh q).toLp q)
    ((memLp_piecewiseGrad hmesh q).toLp (piecewiseGrad q)) <| by
      refine ((hasWeakFDerivOn_lagrange hmesh q).congr_ae
        (memLp_lagrange_value hmesh q).coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [(memLp_piecewiseGrad hmesh q).coeFn_toLp] with x hx; rw [hx]
  map_add' q₁ q₂ := TauCeti.W1p.ext
    (Lp.ext <| by
      filter_upwards [TauCeti.W1p.value_add_ae
          (TauCeti.W1p.mk ((memLp_lagrange_value hmesh q₁).toLp q₁)
            ((memLp_piecewiseGrad hmesh q₁).toLp (piecewiseGrad q₁)) _)
          (TauCeti.W1p.mk ((memLp_lagrange_value hmesh q₂).toLp q₂)
            ((memLp_piecewiseGrad hmesh q₂).toLp (piecewiseGrad q₂)) _),
        (memLp_lagrange_value hmesh (q₁ + q₂)).coeFn_toLp,
        (memLp_lagrange_value hmesh q₁).coeFn_toLp,
        (memLp_lagrange_value hmesh q₂).coeFn_toLp] with x hadd h12 h1 h2
      rw [TauCeti.W1p.value_mk, h12, hadd, Pi.add_apply, TauCeti.W1p.value_mk,
        TauCeti.W1p.value_mk, h1, h2]; rfl)
    (by
      rw [TauCeti.W1p.gradient_mk, ContinuousLinearMap.map_add,
        TauCeti.W1p.gradient_mk, TauCeti.W1p.gradient_mk,
        ← (memLp_piecewiseGrad hmesh q₁).toLp_add (memLp_piecewiseGrad hmesh q₂),
        MemLp.toLp_eq_toLp_iff]
      exact .of_forall (congrFun (piecewiseGrad.map_add q₁ q₂)))
  map_smul' c q := TauCeti.W1p.ext
    (Lp.ext <| by
      rw [RingHom.id_apply]
      filter_upwards [TauCeti.W1p.value_smul_ae c
          (TauCeti.W1p.mk ((memLp_lagrange_value hmesh q).toLp q)
            ((memLp_piecewiseGrad hmesh q).toLp (piecewiseGrad q)) _),
        (memLp_lagrange_value hmesh (c • q)).coeFn_toLp,
        (memLp_lagrange_value hmesh q).coeFn_toLp] with x hsmul hcq hq
      rw [TauCeti.W1p.value_mk, hcq, hsmul, Pi.smul_apply, TauCeti.W1p.value_mk, hq]; rfl)
    (by
      have hsm : TauCeti.W1p.gradient
          (c • TauCeti.W1p.mk ((memLp_lagrange_value hmesh q).toLp q)
            ((memLp_piecewiseGrad hmesh q).toLp (piecewiseGrad q)) (by
              refine ((hasWeakFDerivOn_lagrange hmesh q).congr_ae
                (memLp_lagrange_value hmesh q).coeFn_toLp.symm).congr_ae_deriv ?_
              filter_upwards [(memLp_piecewiseGrad hmesh q).coeFn_toLp] with x hx; rw [hx])) =
          c • (memLp_piecewiseGrad hmesh q).toLp (piecewiseGrad q) := by
        rw [map_smul, TauCeti.W1p.gradient_mk]
      rw [RingHom.id_apply, TauCeti.W1p.gradient_mk, hsm,
        ← (memLp_piecewiseGrad hmesh q).toLp_const_smul c, MemLp.toLp_eq_toLp_iff]
      exact .of_forall (congrFun (piecewiseGrad.map_smul c q)))

theorem lagrangeToW1p_def (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    TauCeti.W1p.value (lagrangeToW1p hmesh q) = (memLp_lagrange_value hmesh q).toLp q ∧
      TauCeti.W1p.gradient (lagrangeToW1p hmesh q) =
        (memLp_piecewiseGrad hmesh q).toLp (piecewiseGrad q) :=
  ⟨TauCeti.W1p.value_mk _ _ _, TauCeti.W1p.gradient_mk _ _ _⟩

theorem value_lagrangeToW1p_ae (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    (TauCeti.W1p.value (lagrangeToW1p hmesh q) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      (q : Euc[d] → ℝ) :=
  (lagrangeToW1p_def hmesh q).1 ▸ (memLp_lagrange_value hmesh q).coeFn_toLp

theorem gradient_lagrangeToW1p_ae (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    (TauCeti.W1p.gradient (lagrangeToW1p hmesh q) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
      piecewiseGrad q :=
  (lagrangeToW1p_def hmesh q).2 ▸ (memLp_piecewiseGrad hmesh q).coeFn_toLp

theorem norm_gradient_lagrangeToW1p_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : lagrangeSimplexSubmodule Ω mesh k) :
    ‖TauCeti.W1p.gradient (lagrangeToW1p hmesh q)‖ ^ 2 = ∫ x in Ω, ‖piecewiseGrad q x‖ ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine integral_congr_ae ?_; filter_upwards [gradient_lagrangeToW1p_ae hmesh q] with _ hx; rw [hx]

/-- **Zero-boundary `W^{1,2}_0(Ω)` embedding** for `lagrangeSimplexSubmodule`. -/
theorem lagrangeToW1p_mem_w1p0Submodule (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {q : lagrangeSimplexSubmodule Ω mesh k} (hq0 : ∀ x ∈ frontier Ω, q.val x = 0) :
    lagrangeToW1p hmesh q ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 :=
  TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure
      (by norm_num) hmesh.isBounded q.property.1 hq0
    (value_lagrangeToW1p_ae hmesh q)

/-- Canonical linear embedding `ConformingScalarFE hmesh k →ₗ[ℝ] W^{1,2}(Ω)`. -/
def scalarFEToW1p (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} :
    ConformingScalarFE hmesh k →ₗ[ℝ] TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 :=
  (lagrangeToW1p hmesh).comp ConformingFE.toSubmoduleLM

theorem value_scalarFEToW1p_ae (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : ConformingScalarFE hmesh k) :
    (TauCeti.W1p.value (scalarFEToW1p hmesh q) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      (q : Euc[d] → ℝ) :=
  value_lagrangeToW1p_ae hmesh (ConformingFE.toSubmoduleLM q)

theorem gradient_scalarFEToW1p_ae (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : ConformingScalarFE hmesh k) :
    (TauCeti.W1p.gradient (scalarFEToW1p hmesh q) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] q.grad :=
  gradient_lagrangeToW1p_ae hmesh (ConformingFE.toSubmoduleLM q)

theorem norm_value_scalarFEToW1p_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : ConformingScalarFE hmesh k) :
    ‖TauCeti.W1p.value (scalarFEToW1p hmesh q)‖ ^ 2 = ‖q‖ ^ 2 := by
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, ConformingFE.norm_sq_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [value_scalarFEToW1p_ae hmesh q] with _ hx; rw [hx, Real.norm_eq_abs, sq_abs]

theorem norm_gradient_scalarFEToW1p_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (q : ConformingScalarFE hmesh k) :
    ‖TauCeti.W1p.gradient (scalarFEToW1p hmesh q)‖ ^ 2 = ∫ x in Ω, ‖q.grad x‖ ^ 2 :=
  norm_gradient_lagrangeToW1p_sq hmesh (ConformingFE.toSubmoduleLM q)

theorem scalarFEToW1p_mem_w1p0Submodule (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {q : ConformingScalarFE hmesh k} (hq0 : ∀ x ∈ frontier Ω, q x = 0) :
    scalarFEToW1p hmesh q ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 :=
  lagrangeToW1p_mem_w1p0Submodule hmesh (q := ConformingFE.toSubmoduleLM q) hq0

/-- Canonical componentwise linear embedding `ConformingVecFE hmesh k →ₗ[ℝ] (Fin d → W^{1,2}(Ω))`.
-/
def vecFEToW1p (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} :
    ConformingVecFE hmesh k →ₗ[ℝ] (Fin d → TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :=
  LinearMap.pi fun c ↦
    (scalarFEToW1p hmesh).comp ((LinearMap.proj c).comp ConformingFE.coordEquiv.toLinearMap)

@[simp, grind =]
theorem vecFEToW1p_apply (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) (c : Fin d) :
    vecFEToW1p hmesh u c = scalarFEToW1p hmesh (u.coord c) := rfl

theorem w1pVecDiv_vecFEToW1p_ae (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) :
    (TauCeti.w1pVecDiv (vecFEToW1p hmesh u) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] u.div := by
  filter_upwards [TauCeti.w1pVecDiv_apply_ae (vecFEToW1p hmesh u),
    Filter.eventually_all.2 fun c ↦ gradient_scalarFEToW1p_ae hmesh (u.coord c)] with x hdiv hgrad
  rw [hdiv, ConformingFE.div_apply]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [vecFEToW1p_apply, hgrad c]; rfl

theorem norm_w1pVecDiv_vecFEToW1p_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) :
    ‖TauCeti.w1pVecDiv (vecFEToW1p hmesh u)‖ ^ 2 = ∫ x in Ω, (u.div x) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
  filter_upwards [w1pVecDiv_vecFEToW1p_ae hmesh u] with _ hx; rw [hx, Real.norm_eq_abs, sq_abs]

theorem w1pVecGradNorm_vecFEToW1p_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) :
    TauCeti.w1pVecGradNorm (vecFEToW1p hmesh u) ^ 2 =
      ∫ x in Ω, ∑ c : Fin d, ‖u.compGrad c x‖ ^ 2 := by
  have hint : ∀ c : Fin d, IntegrableOn (fun x ↦ ‖u.compGrad c x‖ ^ 2) Ω volume := fun c ↦
    (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c))).norm.integrable_sq
  rw [TauCeti.w1pVecGradNorm_sq]; simp_rw [vecFEToW1p_apply, norm_gradient_scalarFEToW1p_sq]
  exact (integral_finsetSum Finset.univ fun c _ ↦ hint c).symm

theorem vecFEToW1p_mem_w1p0Submodule (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {u : ConformingVecFE hmesh k} (hu0 : ∀ x ∈ frontier Ω, u x = 0) (c : Fin d) :
    vecFEToW1p hmesh u c ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 := by
  rw [vecFEToW1p_apply]; exact scalarFEToW1p_mem_w1p0Submodule hmesh fun x hx ↦ by
    rw [ConformingFE.coord_apply, hu0 x hx]; rfl

theorem vecFEToLpTop_ofLp_ae_eq_value_vecFEToW1p (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) : ∀ᵐ x ∂volume.restrict Ω, ∀ c : Fin d,
      (vecFEToLpTop hmesh u x).ofLp c = TauCeti.W1p.value (vecFEToW1p hmesh u c) x := by
  filter_upwards [coeFn_vecFEToLpTop_ae hmesh u,
    Filter.eventually_all.2 fun c ↦ value_scalarFEToW1p_ae hmesh (u.coord c)] with x hu hv c
  rw [hu, vecFEToW1p_apply, hv c, ConformingFE.coord_apply]

end SobolevEmbeddings

end FiniteElement

end

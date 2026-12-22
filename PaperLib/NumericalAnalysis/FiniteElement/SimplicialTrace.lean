module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Simplicial Polyhedral Presentation, Ciarlet Inradius, Facet Gauss–Green, and Discrete Trace Bounds

This module develops reusable finite element geometry and discrete polynomial trace inequalities on
nondegenerate $d$-simplices in `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`):

1. **Unit-normal polyhedral presentation**: `simplexAltitude`, `simplexOutwardNormal` (pairwise
   distinct unit normals), `simplexFacetThreshold`, `simplexFace`, and `openSimplexFace`,
   identified with `TauCeti.closedPolyhedron`, `TauCeti.openPolyhedron`, `TauCeti.polyhedronFacet`,
   and `TauCeti.openPolyhedronFacet`, with `(d - 1)`-dimensional Hausdorff ridge nullity.
2. **Simplicial facet Gauss–Green theorems**: divergence and directional derivative formulas over
   `interior T.closedInterior` and `T.closedInterior`, plus surface integral decomposition over
   `frontier T.closedInterior`.
3. **Exact Ciarlet inradius, incenter, and shape regularity**: `simplexInradius`, `simplexIncenter`,
   inscribed ball inclusion and maximality, `2 * ρ_T ≤ h_T`, and `IsShapeRegularSimplex T σ`.
4. **Discrete polynomial $L^2$ trace inequality**: `refSimplex d`, `simplexChart T`, exact radial
   trace identity, `refSimplexTraceConstSq d k > 0`, and shape-regular single-face and arbitrary
   measurable boundary-subset trace bounds governed by `discreteTraceConst d k σ`.
5. **Concrete witnesses and sharpness**: exact values on `refTriangle2D` and thin planar triangles
   `thinTriangle2D` (`ε → 0⁺`) proving shape regularity `σ` cannot be omitted.

## Main declarations

* `FiniteElement.simplexAltitude`, `FiniteElement.simplexOutwardNormal`,
  `FiniteElement.simplexFacetThreshold`, `FiniteElement.simplexFace`,
  `FiniteElement.openSimplexFace`, `FiniteElement.closedInterior_eq_closedPolyhedron`,
  `FiniteElement.interior_closedInterior_eq_openPolyhedron`,
  `FiniteElement.simplexFace_eq_polyhedronFacet`,
  `FiniteElement.openSimplexFace_eq_openPolyhedronFacet`,
  `FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace`.
* `FiniteElement.setIntegral_simplex_trace_fderiv`,
  `FiniteElement.setIntegral_simplex_closedInterior_trace_fderiv`,
  `FiniteElement.setIntegral_simplex_fderiv_apply`,
  `FiniteElement.setIntegral_simplex_closedInterior_fderiv_apply`,
  `FiniteElement.setIntegral_frontier_closedInterior_eq_sum`.
* `FiniteElement.simplexInradius`, `FiniteElement.simplexIncenter`,
  `FiniteElement.closedBall_simplexIncenter_subset_closedInterior`,
  `FiniteElement.le_simplexInradius_of_closedBall_subset`,
  `FiniteElement.two_mul_simplexInradius_le_diam`, `FiniteElement.diam_closedInterior_pos`,
  `FiniteElement.IsShapeRegularSimplex`.
* `FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq`, `FiniteElement.refSimplex`,
  `FiniteElement.simplexChart`, `FiniteElement.refSimplexTraceConstSq`,
  `FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq_le`,
  `FiniteElement.discreteTraceConst`, `FiniteElement.diam_mul_setIntegral_simplexFace_sq_le`,
  `FiniteElement.sqrt_diam_mul_sqrt_setIntegral_simplexFace_sq_le`,
  `FiniteElement.diam_mul_setIntegral_frontier_subset_sq_le`.
* `FiniteElement.thinTriangle2D`, `FiniteElement.simplexInradius_refTriangle2D`,
  `FiniteElement.isShapeRegularSimplex_refTriangle2D`, `FiniteElement.trace_ratio_thinTriangle2D`,
  `FiniteElement.not_exists_uniform_discreteTrace_fin_two`.

## References

* Douglas R. Q. Pacheco, *Consistent splitting SAV schemes for finite element approximations of
  incompressible flows*, arXiv:2503.20474 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Unit-Normal Polyhedral Presentation of a `d`-Simplex -/

section PolyhedralPresentation

variable {d : ℕ}

private lemma finrank_euclideanSpace_sub_one (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by
  rw [finrank_euclideanSpace_fin]

/-- For `d ≥ 1`, every barycentric coordinate of a `d`-simplex has nonzero Euclidean gradient. -/
theorem affineGrad_barycentricCoord_ne_zero [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    affineGrad (barycentricCoord T i) ≠ 0 := by
  let j : Fin (d + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ else 0
  have hij : i ≠ j := by
    by_cases hi0 : i = 0
    · subst hi0; simp [j, Fin.ext_iff]
    · simp [j, hi0]
  intro h0
  have hsub := inner_affineGrad_sub (barycentricCoord T i) (T.points j) (T.points i)
  simp only [h0, inner_zero_left, barycentricCoord_apply_vertex, ite_true, hij, ite_false,
    sub_zero] at hsub
  exact zero_ne_one hsub

/-- The `i`-th altitude `h_i(T) = ‖∇λ_i‖⁻¹` of a `d`-simplex `T` opposite vertex `i`. -/
noncomputable def simplexAltitude (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : ℝ := (‖affineGrad (barycentricCoord T i)‖)⁻¹

theorem simplexAltitude_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexAltitude T i = (‖affineGrad (barycentricCoord T i)‖)⁻¹ := rfl

/-- Every altitude of a `d`-simplex (`d ≥ 1`) is strictly positive. -/
theorem simplexAltitude_pos [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : 0 < simplexAltitude T i :=
  inv_pos.mpr (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i))

/-- Unit outward normal `ν_i = -h_i(T) • ∇λ_i` to the `i`-th facet opposite vertex `i`. -/
noncomputable def simplexOutwardNormal (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  -(simplexAltitude T i) • affineGrad (barycentricCoord T i)

theorem simplexOutwardNormal_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) :
    simplexOutwardNormal T i = -(simplexAltitude T i) • affineGrad (barycentricCoord T i) := rfl

/-- Every outward facet normal of a `d`-simplex (`d ≥ 1`) has unit Euclidean norm. -/
@[simp]
theorem norm_simplexOutwardNormal [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : ‖simplexOutwardNormal T i‖ = 1 := by
  have hne : ‖affineGrad (barycentricCoord T i)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  rw [simplexOutwardNormal_def, norm_smul, norm_neg, simplexAltitude_def,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]

/-- The gradients of all `d + 1` barycentric coordinates sum to zero. -/
theorem sum_affineGrad_barycentricCoord (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∑ i : Fin (d + 1), affineGrad (barycentricCoord T i) = 0 := by
  have hconst : ∑ i : Fin (d + 1), barycentricCoord T i =
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (1 : ℝ) := by
    ext x
    have hsum : (∑ i : Fin (d + 1), barycentricCoord T i) x =
        ∑ i : Fin (d + 1), barycentricCoord T i x := by
      classical
      induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum, sum_barycentricCoord, AffineMap.const_apply]
  rw [← affineGrad_sum, hconst, affineGrad_const]

/-- The `d + 1` unit outward facet normals of a `d`-simplex (`d ≥ 1`) are pairwise distinct. -/
theorem pairwise_ne_simplexOutwardNormal [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Pairwise fun i j ↦ simplexOutwardNormal T i ≠ simplexOutwardNormal T j := by
  intro i j hij heq
  have hin := congrArg (fun v ↦ ⟪v, T.points i - T.points j⟫) heq
  simp only [simplexOutwardNormal_def, real_inner_smul_left, inner_affineGrad_sub,
    barycentricCoord_apply_vertex, ite_true, hij, hij.symm, ite_false] at hin
  linarith [simplexAltitude_pos T i, simplexAltitude_pos T j]

/-- Half-space threshold `c_i(T) = ⟪v_i, ν_i⟫ + h_i(T)` of the `i`-th facet of `T`. -/
noncomputable def simplexFacetThreshold (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : ℝ := ⟪T.points i, simplexOutwardNormal T i⟫ + simplexAltitude T i

theorem simplexFacetThreshold_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) :
    simplexFacetThreshold T i = ⟪T.points i, simplexOutwardNormal T i⟫ + simplexAltitude T i := rfl

/-- Half-space formula `λ_i(x) = ‖∇λ_i‖ * (c_i(T) - ⟪x, ν_i⟫)`. -/
theorem barycentricCoord_apply_eq_norm_mul_sub [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    barycentricCoord T i x =
      ‖affineGrad (barycentricCoord T i)‖ *
        (simplexFacetThreshold T i - ⟪x, simplexOutwardNormal T i⟫) := by
  have hne : ‖affineGrad (barycentricCoord T i)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  have hdiff : simplexFacetThreshold T i - ⟪x, simplexOutwardNormal T i⟫ =
      simplexAltitude T i * barycentricCoord T i x := by
    rw [simplexFacetThreshold_def]
    have h1 : ⟪T.points i, simplexOutwardNormal T i⟫ + simplexAltitude T i -
        ⟪x, simplexOutwardNormal T i⟫ =
        simplexAltitude T i - ⟪x - T.points i, simplexOutwardNormal T i⟫ := by
      rw [inner_sub_left]; ring
    rw [h1, simplexOutwardNormal_def, real_inner_smul_right,
      real_inner_comm (affineGrad (barycentricCoord T i)) (x - T.points i), inner_affineGrad_sub]
    simp only [barycentricCoord_apply_vertex, ite_true]
    ring
  rw [hdiff, simplexAltitude_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private lemma barycentricCoord_eq_zero_iff_inner_eq [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    barycentricCoord T i x = 0 ↔ ⟪x, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i := by
  have hpos : 0 < ‖affineGrad (barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  rw [barycentricCoord_apply_eq_norm_mul_sub, mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero,
    eq_comm]

private lemma barycentricCoord_nonneg_iff_inner_le [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ barycentricCoord T i x ↔ ⟪x, simplexOutwardNormal T i⟫ ≤ simplexFacetThreshold T i := by
  have hpos : 0 < ‖affineGrad (barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  rw [barycentricCoord_apply_eq_norm_mul_sub, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

private lemma barycentricCoord_pos_iff_inner_lt [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < barycentricCoord T i x ↔ ⟪x, simplexOutwardNormal T i⟫ < simplexFacetThreshold T i := by
  have hpos : 0 < ‖affineGrad (barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  rw [barycentricCoord_apply_eq_norm_mul_sub, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- Every vertex `T.points j` with `j ≠ i` satisfies `⟪v_j, ν_i⟫ = c_i(T)`. -/
theorem inner_vertex_simplexOutwardNormal_of_ne [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {i j : Fin (d + 1)} (hij : j ≠ i) :
    ⟪T.points j, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i := by
  rw [← barycentricCoord_eq_zero_iff_inner_eq, barycentricCoord_apply_vertex]
  simp [hij.symm]

/-- Closed `(d - 1)`-face `F_i = T.closedInterior ∩ {λ_i = 0}` opposite vertex `i`. -/
noncomputable def simplexFace (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  T.closedInterior ∩ {x | barycentricCoord T i x = 0}

theorem simplexFace_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexFace T i = T.closedInterior ∩ {x | barycentricCoord T i x = 0} := rfl

@[simp, grind =]
theorem mem_simplexFace_iff {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    {i : Fin (d + 1)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ simplexFace T i ↔ x ∈ T.closedInterior ∧ barycentricCoord T i x = 0 := Iff.rfl

/-- Open `(d - 1)`-face `{x | λ_i(x) = 0 ∧ ∀ j ≠ i, 0 < λ_j(x)}` opposite vertex `i`. -/
noncomputable def openSimplexFace (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | barycentricCoord T i x = 0 ∧ ∀ j, j ≠ i → 0 < barycentricCoord T j x}

theorem openSimplexFace_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    openSimplexFace T i =
      {x | barycentricCoord T i x = 0 ∧ ∀ j, j ≠ i → 0 < barycentricCoord T j x} := rfl

@[simp, grind =]
theorem mem_openSimplexFace_iff {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    {i : Fin (d + 1)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openSimplexFace T i ↔
      barycentricCoord T i x = 0 ∧ ∀ j, j ≠ i → 0 < barycentricCoord T j x := Iff.rfl

/-- Characterization of `T.closedInterior` by nonnegativity of all barycentric coordinates. -/
theorem mem_closedInterior_iff_barycentricCoord_nonneg
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ T.closedInterior ↔ ∀ i : Fin (d + 1), 0 ≤ barycentricCoord T i x := by
  have hx : Finset.univ.affineCombination ℝ T.points (fun i ↦ barycentricCoord T i x) = x := by
    simpa only [barycentricCoord_def, simplexAffineBasis_def] using
      (simplexAffineBasis T).affineCombination_coord_eq_self x
  conv_lhs => rw [← hx, T.affineCombination_mem_closedInterior_iff (sum_barycentricCoord T x)]
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, ?_⟩⟩
  rw [← sum_barycentricCoord T x]
  exact Finset.single_le_sum (fun j _ ↦ h j) (Finset.mem_univ i)

/-- Identification of `T.closedInterior` with `TauCeti.closedPolyhedron`. -/
theorem closedInterior_eq_closedPolyhedron [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    T.closedInterior =
      TauCeti.closedPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T) := by
  ext x
  rw [mem_closedInterior_iff_barycentricCoord_nonneg, TauCeti.mem_closedPolyhedron_iff]
  exact forall_congr' fun i ↦ barycentricCoord_nonneg_iff_inner_le T i x

/-- Identification of `interior T.closedInterior` with `TauCeti.openPolyhedron`. -/
theorem interior_closedInterior_eq_openPolyhedron [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    interior T.closedInterior =
      TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T) := by
  have hν : ∀ i : Fin (d + 1), simplexOutwardNormal T i ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by rw [norm_simplexOutwardNormal]; exact one_ne_zero)
  rw [closedInterior_eq_closedPolyhedron, TauCeti.interior_closedPolyhedron hν]

/-- `interior T.closedInterior` is nonempty, witnessed by `simplexBarycenter T`. -/
theorem nonempty_interior_closedInterior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : (interior T.closedInterior).Nonempty := by
  refine ⟨simplexBarycenter T, ?_⟩
  rw [interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
  intro i; rw [← barycentricCoord_pos_iff_inner_lt, barycentricCoord_apply_simplexBarycenter]
  positivity

/-- The closure of `interior T.closedInterior` equals `T.closedInterior`. -/
theorem closure_interior_closedInterior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    closure (interior T.closedInterior) = T.closedInterior := by
  have hne : (TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)).Nonempty :=
    interior_closedInterior_eq_openPolyhedron T ▸ nonempty_interior_closedInterior T
  rw [interior_closedInterior_eq_openPolyhedron, closedInterior_eq_closedPolyhedron,
    TauCeti.closure_openPolyhedron_eq_closedPolyhedron hne]

/-- Identification of `simplexFace T i` with `TauCeti.polyhedronFacet`. -/
theorem simplexFace_eq_polyhedronFacet [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexFace T i =
      TauCeti.polyhedronFacet (simplexOutwardNormal T) (simplexFacetThreshold T) i := by
  have hne : (TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)).Nonempty :=
    interior_closedInterior_eq_openPolyhedron T ▸ nonempty_interior_closedInterior T
  rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne, ← closedInterior_eq_closedPolyhedron,
    simplexFace_def]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, TauCeti.mem_polyhedronHyperplane_iff,
    barycentricCoord_eq_zero_iff_inner_eq]

/-- Identification of `openSimplexFace T i` with `TauCeti.openPolyhedronFacet`. -/
theorem openSimplexFace_eq_openPolyhedronFacet [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    openSimplexFace T i =
      TauCeti.openPolyhedronFacet (simplexOutwardNormal T) (simplexFacetThreshold T) i := by
  have hne : (TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)).Nonempty :=
    interior_closedInterior_eq_openPolyhedron T ▸ nonempty_interior_closedInterior T
  rw [TauCeti.openPolyhedronFacet_eq_of_nonempty hne, openSimplexFace_def]
  ext x
  simp only [mem_ofPred_eq, barycentricCoord_eq_zero_iff_inner_eq,
    barycentricCoord_pos_iff_inner_lt]

/-- `T.closedInterior` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_closedInterior (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsClosed T.closedInterior := by
  have heq : T.closedInterior =
      ⋂ i : Fin (d + 1), {x : EuclideanSpace ℝ (Fin d) | 0 ≤ barycentricCoord T i x} := by
    ext x; simp only [mem_closedInterior_iff_barycentricCoord_nonneg, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (barycentricCoord T i).continuous_of_finiteDimensional

/-- `T.closedInterior` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_closedInterior (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsBounded T.closedInterior := by
  refine isBounded_iff_forall_norm_le.mpr ⟨∑ i : Fin (d + 1), ‖T.points i‖, fun x hx ↦ ?_⟩
  rcases hx with ⟨w, hw1, hw01, rfl⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw01 i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw01 i).2

/-- `T.closedInterior` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_closedInterior (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsCompact T.closedInterior := by
  rw [← (isClosed_closedInterior T).closure_eq]
  exact (isBounded_closedInterior T).isCompact_closure

/-- `interior T.closedInterior` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_interior_closedInterior (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsBounded (interior T.closedInterior) :=
  (isBounded_closedInterior T).subset interior_subset

/-- The topological frontier of `T.closedInterior` is the union of its `d + 1` faces. -/
theorem frontier_closedInterior_eq_iUnion_simplexFace [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    frontier T.closedInterior = ⋃ i : Fin (d + 1), simplexFace T i := by
  have hfr : frontier T.closedInterior =
      frontier (TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)) := by
    rw [(isClosed_closedInterior T).frontier_eq,
      (TauCeti.isOpen_openPolyhedron (simplexOutwardNormal T)
        (simplexFacetThreshold T)).frontier_eq,
      ← interior_closedInterior_eq_openPolyhedron, closure_interior_closedInterior]
  rw [hfr, TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet]
  exact iUnion_congr fun i ↦ (simplexFace_eq_polyhedronFacet T i).symm

/-- Each closed face `simplexFace T i` is closed. -/
theorem isClosed_simplexFace (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : IsClosed (simplexFace T i) :=
  (isClosed_closedInterior T).inter <|
    isClosed_eq (barycentricCoord T i).continuous_of_finiteDimensional continuous_const

/-- Each closed face `simplexFace T i` is compact. -/
theorem isCompact_simplexFace (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : IsCompact (simplexFace T i) :=
  (isCompact_closedInterior T).inter_right <|
    isClosed_eq (barycentricCoord T i).continuous_of_finiteDimensional continuous_const

/-- Each closed face `simplexFace T i` is Borel measurable. -/
theorem measurableSet_simplexFace (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : MeasurableSet (simplexFace T i) :=
  (isClosed_simplexFace T i).measurableSet

/-- Each closed face `simplexFace T i` (`d ≥ 1`) has finite `(d - 1)`-dimensional Hausdorff
measure. -/
theorem euclideanHausdorffMeasure_simplexFace_lt_top [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    μHE[d - 1] (simplexFace T i) < (∞ : ℝ≥0∞) := by
  rw [← finrank_euclideanSpace_sub_one d, simplexFace_eq_polyhedronFacet]
  exact TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top (norm_simplexOutwardNormal T)
    (simplexFacetThreshold T)
    (interior_closedInterior_eq_openPolyhedron T ▸ isBounded_interior_closedInterior T) i

/-- `simplexFace T i \ openSimplexFace T i` has zero `(d - 1)`-dimensional Hausdorff measure. -/
theorem euclideanHausdorffMeasure_simplexFace_diff_openSimplexFace_eq_zero [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    μHE[d - 1] (simplexFace T i \ openSimplexFace T i) = 0 := by
  rw [← finrank_euclideanSpace_sub_one d, simplexFace_eq_polyhedronFacet,
    openSimplexFace_eq_openPolyhedronFacet]
  exact TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero
    (norm_simplexOutwardNormal T) (pairwise_ne_simplexOutwardNormal T) (simplexFacetThreshold T) i

/-- Distinct faces `simplexFace T i` and `simplexFace T j` (`i ≠ j`) intersect in `μHE[d - 1]`-null
sets. -/
theorem euclideanHausdorffMeasure_simplexFace_inter_eq_zero [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {i j : Fin (d + 1)} (hij : i ≠ j) :
    μHE[d - 1] (simplexFace T i ∩ simplexFace T j) = 0 := by
  rw [← finrank_euclideanSpace_sub_one d, simplexFace_eq_polyhedronFacet,
    simplexFace_eq_polyhedronFacet]
  refine measure_mono_null (fun x ⟨hxi, hxj⟩ ↦ ?_)
    (TauCeti.euclideanHausdorffMeasure_polyhedronRidge_eq_zero (norm_simplexOutwardNormal T)
      (pairwise_ne_simplexOutwardNormal T) (simplexFacetThreshold T) hij)
  rw [TauCeti.mem_polyhedronFacet_iff] at hxi hxj
  exact TauCeti.mem_polyhedronRidge_iff.mpr ⟨hxi, hxj.2⟩

end PolyhedralPresentation

/-! ### 2. Simplicial Facet Gauss–Green Theorem -/

section SimplicialGaussGreen

variable {d : ℕ} [NeZero d]

/-- The boundary `frontier T.closedInterior` of a `d`-simplex (`d ≥ 1`) has `volume` zero. -/
theorem volume_frontier_closedInterior_eq_zero
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    volume (frontier T.closedInterior) = 0 := by
  rw [frontier_closedInterior_eq_iUnion_simplexFace]
  refine measure_iUnion_null fun i ↦ ?_
  let ν := simplexOutwardNormal T i; let c := simplexFacetThreshold T i
  have hsub : simplexFace T i ⊆ (fun x : EuclideanSpace ℝ (Fin d) ↦ x + (-(c • ν))) ⁻¹'
      ((ℝ ∙ ν)ᗮ : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ by
    have hxc : ⟪x, ν⟫ = c := (barycentricCoord_eq_zero_iff_inner_eq T i x).mp hx.2
    change x + (-(c • ν)) ∈ (ℝ ∙ ν)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_add_left, inner_neg_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_simplexOutwardNormal, hxc]
    ring
  have hproper : (ℝ ∙ ν)ᗮ ≠ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := fun htop ↦ by
    have hmem : ν ∈ (ℝ ∙ ν)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq,
      norm_simplexOutwardNormal] at hmem
    norm_num at hmem
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]
  exact Measure.addHaar_submodule volume (ℝ ∙ ν)ᗮ hproper

/-- `interior T.closedInterior` and `T.closedInterior` are `volume`-almost-everywhere equal. -/
theorem ae_eq_volume_interior_closedInterior (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (interior T.closedInterior : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] T.closedInterior := by
  rw [ae_eq_set]
  refine ⟨by simp [sdiff_eq_empty.mpr interior_subset], ?_⟩
  rw [← (isClosed_closedInterior T).frontier_eq]
  exact volume_frontier_closedInterior_eq_zero T

/-- **Simplicial facet Gauss–Green divergence theorem** over `interior T.closedInterior`. -/
theorem setIntegral_simplex_trace_fderiv (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in interior T.closedInterior,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∑ i : Fin (d + 1), ∫ x in simplexFace T i, ⟪Φ x, simplexOutwardNormal T i⟫ ∂μHE[d - 1] := by
  rw [interior_closedInterior_eq_openPolyhedron,
    TauCeti.setIntegral_openPolyhedron_trace_fderiv (norm_simplexOutwardNormal T)
      (pairwise_ne_simplexOutwardNormal T) (simplexFacetThreshold T)
      (interior_closedInterior_eq_openPolyhedron T ▸ isBounded_interior_closedInterior T) hΦ]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← simplexFace_eq_polyhedronFacet, finrank_euclideanSpace_sub_one]

/-- **Simplicial facet Gauss–Green divergence theorem** over `T.closedInterior`. -/
theorem setIntegral_simplex_closedInterior_trace_fderiv
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in T.closedInterior,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∑ i : Fin (d + 1), ∫ x in simplexFace T i, ⟪Φ x, simplexOutwardNormal T i⟫ ∂μHE[d - 1] := by
  rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T),
    setIntegral_simplex_trace_fderiv T hΦ]

/-- **Simplicial scalar directional Gauss–Green formula** over `interior T.closedInterior`. -/
theorem setIntegral_simplex_fderiv_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x in interior T.closedInterior, fderiv ℝ g x v =
      ∑ i : Fin (d + 1), ⟪v, simplexOutwardNormal T i⟫ *
        ∫ x in simplexFace T i, g x ∂μHE[d - 1] := by
  rw [interior_closedInterior_eq_openPolyhedron,
    TauCeti.setIntegral_openPolyhedron_fderiv_apply (norm_simplexOutwardNormal T)
      (pairwise_ne_simplexOutwardNormal T) (simplexFacetThreshold T)
      (interior_closedInterior_eq_openPolyhedron T ▸ isBounded_interior_closedInterior T) hg v]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← simplexFace_eq_polyhedronFacet, finrank_euclideanSpace_sub_one]

/-- **Simplicial scalar directional Gauss–Green formula** over `T.closedInterior`. -/
theorem setIntegral_simplex_closedInterior_fderiv_apply
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x in T.closedInterior, fderiv ℝ g x v =
      ∑ i : Fin (d + 1), ⟪v, simplexOutwardNormal T i⟫ *
        ∫ x in simplexFace T i, g x ∂μHE[d - 1] := by
  rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T),
    setIntegral_simplex_fderiv_apply T hg v]

/-- Decomposition of surface integrals over `frontier T.closedInterior` into facet integrals. -/
theorem setIntegral_frontier_closedInterior_eq_sum
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (frontier T.closedInterior) μHE[d - 1]) :
    ∫ x in frontier T.closedInterior, g x ∂μHE[d - 1] =
      ∑ i : Fin (d + 1), ∫ x in simplexFace T i, g x ∂μHE[d - 1] := by
  rw [frontier_closedInterior_eq_iUnion_simplexFace,
    integral_iUnion_ae (fun i ↦ (measurableSet_simplexFace T i).nullMeasurableSet)
      (fun _ _ hij ↦ euclideanHausdorffMeasure_simplexFace_inter_eq_zero T hij)
      (frontier_closedInterior_eq_iUnion_simplexFace T ▸ hg),
    tsum_fintype]

end SimplicialGaussGreen

/-! ### 3. Exact Ciarlet Inradius, Incenter, and Shape Regularity -/

section InradiusAndShapeRegularity

variable {d : ℕ}

/-- Exact Ciarlet inradius `ρ_T = (∑ i, ‖∇λ_i‖)⁻¹` of a `d`-simplex `T`. -/
noncomputable def simplexInradius (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  (∑ i : Fin (d + 1), ‖affineGrad (barycentricCoord T i)‖)⁻¹

theorem simplexInradius_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexInradius T = (∑ i : Fin (d + 1), ‖affineGrad (barycentricCoord T i)‖)⁻¹ := rfl

private lemma sum_norm_affineGrad_barycentricCoord_pos [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < ∑ i : Fin (d + 1), ‖affineGrad (barycentricCoord T i)‖ :=
  Finset.sum_pos
    (fun i _ ↦ norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)) ⟨0, Finset.mem_univ 0⟩

/-- For `d ≥ 1`, `simplexInradius T` is strictly positive. -/
theorem simplexInradius_pos [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < simplexInradius T := inv_pos.mpr (sum_norm_affineGrad_barycentricCoord_pos T)

/-- Every altitude bounds the inradius from above: `simplexInradius T ≤ simplexAltitude T i`. -/
theorem simplexInradius_le_simplexAltitude [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexInradius T ≤ simplexAltitude T i := by
  rw [simplexInradius_def, simplexAltitude_def]
  exact inv_anti₀ (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i))
    (Finset.single_le_sum (f := fun j ↦ ‖affineGrad (barycentricCoord T j)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))

/-- Exact incenter of a `d`-simplex `T`, with barycentric weights `ρ_T * ‖∇λ_i‖`. -/
noncomputable def simplexIncenter (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    EuclideanSpace ℝ (Fin d) :=
  Finset.univ.affineCombination ℝ T.points
    (fun i ↦ simplexInradius T * ‖affineGrad (barycentricCoord T i)‖)

theorem simplexIncenter_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexIncenter T = Finset.univ.affineCombination ℝ T.points
      (fun i ↦ simplexInradius T * ‖affineGrad (barycentricCoord T i)‖) := rfl

private lemma sum_simplexIncenter_weights [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∑ i : Fin (d + 1), simplexInradius T * ‖affineGrad (barycentricCoord T i)‖ = 1 := by
  rw [← Finset.mul_sum, simplexInradius_def,
    inv_mul_cancel₀ (sum_norm_affineGrad_barycentricCoord_pos T).ne']

/-- Barycentric coordinates of `simplexIncenter T`: `λ_i(x_in) = ρ_T * ‖∇λ_i‖`. -/
@[simp, grind =]
theorem barycentricCoord_apply_simplexIncenter [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    barycentricCoord T i (simplexIncenter T) =
      simplexInradius T * ‖affineGrad (barycentricCoord T i)‖ := by
  rw [barycentricCoord_def, simplexIncenter_def]
  exact (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ i)
    (sum_simplexIncenter_weights T)

/-- `simplexIncenter T` lies in `T.closedInterior`. -/
theorem simplexIncenter_mem_closedInterior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexIncenter T ∈ T.closedInterior := by
  rw [mem_closedInterior_iff_barycentricCoord_nonneg]; intro i
  rw [barycentricCoord_apply_simplexIncenter]
  exact mul_nonneg (simplexInradius_pos T).le (norm_nonneg _)

/-- The closed ball centered at `simplexIncenter T` of radius `simplexInradius T` lies in
`T.closedInterior`. -/
theorem closedBall_simplexIncenter_subset_closedInterior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Metric.closedBall (simplexIncenter T) (simplexInradius T) ⊆ T.closedInterior := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [mem_closedInterior_iff_barycentricCoord_nonneg]; intro i
  have hdiff := inner_affineGrad_sub (barycentricCoord T i) (simplexIncenter T) x
  have habs := abs_real_inner_le_norm (affineGrad (barycentricCoord T i)) (x - simplexIncenter T)
  have hcs : -‖affineGrad (barycentricCoord T i)‖ * ‖x - simplexIncenter T‖ ≤
      ⟪affineGrad (barycentricCoord T i), x - simplexIncenter T⟫ := by
    linarith [neg_abs_le ⟪affineGrad (barycentricCoord T i), x - simplexIncenter T⟫]
  have hle : ‖affineGrad (barycentricCoord T i)‖ * ‖x - simplexIncenter T‖ ≤
      simplexInradius T * ‖affineGrad (barycentricCoord T i)‖ := by
    rw [mul_comm (simplexInradius T)]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  rw [barycentricCoord_apply_simplexIncenter] at hdiff
  linarith

/-- **Maximality of `simplexInradius T`** among all closed balls contained in `T.closedInterior`. -/
theorem le_simplexInradius_of_closedBall_subset [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hsub : Metric.closedBall c r ⊆ T.closedInterior) :
    r ≤ simplexInradius T := by
  rcases le_or_gt r 0 with hr0 | hr_pos
  · exact hr0.trans (simplexInradius_pos T).le
  · have hterm : ∀ i : Fin (d + 1),
        r * ‖affineGrad (barycentricCoord T i)‖ ≤ barycentricCoord T i c := fun i ↦ by
      let y : EuclideanSpace ℝ (Fin d) := c + r • simplexOutwardNormal T i
      have hy_ball : y ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          norm_simplexOutwardNormal, mul_one, Real.norm_of_nonneg hr_pos.le]
      have hy_nn := (mem_closedInterior_iff_barycentricCoord_nonneg T y).mp (hsub hy_ball) i
      have hdiff := inner_affineGrad_sub (barycentricCoord T i) c y
      have hne : ‖affineGrad (barycentricCoord T i)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
      have hin : ⟪affineGrad (barycentricCoord T i), y - c⟫ =
          -(r * ‖affineGrad (barycentricCoord T i)‖) := by
        dsimp only [y]
        rw [add_sub_cancel_left, simplexOutwardNormal_def, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, simplexAltitude_def]
        field_simp [hne]
      linarith
    have hsum : r * ∑ i : Fin (d + 1), ‖affineGrad (barycentricCoord T i)‖ ≤ 1 := by
      rw [Finset.mul_sum, ← sum_barycentricCoord T c]
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    rw [simplexInradius_def, ← one_div, le_div_iff₀ (sum_norm_affineGrad_barycentricCoord_pos T)]
    exact hsum

/-- Twice the inradius never exceeds the Euclidean diameter of `T.closedInterior`. -/
theorem two_mul_simplexInradius_le_diam [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    2 * simplexInradius T ≤ Metric.diam T.closedInterior := by
  let c := simplexIncenter T; let r := simplexInradius T; let e := simplexOutwardNormal T 0
  have hr : 0 ≤ r := (simplexInradius_pos T).le
  have hp₁ : c - r • e ∈ T.closedInterior := closedBall_simplexIncenter_subset_closedInterior T <|
    by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        norm_simplexOutwardNormal, mul_one, Real.norm_of_nonneg hr]
  have hp₂ : c + r • e ∈ T.closedInterior := closedBall_simplexIncenter_subset_closedInterior T <|
    by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_simplexOutwardNormal, mul_one, Real.norm_of_nonneg hr]
  have hdist : dist (c - r • e) (c + r • e) = 2 * r := by
    rw [dist_eq_norm, show (c - r • e) - (c + r • e) = (-(2 * r)) • e by module, norm_smul,
      norm_simplexOutwardNormal, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hp₁ hp₂

/-- For `d ≥ 1`, `T.closedInterior` has strictly positive diameter. -/
theorem diam_closedInterior_pos [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : 0 < Metric.diam T.closedInterior := by
  linarith [simplexInradius_pos T, two_mul_simplexInradius_le_diam T]

/-- Ciarlet shape-regularity predicate `h_T ≤ σ * ρ_T` on a `d`-simplex `T`. -/
def IsShapeRegularSimplex (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (σ : ℝ) : Prop :=
  Metric.diam T.closedInterior ≤ σ * simplexInradius T

@[simp, grind =]
theorem isShapeRegularSimplex_iff {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ} :
    IsShapeRegularSimplex T σ ↔ Metric.diam T.closedInterior ≤ σ * simplexInradius T := Iff.rfl

/-- Every shape-regularity parameter on a `d`-simplex (`d ≥ 1`) satisfies `2 ≤ σ`. -/
theorem two_le_of_isShapeRegularSimplex [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) : 2 ≤ σ :=
  le_of_mul_le_mul_right ((two_mul_simplexInradius_le_diam T).trans hσ) (simplexInradius_pos T)

/-- Shape regularity bounds `Metric.diam T.closedInterior` by `σ * simplexAltitude T i`. -/
theorem diam_le_mul_simplexAltitude_of_isShapeRegularSimplex [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1)) :
    Metric.diam T.closedInterior ≤ σ * simplexAltitude T i := by
  have hσ0 : 0 ≤ σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  exact hσ.trans (mul_le_mul_of_nonneg_left (simplexInradius_le_simplexAltitude T i) hσ0)

end InradiusAndShapeRegularity

/-! ### 4. Reference Simplex, Vertex Chart, and Discrete Polynomial Trace Inequality -/

section DiscreteTraceInequality

variable {d : ℕ}

/-- Normal component of `x - T.points i` along `simplexFace T j`. -/
theorem inner_sub_vertex_simplexOutwardNormal_of_mem_simplexFace [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ simplexFace T j) :
    ⟪x - T.points i, simplexOutwardNormal T j⟫ = if i = j then simplexAltitude T i else 0 := by
  rw [inner_sub_left, (barycentricCoord_eq_zero_iff_inner_eq T j x).mp hx.2]
  split_ifs with hij
  · subst hij; rw [simplexFacetThreshold_def]; ring
  · rw [inner_vertex_simplexOutwardNormal_of_ne T hij, sub_self]

/-- **Exact simplicial radial trace identity** on `T.closedInterior`. -/
theorem simplexAltitude_mul_setIntegral_simplexFace_sq [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 1 p) :
    simplexAltitude T i * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] =
      ∫ x in T.closedInterior,
        ((d : ℝ) * (p x) ^ 2 + 2 * p x * fderiv ℝ p x (x - T.points i)) := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (p x * p x) • (x - T.points i)
  have hΦ : ContDiff ℝ 1 Φ := (hp.mul hp).smul (contDiff_id.sub contDiff_const)
  have hgg := setIntegral_simplex_closedInterior_trace_fderiv T hΦ
  have hlhs : ∀ x : EuclideanSpace ℝ (Fin d),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (d : ℝ) * (p x) ^ 2 + 2 * p x * fderiv ℝ p x (x - T.points i) := fun x ↦ by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hdp : HasFDerivAt p (fderiv ℝ p x) x := (hp.differentiable one_ne_zero x).hasFDerivAt
    have hdΦ : HasFDerivAt Φ
        ((p x * p x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          (p x • fderiv ℝ p x + p x • fderiv ℝ p x).smulRight (x - T.points i)) x :=
      (hdp.mul hdp).smul ((hasFDerivAt_id x).sub_const (T.points i))
    rw [hdΦ.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
    have htr1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (((p x * p x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).toLinearMap) =
        (d : ℝ) * (p x) ^ 2 := by
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((p x * p x) • LinearMap.id) = (d : ℝ) * (p x) ^ 2
      rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul, sq, mul_comm]
    set L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := p x • fderiv ℝ p x + p x • fderiv ℝ p x
    set v : EuclideanSpace ℝ (Fin d) := x - T.points i
    have hL : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) ((L.smulRight v).toLinearMap) = L v := by
      rw [LinearMap.trace_eq_sum_inner _ b]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
      conv_rhs => rw [← b.sum_repr' v, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [real_inner_comm v, map_smul, smul_eq_mul, mul_comm]
    rw [htr1, hL]
    simp only [L, add_apply, smul_apply, smul_eq_mul]; ring
  simp_rw [hlhs] at hgg
  rw [hgg]
  have hface : ∀ j : Fin (d + 1),
      ∫ x in simplexFace T j, ⟪Φ x, simplexOutwardNormal T j⟫ ∂μHE[d - 1] =
        if i = j then
          simplexAltitude T i * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1]
        else 0 := fun j ↦ by
    have hcongr : ∫ x in simplexFace T j, ⟪Φ x, simplexOutwardNormal T j⟫ ∂μHE[d - 1] =
        ∫ x in simplexFace T j,
          (if i = j then simplexAltitude T i * (p x) ^ 2 else 0) ∂μHE[d - 1] := by
      refine setIntegral_congr_fun (measurableSet_simplexFace T j) fun x hx ↦ ?_
      dsimp only [Φ]
      rw [real_inner_smul_left, inner_sub_vertex_simplexOutwardNormal_of_mem_simplexFace T i j hx,
        ← sq]
      split_ifs <;> ring
    rw [hcongr]
    split_ifs with hij
    · subst hij; exact integral_const_mul (simplexAltitude T i) _
    · simp
  simp_rw [hface]
  simp [Finset.sum_ite_eq]

/-- Interior-integral form of `simplexAltitude_mul_setIntegral_simplexFace_sq`. -/
theorem simplexAltitude_mul_setIntegral_simplexFace_sq_interior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 1 p) :
    simplexAltitude T i * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] =
      ∫ x in interior T.closedInterior,
        ((d : ℝ) * (p x) ^ 2 + 2 * p x * fderiv ℝ p x (x - T.points i)) := by
  rw [simplexAltitude_mul_setIntegral_simplexFace_sq T i hp,
    setIntegral_congr_set (ae_eq_volume_interior_closedInterior T)]

/-- Vertices of the standard reference `d`-simplex: `0` at `0` and `e_j` at `j.succ`. -/
noncomputable def refSimplexPoints (d : ℕ) : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases 0 (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ))

/-- Standard reference `d`-simplex `conv{0, e_0, ..., e_{d-1}}` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def refSimplex (d : ℕ) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d where
  points := refSimplexPoints d
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (refSimplexPoints d) 0]
    have heq : (fun i : {x : Fin (d + 1) // x ≠ 0} ↦
        refSimplexPoints d i -ᵥ refSimplexPoints d 0) ∘ finSuccAboveEquiv (0 : Fin (d + 1)) =
        fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ) := by
      ext j m; simp [refSimplexPoints, finSuccAboveEquiv_apply, vsub_eq_sub]
    rw [← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (d + 1))), heq,
      Fintype.linearIndependent_iff]
    intro c hc j
    simpa [WithLp.ofLp_sum, Pi.single_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp j) hc

@[simp] theorem refSimplex_points_zero (d : ℕ) : (refSimplex d).points 0 = 0 := rfl

theorem refSimplex_points_succ (d : ℕ) (j : Fin d) :
    (refSimplex d).points j.succ = EuclideanSpace.single j (1 : ℝ) := rfl

/-- At `d = 2`, `refSimplex 2` coincides with `refTriangle2D`. -/
@[simp]
theorem refSimplex_two_eq_refTriangle2D : refSimplex 2 = refTriangle2D := by
  refine Affine.Simplex.ext fun i ↦ ?_
  fin_cases i
  · ext m; fin_cases m <;> simp
  · dsimp only [Fin.mk_one]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, refSimplex_points_succ]
    ext m; fin_cases m <;> simp
  · dsimp only [Fin.reduceFinMk]
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, refSimplex_points_succ]
    ext m; fin_cases m <;> simp

/-- Invertible affine equivalence mapping the vertices of `refSimplex d` onto `T` in order. -/
noncomputable def simplexChart (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((refSimplex d).refAffineEquiv finrank_euclideanSpace_fin).symm.trans
    (T.refAffineEquiv finrank_euclideanSpace_fin)

theorem simplexChart_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexChart T = ((refSimplex d).refAffineEquiv finrank_euclideanSpace_fin).symm.trans
      (T.refAffineEquiv finrank_euclideanSpace_fin) := rfl

/-- `simplexChart T` maps each vertex `(refSimplex d).points i` to `T.points i`. -/
@[simp, grind =]
theorem simplexChart_apply_vertex (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : simplexChart T ((refSimplex d).points i) = T.points i := by
  rw [simplexChart_def, AffineEquiv.trans_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [← (refSimplex d).refAffineEquiv_zero finrank_euclideanSpace_fin,
      AffineEquiv.symm_apply_apply, T.refAffineEquiv_zero]
  · rw [← (refSimplex d).refAffineEquiv_single finrank_euclideanSpace_fin j,
      AffineEquiv.symm_apply_apply, T.refAffineEquiv_single]

/-- Pushing `refSimplex d` forward along `simplexChart T` yields `T`. -/
@[simp]
theorem map_refSimplex_simplexChart (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (refSimplex d).map (simplexChart T).toAffineMap (simplexChart T).injective = T :=
  Affine.Simplex.ext fun i ↦ simplexChart_apply_vertex T i

/-- `simplexChart T` maps `(refSimplex d).closedInterior` onto `T.closedInterior`. -/
theorem image_closedInterior_simplexChart (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexChart T '' (refSimplex d).closedInterior = T.closedInterior := by
  have h := (refSimplex d).closedInterior_map (f := (simplexChart T).toAffineMap)
    (simplexChart T).injective
  rw [map_refSimplex_simplexChart] at h; exact h.symm

/-- `simplexChart T` maps `interior (refSimplex d).closedInterior` onto `interior T.closedInterior`.
-/
theorem image_interior_closedInterior_simplexChart
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexChart T '' interior (refSimplex d).closedInterior = interior T.closedInterior := by
  let H := (simplexChart T).toContinuousAffineEquiv.toHomeomorph
  have hH : (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = simplexChart T := rfl
  rw [← hH, H.image_interior, hH, image_closedInterior_simplexChart]

/-- Composition with `simplexChart T` preserves `Module.polyFunSubmodule` in both directions. -/
theorem comp_simplexChart_mem_polyFunSubmodule {k : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    p ∘ simplexChart T ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k ↔
      p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  let e := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).equivFun.toAffineEquiv
  rw [Module.mem_polyFunSubmodule_iff_of_affineEquiv e,
    Module.mem_polyFunSubmodule_iff_of_affineEquiv ((simplexChart T).symm.trans e)]
  exact ⟨fun ⟨r, hr, hpr⟩ ↦ ⟨r, hr, fun x ↦ by simpa using hpr ((simplexChart T).symm x)⟩,
    fun ⟨r, hr, hpr⟩ ↦ ⟨r, hr, fun u ↦ by simpa using hpr (simplexChart T u)⟩⟩

/-- The Jacobian determinant of `simplexChart T` has strictly positive absolute value. -/
theorem abs_det_simplexChart_pos (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < |LinearMap.det (simplexChart T).linear.toLinearMap| :=
  abs_pos.mpr (LinearEquiv.isUnit_det' (simplexChart T).linear).ne_zero

/-- Change-of-variables formula for Lebesgue integrals over `T.closedInterior` along
`simplexChart T`. -/
theorem setIntegral_closedInterior_eq_det_simplexChart_mul
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in T.closedInterior, g x =
      |LinearMap.det (simplexChart T).linear.toLinearMap| *
        ∫ u in (refSimplex d).closedInterior, g (simplexChart T u) := by
  rw [← image_closedInterior_simplexChart T]
  let Ac : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (simplexChart T).toContinuousAffineEquiv.toContinuousAffineMap
  have hAc : (Ac : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = simplexChart T := rfl
  have hf' : ∀ u ∈ (refSimplex d).closedInterior,
      HasFDerivWithinAt (simplexChart T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        Ac.contLinear (refSimplex d).closedInterior u :=
    fun u _ ↦ by simpa [hAc] using Ac.hasFDerivWithinAt
  have hdet : Ac.contLinear.det = LinearMap.det (simplexChart T).linear.toLinearMap := rfl
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (isClosed_closedInterior (refSimplex d)).measurableSet hf' (simplexChart T).injective.injOn g]
  simp_rw [hdet, smul_eq_mul]; exact integral_const_mul _ _

/-- Existence of a positive constant bounding the radial polynomial trace integral on `refSimplex d`
by the bulk $L^2$ integral. -/
theorem exists_refSimplex_trace_bound (d k : ℕ) :
    ∃ C > 0, ∀ [NeZero d] (i : Fin (d + 1)) (q : EuclideanSpace ℝ (Fin d) → ℝ),
      q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
      ∫ u in (refSimplex d).closedInterior,
        ((d : ℝ) * (q u) ^ 2 + 2 * q u * fderiv ℝ q u (u - (refSimplex d).points i)) ≤
        C * ∫ u in (refSimplex d).closedInterior, (q u) ^ 2 := by
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun {inst} ↦ (inst.out rfl).elim⟩
  · have : NeZero d := ⟨hd⟩
    let KHat := (refSimplex d).closedInterior
    have hK_comp : IsCompact KHat := isCompact_closedInterior (refSimplex d)
    have hK_meas : MeasurableSet KHat := (isClosed_closedInterior (refSimplex d)).measurableSet
    have hK_int : (interior KHat).Nonempty := nonempty_interior_closedInterior (refSimplex d)
    have hK_fin : volume KHat ≠ ⊤ := hK_comp.measure_lt_top.ne
    obtain ⟨C_grad, hCg_nn, hC_grad⟩ := exists_fderiv_norm_le_supNormOn_polyFunSubmodule
      (E := EuclideanSpace ℝ (Fin d)) k hK_comp hK_int
    obtain ⟨C_L1, hCL1_nn, hC_L1⟩ := exists_supNormOn_le_integral_abs_polyFunSubmodule
      (E := EuclideanSpace ℝ (Fin d)) volume (2 * k) hK_meas hK_comp hK_int
    let D := Metric.diam KHat
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    let C : ℝ := (d : ℝ) + 1 + C_grad ^ 2 * D ^ 2 * C_L1 * volume.real KHat
    have hC_pos : 0 < C := by
      have : 0 ≤ C_grad ^ 2 * D ^ 2 * C_L1 * volume.real KHat := by positivity
      dsimp only [C]; linarith
    refine ⟨C, hC_pos, fun i q hq ↦ ?_⟩
    have hq_sq_mem : (fun u ↦ (q u) ^ 2) ∈
        Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (2 * k) := by
      let e := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).equivFun
      obtain ⟨r, hr, hqr⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hq
      refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr
        ⟨r * r, ?_, fun u ↦ by simp [sq, hqr u]⟩
      rw [MvPolynomial.mem_restrictTotalDegree] at hr ⊢
      exact (MvPolynomial.totalDegree_mul r r).trans (by omega)
    have hsup_sq : supNormOn KHat q ^ 2 ≤ C_L1 * ∫ w in KHat, (q w) ^ 2 := by
      set M : ℝ := C_L1 * ∫ w in KHat, (q w) ^ 2
      have hM_nn : 0 ≤ M := mul_nonneg hCL1_nn (integral_nonneg fun _ ↦ sq_nonneg _)
      have hbdd_q2 : BddAbove ((fun u ↦ |((fun z ↦ (q z) ^ 2) u)|) '' KHat) :=
        (hK_comp.image (continuous_abs.comp
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            hq_sq_mem).1.continuous)).bddAbove
      have hle_sqrt : supNormOn KHat q ≤ Real.sqrt M :=
        supNormOn_le_of_forall (hK_int.mono interior_subset) fun u hu ↦ by
          have hu2 : |q u| ^ 2 ≤ supNormOn KHat (fun z ↦ (q z) ^ 2) := by
            simpa [sq_abs] using abs_apply_le_supNormOn hbdd_q2 hu
          have heq_abs : (fun z ↦ |(q z) ^ 2|) = fun z ↦ (q z) ^ 2 :=
            funext fun _ ↦ abs_of_nonneg (sq_nonneg _)
          have hM_bound : supNormOn KHat (fun z ↦ (q z) ^ 2) ≤ M := by
            simpa [M, heq_abs] using hC_L1 (fun z ↦ (q z) ^ 2) hq_sq_mem
          exact (Real.le_sqrt (abs_nonneg _) hM_nn).mpr (hu2.trans hM_bound)
      exact (sq_le_sq' (by linarith [supNormOn_nonneg (K := KHat) q]) hle_sqrt).trans_eq
        (Real.sq_sqrt hM_nn)
    have hq_cont := differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq
    have hint_lhs : IntegrableOn
        (fun u ↦ (d : ℝ) * (q u) ^ 2 + 2 * q u * fderiv ℝ q u (u - (refSimplex d).points i))
        KHat volume :=
      ((continuous_const.mul (hq_cont.1.continuous.pow 2)).add
        ((continuous_const.mul hq_cont.1.continuous).mul
          (hq_cont.2.clm_apply (continuous_id.sub continuous_const)))
        ).continuousOn.integrableOn_compact hK_comp
    have hint_sq : IntegrableOn (fun u ↦ (q u) ^ 2) KHat volume :=
      (hq_cont.1.continuous.pow 2).continuousOn.integrableOn_compact hK_comp
    let K_const : ℝ := C_grad ^ 2 * D ^ 2 * C_L1 * ∫ w in KHat, (q w) ^ 2
    have hpt : ∀ u ∈ KHat,
        (d : ℝ) * (q u) ^ 2 + 2 * q u * fderiv ℝ q u (u - (refSimplex d).points i) ≤
          ((d : ℝ) + 1) * (q u) ^ 2 + K_const := fun u hu ↦ by
      have hdist : ‖u - (refSimplex d).points i‖ ≤ D := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem (isBounded_closedInterior (refSimplex d)) hu
          ((refSimplex d).point_mem_closedInterior i)
      have hfd : |fderiv ℝ q u (u - (refSimplex d).points i)| ≤
          C_grad * D * supNormOn KHat q := by
        calc |fderiv ℝ q u (u - (refSimplex d).points i)|
            = ‖fderiv ℝ q u (u - (refSimplex d).points i)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ q u‖ * ‖u - (refSimplex d).points i‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C_grad * supNormOn KHat q) * D := mul_le_mul (hC_grad q hq u hu) hdist
              (norm_nonneg _) (mul_nonneg hCg_nn (supNormOn_nonneg _))
          _ = C_grad * D * supNormOn KHat q := by ring
      have hsq_fd : (fderiv ℝ q u (u - (refSimplex d).points i)) ^ 2 ≤ K_const := by
        calc (fderiv ℝ q u (u - (refSimplex d).points i)) ^ 2
            = |fderiv ℝ q u (u - (refSimplex d).points i)| ^ 2 := (sq_abs _).symm
          _ ≤ (C_grad * D * supNormOn KHat q) ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (fderiv ℝ q u (u - (refSimplex d).points i))]) hfd
          _ = C_grad ^ 2 * D ^ 2 * supNormOn KHat q ^ 2 := by ring
          _ ≤ C_grad ^ 2 * D ^ 2 * (C_L1 * ∫ w in KHat, (q w) ^ 2) :=
              mul_le_mul_of_nonneg_left hsup_sq (by positivity)
          _ = K_const := by ring
      nlinarith [sq_nonneg (q u - fderiv ℝ q u (u - (refSimplex d).points i))]
    have hint_rhs : IntegrableOn (fun u ↦ ((d : ℝ) + 1) * (q u) ^ 2 + K_const) KHat volume :=
      (hint_sq.const_mul ((d : ℝ) + 1)).add (integrableOn_const hK_fin)
    calc ∫ u in KHat, ((d : ℝ) * (q u) ^ 2 + 2 * q u * fderiv ℝ q u (u - (refSimplex d).points i))
        ≤ ∫ u in KHat, (((d : ℝ) + 1) * (q u) ^ 2 + K_const) :=
          setIntegral_mono_on hint_lhs hint_rhs hK_meas hpt
      _ = ((d : ℝ) + 1) * (∫ u in KHat, (q u) ^ 2) + volume.real KHat * K_const := by
          rw [integral_add (hint_sq.const_mul _) (integrableOn_const hK_fin),
            integral_const_mul, setIntegral_const, smul_eq_mul]
      _ = C * ∫ u in KHat, (q u) ^ 2 := by dsimp only [C, K_const]; ring

/-- Positive reference-simplex trace constant `C_hat(d, k) > 0` for degree-`≤ k` polynomials. -/
noncomputable def refSimplexTraceConstSq (d k : ℕ) : ℝ :=
  (exists_refSimplex_trace_bound d k).choose

theorem refSimplexTraceConstSq_def (d k : ℕ) :
    refSimplexTraceConstSq d k = (exists_refSimplex_trace_bound d k).choose := rfl

/-- `refSimplexTraceConstSq d k` is strictly positive for all `d, k : ℕ`. -/
theorem refSimplexTraceConstSq_pos (d k : ℕ) : 0 < refSimplexTraceConstSq d k :=
  (exists_refSimplex_trace_bound d k).choose_spec.1

/-- **Affine-invariant face-altitude polynomial trace inequality** over `T.closedInterior`. -/
theorem simplexAltitude_mul_setIntegral_simplexFace_sq_le [NeZero d] {k : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    simplexAltitude T i * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] ≤
      refSimplexTraceConstSq d k * ∫ x in T.closedInterior, (p x) ^ 2 := by
  have hp_c1 : ContDiff ℝ 1 p := (analyticOnNhd_of_mem_polyFunSubmodule hp).contDiff.of_le le_top
  rw [simplexAltitude_mul_setIntegral_simplexFace_sq T i hp_c1,
    setIntegral_closedInterior_eq_det_simplexChart_mul T,
    setIntegral_closedInterior_eq_det_simplexChart_mul T]
  let A := simplexChart T; let q : EuclideanSpace ℝ (Fin d) → ℝ := p ∘ A
  have hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
    (comp_simplexChart_mem_polyFunSubmodule T).mpr hp
  have hchain : ∀ u : EuclideanSpace ℝ (Fin d),
      fderiv ℝ p (A u) (A u - T.points i) = fderiv ℝ q u (u - (refSimplex d).points i) := fun u ↦ by
    let Ac := A.toContinuousAffineEquiv.toContinuousAffineMap
    have hp_diff := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1 (A u)
    have hfd_q : fderiv ℝ q u = (fderiv ℝ p (A u)).comp Ac.contLinear :=
      (hp_diff.hasFDerivAt.comp u Ac.hasFDerivAt).fderiv
    have hvec : Ac.contLinear (u - (refSimplex d).points i) = A u - T.points i := by
      change A.linear (u - (refSimplex d).points i) = A u - T.points i
      have hv := A.map_vadd ((refSimplex d).points i) (u - (refSimplex d).points i)
      simp only [vadd_eq_add, sub_add_cancel, A, simplexChart_apply_vertex] at hv
      rw [hv, add_sub_cancel_right]
    rw [hfd_q, ContinuousLinearMap.comp_apply, hvec]
  have heq_int : (fun u ↦ (d : ℝ) * (p (A u)) ^ 2 +
        2 * p (A u) * fderiv ℝ p (A u) (A u - T.points i)) =
      fun u ↦ (d : ℝ) * (q u) ^ 2 + 2 * q u * fderiv ℝ q u (u - (refSimplex d).points i) := by
    ext u; rw [hchain u]; rfl
  change |LinearMap.det A.linear.toLinearMap| *
      (∫ u in (refSimplex d).closedInterior,
        ((d : ℝ) * (p (A u)) ^ 2 + 2 * p (A u) * fderiv ℝ p (A u) (A u - T.points i))) ≤
    refSimplexTraceConstSq d k *
      (|LinearMap.det A.linear.toLinearMap| *
        ∫ u in (refSimplex d).closedInterior, (q u) ^ 2)
  rw [heq_int, ← mul_assoc, mul_comm (refSimplexTraceConstSq d k), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((exists_refSimplex_trace_bound d k).choose_spec.2 i q hq) (abs_nonneg _)

/-- Interior-integral form of `simplexAltitude_mul_setIntegral_simplexFace_sq_le`. -/
theorem simplexAltitude_mul_setIntegral_simplexFace_sq_le_interior [NeZero d] {k : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    simplexAltitude T i * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] ≤
      refSimplexTraceConstSq d k * ∫ x in interior T.closedInterior, (p x) ^ 2 := by
  rw [setIntegral_congr_set (ae_eq_volume_interior_closedInterior T)]
  exact simplexAltitude_mul_setIntegral_simplexFace_sq_le T i hp

/-- Shape-regular discrete polynomial trace constant
`C_tr(d, k, σ) = √((d + 1) * max σ 1 * refSimplexTraceConstSq d k)`. -/
noncomputable def discreteTraceConst (d k : ℕ) (σ : ℝ) : ℝ :=
  Real.sqrt (((d : ℝ) + 1) * max σ 1 * refSimplexTraceConstSq d k)

theorem discreteTraceConst_def (d k : ℕ) (σ : ℝ) :
    discreteTraceConst d k σ =
      Real.sqrt (((d : ℝ) + 1) * max σ 1 * refSimplexTraceConstSq d k) := rfl

/-- `discreteTraceConst d k σ` is strictly positive for all `d, k : ℕ` and `σ : ℝ`. -/
theorem discreteTraceConst_pos (d k : ℕ) (σ : ℝ) : 0 < discreteTraceConst d k σ := by
  rw [discreteTraceConst_def]
  have hmax : 0 < max σ 1 := lt_of_lt_of_le zero_lt_one (le_max_right σ 1)
  have href : 0 < refSimplexTraceConstSq d k := refSimplexTraceConstSq_pos d k
  exact Real.sqrt_pos.mpr (by positivity)

/-- Exact square of `discreteTraceConst d k σ`. -/
theorem discreteTraceConst_sq (d k : ℕ) (σ : ℝ) :
    discreteTraceConst d k σ ^ 2 = ((d : ℝ) + 1) * max σ 1 * refSimplexTraceConstSq d k := by
  rw [discreteTraceConst_def]
  have hmax : 0 ≤ max σ 1 := zero_le_one.trans (le_max_right σ 1)
  have href : 0 ≤ refSimplexTraceConstSq d k := (refSimplexTraceConstSq_pos d k).le
  exact Real.sq_sqrt (by positivity)

/-- **Tight single-face shape-regular discrete trace inequality** under
`IsShapeRegularSimplex T σ`. -/
theorem diam_mul_setIntegral_simplexFace_sq_le_mul_sigma [NeZero d] {k : ℕ}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    Metric.diam T.closedInterior * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] ≤
      σ * refSimplexTraceConstSq d k * ∫ x in T.closedInterior, (p x) ^ 2 := by
  have hσ0 : 0 ≤ σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  calc Metric.diam T.closedInterior * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1]
      ≤ (σ * simplexAltitude T i) * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] :=
        mul_le_mul_of_nonneg_right (diam_le_mul_simplexAltitude_of_isShapeRegularSimplex hσ i)
          (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = σ * (simplexAltitude T i * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1]) := by ring
    _ ≤ σ * (refSimplexTraceConstSq d k * ∫ x in T.closedInterior, (p x) ^ 2) :=
        mul_le_mul_of_nonneg_left (simplexAltitude_mul_setIntegral_simplexFace_sq_le T i hp) hσ0
    _ = σ * refSimplexTraceConstSq d k * ∫ x in T.closedInterior, (p x) ^ 2 := by ring

/-- **Single-face squared discrete trace inequality** governed by `discreteTraceConst d k σ`. -/
theorem diam_mul_setIntegral_simplexFace_sq_le [NeZero d] {k : ℕ}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    Metric.diam T.closedInterior * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] ≤
      discreteTraceConst d k σ ^ 2 * ∫ x in T.closedInterior, (p x) ^ 2 := by
  have hmax : σ ≤ max σ 1 := le_max_left σ 1
  have hmax0 : 0 ≤ max σ 1 := zero_le_one.trans (le_max_right σ 1)
  have href0 : 0 ≤ refSimplexTraceConstSq d k := (refSimplexTraceConstSq_pos d k).le
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  rw [discreteTraceConst_sq]
  have hcoeff : σ * refSimplexTraceConstSq d k ≤
      ((d : ℝ) + 1) * max σ 1 * refSimplexTraceConstSq d k :=
    (mul_le_mul_of_nonneg_right hmax href0).trans <| by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd1 hmax0) href0
  exact (diam_mul_setIntegral_simplexFace_sq_le_mul_sigma hσ i hp).trans
    (mul_le_mul_of_nonneg_right hcoeff (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **Single-face $L^2$ discrete trace inequality** in square-root norm form. -/
theorem sqrt_diam_mul_sqrt_setIntegral_simplexFace_sq_le [NeZero d] {k : ℕ}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    Real.sqrt (Metric.diam T.closedInterior) *
        Real.sqrt (∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1]) ≤
      discreteTraceConst d k σ * Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2) := by
  refine le_of_sq_le_sq ?_
    (mul_nonneg (discreteTraceConst_pos d k σ).le (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt Metric.diam_nonneg,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact diam_mul_setIntegral_simplexFace_sq_le hσ i hp

/-- **Arbitrary boundary-subset discrete polynomial trace inequality** for any subset
`S ⊆ frontier T.closedInterior` under `IsShapeRegularSimplex T σ`. -/
theorem diam_mul_setIntegral_frontier_subset_sq_le [NeZero d] {k : ℕ}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_sub : S ⊆ frontier T.closedInterior) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    Metric.diam T.closedInterior * ∫ x in S, (p x) ^ 2 ∂μHE[d - 1] ≤
      discreteTraceConst d k σ ^ 2 * ∫ x in T.closedInterior, (p x) ^ 2 := by
  have hp_cont : Continuous (fun x ↦ (p x) ^ 2) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous.pow 2
  have hfr_fin : μHE[d - 1] (frontier T.closedInterior) < (∞ : ℝ≥0∞) := by
    rw [frontier_closedInterior_eq_iUnion_simplexFace]
    exact lt_of_le_of_lt (measure_iUnion_fintype_le _ _)
      (ENNReal.sum_lt_top.mpr fun i _ ↦ euclideanHausdorffMeasure_simplexFace_lt_top T i)
  have hint_fr : IntegrableOn (fun x ↦ (p x) ^ 2) (frontier T.closedInterior) μHE[d - 1] := by
    have hcpt_fr : IsCompact (frontier T.closedInterior) :=
      (isCompact_closedInterior T).of_isClosed_subset isClosed_frontier
        ((isClosed_closedInterior T).frontier_eq ▸ sdiff_subset)
    obtain ⟨M, hM⟩ := hcpt_fr.exists_bound_of_continuousOn hp_cont.continuousOn
    exact Measure.integrableOn_of_bounded hfr_fin.ne hp_cont.aestronglyMeasurable
      ((ae_restrict_iff' isClosed_frontier.measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ hM x hx))
  have hmono : ∫ x in S, (p x) ^ 2 ∂μHE[d - 1] ≤
      ∫ x in frontier T.closedInterior, (p x) ^ 2 ∂μHE[d - 1] :=
    setIntegral_mono_set hint_fr (Eventually.of_forall fun _ ↦ sq_nonneg _) hS_sub.eventuallySubset
  have hmax : σ ≤ max σ 1 := le_max_left σ 1
  have href0 : 0 ≤ refSimplexTraceConstSq d k := (refSimplexTraceConstSq_pos d k).le
  have hbulk_nn : 0 ≤ ∫ x in T.closedInterior, (p x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [discreteTraceConst_sq]
  calc Metric.diam T.closedInterior * ∫ x in S, (p x) ^ 2 ∂μHE[d - 1]
      ≤ Metric.diam T.closedInterior * ∫ x in frontier T.closedInterior, (p x) ^ 2 ∂μHE[d - 1] :=
        mul_le_mul_of_nonneg_left hmono Metric.diam_nonneg
    _ = ∑ i : Fin (d + 1),
          Metric.diam T.closedInterior * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] := by
        rw [setIntegral_frontier_closedInterior_eq_sum T hint_fr, Finset.mul_sum]
    _ ≤ ∑ _i : Fin (d + 1),
          max σ 1 * refSimplexTraceConstSq d k * ∫ x in T.closedInterior, (p x) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (diam_mul_setIntegral_simplexFace_sq_le_mul_sigma hσ i hp).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax href0) hbulk_nn)
    _ = ((d : ℝ) + 1) * max σ 1 * refSimplexTraceConstSq d k *
          ∫ x in T.closedInterior, (p x) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring

/-- Square-root $L^2$ norm form of `diam_mul_setIntegral_frontier_subset_sq_le`. -/
theorem sqrt_diam_mul_sqrt_setIntegral_frontier_subset_sq_le [NeZero d] {k : ℕ}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_sub : S ⊆ frontier T.closedInterior) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    Real.sqrt (Metric.diam T.closedInterior) *
        Real.sqrt (∫ x in S, (p x) ^ 2 ∂μHE[d - 1]) ≤
      discreteTraceConst d k σ * Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2) := by
  refine le_of_sq_le_sq ?_
    (mul_nonneg (discreteTraceConst_pos d k σ).le (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt Metric.diam_nonneg,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact diam_mul_setIntegral_frontier_subset_sq_le hσ hS_sub hp

end DiscreteTraceInequality

/-! ### 5. Concrete Reference Triangle Witnesses and Shape-Regularity Sharpness -/

section Witnesses

/-- Vertices `(0, 0)`, `(1, 0)`, `(0, ε)` of the planar right triangle of height `ε`. -/
def thinTriangle2DPoints (ε : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, ε]]

/-- Planar right triangle `conv{(0, 0), (1, 0), (0, ε)}` (`ε > 0`) as an `Affine.Simplex`. -/
noncomputable def thinTriangle2D {ε : ℝ} (hε : 0 < ε) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 where
  points := thinTriangle2DPoints ε
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (thinTriangle2DPoints ε) 0,
      Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at h0 h1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_sub,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, smul_eq_mul, vsub_eq_sub,
      thinTriangle2DPoints, i1, i2, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, mul_one, mul_zero, zero_add] at h0 h1
    rcases i with ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · simpa using h0
    · dsimp only [Fin.reduceFinMk] at h1 ⊢
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1
      exact (mul_eq_zero.mp h1).resolve_right hε.ne'

@[simp] theorem thinTriangle2D_points_zero {ε : ℝ} (hε : 0 < ε) :
    (thinTriangle2D hε).points 0 = WithLp.toLp 2 ![(0 : ℝ), 0] := rfl

@[simp] theorem thinTriangle2D_points_one {ε : ℝ} (hε : 0 < ε) :
    (thinTriangle2D hε).points 1 = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl

@[simp] theorem thinTriangle2D_points_two {ε : ℝ} (hε : 0 < ε) :
    (thinTriangle2D hε).points 2 = WithLp.toLp 2 ![(0 : ℝ), ε] := rfl

/-- At `ε = 1`, `thinTriangle2D zero_lt_one` coincides with `refTriangle2D`. -/
@[simp]
theorem thinTriangle2D_one_eq_refTriangle2D : thinTriangle2D zero_lt_one = refTriangle2D := by
  refine Affine.Simplex.ext fun i ↦ ?_; ext c; fin_cases i <;> fin_cases c <;> simp

private lemma affineMap_ext_vertices {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    (h : ∀ j : Fin (d + 1), f (T.points j) = g (T.points j)) : f = g := by
  ext y
  have hy := (simplexAffineBasis T).affineCombination_coord_eq_self y
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one y
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i y) hw f
  have hg := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i y) hw g
  rw [hy] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [comp_apply, simplexAffineBasis_apply, h j]

/-- Explicit barycentric coordinates on `thinTriangle2D hε`. -/
theorem barycentricCoord_thinTriangle2D {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    barycentricCoord (thinTriangle2D hε) 0 x = 1 - x.ofLp 0 - ε⁻¹ * x.ofLp 1 ∧
    barycentricCoord (thinTriangle2D hε) 1 x = x.ofLp 0 ∧
    barycentricCoord (thinTriangle2D hε) 2 x = ε⁻¹ * x.ofLp 1 := by
  have h1 : barycentricCoord (thinTriangle2D hε) 1 =
      (EuclideanSpace.projₗ (0 : Fin 2)).toAffineMap :=
    affineMap_ext_vertices (thinTriangle2D hε) fun j ↦ by
      rw [barycentricCoord_apply_vertex]; fin_cases j <;> simp
  have h2 : barycentricCoord (thinTriangle2D hε) 2 =
      (ε⁻¹ • EuclideanSpace.projₗ (1 : Fin 2)).toAffineMap :=
    affineMap_ext_vertices (thinTriangle2D hε) fun j ↦ by
      rw [barycentricCoord_apply_vertex]; fin_cases j <;> simp [inv_mul_cancel₀ hε.ne']
  have hx1 : barycentricCoord (thinTriangle2D hε) 1 x = x.ofLp 0 := by rw [h1]; rfl
  have hx2 : barycentricCoord (thinTriangle2D hε) 2 x = ε⁻¹ * x.ofLp 1 := by
    rw [h2]; simp [smul_eq_mul]
  have hsum := sum_barycentricCoord (thinTriangle2D hε) x
  rw [Fin.sum_univ_three, hx1, hx2] at hsum
  exact ⟨by linarith, hx1, hx2⟩

private lemma affineGrad_barycentricCoord_thinTriangle2D {ε : ℝ} (hε : 0 < ε) :
    affineGrad (barycentricCoord (thinTriangle2D hε) 0) = WithLp.toLp 2 ![-1, -ε⁻¹] ∧
    affineGrad (barycentricCoord (thinTriangle2D hε) 1) = WithLp.toLp 2 ![1, 0] ∧
    affineGrad (barycentricCoord (thinTriangle2D hε) 2) = WithLp.toLp 2 ![0, ε⁻¹] := by
  have hdiff : ∀ (i : Fin 3) (c : Fin 2),
      (affineGrad (barycentricCoord (thinTriangle2D hε) i)).ofLp c =
        barycentricCoord (thinTriangle2D hε) i (EuclideanSpace.single c (1 : ℝ)) -
          barycentricCoord (thinTriangle2D hε) i 0 := fun i c ↦ by
    have h := inner_affineGrad_sub (barycentricCoord (thinTriangle2D hε) i) 0
      (EuclideanSpace.single c (1 : ℝ))
    rw [sub_zero, EuclideanSpace.inner_single_right] at h
    simpa only [one_mul, RCLike.conj_to_real] using h
  refine ⟨?_, ?_, ?_⟩
  · ext c; rw [hdiff 0 c, (barycentricCoord_thinTriangle2D hε _).1,
      (barycentricCoord_thinTriangle2D hε _).1]; fin_cases c <;> simp
  · ext c; rw [hdiff 1 c, (barycentricCoord_thinTriangle2D hε _).2.1,
      (barycentricCoord_thinTriangle2D hε _).2.1]; fin_cases c <;> simp
  · ext c; rw [hdiff 2 c, (barycentricCoord_thinTriangle2D hε _).2.2,
      (barycentricCoord_thinTriangle2D hε _).2.2]; fin_cases c <;> simp

/-- The bottom-edge altitude `simplexAltitude (thinTriangle2D hε) 2` equals `ε`. -/
theorem simplexAltitude_thinTriangle2D_two {ε : ℝ} (hε : 0 < ε) :
    simplexAltitude (thinTriangle2D hε) 2 = ε := by
  rw [simplexAltitude_def, (affineGrad_barycentricCoord_thinTriangle2D hε).2.2,
    EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [Real.sqrt_sq (inv_nonneg.mpr hε.le), inv_inv]

/-- Exact Euclidean diameter `√(1 + ε^2)` of `(thinTriangle2D hε).closedInterior`. -/
theorem diam_closedInterior_thinTriangle2D {ε : ℝ} (hε : 0 < ε) :
    Metric.diam (thinTriangle2D hε).closedInterior = Real.sqrt (1 + ε ^ 2) := by
  have hcoord : ∀ z ∈ (thinTriangle2D hε).closedInterior,
      0 ≤ z.ofLp 0 ∧ z.ofLp 0 ≤ 1 ∧ 0 ≤ z.ofLp 1 ∧ z.ofLp 1 ≤ ε := fun z hz ↦ by
    have hzb := (mem_closedInterior_iff_barycentricCoord_nonneg (thinTriangle2D hε) z).mp hz
    have hz0 := hzb 0; have hz1 := hzb 1; have hz2 := hzb 2
    rw [(barycentricCoord_thinTriangle2D hε z).1] at hz0
    rw [(barycentricCoord_thinTriangle2D hε z).2.1] at hz1
    rw [(barycentricCoord_thinTriangle2D hε z).2.2] at hz2
    have hz1_nn : 0 ≤ z.ofLp 1 := nonneg_of_mul_nonneg_right hz2 (inv_pos.mpr hε)
    have hmul := mul_le_mul_of_nonneg_left (show ε⁻¹ * z.ofLp 1 ≤ 1 by linarith) hε.le
    rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_one] at hmul
    exact ⟨hz1, by linarith, hz1_nn, hmul⟩
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_
    obtain ⟨_, _, _, _⟩ := hcoord x hx
    obtain ⟨_, _, _, _⟩ := hcoord y hy
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith
  · have hdist : dist ((thinTriangle2D hε).points 1) ((thinTriangle2D hε).points 2) =
        Real.sqrt (1 + ε ^ 2) := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]; congr 1
      simp only [Fin.sum_univ_two, thinTriangle2D_points_one, thinTriangle2D_points_two,
        WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (isBounded_closedInterior (thinTriangle2D hε))
      ((thinTriangle2D hε).point_mem_closedInterior 1)
      ((thinTriangle2D hε).point_mem_closedInterior 2)

/-- Exact Ciarlet inradius `(2 + √2)⁻¹` of `refTriangle2D`. -/
theorem simplexInradius_refTriangle2D : simplexInradius refTriangle2D = (2 + Real.sqrt 2)⁻¹ := by
  rw [← thinTriangle2D_one_eq_refTriangle2D, simplexInradius_def, Fin.sum_univ_three,
    (affineGrad_barycentricCoord_thinTriangle2D zero_lt_one).1,
    (affineGrad_barycentricCoord_thinTriangle2D zero_lt_one).2.1,
    (affineGrad_barycentricCoord_thinTriangle2D zero_lt_one).2.2]
  congr 1
  have h0 : ‖(WithLp.toLp 2 ![-1, -(1 : ℝ)⁻¹] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]; congr 1; simp [Fin.sum_univ_two]; norm_num
  have h1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have h2 : ‖(WithLp.toLp 2 ![(0 : ℝ), (1 : ℝ)⁻¹] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  rw [h0, h1, h2]; ring

/-- Exact Euclidean diameter `√2` of `refTriangle2D.closedInterior`. -/
theorem diam_closedInterior_refTriangle2D :
    Metric.diam refTriangle2D.closedInterior = Real.sqrt 2 := by
  rw [← thinTriangle2D_one_eq_refTriangle2D, diam_closedInterior_thinTriangle2D zero_lt_one]
  norm_num

/-- Exact shape-regularity characterization of `refTriangle2D`. -/
theorem isShapeRegularSimplex_refTriangle2D_iff {σ : ℝ} :
    IsShapeRegularSimplex refTriangle2D σ ↔ 2 + 2 * Real.sqrt 2 ≤ σ := by
  have hpos : 0 < 2 + Real.sqrt 2 := by positivity
  have hprod : Real.sqrt 2 * (2 + Real.sqrt 2) = 2 + 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 * (2 + Real.sqrt 2) = 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 := by ring
      _ = 2 + 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
  rw [isShapeRegularSimplex_iff, diam_closedInterior_refTriangle2D,
    simplexInradius_refTriangle2D, le_mul_inv_iff₀ hpos, hprod]

/-- Concrete shape-regularity witness on `refTriangle2D` with sharp parameter `2 + 2 * √2`. -/
theorem isShapeRegularSimplex_refTriangle2D :
    IsShapeRegularSimplex refTriangle2D (2 + 2 * Real.sqrt 2) :=
  isShapeRegularSimplex_refTriangle2D_iff.mpr le_rfl

/-- Joint positive and negative witness for `IsShapeRegularSimplex` on `refTriangle2D`. -/
theorem exists_isShapeRegularSimplex_and_not :
    IsShapeRegularSimplex refTriangle2D (2 + 2 * Real.sqrt 2) ∧
      ¬ IsShapeRegularSimplex refTriangle2D (2 + Real.sqrt 2) := by
  refine ⟨isShapeRegularSimplex_refTriangle2D, ?_⟩
  rw [isShapeRegularSimplex_refTriangle2D_iff]
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

/-- The bottom edge `simplexFace (thinTriangle2D hε) 2` has `1`-dimensional Hausdorff integral `1`.
-/
theorem setIntegral_simplexFace_thinTriangle2D_const_one {ε : ℝ} (hε : 0 < ε) :
    ∫ _x in simplexFace (thinTriangle2D hε) 2, (1 : ℝ) ^ 2 ∂μHE[2 - 1] = 1 := by
  let ι_seg : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
  have hiso : Isometry ι_seg := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq]
    simp only [ι_seg, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq_eq_abs (s - t)
  have hface_eq : simplexFace (thinTriangle2D hε) 2 = ι_seg '' Set.Icc (0 : ℝ) 1 := by
    ext x; constructor
    · rintro ⟨hx_cl, hx_z⟩
      have hxb := (mem_closedInterior_iff_barycentricCoord_nonneg (thinTriangle2D hε) x).mp hx_cl
      have hx0 := hxb 0; have hx1 := hxb 1
      rw [(barycentricCoord_thinTriangle2D hε x).1] at hx0
      rw [(barycentricCoord_thinTriangle2D hε x).2.1] at hx1
      rw [mem_ofPred_eq, (barycentricCoord_thinTriangle2D hε x).2.2,
        mul_eq_zero, inv_eq_zero, or_iff_right hε.ne'] at hx_z
      rw [hx_z, mul_zero, sub_zero] at hx0
      refine ⟨x.ofLp 0, ⟨hx1, by linarith⟩, ?_⟩; ext c; fin_cases c <;> simp [ι_seg, hx_z]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_closedInterior_iff_barycentricCoord_nonneg]
        intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [(barycentricCoord_thinTriangle2D hε _).1]
          simp only [ι_seg, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
            sub_nonneg]
          exact ht1
        · rw [(barycentricCoord_thinTriangle2D hε _).2.1]; simpa [ι_seg] using ht0
        · rw [(barycentricCoord_thinTriangle2D hε _).2.2]; simp [ι_seg]
      · rw [mem_ofPred_eq, (barycentricCoord_thinTriangle2D hε _).2.2]; simp [ι_seg]
  have hmeas : μHE[1] (simplexFace (thinTriangle2D hε) 2) = 1 := by
    rw [hface_eq, hiso.euclideanHausdorffMeasure_image]
    have hdim1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [← hdim1, InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Icc]; simp
  simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one]
  change (μHE[1]).real (simplexFace (thinTriangle2D hε) 2) = 1
  rw [Measure.real, hmeas]; simp

/-- `(thinTriangle2D hε).closedInterior` has Lebesgue integral of `1` equal to `ε / 2`. -/
theorem setIntegral_closedInterior_thinTriangle2D_const_one {ε : ℝ} (hε : 0 < ε) :
    ∫ _x in (thinTriangle2D hε).closedInterior, (1 : ℝ) ^ 2 = ε / 2 := by
  have hrad := simplexAltitude_mul_setIntegral_simplexFace_sq (thinTriangle2D hε) 2
    (contDiff_const (c := (1 : ℝ)))
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x = 0 := fun _ ↦ fderiv_const_apply 1
  rw [simplexAltitude_thinTriangle2D_two hε,
    setIntegral_simplexFace_thinTriangle2D_const_one hε] at hrad
  simp_rw [hfd] at hrad
  simp only [Nat.cast_ofNat, one_pow, mul_one, zero_apply, mul_zero, add_zero, setIntegral_const,
    smul_eq_mul] at hrad
  have hvol : ∫ _x in (thinTriangle2D hε).closedInterior, (1 : ℝ) ^ 2 =
      volume.real (thinTriangle2D hε).closedInterior := by simp [one_pow, smul_eq_mul]
  rw [hvol]; linarith

/-- Scaled boundary-to-bulk trace ratio `2 * √(1 + ε^2) / ε ≥ 2 / ε` on `thinTriangle2D hε`. -/
theorem trace_ratio_thinTriangle2D {ε : ℝ} (hε : 0 < ε) :
    Metric.diam (thinTriangle2D hε).closedInterior *
        (∫ _x in simplexFace (thinTriangle2D hε) 2, (1 : ℝ) ^ 2 ∂μHE[2 - 1]) /
        (∫ _x in (thinTriangle2D hε).closedInterior, (1 : ℝ) ^ 2) =
      2 * Real.sqrt (1 + ε ^ 2) / ε ∧
    2 / ε ≤
      Metric.diam (thinTriangle2D hε).closedInterior *
        (∫ _x in simplexFace (thinTriangle2D hε) 2, (1 : ℝ) ^ 2 ∂μHE[2 - 1]) /
        (∫ _x in (thinTriangle2D hε).closedInterior, (1 : ℝ) ^ 2) := by
  have heq : Metric.diam (thinTriangle2D hε).closedInterior *
        (∫ _x in simplexFace (thinTriangle2D hε) 2, (1 : ℝ) ^ 2 ∂μHE[2 - 1]) /
        (∫ _x in (thinTriangle2D hε).closedInterior, (1 : ℝ) ^ 2) =
      2 * Real.sqrt (1 + ε ^ 2) / ε := by
    rw [diam_closedInterior_thinTriangle2D hε,
      setIntegral_simplexFace_thinTriangle2D_const_one hε,
      setIntegral_closedInterior_thinTriangle2D_const_one hε]
    field_simp [hε.ne']
  refine ⟨heq, ?_⟩; rw [heq]
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + ε ^ 2) := by rw [Real.one_le_sqrt]; nlinarith
  exact div_le_div_of_nonneg_right (by linarith) hε.le

/-- **Sharpness of shape regularity**: for every degree `k : ℕ`, no `σ`-independent constant `C`
can bound `diam(T) * ∫_{simplexFace T i} p^2 dμHE[1] ≤ C * ∫_T p^2` across all planar triangles. -/
theorem not_exists_uniform_discreteTrace_fin_two (k : ℕ) :
    ¬ ∃ C : ℝ, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (i : Fin 3),
      ∀ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k,
        Metric.diam T.closedInterior * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[2 - 1] ≤
          C * ∫ x in T.closedInterior, (p x) ^ 2 := by
  rintro ⟨C, hC⟩
  let ε : ℝ := (max C 0 + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by linarith [le_max_right C 0])
  have hp1 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k := by
    let e := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).equivFun
    refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr ⟨1, ?_, fun _ ↦ by simp⟩
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]; exact Nat.zero_le k
  have hbulk_pos : 0 < ∫ _x in (thinTriangle2D hε).closedInterior, (1 : ℝ) ^ 2 := by
    rw [setIntegral_closedInterior_thinTriangle2D_const_one hε]; positivity
  have hdiv := (div_le_iff₀ hbulk_pos).mpr (hC (thinTriangle2D hε) 2 _ hp1)
  have hlow := (trace_ratio_thinTriangle2D hε).2
  have hinv : 2 / ε = 2 * (max C 0 + 1) := by dsimp only [ε]; rw [div_inv_eq_mul]
  linarith [le_max_left C 0, le_max_right C 0]

end Witnesses

end FiniteElement

end

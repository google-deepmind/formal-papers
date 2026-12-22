module

public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Barycentric Dual-Box Geometry and Cellwise Finite-Volume Flux Identities

This module develops the classical Bank–Rose (1987) and Hackbusch (1989) barycentric dual-box
geometry and cellwise flux identities on an arbitrary nondegenerate planar triangle
`T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`:

1. **Simplex interior equivalence and area**: `closedSimplex_eq_closedInterior` identifies
   `σ.closedSimplex` with `σ.closedInterior` on every nondegenerate Euclidean `d`-simplex `σ`,
   yielding `volume_real_closedInterior_eq_triArea` on planar triangles.
2. **Barycentric dual-box segments and outward unit normals**: for each corner `i : Fin 3`, the
   two-segment dual-box boundary inside `T` connects the adjacent edge midpoints
   `dualSegStart T i` and `dualSegEnd T i` through `FiniteElement.simplexBarycenter T` with
   nonzero segment vectors `dualSeg1Vec T i`, `dualSeg2Vec T i`, affine parameterizations
   `dualSeg1Param T i`, `dualSeg2Param T i`, and orientation-invariant outward unit normals
   `dualSeg1Normal T i`, `dualSeg2Normal T i` pointing strictly away from `T.points i`. Their
   length-weighted normal sum satisfies `dualSeg_normal_sum_eq_neg_triArea_smul_affineGrad`.
3. **Dual-box cell flux and Hackbusch's cellwise identity**: the parameterized line-integral flux
   `dualBoxCellFluxField T i F` evaluates on constant fields `w` to
   `-FiniteElement.triArea T * ⟪w, ∇λ_i⟫_ℝ`, yielding Hackbusch's cellwise equivalence
   `setIntegral_inner_barycentricGrad_eq_neg_dualBoxCellFlux`, its anisotropic permeability
   corollary `setIntegral_permeability_affineGrad_eq_neg_dualBoxCellFlux`, and local flux
   conservation `sum_dualBoxCellFluxField_const_eq_zero`.
4. **Exact half-edge line integrals and reference-triangle witness**: `halfEdgeIntegralLeft` and
   `halfEdgeIntegralRight` evaluate exact linear edge-flux contributions `(3/8, 1/8)` and
   `(1/8, 3/8)` summing to the trapezoidal rule, followed by an explicit nondegenerate evaluation
   on `FiniteElement.refTriangle2D`.

## Main declarations

* `NumericalAnalysis.FiniteVolume.closedSimplex_eq_closedInterior`,
  `NumericalAnalysis.FiniteVolume.volume_real_closedInterior_eq_triArea`.
* `NumericalAnalysis.FiniteVolume.dualSegStart`, `NumericalAnalysis.FiniteVolume.dualSegEnd`,
  `NumericalAnalysis.FiniteVolume.dualSegStart_eq_midpoint`,
  `NumericalAnalysis.FiniteVolume.dualSegEnd_eq_midpoint`,
  `NumericalAnalysis.FiniteVolume.dualSegEnd_sub_dualSegStart`.
* `NumericalAnalysis.FiniteVolume.dualSeg1Vec`, `NumericalAnalysis.FiniteVolume.dualSeg2Vec`,
  `NumericalAnalysis.FiniteVolume.dualSeg1Vec_ne_zero`,
  `NumericalAnalysis.FiniteVolume.dualSeg2Vec_ne_zero`,
  `NumericalAnalysis.FiniteVolume.dualSeg1Param`, `NumericalAnalysis.FiniteVolume.dualSeg2Param`,
  `NumericalAnalysis.FiniteVolume.dualSeg1Normal`, `NumericalAnalysis.FiniteVolume.dualSeg2Normal`,
  `NumericalAnalysis.FiniteVolume.norm_dualSeg1Normal`,
  `NumericalAnalysis.FiniteVolume.norm_dualSeg2Normal`,
  `NumericalAnalysis.FiniteVolume.inner_dualSeg1Normal_vec`,
  `NumericalAnalysis.FiniteVolume.inner_dualSeg2Normal_vec`,
  `NumericalAnalysis.FiniteVolume.inner_dualSeg1Normal_vertex_sub_neg`,
  `NumericalAnalysis.FiniteVolume.inner_dualSeg2Normal_vertex_sub_neg`,
  `NumericalAnalysis.FiniteVolume.dualSeg_normal_sum_eq_neg_triArea_smul_affineGrad`.
* `NumericalAnalysis.FiniteVolume.dualBoxCellFluxField`,
  `NumericalAnalysis.FiniteVolume.dualBoxCellFluxField_const`,
  `NumericalAnalysis.FiniteVolume.dualBoxCellFluxField_const_add`,
  `NumericalAnalysis.FiniteVolume.dualBoxCellFluxField_const_smul`,
  `NumericalAnalysis.FiniteVolume.setIntegral_inner_barycentricGrad_eq_neg_dualBoxCellFlux`,
  `NumericalAnalysis.FiniteVolume.setIntegral_permeability_affineGrad_eq_neg_dualBoxCellFlux`,
  `NumericalAnalysis.FiniteVolume.sum_dualBoxCellFluxField_const_eq_zero`.
* `NumericalAnalysis.FiniteVolume.halfEdgeIntegralLeft`,
  `NumericalAnalysis.FiniteVolume.halfEdgeIntegralRight`,
  `NumericalAnalysis.FiniteVolume.halfEdgeIntegralLeft_eq`,
  `NumericalAnalysis.FiniteVolume.halfEdgeIntegralRight_eq`,
  `NumericalAnalysis.FiniteVolume.halfEdgeIntegralLeft_add_right`,
  `NumericalAnalysis.FiniteVolume.dualBoxCellFluxField_refTriangle2D_witness`.

## References

* Ziyao Xu, Dennis Gläser, *An extension of the box method discrete fracture model (Box-DFM) to
  include low-permeable barriers with minimal additional degrees of freedom*, arXiv:2404.18338
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.FiniteVolume

open Finset MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Simplex Interior Equivalence and Area -/

section SimplexArea

/-- On any nondegenerate Euclidean `d`-simplex `σ`, `σ.closedSimplex` equals
`σ.closedInterior`. -/
theorem closedSimplex_eq_closedInterior {d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    σ.closedSimplex = σ.closedInterior := by
  ext x
  rw [FiniteElement.mem_closedSimplex_iff_barycentricCoord_nonneg,
    FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]

/-- The Lebesgue area `volume.real T.closedInterior` of a planar triangle `T` equals
`FiniteElement.triArea T`. -/
theorem volume_real_closedInterior_eq_triArea
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume.real T.closedInterior = FiniteElement.triArea T := by
  rw [← closedSimplex_eq_closedInterior, FiniteElement.triArea_def]

end SimplexArea

/-! ### 2. Barycentric Dual-Box Segments and Outward Unit Normals -/

section DualBoxGeometry

private lemma finRotate_three_zero : finRotate 3 0 = 1 := by decide

private lemma finRotate_three_one : finRotate 3 1 = 2 := by decide

private lemma finRotate_three_two : finRotate 3 2 = 0 := by decide

variable (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-- Start endpoint of the two-segment barycentric dual-box boundary around vertex `i` inside `T`,
namely the midpoint of the edge joining `T.points i` and `FiniteElement.edgeStart T i`. -/
noncomputable def dualSegStart (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  FiniteElement.crFaceBarycenter T (finRotate 3 (finRotate 3 i))

theorem dualSegStart_def (i : Fin 3) :
    dualSegStart T i = FiniteElement.crFaceBarycenter T (finRotate 3 (finRotate 3 i)) := by rfl

/-- End endpoint of the two-segment barycentric dual-box boundary around vertex `i` inside `T`,
namely the midpoint of the edge joining `T.points i` and `FiniteElement.edgeEnd T i`. -/
noncomputable def dualSegEnd (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  FiniteElement.crFaceBarycenter T (finRotate 3 i)

theorem dualSegEnd_def (i : Fin 3) :
    dualSegEnd T i = FiniteElement.crFaceBarycenter T (finRotate 3 i) := by rfl

/-- `dualSegStart T i` is the midpoint of `T.points i` and `FiniteElement.edgeStart T i`. -/
theorem dualSegStart_eq_midpoint (i : Fin 3) :
    dualSegStart T i = (1 / 2 : ℝ) • (T.points i + FiniteElement.edgeStart T i) := by
  rw [dualSegStart_def, FiniteElement.crFaceBarycenter_eq_sum,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, finRotate_three_zero,
      finRotate_three_one, finRotate_three_two, FiniteElement.edgeStart_zero,
      FiniteElement.edgeStart_one, FiniteElement.edgeStart_two, Nat.cast_ofNat, one_div] <;>
    module

/-- `dualSegEnd T i` is the midpoint of `T.points i` and `FiniteElement.edgeEnd T i`. -/
theorem dualSegEnd_eq_midpoint (i : Fin 3) :
    dualSegEnd T i = (1 / 2 : ℝ) • (T.points i + FiniteElement.edgeEnd T i) := by
  rw [dualSegEnd_def, FiniteElement.crFaceBarycenter_eq_sum,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, finRotate_three_zero,
      finRotate_three_one, finRotate_three_two, FiniteElement.edgeEnd_zero,
      FiniteElement.edgeEnd_one, FiniteElement.edgeEnd_two, Nat.cast_ofNat, one_div] <;>
    module

/-- The chord `dualSegEnd T i - dualSegStart T i` is half the opposite edge vector
`FiniteElement.edgeEnd T i - FiniteElement.edgeStart T i`. -/
theorem dualSegEnd_sub_dualSegStart (i : Fin 3) :
    dualSegEnd T i - dualSegStart T i =
      (1 / 2 : ℝ) • (FiniteElement.edgeEnd T i - FiniteElement.edgeStart T i) := by
  rw [dualSegEnd_eq_midpoint, dualSegStart_eq_midpoint]
  module

/-- Direction vector `x_T - dualSegStart T i` of the first dual-box segment inside `T`. -/
noncomputable def dualSeg1Vec (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  FiniteElement.simplexBarycenter T - dualSegStart T i

theorem dualSeg1Vec_def (i : Fin 3) :
    dualSeg1Vec T i = FiniteElement.simplexBarycenter T - dualSegStart T i := by rfl

/-- Direction vector `dualSegEnd T i - x_T` of the second dual-box segment inside `T`. -/
noncomputable def dualSeg2Vec (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  dualSegEnd T i - FiniteElement.simplexBarycenter T

theorem dualSeg2Vec_def (i : Fin 3) :
    dualSeg2Vec T i = dualSegEnd T i - FiniteElement.simplexBarycenter T := by rfl

/-- The two dual-box segment vectors sum to half the opposite edge vector. -/
theorem dualSeg1Vec_add_dualSeg2Vec (i : Fin 3) :
    dualSeg1Vec T i + dualSeg2Vec T i =
      (1 / 2 : ℝ) • (FiniteElement.edgeEnd T i - FiniteElement.edgeStart T i) := by
  rw [dualSeg1Vec_def, dualSeg2Vec_def, ← dualSegEnd_sub_dualSegStart]
  abel

/-- The first dual-box segment vector inside a nondegenerate triangle is nonzero. -/
theorem dualSeg1Vec_ne_zero (i : Fin 3) : dualSeg1Vec T i ≠ 0 := by
  intro h
  have heq : FiniteElement.simplexBarycenter T = dualSegStart T i := sub_eq_zero.mp h
  have hval := congrArg (FiniteElement.barycentricCoord T (finRotate 3 (finRotate 3 i))) heq
  simp only [dualSegStart_def, FiniteElement.barycentricCoord_apply_simplexBarycenter,
    FiniteElement.barycentricCoord_apply_crFaceBarycenter, ↓reduceIte] at hval
  norm_num at hval

/-- The length `‖dualSeg1Vec T i‖` of the first dual-box segment is strictly positive. -/
theorem norm_dualSeg1Vec_pos (i : Fin 3) : 0 < ‖dualSeg1Vec T i‖ :=
  norm_pos_iff.mpr (dualSeg1Vec_ne_zero T i)

/-- The second dual-box segment vector inside a nondegenerate triangle is nonzero. -/
theorem dualSeg2Vec_ne_zero (i : Fin 3) : dualSeg2Vec T i ≠ 0 := by
  intro h
  have heq : dualSegEnd T i = FiniteElement.simplexBarycenter T := sub_eq_zero.mp h
  have hval := congrArg (FiniteElement.barycentricCoord T (finRotate 3 i)) heq
  simp only [dualSegEnd_def, FiniteElement.barycentricCoord_apply_crFaceBarycenter, ↓reduceIte,
    FiniteElement.barycentricCoord_apply_simplexBarycenter] at hval
  norm_num at hval

/-- The length `‖dualSeg2Vec T i‖` of the second dual-box segment is strictly positive. -/
theorem norm_dualSeg2Vec_pos (i : Fin 3) : 0 < ‖dualSeg2Vec T i‖ :=
  norm_pos_iff.mpr (dualSeg2Vec_ne_zero T i)

/-- Affine parameterization of the first dual-box segment from `dualSegStart T i` (`t = 0`) to
`FiniteElement.simplexBarycenter T` (`t = 1`). -/
noncomputable def dualSeg1Param (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  dualSegStart T i + t • dualSeg1Vec T i

theorem dualSeg1Param_def (i : Fin 3) :
    dualSeg1Param T i = fun t ↦ dualSegStart T i + t • dualSeg1Vec T i := by rfl

@[simp, grind =] theorem dualSeg1Param_apply (i : Fin 3) (t : ℝ) :
    dualSeg1Param T i t = dualSegStart T i + t • dualSeg1Vec T i := by rfl

theorem dualSeg1Param_zero (i : Fin 3) : dualSeg1Param T i 0 = dualSegStart T i := by
  simp [dualSeg1Param_apply]

theorem dualSeg1Param_one (i : Fin 3) :
    dualSeg1Param T i 1 = FiniteElement.simplexBarycenter T := by
  simp [dualSeg1Param_apply, dualSeg1Vec_def]

/-- Affine parameterization of the second dual-box segment from `FiniteElement.simplexBarycenter T`
(`t = 0`) to `dualSegEnd T i` (`t = 1`). -/
noncomputable def dualSeg2Param (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  FiniteElement.simplexBarycenter T + t • dualSeg2Vec T i

theorem dualSeg2Param_def (i : Fin 3) :
    dualSeg2Param T i = fun t ↦ FiniteElement.simplexBarycenter T + t • dualSeg2Vec T i := by rfl

@[simp, grind =] theorem dualSeg2Param_apply (i : Fin 3) (t : ℝ) :
    dualSeg2Param T i t = FiniteElement.simplexBarycenter T + t • dualSeg2Vec T i := by rfl

theorem dualSeg2Param_zero (i : Fin 3) :
    dualSeg2Param T i 0 = FiniteElement.simplexBarycenter T := by
  simp [dualSeg2Param_apply]

theorem dualSeg2Param_one (i : Fin 3) : dualSeg2Param T i 1 = dualSegEnd T i := by
  simp [dualSeg2Param_apply, dualSeg2Vec_def]

/-- Outward unit normal to the first dual-box segment around vertex `i` inside `T`, pointing
strictly away from `T.points i` regardless of triangle orientation. -/
noncomputable def dualSeg1Normal (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (FiniteElement.triOrientation T / ‖dualSeg1Vec T i‖) •
    EuclideanSpace.curl2Dₗᵢ (dualSeg1Vec T i)

theorem dualSeg1Normal_def (i : Fin 3) :
    dualSeg1Normal T i =
      (FiniteElement.triOrientation T / ‖dualSeg1Vec T i‖) •
        EuclideanSpace.curl2Dₗᵢ (dualSeg1Vec T i) := by rfl

/-- Outward unit normal to the second dual-box segment around vertex `i` inside `T`, pointing
strictly away from `T.points i` regardless of triangle orientation. -/
noncomputable def dualSeg2Normal (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (FiniteElement.triOrientation T / ‖dualSeg2Vec T i‖) •
    EuclideanSpace.curl2Dₗᵢ (dualSeg2Vec T i)

theorem dualSeg2Normal_def (i : Fin 3) :
    dualSeg2Normal T i =
      (FiniteElement.triOrientation T / ‖dualSeg2Vec T i‖) •
        EuclideanSpace.curl2Dₗᵢ (dualSeg2Vec T i) := by rfl

/-- `dualSeg1Normal T i` is a unit vector. -/
@[simp] theorem norm_dualSeg1Normal (i : Fin 3) : ‖dualSeg1Normal T i‖ = 1 := by
  have hpos := norm_dualSeg1Vec_pos T i
  rw [dualSeg1Normal_def, norm_smul, Real.norm_eq_abs, abs_div,
    FiniteElement.abs_triOrientation, abs_of_pos hpos, LinearIsometryEquiv.norm_map,
    one_div, inv_mul_cancel₀ hpos.ne']

/-- `dualSeg2Normal T i` is a unit vector. -/
@[simp] theorem norm_dualSeg2Normal (i : Fin 3) : ‖dualSeg2Normal T i‖ = 1 := by
  have hpos := norm_dualSeg2Vec_pos T i
  rw [dualSeg2Normal_def, norm_smul, Real.norm_eq_abs, abs_div,
    FiniteElement.abs_triOrientation, abs_of_pos hpos, LinearIsometryEquiv.norm_map,
    one_div, inv_mul_cancel₀ hpos.ne']

/-- `dualSeg1Normal T i` is orthogonal to the first dual-box segment direction `dualSeg1Vec T i`.
-/
@[simp] theorem inner_dualSeg1Normal_vec (i : Fin 3) :
    ⟪dualSeg1Normal T i, dualSeg1Vec T i⟫_ℝ = 0 := by
  rw [dualSeg1Normal_def, inner_smul_left, EuclideanSpace.inner_curl2Dₗᵢ_self, mul_zero]

/-- `dualSeg2Normal T i` is orthogonal to the second dual-box segment direction `dualSeg2Vec T i`.
-/
@[simp] theorem inner_dualSeg2Normal_vec (i : Fin 3) :
    ⟪dualSeg2Normal T i, dualSeg2Vec T i⟫_ℝ = 0 := by
  rw [dualSeg2Normal_def, inner_smul_left, EuclideanSpace.inner_curl2Dₗᵢ_self, mul_zero]

private lemma inner_curl2D_dualSeg1Vec_vertex_sub (i : Fin 3) :
    ⟪EuclideanSpace.curl2Dₗᵢ (dualSeg1Vec T i), T.points i - dualSegStart T i⟫_ℝ =
      -(FiniteElement.triSignedArea T / 3) := by
  rw [dualSeg1Vec_def, FiniteElement.simplexBarycenter_eq_sum, Fin.sum_univ_three,
    dualSegStart_eq_midpoint, FiniteElement.triSignedArea_eq_coords, PiLp.inner_apply,
    Fin.sum_univ_two]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, FiniteElement.edgeStart_zero,
      FiniteElement.edgeStart_one, FiniteElement.edgeStart_two,
      EuclideanSpace.curl2Dₗᵢ_apply_zero, EuclideanSpace.curl2Dₗᵢ_apply_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Nat.cast_ofNat] <;>
    ring

private lemma inner_curl2D_dualSeg2Vec_vertex_sub (i : Fin 3) :
    ⟪EuclideanSpace.curl2Dₗᵢ (dualSeg2Vec T i), T.points i - dualSegEnd T i⟫_ℝ =
      -(FiniteElement.triSignedArea T / 3) := by
  rw [dualSeg2Vec_def, FiniteElement.simplexBarycenter_eq_sum, Fin.sum_univ_three,
    dualSegEnd_eq_midpoint, FiniteElement.triSignedArea_eq_coords, PiLp.inner_apply,
    Fin.sum_univ_two]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, FiniteElement.edgeEnd_zero,
      FiniteElement.edgeEnd_one, FiniteElement.edgeEnd_two,
      EuclideanSpace.curl2Dₗᵢ_apply_zero, EuclideanSpace.curl2Dₗᵢ_apply_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Nat.cast_ofNat] <;>
    ring

/-- Exact signed projection of `T.points i - dualSegStart T i` onto `dualSeg1Normal T i`. -/
theorem inner_dualSeg1Normal_vertex_sub (i : Fin 3) :
    ⟪dualSeg1Normal T i, T.points i - dualSegStart T i⟫_ℝ =
      -(FiniteElement.triArea T / (3 * ‖dualSeg1Vec T i‖)) := by
  rw [dualSeg1Normal_def, inner_smul_left, conj_trivial, inner_curl2D_dualSeg1Vec_vertex_sub,
    ← FiniteElement.triOrientation_mul_triSignedArea]
  ring

/-- True outwardness of `dualSeg1Normal T i`: it points strictly away from corner vertex
`T.points i`. -/
theorem inner_dualSeg1Normal_vertex_sub_neg (i : Fin 3) :
    ⟪dualSeg1Normal T i, T.points i - dualSegStart T i⟫_ℝ < 0 := by
  rw [inner_dualSeg1Normal_vertex_sub, neg_lt_zero]
  exact div_pos (FiniteElement.triArea_pos T) (mul_pos (by norm_num) (norm_dualSeg1Vec_pos T i))

/-- Exact signed projection of `T.points i - dualSegEnd T i` onto `dualSeg2Normal T i`. -/
theorem inner_dualSeg2Normal_vertex_sub (i : Fin 3) :
    ⟪dualSeg2Normal T i, T.points i - dualSegEnd T i⟫_ℝ =
      -(FiniteElement.triArea T / (3 * ‖dualSeg2Vec T i‖)) := by
  rw [dualSeg2Normal_def, inner_smul_left, conj_trivial, inner_curl2D_dualSeg2Vec_vertex_sub,
    ← FiniteElement.triOrientation_mul_triSignedArea]
  ring

/-- True outwardness of `dualSeg2Normal T i`: it points strictly away from corner vertex
`T.points i`. -/
theorem inner_dualSeg2Normal_vertex_sub_neg (i : Fin 3) :
    ⟪dualSeg2Normal T i, T.points i - dualSegEnd T i⟫_ℝ < 0 := by
  rw [inner_dualSeg2Normal_vertex_sub, neg_lt_zero]
  exact div_pos (FiniteElement.triArea_pos T) (mul_pos (by norm_num) (norm_dualSeg2Vec_pos T i))

/-- Length-weighted outward normal on the first dual-box segment. -/
theorem norm_smul_dualSeg1Normal (i : Fin 3) :
    ‖dualSeg1Vec T i‖ • dualSeg1Normal T i =
      FiniteElement.triOrientation T • EuclideanSpace.curl2Dₗᵢ (dualSeg1Vec T i) := by
  rw [dualSeg1Normal_def, smul_smul, mul_div_cancel₀ _ (norm_dualSeg1Vec_pos T i).ne']

/-- Length-weighted outward normal on the second dual-box segment. -/
theorem norm_smul_dualSeg2Normal (i : Fin 3) :
    ‖dualSeg2Vec T i‖ • dualSeg2Normal T i =
      FiniteElement.triOrientation T • EuclideanSpace.curl2Dₗᵢ (dualSeg2Vec T i) := by
  rw [dualSeg2Normal_def, smul_smul, mul_div_cancel₀ _ (norm_dualSeg2Vec_pos T i).ne']

/-- Fundamental Bank–Rose / Hackbusch normal-length vector identity: the sum of the two
length-weighted outward normals of the barycentric dual-box boundary around vertex `i` inside `T`
equals `-|T| • ∇λ_i`. -/
theorem dualSeg_normal_sum_eq_neg_triArea_smul_affineGrad (i : Fin 3) :
    ‖dualSeg1Vec T i‖ • dualSeg1Normal T i + ‖dualSeg2Vec T i‖ • dualSeg2Normal T i =
      -(FiniteElement.triArea T •
        FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)) := by
  have hgrad := FiniteElement.two_mul_triArea_smul_affineGrad_barycentricCoord T i
  have hedge : FiniteElement.edgeLength T i • FiniteElement.edgeOutwardNormal T i =
      -((2 * FiniteElement.triArea T) •
        FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)) := by
    rw [hgrad, neg_smul, neg_neg]
  calc
    ‖dualSeg1Vec T i‖ • dualSeg1Normal T i + ‖dualSeg2Vec T i‖ • dualSeg2Normal T i
        = FiniteElement.triOrientation T • EuclideanSpace.curl2Dₗᵢ (dualSeg1Vec T i) +
            FiniteElement.triOrientation T • EuclideanSpace.curl2Dₗᵢ (dualSeg2Vec T i) := by
          rw [norm_smul_dualSeg1Normal, norm_smul_dualSeg2Normal]
    _ = FiniteElement.triOrientation T •
          EuclideanSpace.curl2Dₗᵢ (dualSeg1Vec T i + dualSeg2Vec T i) := by
          rw [← smul_add, map_add]
    _ = (1 / 2 : ℝ) • (FiniteElement.triOrientation T •
          EuclideanSpace.curl2Dₗᵢ (FiniteElement.edgeEnd T i - FiniteElement.edgeStart T i)) := by
          rw [dualSeg1Vec_add_dualSeg2Vec, map_smul, smul_comm]
    _ = (1 / 2 : ℝ) • (FiniteElement.edgeLength T i • FiniteElement.edgeOutwardNormal T i) := by
          rw [← FiniteElement.edgeLength_smul_edgeOutwardNormal]
    _ = -(FiniteElement.triArea T •
          FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)) := by
          rw [hedge, smul_neg, smul_smul]
          congr 2
          ring

end DualBoxGeometry

/-! ### 3. Dual-Box Cell Flux and Hackbusch's Cellwise Identity -/

section DualBoxFlux

variable (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-- Parameterized outward normal flux of a planar vector field `F` across the two barycentric
dual-box boundary segments surrounding vertex `i` inside `T`. -/
noncomputable def dualBoxCellFluxField (i : Fin 3)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ t in (0 : ℝ)..1,
      ⟪F (dualSeg1Param T i t), dualSeg1Normal T i⟫_ℝ * ‖dualSeg1Vec T i‖) +
    (∫ t in (0 : ℝ)..1,
      ⟪F (dualSeg2Param T i t), dualSeg2Normal T i⟫_ℝ * ‖dualSeg2Vec T i‖)

theorem dualBoxCellFluxField_def (i : Fin 3) :
    dualBoxCellFluxField T i = fun F ↦
      (∫ t in (0 : ℝ)..1,
          ⟪F (dualSeg1Param T i t), dualSeg1Normal T i⟫_ℝ * ‖dualSeg1Vec T i‖) +
        (∫ t in (0 : ℝ)..1,
          ⟪F (dualSeg2Param T i t), dualSeg2Normal T i⟫_ℝ * ‖dualSeg2Vec T i‖) := by rfl

theorem dualBoxCellFluxField_apply (i : Fin 3)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    dualBoxCellFluxField T i F =
      (∫ t in (0 : ℝ)..1,
          ⟪F (dualSeg1Param T i t), dualSeg1Normal T i⟫_ℝ * ‖dualSeg1Vec T i‖) +
        (∫ t in (0 : ℝ)..1,
          ⟪F (dualSeg2Param T i t), dualSeg2Normal T i⟫_ℝ * ‖dualSeg2Vec T i‖) := by rfl

/-- Exact evaluation of `dualBoxCellFluxField` on a constant vector field `w`. -/
@[simp] theorem dualBoxCellFluxField_const (i : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    dualBoxCellFluxField T i (fun _ ↦ w) =
      -FiniteElement.triArea T *
        ⟪w, FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)⟫_ℝ := by
  rw [dualBoxCellFluxField_apply, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  have hcomb :
      ⟪w, dualSeg1Normal T i⟫_ℝ * ‖dualSeg1Vec T i‖ +
          ⟪w, dualSeg2Normal T i⟫_ℝ * ‖dualSeg2Vec T i‖ =
        ⟪w, ‖dualSeg1Vec T i‖ • dualSeg1Normal T i + ‖dualSeg2Vec T i‖ • dualSeg2Normal T i⟫_ℝ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring
  rw [hcomb, dualSeg_normal_sum_eq_neg_triArea_smul_affineGrad, inner_neg_right, inner_smul_right]
  ring

/-- Additivity of `dualBoxCellFluxField` on constant vector fields. -/
theorem dualBoxCellFluxField_const_add (i : Fin 3) (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    dualBoxCellFluxField T i (fun _ ↦ w₁ + w₂) =
      dualBoxCellFluxField T i (fun _ ↦ w₁) + dualBoxCellFluxField T i (fun _ ↦ w₂) := by
  simp only [dualBoxCellFluxField_const, inner_add_left]
  ring

/-- Scalar homogeneity of `dualBoxCellFluxField` on constant vector fields. -/
theorem dualBoxCellFluxField_const_smul (i : Fin 3) (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    dualBoxCellFluxField T i (fun _ ↦ c • w) = c * dualBoxCellFluxField T i (fun _ ↦ w) := by
  simp only [dualBoxCellFluxField_const, inner_smul_left, conj_trivial]
  ring

/-- Hackbusch's (1989) cellwise finite-volume / finite-element equivalence on a planar triangle:
the element integral of `⟪w, ∇λ_i⟫` over `T.closedInterior` equals minus the outward dual-box flux
of `w` around vertex `i` inside `T`. -/
theorem setIntegral_inner_barycentricGrad_eq_neg_dualBoxCellFlux (i : Fin 3)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ _ in T.closedInterior,
        ⟪w, FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)⟫_ℝ =
      -dualBoxCellFluxField T i (fun _ ↦ w) := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_closedInterior_eq_triArea,
    dualBoxCellFluxField_const]
  ring

/-- Anisotropic matrix-permeability corollary of Hackbusch's cellwise identity for a constant
diffusivity tensor `K` and affine test function `v`. -/
theorem setIntegral_permeability_affineGrad_eq_neg_dualBoxCellFlux (i : Fin 3)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    ∫ _ in T.closedInterior,
        ⟪Matrix.toEuclideanLin K (FiniteElement.affineGrad v),
          FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)⟫_ℝ =
      -dualBoxCellFluxField T i
        (fun _ ↦ Matrix.toEuclideanLin K (FiniteElement.affineGrad v)) :=
  setIntegral_inner_barycentricGrad_eq_neg_dualBoxCellFlux T i
    (Matrix.toEuclideanLin K (FiniteElement.affineGrad v))

/-- Local flux conservation on `T`: the three barycentric dual-box cell fluxes of a constant vector
field sum to zero. -/
theorem sum_dualBoxCellFluxField_const_eq_zero (w : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, dualBoxCellFluxField T i (fun _ ↦ w) = 0 := by
  simp_rw [dualBoxCellFluxField_const, ← Finset.mul_sum, ← inner_sum,
    FiniteElement.sum_affineGrad_barycentricCoord, inner_zero_right, mul_zero]

end DualBoxFlux

/-! ### 4. Exact Half-Edge Line Integrals for Linear Functions -/

section HalfEdgeIntegrals

/-- Exact line integral of an affine function taking endpoint values `a` (at `t = 0`) and `b`
(at `t = 1`) over the left half `[0, 1/2]` of an edge of length `L`. -/
noncomputable def halfEdgeIntegralLeft (L a b : ℝ) : ℝ :=
  L * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ((1 - t) * a + t * b)

theorem halfEdgeIntegralLeft_def (L a b : ℝ) :
    halfEdgeIntegralLeft L a b =
      L * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ((1 - t) * a + t * b) := by rfl

/-- Exact line integral of an affine function taking endpoint values `a` (at `t = 0`) and `b`
(at `t = 1`) over the right half `[1/2, 1]` of an edge of length `L`. -/
noncomputable def halfEdgeIntegralRight (L a b : ℝ) : ℝ :=
  L * ∫ t in (1 / 2 : ℝ)..(1 : ℝ), ((1 - t) * a + t * b)

theorem halfEdgeIntegralRight_def (L a b : ℝ) :
    halfEdgeIntegralRight L a b =
      L * ∫ t in (1 / 2 : ℝ)..(1 : ℝ), ((1 - t) * a + t * b) := by rfl

private lemma integral_affine_segment (a b α β : ℝ) :
    ∫ t in α..β, ((1 - t) * a + t * b) =
      ((β - β ^ 2 / 2) * a + β ^ 2 / 2 * b) - ((α - α ^ 2 / 2) * a + α ^ 2 / 2 * b) := by
  have hderiv : ∀ t ∈ Set.uIcc α β,
      HasDerivAt (fun s : ℝ ↦ (s - s ^ 2 / 2) * a + s ^ 2 / 2 * b) ((1 - t) * a + t * b) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - s ^ 2 / 2) * a) ((1 - t) * a) t :=
      ((hasDerivAt_id t).sub h1).mul_const a
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * b) (t * b) t := h1.mul_const b
    exact h2.add h3
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * a + t * b) volume α β :=
    ((continuous_const.sub continuous_id).mul continuous_const |>.add
      (continuous_id.mul continuous_const)).intervalIntegrable α β
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact `(3/8, 1/8)` quadrature formula for `halfEdgeIntegralLeft`. -/
@[simp] theorem halfEdgeIntegralLeft_eq (L a b : ℝ) :
    halfEdgeIntegralLeft L a b = L * (3 / 8 * a + 1 / 8 * b) := by
  rw [halfEdgeIntegralLeft_def, integral_affine_segment]
  ring

/-- Exact `(1/8, 3/8)` quadrature formula for `halfEdgeIntegralRight`. -/
@[simp] theorem halfEdgeIntegralRight_eq (L a b : ℝ) :
    halfEdgeIntegralRight L a b = L * (1 / 8 * a + 3 / 8 * b) := by
  rw [halfEdgeIntegralRight_def, integral_affine_segment]
  ring

/-- Summing the left and right half-edge integrals recovers the exact trapezoidal rule
`L * ((a + b) / 2)`. -/
theorem halfEdgeIntegralLeft_add_right (L a b : ℝ) :
    halfEdgeIntegralLeft L a b + halfEdgeIntegralRight L a b = L * ((a + b) / 2) := by
  rw [halfEdgeIntegralLeft_eq, halfEdgeIntegralRight_eq]
  ring

end HalfEdgeIntegrals

/-! ### 5. Nondegenerate Concrete Witness on the Reference Triangle -/

section ConcreteWitness

/-- Nondegenerate evaluation of the dual-box endpoints, segment vectors, and constant-field flux
on the canonical planar reference triangle `FiniteElement.refTriangle2D`. -/
theorem dualBoxCellFluxField_refTriangle2D_witness :
    dualSegStart FiniteElement.refTriangle2D 0 = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∧
      dualSegEnd FiniteElement.refTriangle2D 0 = WithLp.toLp 2 ![(0 : ℝ), 1 / 2] ∧
      dualBoxCellFluxField FiniteElement.refTriangle2D 0
        (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]) = 1 / 2 := by
  have hstart : dualSegStart FiniteElement.refTriangle2D 0 = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := by
    rw [dualSegStart_def, finRotate_three_zero, finRotate_three_one]
    exact FiniteElement.crFaceBarycenter_refTriangle2D.2.2
  have hend : dualSegEnd FiniteElement.refTriangle2D 0 = WithLp.toLp 2 ![(0 : ℝ), 1 / 2] := by
    rw [dualSegEnd_def, finRotate_three_zero]
    exact FiniteElement.crFaceBarycenter_refTriangle2D.2.1
  have harea : FiniteElement.triArea FiniteElement.refTriangle2D = 1 / 2 := by
    rw [FiniteElement.triArea_eq_abs_triSignedArea, FiniteElement.triSignedArea_eq_coords,
      FiniteElement.refTriangle2D_points_zero, FiniteElement.refTriangle2D_points_one,
      FiniteElement.refTriangle2D_points_two]
    norm_num
  have hgrad0 :
      FiniteElement.affineGrad (FiniteElement.barycentricCoord FiniteElement.refTriangle2D 0) =
        WithLp.toLp 2 ![(-1 : ℝ), -1] := by
    have hcr := FiniteElement.affineGrad_crBasis_refTriangle2D.1
    have hrel :
        FiniteElement.affineGrad (FiniteElement.crBasis FiniteElement.refTriangle2D 0) =
          -(2 : ℝ) • FiniteElement.affineGrad
            (FiniteElement.barycentricCoord FiniteElement.refTriangle2D 0) := by
      rw [FiniteElement.crBasis_def, sub_eq_add_neg, ← neg_smul, FiniteElement.affineGrad_add,
        FiniteElement.affineGrad_const, zero_add, FiniteElement.affineGrad_smul]
      norm_num
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp j) (hrel.symm.trans hcr)
    fin_cases j <;> simp at hj ⊢ <;> linarith
  refine ⟨hstart, hend, ?_⟩
  rw [dualBoxCellFluxField_const, harea, hgrad0, PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

end ConcreteWitness

end NumericalAnalysis.FiniteVolume

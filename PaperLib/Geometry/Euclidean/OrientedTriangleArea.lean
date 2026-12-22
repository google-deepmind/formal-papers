module

public import PaperLib.Geometry.Euclidean.SimplexVolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Three-Dimensional Cross Products and Oriented Triangle Area Vectors

This module lifts the algebraic cross product on `Fin 3 → ℝ` to a bilinear map
`EuclideanGeometry.euclideanCross` on `EuclideanSpace ℝ (Fin 3)` and develops the oriented
triangle area vector `EuclideanGeometry.triangleAreaVec`, proving cyclic invariance, antisymmetry,
orthogonality, equality of its norm with `Affine.simplexVol`, the unconditional planar-subdivision
summation identity, and explicit affine-combination area-vector and norm decompositions.

## Main declarations

* `EuclideanGeometry.euclideanCross`, `EuclideanGeometry.euclideanCross_def`,
  `EuclideanGeometry.euclideanCross_apply`: bilinear 3D Euclidean cross product on
  `EuclideanSpace ℝ (Fin 3)`.
* `EuclideanGeometry.euclideanCross_antisymm`, `EuclideanGeometry.euclideanCross_self`,
  `EuclideanGeometry.inner_euclideanCross_self_left`,
  `EuclideanGeometry.inner_euclideanCross_self_right`,
  `EuclideanGeometry.inner_euclideanCross_eq_det`,
  `EuclideanGeometry.norm_euclideanCross_sq`,
  `EuclideanGeometry.euclideanCross_eq_zero_iff`: algebraic, orthogonality, determinant, and
  Lagrange identities for `euclideanCross`.
* `EuclideanGeometry.triangleAreaVec`, `EuclideanGeometry.triangleAreaVec_def`,
  `EuclideanGeometry.triangleAreaVec_apply`, `EuclideanGeometry.triangleAreaVec_cycle`,
  `EuclideanGeometry.triangleAreaVec_swap_snd_thd`,
  `EuclideanGeometry.norm_triangleAreaVec_eq_volume`,
  `EuclideanGeometry.triangleAreaVec_add_add_eq`,
  `EuclideanGeometry.triangleAreaVec_affineCombination_fst_snd`,
  `EuclideanGeometry.triangleAreaVec_affineCombination_snd_thd`,
  `EuclideanGeometry.triangleAreaVec_affineCombination_thd_fst`,
  `EuclideanGeometry.norm_triangleAreaVec_affineCombination_fst_snd`: oriented triangle area
  vectors and planar subdivision identities.
* `EuclideanGeometry.triangleAreaVec_witness_nondegenerate`,
  `EuclideanGeometry.triangleAreaVec_witness_collinear`: concrete 3D witnesses.

## References

* Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, *A Robust Hessian-based Trust Region
  Algorithm for Spherical Conformal Parameterizations*, arXiv:2311.18474 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace EuclideanGeometry

section CrossProduct

/-- The bilinear three-dimensional cross product on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def euclideanCross :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)))
    (fun u₁ u₂ v ↦ by
      ext i
      fin_cases i <;> simp [cross_apply])
    (fun c u v ↦ by
      ext i
      fin_cases i <;> simp [cross_apply])
    (fun u v₁ v₂ ↦ by
      ext i
      fin_cases i <;> simp [cross_apply] <;> ring)
    (fun c u v ↦ by
      ext i
      fin_cases i <;> simp [cross_apply])

/-- Definitional unfolding of `EuclideanGeometry.euclideanCross`. -/
theorem euclideanCross_def :
    euclideanCross =
      LinearMap.mk₂ ℝ
        (fun u v ↦ WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)))
        (fun u₁ u₂ v ↦ by
          ext i
          fin_cases i <;> simp [cross_apply])
        (fun c u v ↦ by
          ext i
          fin_cases i <;> simp [cross_apply])
        (fun u v₁ v₂ ↦ by
          ext i
          fin_cases i <;> simp [cross_apply] <;> ring)
        (fun c u v ↦ by
          ext i
          fin_cases i <;> simp [cross_apply]) := by
  rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.euclideanCross`. -/
@[grind =]
theorem euclideanCross_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    euclideanCross u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by
  rfl

/-- Zeroth coordinate of `euclideanCross u v`. -/
@[simp, grind =]
theorem euclideanCross_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    (euclideanCross u v) 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [euclideanCross_apply, cross_apply]

/-- First coordinate of `euclideanCross u v`. -/
@[simp, grind =]
theorem euclideanCross_one (u v : EuclideanSpace ℝ (Fin 3)) :
    (euclideanCross u v) 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [euclideanCross_apply, cross_apply]

/-- Second coordinate of `euclideanCross u v`. -/
@[simp, grind =]
theorem euclideanCross_two (u v : EuclideanSpace ℝ (Fin 3)) :
    (euclideanCross u v) 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [euclideanCross_apply, cross_apply]

/-- Antisymmetry of `EuclideanGeometry.euclideanCross`. -/
theorem euclideanCross_antisymm (u v : EuclideanSpace ℝ (Fin 3)) :
    euclideanCross u v = -euclideanCross v u := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Self-vanishing of `EuclideanGeometry.euclideanCross`. -/
@[simp]
theorem euclideanCross_self (u : EuclideanSpace ℝ (Fin 3)) :
    euclideanCross u u = 0 := by
  simp [euclideanCross_apply]

/-- Orthogonality of `euclideanCross u v` to `u`. -/
@[simp]
theorem inner_euclideanCross_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclideanCross u v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, euclideanCross_zero, euclideanCross_one,
    euclideanCross_two]
  ring

/-- Orthogonality of `euclideanCross u v` to `v`. -/
@[simp]
theorem inner_euclideanCross_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclideanCross u v⟫_ℝ = 0 := by
  rw [euclideanCross_antisymm, inner_neg_right, inner_euclideanCross_self_left, neg_zero]

/-- Orthogonality of `euclideanCross u v` to `u` with cross product on the left. -/
@[simp]
theorem inner_euclideanCross_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclideanCross u v, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_euclideanCross_self_left]

/-- Orthogonality of `euclideanCross u v` to `v` with cross product on the left. -/
@[simp]
theorem inner_euclideanCross_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclideanCross u v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_euclideanCross_self_right]

/-- Scalar triple product equals the $3 \times 3$ determinant. -/
theorem inner_euclideanCross_eq_det (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclideanCross v w⟫_ℝ =
      Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w] := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change _ = Matrix.det (Matrix.of ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w])
  rw [Matrix.det_fin_three]
  simp only [RCLike.inner_apply, conj_trivial, euclideanCross_zero, euclideanCross_one,
    euclideanCross_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Lagrange's identity for `EuclideanGeometry.euclideanCross`. -/
theorem norm_euclideanCross_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclideanCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial,
    euclideanCross_zero, euclideanCross_one, euclideanCross_two]
  ring

/-- `euclideanCross u v = 0` iff `u` and `v` are linearly dependent over `ℝ`. -/
theorem euclideanCross_eq_zero_iff (u v : EuclideanSpace ℝ (Fin 3)) :
    euclideanCross u v = 0 ↔ ¬ LinearIndependent ℝ ![u, v] := by
  have hgram : (Matrix.gram ℝ ![u, v]).det = ‖euclideanCross u v‖ ^ 2 := by
    rw [Matrix.det_fin_two, Matrix.gram_apply, Matrix.gram_apply, Matrix.gram_apply,
      Matrix.gram_apply, norm_euclideanCross_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq,
      real_inner_comm v u]
    ring
  have hdet : (Matrix.gram ℝ ![u, v]).det ≠ 0 ↔ LinearIndependent ℝ ![u, v] :=
    Matrix.det_gram_ne_zero_iff_linearIndependent
  rw [← norm_eq_zero (a := euclideanCross u v), ← sq_eq_zero_iff (a := ‖euclideanCross u v‖),
    ← hgram]
  simpa using hdet.not

end CrossProduct

section AreaVector

/-- Oriented triangle area vector $\mathbf{S}_{ABC} = \frac{1}{2} (B -_{\mathrm{v}} A) \times
(C -_{\mathrm{v}} A)$ in $\mathbb{R}^3$. -/
noncomputable def triangleAreaVec (A B C : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • euclideanCross (B -ᵥ A) (C -ᵥ A)

/-- Definitional function-level unfolding of `EuclideanGeometry.triangleAreaVec`. -/
theorem triangleAreaVec_def :
    triangleAreaVec =
      fun A B C : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) • euclideanCross (B -ᵥ A) (C -ᵥ A) := by
  rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.triangleAreaVec`. -/
@[grind =]
theorem triangleAreaVec_apply (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec A B C = (1 / 2 : ℝ) • euclideanCross (B -ᵥ A) (C -ᵥ A) := by
  rfl

/-- Cyclic invariance of `triangleAreaVec`: `triangleAreaVec B C A = triangleAreaVec A B C`. -/
theorem triangleAreaVec_cycle (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec B C A = triangleAreaVec A B C := by
  rw [triangleAreaVec_apply, triangleAreaVec_apply]
  congr 1
  have h1 : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right C B A).symm
  have h2 : A -ᵥ B = -(B -ᵥ A) := (neg_vsub_eq_vsub_rev B A).symm
  simp only [h1, h2, map_neg, map_sub, LinearMap.sub_apply, euclideanCross_self, sub_zero]
  rw [euclideanCross_antisymm (C -ᵥ A) (B -ᵥ A), neg_neg]

/-- Second cyclic shift of `triangleAreaVec`: `triangleAreaVec C A B = triangleAreaVec A B C`. -/
theorem triangleAreaVec_cycle₂ (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec C A B = triangleAreaVec A B C := by
  rw [triangleAreaVec_cycle, triangleAreaVec_cycle]

/-- Swapping the last two vertices negates `triangleAreaVec`. -/
theorem triangleAreaVec_swap_snd_thd (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec A C B = -triangleAreaVec A B C := by
  rw [triangleAreaVec_apply, triangleAreaVec_apply, euclideanCross_antisymm (C -ᵥ A) (B -ᵥ A),
    smul_neg]

/-- Swapping the first two vertices negates `triangleAreaVec`. -/
theorem triangleAreaVec_swap_fst_snd (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec B A C = -triangleAreaVec A B C := by
  rw [← triangleAreaVec_cycle A B C, triangleAreaVec_swap_snd_thd, triangleAreaVec_cycle₂]

/-- Degeneracy when the first two vertices coincide. -/
@[simp]
theorem triangleAreaVec_self_left (A C : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec A A C = 0 := by
  rw [triangleAreaVec_apply, vsub_self, map_zero, LinearMap.zero_apply, smul_zero]

/-- Degeneracy when the last two vertices coincide. -/
@[simp]
theorem triangleAreaVec_self_right (A B : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec A B B = 0 := by
  rw [triangleAreaVec_apply, euclideanCross_self, smul_zero]

/-- Degeneracy when the outer vertices coincide. -/
@[simp]
theorem triangleAreaVec_self_fst_thd (A B : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec A B A = 0 := by
  rw [triangleAreaVec_apply, vsub_self, map_zero, smul_zero]

/-- `triangleAreaVec A B C` is orthogonal to every edge vector `X -ᵥ Y` among `A, B, C`. -/
theorem inner_vsub_triangleAreaVec_eq_zero (A B C : EuclideanSpace ℝ (Fin 3)) :
    ⟪B -ᵥ A, triangleAreaVec A B C⟫_ℝ = 0 ∧
      ⟪C -ᵥ A, triangleAreaVec A B C⟫_ℝ = 0 ∧
      ⟪C -ᵥ B, triangleAreaVec A B C⟫_ℝ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [triangleAreaVec_apply, real_inner_smul_right, inner_euclideanCross_self_left, mul_zero]
  · rw [triangleAreaVec_apply, real_inner_smul_right, inner_euclideanCross_self_right, mul_zero]
  · have h : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right C B A).symm
    rw [h, inner_sub_left]
    simp only [triangleAreaVec_apply, real_inner_smul_right, inner_euclideanCross_self_right,
      inner_euclideanCross_self_left, mul_zero, sub_self]

/-- The Euclidean norm of `triangleAreaVec A B C` equals `Affine.simplexVol ![A, B, C]`. -/
theorem norm_triangleAreaVec_eq_volume (A B C : EuclideanSpace ℝ (Fin 3)) :
    ‖triangleAreaVec A B C‖ = Affine.simplexVol ![A, B, C] := by
  have hsq : (2 * ‖triangleAreaVec A B C‖) ^ 2 = (2 * Affine.simplexVol ![A, B, C]) ^ 2 := by
    have hnorm : 2 * ‖triangleAreaVec A B C‖ = ‖euclideanCross (B -ᵥ A) (C -ᵥ A)‖ := by
      rw [triangleAreaVec_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [hnorm, norm_euclideanCross_sq,
      show (2 : ℝ) = ((2 : ℕ).factorial : ℝ) by norm_num,
      Affine.simplexVol_sq_eq_gram_det ![A, B, C], Matrix.det_fin_two, Matrix.gram_apply,
      Matrix.gram_apply, Matrix.gram_apply, Matrix.gram_apply]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, real_inner_self_eq_norm_sq,
      real_inner_comm (C -ᵥ A) (B -ᵥ A)]
    ring
  have hnonneg1 : 0 ≤ 2 * ‖triangleAreaVec A B C‖ := by positivity
  have hnonneg2 : 0 ≤ 2 * Affine.simplexVol ![A, B, C] :=
    mul_nonneg (by norm_num) (Affine.simplexVol_nonneg _)
  have heq : 2 * ‖triangleAreaVec A B C‖ = 2 * Affine.simplexVol ![A, B, C] :=
    (sq_eq_sq₀ hnonneg1 hnonneg2).mp hsq
  linarith

/-- `triangleAreaVec A B C = 0` iff `![A, B, C]` is not affinely independent. -/
theorem triangleAreaVec_eq_zero_iff_not_affineIndependent (A B C : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec A B C = 0 ↔ ¬ AffineIndependent ℝ ![A, B, C] := by
  rw [← norm_eq_zero, norm_triangleAreaVec_eq_volume, Affine.simplexVol_eq_zero_iff]

/-- Unconditional planar-subdivision sum identity: for ALL `A B C P` in $\mathbb{R}^3$,
$\mathbf{S}_{ABP} + \mathbf{S}_{BCP} + \mathbf{S}_{CAP} = \mathbf{S}_{ABC}$. -/
theorem triangleAreaVec_add_add_eq (A B C P : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaVec A B P + triangleAreaVec B C P + triangleAreaVec C A P =
      triangleAreaVec A B C := by
  rw [triangleAreaVec_apply, triangleAreaVec_apply, triangleAreaVec_apply, triangleAreaVec_apply]
  have hBP : P -ᵥ B = (P -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right P B A).symm
  have hCB : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right C B A).symm
  have hAC : A -ᵥ C = -(C -ᵥ A) := (neg_vsub_eq_vsub_rev C A).symm
  have hCP : P -ᵥ C = (P -ᵥ A) - (C -ᵥ A) := (vsub_sub_vsub_cancel_right P C A).symm
  rw [hBP, hCB, hAC, hCP]
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, euclideanCross_self,
    sub_zero, ← smul_add]
  congr 1
  have hsub1 : euclideanCross (C -ᵥ A) (B -ᵥ A) = -euclideanCross (B -ᵥ A) (C -ᵥ A) :=
    euclideanCross_antisymm _ _
  rw [hsub1]
  abel

private lemma affineCombination_three_vsub_base {A B C O : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z] -ᵥ O =
      x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) := by
  have hsum : ∑ i : Fin 3, ![x, y, z] i = 1 := by
    rw [Fin.sum_univ_three]
    simpa [add_assoc] using hxyz
  rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one ![x, y, z] ![A, B, C]
    hsum O, vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma vsub_affineCombination_three_fst {A B C : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z] -ᵥ A =
      y • (B -ᵥ A) + z • (C -ᵥ A) := by
  rw [affineCombination_three_vsub_base hxyz, vsub_self, smul_zero, zero_add]

private lemma vsub_affineCombination_three_snd {A B C : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z] -ᵥ B =
      x • (A -ᵥ B) + z • (C -ᵥ B) := by
  rw [affineCombination_three_vsub_base hxyz, vsub_self, smul_zero, add_zero]

private lemma vsub_affineCombination_three_thd {A B C : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z] -ᵥ C =
      x • (A -ᵥ C) + y • (B -ᵥ C) := by
  rw [affineCombination_three_vsub_base hxyz, vsub_self, smul_zero, add_zero]

/-- For $P = x A + y B + z C$ ($x + y + z = 1$), $\mathbf{S}_{ABP} = z \mathbf{S}_{ABC}$. -/
theorem triangleAreaVec_affineCombination_fst_snd {A B C : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    triangleAreaVec A B (Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z]) =
      z • triangleAreaVec A B C := by
  rw [triangleAreaVec_apply, triangleAreaVec_apply, vsub_affineCombination_three_fst hxyz,
    map_add, map_smul, map_smul, euclideanCross_self, smul_zero, zero_add, smul_comm]

/-- For $P = x A + y B + z C$ ($x + y + z = 1$), $\mathbf{S}_{BCP} = x \mathbf{S}_{ABC}$. -/
theorem triangleAreaVec_affineCombination_snd_thd {A B C : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    triangleAreaVec B C (Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z]) =
      x • triangleAreaVec A B C := by
  rw [← triangleAreaVec_cycle A B C, triangleAreaVec_apply, triangleAreaVec_apply,
    vsub_affineCombination_three_snd hxyz, map_add, map_smul, map_smul, euclideanCross_self,
    smul_zero, add_zero, smul_comm]

/-- For $P = x A + y B + z C$ ($x + y + z = 1$), $\mathbf{S}_{CAP} = y \mathbf{S}_{ABC}$. -/
theorem triangleAreaVec_affineCombination_thd_fst {A B C : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    triangleAreaVec C A (Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z]) =
      y • triangleAreaVec A B C := by
  rw [← triangleAreaVec_cycle₂ A B C, triangleAreaVec_apply, triangleAreaVec_apply,
    vsub_affineCombination_three_thd hxyz, map_add, map_smul, map_smul, euclideanCross_self,
    smul_zero, zero_add, smul_comm]

/-- Scalar area decomposition for $\triangle ABP$:
$\mathrm{vol}_2(A, B, P) = |z| \mathrm{vol}_2(A, B, C)$. -/
theorem norm_triangleAreaVec_affineCombination_fst_snd {A B C : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    Affine.simplexVol ![A, B, Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z]] =
      |z| * Affine.simplexVol ![A, B, C] := by
  rw [← norm_triangleAreaVec_eq_volume, ← norm_triangleAreaVec_eq_volume,
    triangleAreaVec_affineCombination_fst_snd hxyz, norm_smul, Real.norm_eq_abs]

/-- Scalar area decomposition for $\triangle BCP$:
$\mathrm{vol}_2(B, C, P) = |x| \mathrm{vol}_2(A, B, C)$. -/
theorem norm_triangleAreaVec_affineCombination_snd_thd {A B C : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    Affine.simplexVol ![B, C, Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z]] =
      |x| * Affine.simplexVol ![A, B, C] := by
  rw [← norm_triangleAreaVec_eq_volume, ← norm_triangleAreaVec_eq_volume,
    triangleAreaVec_affineCombination_snd_thd hxyz, norm_smul, Real.norm_eq_abs]

/-- Scalar area decomposition for $\triangle CAP$:
$\mathrm{vol}_2(C, A, P) = |y| \mathrm{vol}_2(A, B, C)$. -/
theorem norm_triangleAreaVec_affineCombination_thd_fst {A B C : EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ} (hxyz : x + y + z = 1) :
    Affine.simplexVol ![C, A, Finset.univ.affineCombination ℝ ![A, B, C] ![x, y, z]] =
      |y| * Affine.simplexVol ![A, B, C] := by
  rw [← norm_triangleAreaVec_eq_volume, ← norm_triangleAreaVec_eq_volume,
    triangleAreaVec_affineCombination_thd_fst hxyz, norm_smul, Real.norm_eq_abs]

end AreaVector

section Witnesses

/-- Non-degenerate 3D witness: standard xy-plane right triangle has area vector `(0, 0, 1/2)` and
volume `1/2`. -/
theorem triangleAreaVec_witness_nondegenerate :
    let A : EuclideanSpace ℝ (Fin 3) := 0
    let B : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let C : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    triangleAreaVec A B C = !₂[0, 0, 1 / 2] ∧ Affine.simplexVol ![A, B, C] = 1 / 2 := by
  intro A B C
  have hvec : triangleAreaVec A B C = !₂[0, 0, 1 / 2] := by
    ext i
    fin_cases i <;> simp [triangleAreaVec_apply, A, B, C]
  have hvol : Affine.simplexVol ![A, B, C] = 1 / 2 := by
    rw [← norm_triangleAreaVec_eq_volume, hvec]
    have hsq : ‖(!₂[(0 : ℝ), 0, 1 / 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      norm_num
    have hnonneg : 0 ≤ ‖(!₂[(0 : ℝ), 0, 1 / 2] : EuclideanSpace ℝ (Fin 3))‖ := norm_nonneg _
    exact (sq_eq_sq₀ hnonneg (by norm_num)).mp hsq
  exact ⟨hvec, hvol⟩

/-- Collinear 3D degenerate witness with vanishing `triangleAreaVec`. -/
theorem triangleAreaVec_witness_collinear :
    triangleAreaVec (0 : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0] !₂[2, 0, 0] = 0 := by
  ext i
  fin_cases i <;> simp [triangleAreaVec_apply]

end Witnesses

end EuclideanGeometry

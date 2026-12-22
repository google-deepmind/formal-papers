module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.InnerProductSpace.Projection.GraphSubspace
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Largest Principal Angle, Invertible Distortion, and the Zhu–Knyazev Tangent Formula

This module extends `TauCeti.Analysis.InnerProductSpace.Projection.Gap`,
`TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle`, and
`TauCeti.Analysis.InnerProductSpace.Projection.GraphSubspace` with:

1. **Largest principal angle (`Submodule.maxPrincipalAngle`)**: defined on general real and complex
   inner product spaces as `Real.arcsin (U.projectionGap V) ∈ [0, π / 2]` for subspaces admitting
   orthogonal projections, with symmetry, vanishing, trigonometric identities (`sin`, `cos`, `tan`),
   elementary angle inequalities (`sin θ ≤ θ ≤ tan θ`), and finite-dimensional equal-dimension
   identification with `TauCeti`'s `U.principalAngles V 0` and
   `Real.arcsin (U.directedProjectionGap V)`.
2. **One-dimensional vector angle (`Submodule.vecAngle`)**: defined as the largest principal angle
   between `Submodule.span 𝕜 {x}` and `Submodule.span 𝕜 {u}`, with closed-form sine formula
   `‖x - P_{span u} x‖ / ‖x‖` (for nonzero vectors) and orthogonal-decomposition tangent identity
   `Real.tan (Submodule.vecAngle 𝕜 (u + w) u) = ‖w‖ / ‖u‖` when `⟪u, w⟫_𝕜 = 0` and `u ≠ 0`.
3. **Invertible linear-map distortion of principal angles**: for any continuous linear equivalence
   `T : E ≃L[𝕜] E` and finite-dimensional subspaces `U, V` of equal dimension,
   `sin θ_max(T(U), T(V)) ≤ ‖T‖ * ‖T⁻¹‖ * sin θ_max(U, V)`, together with its one-dimensional
   `vecAngle` specialization and matrix `Matrix.l2CondNumber` specializations (including the
   unit-vector orthogonal-decomposition tangent identity for `U⁻¹`).
4. **Zhu–Knyazev tangent formula (`[Zhu2013, Thm. 3.1]`)**: the Hilbert-space graph-subspace
   identity `Real.tan (U.maxPrincipalAngle (U.graphSubspace X)) = ‖X‖` for every angular operator
   `X`, its matrix block specialization `Real.tan (E_m.maxPrincipalAngle X_col) = ‖B * A⁻¹‖` for
   `fromRows A B` with invertible `A`, and its oblique-basis pseudoinverse form via `Matrix.pinv`.
5. **Nontrivial `[Nontrivial]` witnesses**: concrete `EuclideanSpace 𝕜 (Fin 2)` witnesses
   attaining `maxPrincipalAngle = 0`, `maxPrincipalAngle = π / 4` (`tan = 1`), and
   `maxPrincipalAngle = π / 2`.

## Main declarations

* `Submodule.maxPrincipalAngle`, `Submodule.maxPrincipalAngle_def`,
  `Submodule.maxPrincipalAngle_comm`, `Submodule.maxPrincipalAngle_self`,
  `Submodule.maxPrincipalAngle_nonneg`, `Submodule.maxPrincipalAngle_le_pi_div_two`,
  `Submodule.sin_maxPrincipalAngle`, `Submodule.cos_maxPrincipalAngle`,
  `Submodule.tan_maxPrincipalAngle`, `Submodule.tan_maxPrincipalAngle_of_lt_pi_div_two`,
  `Submodule.maxPrincipalAngle_eq_zero_iff`, `Submodule.maxPrincipalAngle_lt_pi_div_two_iff`,
  `Submodule.maxPrincipalAngle_le_iff`, `Submodule.sin_maxPrincipalAngle_le_maxPrincipalAngle`,
  `Submodule.maxPrincipalAngle_le_tan_maxPrincipalAngle`.
* `Submodule.maxPrincipalAngle_eq_principalAngles_zero`,
  `Submodule.maxPrincipalAngle_eq_arcsin_directedProjectionGap`.
* `Submodule.vecAngle`, `Submodule.vecAngle_def`, `Submodule.vecAngle_comm`,
  `Submodule.vecAngle_self`, `Submodule.sin_vecAngle_eq`,
  `Submodule.vecAngle_add_lt_pi_div_two_of_inner_eq_zero`,
  `Submodule.tan_vecAngle_add_of_inner_eq_zero`.
* `Submodule.sin_maxPrincipalAngle_map_le`, `Submodule.sin_vecAngle_map_le`,
  `Matrix.sin_maxPrincipalAngle_map_toEuclideanLin_le`,
  `Matrix.sin_vecAngle_toEuclideanLin_le`,
  `Matrix.tan_vecAngle_inv_toEuclideanLin_single_of_inner_eq_zero`.
* `Submodule.IsAngularOperator.maxPrincipalAngle_graphSubspace_lt_pi_div_two`,
  `Submodule.IsAngularOperator.tan_maxPrincipalAngle_graphSubspace`,
  `Matrix.maxPrincipalAngle_range_fromRows_lt_pi_div_two`,
  `Matrix.tan_maxPrincipalAngle_range_fromRows`,
  `Matrix.fromRows_pinv_mul_fromCols_eq_one`, `Matrix.fromCols_mul_fromRows_pinv_eq_one`,
  `Matrix.fromRows_pinv_mul`, `Matrix.tan_maxPrincipalAngle_range_fromRows_pinv_mul`.
* `Submodule.maxPrincipalAngle_finTwo_zero_witness`,
  `Submodule.maxPrincipalAngle_finTwo_pi_div_four_witness`,
  `Submodule.maxPrincipalAngle_finTwo_pi_div_two_witness`.

## References

* Mohammad Sababheh, Hamid Reza Moradi, *Numerical Radius Bounds via the Euclidean Operator
  Radius and Norm*, arXiv:2310.03966 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

/-! ### Largest principal angle between subspaces -/

namespace Submodule

section MaxPrincipalAngle

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The largest principal angle `arcsin ‖P_U - P_V‖ ∈ [0, π / 2]` between two subspaces admitting
orthogonal projections. -/
def maxPrincipalAngle : ℝ :=
  Real.arcsin (U.projectionGap V)

/-- Definitional expansion of `Submodule.maxPrincipalAngle`. -/
theorem maxPrincipalAngle_def : U.maxPrincipalAngle V = Real.arcsin (U.projectionGap V) := rfl

/-- Symmetry of the largest principal angle. -/
theorem maxPrincipalAngle_comm : U.maxPrincipalAngle V = V.maxPrincipalAngle U := by
  rw [maxPrincipalAngle_def, maxPrincipalAngle_def, projectionGap_comm]

/-- The largest principal angle of a subspace with itself is zero. -/
@[simp, grind =]
theorem maxPrincipalAngle_self : U.maxPrincipalAngle U = 0 := by
  rw [maxPrincipalAngle_def, projectionGap_self, Real.arcsin_zero]

/-- The largest principal angle is nonnegative. -/
theorem maxPrincipalAngle_nonneg : 0 ≤ U.maxPrincipalAngle V :=
  Real.arcsin_nonneg.2 (U.projectionGap_nonneg V)

/-- The largest principal angle is at most `π / 2`. -/
theorem maxPrincipalAngle_le_pi_div_two : U.maxPrincipalAngle V ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

/-- The sine of the largest principal angle equals the projection gap `‖P_U - P_V‖`. -/
@[simp, grind =]
theorem sin_maxPrincipalAngle : Real.sin (U.maxPrincipalAngle V) = U.projectionGap V :=
  Real.sin_arcsin (by linarith [U.projectionGap_nonneg V]) (U.projectionGap_le_one V)

/-- The cosine of the largest principal angle equals `√(1 - (U.projectionGap V) ^ 2)`. -/
theorem cos_maxPrincipalAngle :
    Real.cos (U.maxPrincipalAngle V) = √(1 - (U.projectionGap V) ^ 2) :=
  Real.cos_arcsin _

/-- The tangent of the largest principal angle equals
`U.projectionGap V / √(1 - (U.projectionGap V) ^ 2)`. When `U.maxPrincipalAngle V < π / 2`, the
denominator is strictly positive (`Submodule.tan_maxPrincipalAngle_of_lt_pi_div_two`). -/
theorem tan_maxPrincipalAngle :
    Real.tan (U.maxPrincipalAngle V) = U.projectionGap V / √(1 - (U.projectionGap V) ^ 2) :=
  Real.tan_arcsin _

/-- When `U.maxPrincipalAngle V < π / 2`, its cosine `√(1 - (U.projectionGap V) ^ 2)` is strictly
positive and its tangent equals `U.projectionGap V / √(1 - (U.projectionGap V) ^ 2)`. -/
theorem tan_maxPrincipalAngle_of_lt_pi_div_two (h : U.maxPrincipalAngle V < Real.pi / 2) :
    0 < √(1 - (U.projectionGap V) ^ 2) ∧
      Real.tan (U.maxPrincipalAngle V) = U.projectionGap V / √(1 - (U.projectionGap V) ^ 2) := by
  have hcos : 0 < Real.cos (U.maxPrincipalAngle V) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [U.maxPrincipalAngle_nonneg V, Real.pi_pos], h⟩
  rw [cos_maxPrincipalAngle] at hcos
  exact ⟨hcos, tan_maxPrincipalAngle U V⟩

/-- The largest principal angle vanishes if and only if the two subspaces coincide. -/
@[simp, grind =]
theorem maxPrincipalAngle_eq_zero_iff : U.maxPrincipalAngle V = 0 ↔ U = V := by
  rw [maxPrincipalAngle_def, Real.arcsin_eq_zero_iff, projectionGap_eq_zero_iff]

/-- The largest principal angle is strictly less than `π / 2` if and only if the projection gap is
strictly less than `1`. -/
theorem maxPrincipalAngle_lt_pi_div_two_iff :
    U.maxPrincipalAngle V < Real.pi / 2 ↔ U.projectionGap V < 1 := by
  have hmem : U.projectionGap V ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [U.projectionGap_nonneg V], U.projectionGap_le_one V⟩
  rw [maxPrincipalAngle_def, Real.arcsin_lt_iff_lt_sin hmem
    ⟨by linarith [Real.pi_pos], le_rfl⟩, Real.sin_pi_div_two]

/-- For `θ ∈ [-π / 2, π / 2]`, `U.maxPrincipalAngle V ≤ θ` if and only if
`U.projectionGap V ≤ Real.sin θ`. -/
theorem maxPrincipalAngle_le_iff {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    U.maxPrincipalAngle V ≤ θ ↔ U.projectionGap V ≤ Real.sin θ := by
  have hmem : U.projectionGap V ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [U.projectionGap_nonneg V], U.projectionGap_le_one V⟩
  rw [maxPrincipalAngle_def, Real.arcsin_le_iff_le_sin hmem hθ]

/-- The sine of the largest principal angle is at most the angle itself. -/
theorem sin_maxPrincipalAngle_le_maxPrincipalAngle :
    Real.sin (U.maxPrincipalAngle V) ≤ U.maxPrincipalAngle V :=
  Real.sin_le (U.maxPrincipalAngle_nonneg V)

/-- When strictly below `π / 2`, the largest principal angle is at most its tangent. -/
theorem maxPrincipalAngle_le_tan_maxPrincipalAngle (h : U.maxPrincipalAngle V < Real.pi / 2) :
    U.maxPrincipalAngle V ≤ Real.tan (U.maxPrincipalAngle V) :=
  Real.le_tan (U.maxPrincipalAngle_nonneg V) h

end MaxPrincipalAngle

section MaxPrincipalAngleFiniteDim

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E)

/-- In a finite-dimensional inner product space, the largest principal angle between subspaces of
equal dimension equals `arcsin (U.directedProjectionGap V)`. -/
theorem maxPrincipalAngle_eq_arcsin_directedProjectionGap
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    U.maxPrincipalAngle V = Real.arcsin (U.directedProjectionGap V) := by
  rw [maxPrincipalAngle_def, projectionGap_eq_directedProjectionGap_of_finrank_eq U V hdim]

/-- In a finite-dimensional inner product space, the largest principal angle between subspaces of
equal dimension coincides with `TauCeti`'s largest principal angle `U.principalAngles V 0`. -/
theorem maxPrincipalAngle_eq_principalAngles_zero
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    U.maxPrincipalAngle V = U.principalAngles V 0 := by
  rw [maxPrincipalAngle_eq_arcsin_directedProjectionGap U V hdim,
    principalAngles_apply, principalSines_zero]

end MaxPrincipalAngleFiniteDim

/-! ### One-dimensional vector angle -/

section VecAngle

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The angle between the one-dimensional subspaces `𝕜 ∙ x` and `𝕜 ∙ u`, defined as their largest
principal angle. -/
def vecAngle (x u : E) : ℝ :=
  (Submodule.span 𝕜 {x}).maxPrincipalAngle (Submodule.span 𝕜 {u})

/-- Definitional expansion of `Submodule.vecAngle`. -/
theorem vecAngle_def (x u : E) :
    vecAngle 𝕜 x u = (Submodule.span 𝕜 {x}).maxPrincipalAngle (Submodule.span 𝕜 {u}) := rfl

/-- Symmetry of the one-dimensional vector angle. -/
theorem vecAngle_comm (x u : E) : vecAngle 𝕜 x u = vecAngle 𝕜 u x :=
  maxPrincipalAngle_comm _ _

/-- The angle between a vector and itself is zero. -/
@[simp, grind =]
theorem vecAngle_self (x : E) : vecAngle 𝕜 x x = 0 :=
  maxPrincipalAngle_self _

/-- The one-dimensional vector angle is nonnegative. -/
theorem vecAngle_nonneg (x u : E) : 0 ≤ vecAngle 𝕜 x u :=
  maxPrincipalAngle_nonneg _ _

/-- The one-dimensional vector angle is at most `π / 2`. -/
theorem vecAngle_le_pi_div_two (x u : E) : vecAngle 𝕜 x u ≤ Real.pi / 2 :=
  maxPrincipalAngle_le_pi_div_two _ _

/-- For nonzero vectors `x` and `u`, the sine of the angle between `𝕜 ∙ x` and `𝕜 ∙ u` equals
`‖x - P_{𝕜 ∙ u} x‖ / ‖x‖`. -/
theorem sin_vecAngle_eq {x u : E} (hx : x ≠ 0) (hu : u ≠ 0) :
    Real.sin (vecAngle 𝕜 x u) = ‖x - (Submodule.span 𝕜 {u}).starProjection x‖ / ‖x‖ := by
  have hdim : Module.finrank 𝕜 (Submodule.span 𝕜 {x}) =
      Module.finrank 𝕜 (Submodule.span 𝕜 {u}) := by
    rw [finrank_span_singleton hx, finrank_span_singleton hu]
  rw [vecAngle_def, sin_maxPrincipalAngle,
    projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hdim]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : (Submodule.span 𝕜 {x}).directedProjectionGap (Submodule.span 𝕜 {u}) ≤
      ‖x - (Submodule.span 𝕜 {u}).starProjection x‖ / ‖x‖ := by
    refine (directedProjectionGap_le_iff _ _ (by positivity)).2 fun y hy ↦ ?_
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
    rw [starProjection_orthogonal_val, map_smul, ← smul_sub, norm_smul, norm_smul]
    have hcalc :
        ‖x - (Submodule.span 𝕜 {u}).starProjection x‖ / ‖x‖ * (‖c‖ * ‖x‖) =
          ‖c‖ * ‖x - (Submodule.span 𝕜 {u}).starProjection x‖ := by
      field_simp [hx_pos.ne']
    exact hcalc.symm.le
  have hge : ‖x - (Submodule.span 𝕜 {u}).starProjection x‖ / ‖x‖ ≤
      (Submodule.span 𝕜 {x}).directedProjectionGap (Submodule.span 𝕜 {u}) := by
    rw [div_le_iff₀ hx_pos]
    have h := (directedProjectionGap_le_iff (Submodule.span 𝕜 {x}) (Submodule.span 𝕜 {u})
      (directedProjectionGap_nonneg _ _)).1 le_rfl x (subset_span (Set.mem_singleton x))
    rwa [starProjection_orthogonal_val] at h
  exact le_antisymm hle hge

private lemma vecAngle_add_aux {u w : E} (hu : u ≠ 0) (hw : ⟪u, w⟫_𝕜 = 0) :
    0 < ‖u + w‖ ∧ ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 ∧
      (Submodule.span 𝕜 {u + w}).projectionGap (Submodule.span 𝕜 {u}) = ‖w‖ / ‖u + w‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hpyth : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) u w hw]
  have huv_ne : u + w ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hpyth; nlinarith [sq_nonneg ‖w‖]
  have hproj : (Submodule.span 𝕜 {u}).starProjection (u + w) = u := by
    rw [map_add, starProjection_eq_self_iff.2 (subset_span (Set.mem_singleton u)),
      (starProjection_apply_eq_zero_iff _).2 (mem_orthogonal_singleton_iff_inner_right.2 hw),
      add_zero]
  refine ⟨norm_pos_iff.mpr huv_ne, hpyth, ?_⟩
  rw [← sin_maxPrincipalAngle, ← vecAngle_def, sin_vecAngle_eq 𝕜 huv_ne hu, hproj,
    add_sub_cancel_left]

/-- If `w ⟂ u` and `u ≠ 0`, then `u + w` makes an angle strictly less than `π / 2` with `u`. -/
theorem vecAngle_add_lt_pi_div_two_of_inner_eq_zero {u w : E} (hu : u ≠ 0) (hw : ⟪u, w⟫_𝕜 = 0) :
    vecAngle 𝕜 (u + w) u < Real.pi / 2 := by
  obtain ⟨huv_pos, hpyth, hgap⟩ := vecAngle_add_aux 𝕜 hu hw
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [vecAngle_def, maxPrincipalAngle_lt_pi_div_two_iff, hgap, div_lt_one huv_pos]
  exact (sq_lt_sq₀ (norm_nonneg w) huv_pos.le).1 (by nlinarith)

/-- **Orthogonal-decomposition tangent formula for one-dimensional subspaces**: if `⟪u, w⟫_𝕜 = 0`
and `u ≠ 0`, then `Real.tan (Submodule.vecAngle 𝕜 (u + w) u) = ‖w‖ / ‖u‖`. -/
theorem tan_vecAngle_add_of_inner_eq_zero {u w : E} (hu : u ≠ 0) (hw : ⟪u, w⟫_𝕜 = 0) :
    Real.tan (vecAngle 𝕜 (u + w) u) = ‖w‖ / ‖u‖ := by
  obtain ⟨huv_pos, hpyth, hgap⟩ := vecAngle_add_aux 𝕜 hu hw
  rw [vecAngle_def, tan_maxPrincipalAngle, hgap]
  have hsub : 1 - (‖w‖ / ‖u + w‖) ^ 2 = (‖u‖ / ‖u + w‖) ^ 2 := by
    rw [div_pow, div_pow, one_sub_div (pow_pos huv_pos 2).ne']; congr 1; linarith
  rw [hsub, Real.sqrt_sq (by positivity), div_div_div_cancel_right₀ huv_pos.ne']

end VecAngle

/-! ### Invertible linear-map distortion of principal angles -/

section InvertibleDistortion

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Invertible distortion of largest principal angles**: for any continuous linear equivalence
`T : E ≃L[𝕜] E` and finite-dimensional subspaces `U, V` of equal dimension,
`sin θ_max(T(U), T(V)) ≤ ‖T‖ * ‖T⁻¹‖ * sin θ_max(U, V)`. -/
theorem sin_maxPrincipalAngle_map_le (T : E ≃L[𝕜] E) (U V : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    Real.sin ((U.map (T : E →ₗ[𝕜] E)).maxPrincipalAngle (V.map (T : E →ₗ[𝕜] E))) ≤
      ‖(T : E →L[𝕜] E)‖ * ‖(T.symm : E →L[𝕜] E)‖ * Real.sin (U.maxPrincipalAngle V) := by
  have hdim_map : Module.finrank 𝕜 (U.map (T : E →ₗ[𝕜] E)) =
      Module.finrank 𝕜 (V.map (T : E →ₗ[𝕜] E)) := by
    rw [LinearEquiv.finrank_map_eq T.toLinearEquiv U, LinearEquiv.finrank_map_eq T.toLinearEquiv V,
      hdim]
  rw [sin_maxPrincipalAngle, sin_maxPrincipalAngle,
    projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hdim_map,
    projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hdim]
  have hnonneg : 0 ≤ ‖(T : E →L[𝕜] E)‖ * ‖(T.symm : E →L[𝕜] E)‖ * U.directedProjectionGap V :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (directedProjectionGap_nonneg U V)
  refine (directedProjectionGap_le_iff _ _ hnonneg).2 fun y hy ↦ ?_
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hy
  let v : E := V.starProjection u
  have hTv : T v ∈ V.map (T : E →ₗ[𝕜] E) :=
    Submodule.mem_map.2 ⟨v, V.starProjection_apply_mem u, rfl⟩
  have hmin : ‖(V.map (T : E →ₗ[𝕜] E))ᗮ.starProjection (T u)‖ ≤ ‖T u - T v‖ := by
    rw [starProjection_orthogonal_val, starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      (⟨T v, hTv⟩ : V.map (T : E →ₗ[𝕜] E))
  have hT_sub : ‖T u - T v‖ ≤ ‖(T : E →L[𝕜] E)‖ * ‖Vᗮ.starProjection u‖ := by
    rw [← map_sub, ← starProjection_orthogonal_val (K := V) u]
    exact (T : E →L[𝕜] E).le_opNorm _
  have hgap_u : ‖Vᗮ.starProjection u‖ ≤ U.directedProjectionGap V * ‖u‖ :=
    (directedProjectionGap_le_iff U V (directedProjectionGap_nonneg U V)).1 le_rfl u hu
  have hu_le : ‖u‖ ≤ ‖(T.symm : E →L[𝕜] E)‖ * ‖T u‖ := by
    have h := (T.symm : E →L[𝕜] E).le_opNorm (T u)
    rwa [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
  calc
    ‖(V.map (T : E →ₗ[𝕜] E))ᗮ.starProjection (T u)‖ ≤ ‖T u - T v‖ := hmin
    _ ≤ ‖(T : E →L[𝕜] E)‖ * ‖Vᗮ.starProjection u‖ := hT_sub
    _ ≤ ‖(T : E →L[𝕜] E)‖ * (U.directedProjectionGap V * ‖u‖) := by gcongr
    _ ≤ ‖(T : E →L[𝕜] E)‖ * (U.directedProjectionGap V *
          (‖(T.symm : E →L[𝕜] E)‖ * ‖T u‖)) := by gcongr; exact directedProjectionGap_nonneg U V
    _ = ‖(T : E →L[𝕜] E)‖ * ‖(T.symm : E →L[𝕜] E)‖ * U.directedProjectionGap V * ‖T u‖ := by ring

/-- **Invertible distortion of one-dimensional vector angles**: for any continuous linear
equivalence `T : E ≃L[𝕜] E` and nonzero vectors `x, u ∈ E`,
`sin (vecAngle 𝕜 (T x) (T u)) ≤ ‖T‖ * ‖T⁻¹‖ * sin (vecAngle 𝕜 x u)`. -/
theorem sin_vecAngle_map_le (T : E ≃L[𝕜] E) {x u : E} (hx : x ≠ 0) (hu : u ≠ 0) :
    Real.sin (vecAngle 𝕜 (T x) (T u)) ≤
      ‖(T : E →L[𝕜] E)‖ * ‖(T.symm : E →L[𝕜] E)‖ * Real.sin (vecAngle 𝕜 x u) := by
  have hdim : Module.finrank 𝕜 (Submodule.span 𝕜 {x}) =
      Module.finrank 𝕜 (Submodule.span 𝕜 {u}) := by
    rw [finrank_span_singleton hx, finrank_span_singleton hu]
  have hmap : ∀ v : E, (Submodule.span 𝕜 {v}).map (T : E →ₗ[𝕜] E) = Submodule.span 𝕜 {T v} :=
    fun v ↦ by rw [Submodule.map_span, Set.image_singleton]; rfl
  simpa only [vecAngle_def, hmap] using
    sin_maxPrincipalAngle_map_le T (Submodule.span 𝕜 {x}) (Submodule.span 𝕜 {u}) hdim

end InvertibleDistortion

/-! ### Abstract Zhu–Knyazev graph-subspace tangent theorem -/

section GraphSubspaceTangent

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {U : Submodule 𝕜 E} [U.HasOrthogonalProjection] {X : E →L[𝕜] E}

namespace IsAngularOperator

/-- The largest principal angle between `U` and a graph subspace `U.graphSubspace X` of an angular
operator `X` is strictly less than `π / 2`. -/
theorem maxPrincipalAngle_graphSubspace_lt_pi_div_two (hX : U.IsAngularOperator X)
    [(U.graphSubspace X).HasOrthogonalProjection] :
    U.maxPrincipalAngle (U.graphSubspace X) < Real.pi / 2 :=
  (maxPrincipalAngle_lt_pi_div_two_iff U (U.graphSubspace X)).2
    hX.projectionGap_graphSubspace_lt_one

/-- **Abstract Zhu–Knyazev tangent theorem**: for any angular operator `X` from `U` to `Uᗮ`,
the tangent of the largest principal angle between `U` and `U.graphSubspace X` equals `‖X‖`. -/
theorem tan_maxPrincipalAngle_graphSubspace (hX : U.IsAngularOperator X)
    [(U.graphSubspace X).HasOrthogonalProjection] :
    Real.tan (U.maxPrincipalAngle (U.graphSubspace X)) = ‖X‖ := by
  rw [tan_maxPrincipalAngle, hX.projectionGap_graphSubspace]
  have hden_pos : 0 < √(1 + ‖X‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : 1 - (‖X‖ / √(1 + ‖X‖ ^ 2)) ^ 2 = (1 / √(1 + ‖X‖ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
      one_sub_div (by positivity : (1 + ‖X‖ ^ 2 : ℝ) ≠ 0)]
    ring
  rw [hsq, Real.sqrt_sq (by positivity), div_div_div_cancel_right₀ hden_pos.ne', div_one]

end IsAngularOperator

end GraphSubspaceTangent

end Submodule

/-! ### Matrix specializations: condition-number distortion and block Zhu–Knyazev formulas -/

namespace Matrix

open scoped Matrix.Norms.L2Operator

section MatrixDistortion

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma opNorm_toEuclideanCLE_symm {U : Matrix n n 𝕜} (hU : U.det ≠ 0) :
    ‖((U.toEuclideanCLE hU).symm : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n)‖ = ‖U⁻¹‖ := by
  rw [show ((U.toEuclideanCLE hU).symm : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) U⁻¹ from
        ContinuousLinearMap.ext fun y ↦ by
          rw [ContinuousLinearEquiv.coe_coe, Matrix.toEuclideanCLE_symm_apply,
            Matrix.toEuclideanCLM_apply],
    Matrix.l2_opNorm_toEuclideanCLM]

/-- **Condition-number distortion of largest principal angles**: for any invertible square matrix
`A : Matrix n n 𝕜` and subspaces `U, V ⊆ EuclideanSpace 𝕜 n` of equal dimension,
`sin θ_max(A(U), A(V)) ≤ A.l2CondNumber * sin θ_max(U, V)`. -/
theorem sin_maxPrincipalAngle_map_toEuclideanLin_le {A : Matrix n n 𝕜} (hA : IsUnit A)
    (U V : Submodule 𝕜 (EuclideanSpace 𝕜 n)) (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    Real.sin ((U.map (Matrix.toEuclideanLin A)).maxPrincipalAngle
        (V.map (Matrix.toEuclideanLin A))) ≤
      A.l2CondNumber * Real.sin (U.maxPrincipalAngle V) := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
  have hlin : (A.toEuclideanCLE hdet : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) =
      Matrix.toEuclideanLin A :=
    LinearMap.ext (A.toEuclideanCLE_apply hdet)
  have h := Submodule.sin_maxPrincipalAngle_map_le (A.toEuclideanCLE hdet) U V hdim
  rwa [hlin, Matrix.coe_toEuclideanCLE, Matrix.l2_opNorm_toEuclideanCLM,
    opNorm_toEuclideanCLE_symm hdet, ← Matrix.l2CondNumber_def] at h

/-- **Condition-number distortion of one-dimensional vector angles**: for any invertible square
matrix `A : Matrix n n 𝕜` and nonzero vectors `x, u : EuclideanSpace 𝕜 n`,
`sin (vecAngle 𝕜 (A x) (A u)) ≤ A.l2CondNumber * sin (vecAngle 𝕜 x u)`. -/
theorem sin_vecAngle_toEuclideanLin_le {A : Matrix n n 𝕜} (hA : IsUnit A)
    {x u : EuclideanSpace 𝕜 n} (hx : x ≠ 0) (hu : u ≠ 0) :
    Real.sin (Submodule.vecAngle 𝕜 (Matrix.toEuclideanLin A x) (Matrix.toEuclideanLin A u)) ≤
      A.l2CondNumber * Real.sin (Submodule.vecAngle 𝕜 x u) := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
  have h := Submodule.sin_vecAngle_map_le (A.toEuclideanCLE hdet) hx hu
  rwa [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply, Matrix.coe_toEuclideanCLE,
    Matrix.l2_opNorm_toEuclideanCLM, opNorm_toEuclideanCLE_symm hdet,
    ← Matrix.l2CondNumber_def] at h

/-- **Tangent formula for an oblique coordinate decomposition**: if `A⁻¹ x = e_i + w` where
`e_i = EuclideanSpace.single i (1 : 𝕜)` and `⟪e_i, w⟫_𝕜 = 0`, then
`Real.tan (Submodule.vecAngle 𝕜 (A⁻¹ x) e_i) = ‖w‖`. -/
theorem tan_vecAngle_inv_toEuclideanLin_single_of_inner_eq_zero (A : Matrix n n 𝕜)
    {x w : EuclideanSpace 𝕜 n} {i : n}
    (hx : Matrix.toEuclideanLin A⁻¹ x = EuclideanSpace.single i (1 : 𝕜) + w)
    (hw : ⟪EuclideanSpace.single i (1 : 𝕜), w⟫_𝕜 = 0) :
    Real.tan (Submodule.vecAngle 𝕜 (Matrix.toEuclideanLin A⁻¹ x)
      (EuclideanSpace.single i (1 : 𝕜))) = ‖w‖ := by
  have he_norm : ‖EuclideanSpace.single i (1 : 𝕜)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have he_ne : EuclideanSpace.single i (1 : 𝕜) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he_norm; exact zero_ne_one he_norm
  rw [hx, Submodule.tan_vecAngle_add_of_inner_eq_zero 𝕜 he_ne hw, he_norm, div_one]

end MatrixDistortion

section BlockZhuKnyazev

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k]

/-- Coordinate projection `EuclideanSpace 𝕜 (m ⊕ k) →L[𝕜] EuclideanSpace 𝕜 m` onto the left
summand `m`. -/
private def projInlCLM : EuclideanSpace 𝕜 (m ⊕ k) →L[𝕜] EuclideanSpace 𝕜 m :=
  ({ toFun := fun z ↦ WithLp.toLp 2 (fun i : m ↦ z.ofLp (Sum.inl i))
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace 𝕜 (m ⊕ k) →ₗ[𝕜] EuclideanSpace 𝕜 m).toContinuousLinearMap

/-- Isometric coordinate inclusion `EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 (m ⊕ k)` into the
left summand `m`. -/
private def inclInlCLM : EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 (m ⊕ k) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (Sum.elim v.ofLp 0)
     map_add' := fun _ _ ↦ by ext (_ | _) <;> simp
     map_smul' := fun _ _ ↦ by ext (_ | _) <;> simp } :
    EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 (m ⊕ k)).toContinuousLinearMap

/-- Isometric coordinate inclusion `EuclideanSpace 𝕜 k →L[𝕜] EuclideanSpace 𝕜 (m ⊕ k)` into the
right summand `k`. -/
private def inclInrCLM : EuclideanSpace 𝕜 k →L[𝕜] EuclideanSpace 𝕜 (m ⊕ k) :=
  ({ toFun := fun w ↦ WithLp.toLp 2 (Sum.elim 0 w.ofLp)
     map_add' := fun _ _ ↦ by ext (_ | _) <;> simp
     map_smul' := fun _ _ ↦ by ext (_ | _) <;> simp } :
    EuclideanSpace 𝕜 k →ₗ[𝕜] EuclideanSpace 𝕜 (m ⊕ k)).toContinuousLinearMap

omit [Fintype k] in
private lemma mem_range_fromRows_one_zero_iff (z : EuclideanSpace 𝕜 (m ⊕ k)) :
    z ∈ LinearMap.range
        (Matrix.toEuclideanLin (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜))) ↔
      ∀ j : k, z.ofLp (Sum.inr j) = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromRows_mulVec]
  · intro hz
    refine ⟨WithLp.toLp 2 (fun i : m ↦ z.ofLp (Sum.inl i)), ?_⟩
    ext (_ | j)
    · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromRows_mulVec]
    · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromRows_mulVec, hz j]

private lemma mem_orthogonal_range_fromRows_one_zero_iff (z : EuclideanSpace 𝕜 (m ⊕ k)) :
    z ∈ (LinearMap.range
        (Matrix.toEuclideanLin (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜))))ᗮ ↔
      ∀ i : m, z.ofLp (Sum.inl i) = 0 := by
  classical
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hz i
    let e : EuclideanSpace 𝕜 (m ⊕ k) := EuclideanSpace.single (Sum.inl i) (1 : 𝕜)
    have he : e ∈ LinearMap.range
        (Matrix.toEuclideanLin (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜))) :=
      (mem_range_fromRows_one_zero_iff e).2 fun j ↦ by simp [e, EuclideanSpace.single]
    simpa [e, EuclideanSpace.inner_single_left] using hz e he
  · intro hz y hy
    rw [mem_range_fromRows_one_zero_iff] at hy
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    have h1 : ∑ i : m, ⟪y.ofLp (Sum.inl i), z.ofLp (Sum.inl i)⟫_𝕜 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hz i, inner_zero_right]
    have h2 : ∑ j : k, ⟪y.ofLp (Sum.inr j), z.ofLp (Sum.inr j)⟫_𝕜 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hy j, inner_zero_left]
    rw [h1, h2, add_zero]

/-- The block angular operator `X_M : EuclideanSpace 𝕜 (m ⊕ k) →L[𝕜] EuclideanSpace 𝕜 (m ⊕ k)`
associated to `M : Matrix k m 𝕜`, mapping `(u, v) ↦ (0, M u)`. -/
private def blockAngularOp (M : Matrix k m 𝕜) :
    EuclideanSpace 𝕜 (m ⊕ k) →L[𝕜] EuclideanSpace 𝕜 (m ⊕ k) :=
  inclInrCLM ∘L (Matrix.toEuclideanLin M).toContinuousLinearMap ∘L projInlCLM

private lemma isAngularOperator_blockAngularOp (M : Matrix k m 𝕜) :
    (LinearMap.range
        (Matrix.toEuclideanLin
          (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜)))).IsAngularOperator
      (blockAngularOp M) := by
  rw [Submodule.isAngularOperator_iff]
  refine ⟨fun z hz ↦ ?_, fun z ↦
    (mem_orthogonal_range_fromRows_one_zero_iff _).2 fun i ↦ by simp [blockAngularOp, inclInrCLM]⟩
  rw [mem_orthogonal_range_fromRows_one_zero_iff] at hz
  have hp : projInlCLM z = 0 := by ext i; exact hz i
  simp [blockAngularOp, hp]

private lemma opNorm_blockAngularOp (M : Matrix k m 𝕜) :
    ‖blockAngularOp M‖ = ‖M‖ := by
  have hnorm_inclInr : ∀ w : EuclideanSpace 𝕜 k,
      ‖inclInrCLM (𝕜 := 𝕜) (m := m) (k := k) w‖ = ‖w‖ := fun w ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      simp [inclInrCLM, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have hnorm_proj : ∀ z : EuclideanSpace 𝕜 (m ⊕ k),
      ‖projInlCLM (𝕜 := 𝕜) (m := m) (k := k) z‖ ≤ ‖z‖ := fun z ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      simp only [projInlCLM, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
        LinearMap.coe_toContinuousLinearMap']
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnorm_inclInl : ∀ v : EuclideanSpace 𝕜 m,
      ‖inclInlCLM (𝕜 := 𝕜) (m := m) (k := k) v‖ = ‖v‖ := fun v ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      simp [inclInlCLM, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have hproj_incl : ∀ v : EuclideanSpace 𝕜 m,
      projInlCLM (inclInlCLM (𝕜 := 𝕜) (m := m) (k := k) v) = v := fun v ↦ by
    ext i; rfl
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun z ↦ ?_
    change ‖inclInrCLM ((Matrix.toEuclideanLin M).toContinuousLinearMap (projInlCLM z))‖ ≤
      ‖M‖ * ‖z‖
    rw [hnorm_inclInr]
    exact (M.l2_opNorm_mulVec (projInlCLM z)).trans
      (mul_le_mul_of_nonneg_left (hnorm_proj z) (norm_nonneg M))
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h1 : ‖((Matrix.toEuclideanLin (𝕜 := 𝕜) (m := k) (n := m)).trans
        LinearMap.toContinuousLinearMap M) v‖ = ‖blockAngularOp M (inclInlCLM v)‖ := by
      change ‖(Matrix.toEuclideanLin M).toContinuousLinearMap v‖ =
        ‖inclInrCLM ((Matrix.toEuclideanLin M).toContinuousLinearMap (projInlCLM (inclInlCLM v)))‖
      rw [hproj_incl, hnorm_inclInr]
    rw [h1, ← hnorm_inclInl v]
    exact (blockAngularOp M).le_opNorm (inclInlCLM v)

private lemma toEuclideanLin_fromRows_one_zero_eq_inclInl (v : EuclideanSpace 𝕜 m) :
    Matrix.toEuclideanLin (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜)) v =
      inclInlCLM v := by
  ext (_ | j) <;>
    simp [inclInlCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromRows_mulVec]

private lemma range_fromRows_eq_graphSubspace {A : Matrix m m 𝕜} (hA : IsUnit A)
    (B : Matrix k m 𝕜) :
    LinearMap.range (Matrix.toEuclideanLin (Matrix.fromRows A B)) =
      (LinearMap.range
          (Matrix.toEuclideanLin
            (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜)))).graphSubspace
        (blockAngularOp (B * A⁻¹)) := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  ext z
  rw [Submodule.mem_graphSubspace]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨inclInlCLM (Matrix.toEuclideanLin A x),
      ⟨Matrix.toEuclideanLin A x, toEuclideanLin_fromRows_one_zero_eq_inclInl _⟩, ?_⟩
    ext (_ | j)
    · simp [blockAngularOp, inclInlCLM, inclInrCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.fromRows_mulVec]
    · change 0 + ((B * A⁻¹) *ᵥ (A *ᵥ x.ofLp)) j = (B *ᵥ x.ofLp) j
      rw [zero_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdetA,
        Matrix.mul_one]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [toEuclideanLin_fromRows_one_zero_eq_inclInl]
    refine ⟨Matrix.toEuclideanLin A⁻¹ v, ?_⟩
    ext (_ | j)
    · change (A *ᵥ (A⁻¹ *ᵥ v.ofLp)) _ = v.ofLp _ + 0
      rw [add_zero, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
    · change (B *ᵥ (A⁻¹ *ᵥ v.ofLp)) j = 0 + ((B * A⁻¹) *ᵥ v.ofLp) j
      rw [zero_add, Matrix.mulVec_mulVec]

private lemma maxPrincipalAngle_congr_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (U V₁ V₂ : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (h : V₁ = V₂) :
    U.maxPrincipalAngle V₁ = U.maxPrincipalAngle V₂ := by
  subst h
  rfl

private lemma maxPrincipalAngle_range_fromRows_eq_graphSubspace {A : Matrix m m 𝕜} (hA : IsUnit A)
    (B : Matrix k m 𝕜) :
    (LinearMap.range
        (Matrix.toEuclideanLin
          (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜)))).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin (Matrix.fromRows A B))) =
    (LinearMap.range
        (Matrix.toEuclideanLin
          (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜)))).maxPrincipalAngle
      ((LinearMap.range
          (Matrix.toEuclideanLin
            (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜)))).graphSubspace
        (blockAngularOp (B * A⁻¹))) :=
  maxPrincipalAngle_congr_right _ _ _ (range_fromRows_eq_graphSubspace hA B)

/-- **Block Zhu–Knyazev acute-angle criterion**: for `A : Matrix m m 𝕜` with `IsUnit A` and any
`B : Matrix k m 𝕜`, the largest principal angle between the first-block coordinate subspace
`range (fromRows 1 0)` and `range (fromRows A B)` is strictly less than `π / 2`. -/
theorem maxPrincipalAngle_range_fromRows_lt_pi_div_two {A : Matrix m m 𝕜} (hA : IsUnit A)
    (B : Matrix k m 𝕜) :
    (LinearMap.range
        (Matrix.toEuclideanLin
          (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜)))).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin (Matrix.fromRows A B))) < Real.pi / 2 := by
  rw [maxPrincipalAngle_range_fromRows_eq_graphSubspace hA B]
  exact (isAngularOperator_blockAngularOp (B * A⁻¹)).maxPrincipalAngle_graphSubspace_lt_pi_div_two

/-- **Matrix Zhu–Knyazev tangent formula (`[Zhu2013, Thm. 3.1]`)**: for `A : Matrix m m 𝕜` with
`IsUnit A` and `B : Matrix k m 𝕜`, the tangent of the largest principal angle between the
first-block coordinate subspace `range (fromRows 1 0)` and `range (fromRows A B)` equals
`‖B * A⁻¹‖` under `Matrix.Norms.L2Operator`. -/
theorem tan_maxPrincipalAngle_range_fromRows {A : Matrix m m 𝕜} (hA : IsUnit A)
    (B : Matrix k m 𝕜) :
    Real.tan
      ((LinearMap.range
          (Matrix.toEuclideanLin
            (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜)))).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin (Matrix.fromRows A B)))) = ‖B * A⁻¹‖ := by
  rw [maxPrincipalAngle_range_fromRows_eq_graphSubspace hA B,
    (isAngularOperator_blockAngularOp (B * A⁻¹)).tan_maxPrincipalAngle_graphSubspace,
    opNorm_blockAngularOp]

end BlockZhuKnyazev

/-! ### Oblique-basis pseudoinverse form of the Zhu–Knyazev tangent formula -/

section ObliqueBasisPinv

open scoped ComplexOrder

variable {𝕜 n m k : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k]

/-- For full-column-rank `U₁ : Matrix n m 𝕜` (`IsUnit (U₁ᴴ * U₁)`) and orthonormal
`U₂ : Matrix n k 𝕜` (`U₂ᴴ * U₂ = 1`) with mutually orthogonal column spaces (`U₁ᴴ * U₂ = 0`),
the stacked pseudoinverse `fromRows U₁.pinv U₂.pinv` is a left inverse of `fromCols U₁ U₂`. -/
theorem fromRows_pinv_mul_fromCols_eq_one {U₁ : Matrix n m 𝕜} {U₂ : Matrix n k 𝕜}
    (hU₁ : IsUnit (U₁ᴴ * U₁)) (hU₂ : U₂ᴴ * U₂ = 1) (h12 : U₁ᴴ * U₂ = 0) :
    Matrix.fromRows U₁.pinv U₂.pinv * Matrix.fromCols U₁ U₂ = 1 := by
  have h1_inj : Function.Injective U₁.mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U₁).1 hU₁
  have h2_inj : Function.Injective U₂.mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U₂).1 (hU₂ ▸ isUnit_one)
  have h1_pinv : U₁.pinv = (U₁ᴴ * U₁)⁻¹ * U₁ᴴ := Matrix.pinv_eq_of_mulVec_injective h1_inj
  have h2_pinv : U₂.pinv = U₂ᴴ := by
    rw [Matrix.pinv_eq_of_mulVec_injective h2_inj, hU₂, inv_one, Matrix.one_mul]
  have hdet1 : IsUnit (U₁ᴴ * U₁).det := (Matrix.isUnit_iff_isUnit_det _).1 hU₁
  have h21 : U₂ᴴ * U₁ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose h12
  rw [Matrix.fromRows_mul_fromCols, h1_pinv, h2_pinv,
    show (U₁ᴴ * U₁)⁻¹ * U₁ᴴ * U₁ = 1 by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet1],
    show (U₁ᴴ * U₁)⁻¹ * U₁ᴴ * U₂ = 0 by rw [Matrix.mul_assoc, h12, Matrix.mul_zero], h21, hU₂]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- When `n` is equivalent to `m ⊕ k`, under the same column-orthogonality hypotheses,
`fromRows U₁.pinv U₂.pinv` is also a right inverse of `fromCols U₁ U₂`. -/
theorem fromCols_mul_fromRows_pinv_eq_one [DecidableEq n] (e : n ≃ m ⊕ k)
    {U₁ : Matrix n m 𝕜} {U₂ : Matrix n k 𝕜}
    (hU₁ : IsUnit (U₁ᴴ * U₁)) (hU₂ : U₂ᴴ * U₂ = 1) (h12 : U₁ᴴ * U₂ = 0) :
    Matrix.fromCols U₁ U₂ * Matrix.fromRows U₁.pinv U₂.pinv = 1 :=
  (Matrix.fromCols_mul_fromRows_eq_one_comm e U₁ U₂ U₁.pinv U₂.pinv).2
    (fromRows_pinv_mul_fromCols_eq_one hU₁ hU₂ h12)

omit [DecidableEq m] [DecidableEq k] in
/-- Block row multiplication of the stacked pseudoinverse `fromRows U₁.pinv U₂.pinv` with any
matrix `X : Matrix n m 𝕜`. -/
theorem fromRows_pinv_mul (U₁ : Matrix n m 𝕜) (U₂ : Matrix n k 𝕜) (X : Matrix n m 𝕜) :
    Matrix.fromRows U₁.pinv U₂.pinv * X = Matrix.fromRows (U₁.pinv * X) (U₂.pinv * X) :=
  Matrix.fromRows_mul U₁.pinv U₂.pinv X

omit [DecidableEq k] in
/-- **Oblique-basis Zhu–Knyazev tangent formula**: for `U₁ : Matrix n m 𝕜`, `U₂ : Matrix n k 𝕜`,
and `X : Matrix n m 𝕜`, whenever `IsUnit (U₁.pinv * X)`, the tangent of the largest principal angle
between the first-block coordinate subspace `range (fromRows 1 0)` and
`range ((fromRows U₁.pinv U₂.pinv * X).toEuclideanLin)` equals
`‖(U₂.pinv * X) * (U₁.pinv * X)⁻¹‖`. -/
theorem tan_maxPrincipalAngle_range_fromRows_pinv_mul {U₁ : Matrix n m 𝕜} {U₂ : Matrix n k 𝕜}
    {X : Matrix n m 𝕜} (hX : IsUnit (U₁.pinv * X)) :
    Real.tan
      ((LinearMap.range
          (Matrix.toEuclideanLin
            (Matrix.fromRows (1 : Matrix m m 𝕜) (0 : Matrix k m 𝕜)))).maxPrincipalAngle
        (LinearMap.range
          (Matrix.toEuclideanLin (Matrix.fromRows U₁.pinv U₂.pinv * X)))) =
      ‖(U₂.pinv * X) * (U₁.pinv * X)⁻¹‖ := by
  rw [fromRows_pinv_mul, tan_maxPrincipalAngle_range_fromRows hX]

end ObliqueBasisPinv

end Matrix

/-! ### Nontrivial `Fin 2` witnesses -/

namespace Submodule

section Witnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Nontrivial `Fin 2` witness with `maxPrincipalAngle = 0` (`U = V = 𝕜 ∙ e₀`). -/
theorem maxPrincipalAngle_finTwo_zero_witness :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
    (Submodule.span 𝕜 {e₀}).maxPrincipalAngle (Submodule.span 𝕜 {e₀}) = 0 :=
  maxPrincipalAngle_self _

/-- Nontrivial `Fin 2` witness with `maxPrincipalAngle = π / 4` and `tan = 1`: the lines spanned by
`e₀` and `e₀ + e₁` in `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem maxPrincipalAngle_finTwo_pi_div_four_witness :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
    (Submodule.span 𝕜 {e₀}).maxPrincipalAngle (Submodule.span 𝕜 {e₀ + e₁}) = Real.pi / 4 ∧
      Real.tan ((Submodule.span 𝕜 {e₀}).maxPrincipalAngle (Submodule.span 𝕜 {e₀ + e₁})) = 1 := by
  dsimp only
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
  have horth : ⟪e₀, e₁⟫_𝕜 = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have htan : Real.tan ((Submodule.span 𝕜 {e₀}).maxPrincipalAngle
      (Submodule.span 𝕜 {e₀ + e₁})) = 1 := by
    rw [maxPrincipalAngle_comm, ← vecAngle_def,
      tan_vecAngle_add_of_inner_eq_zero 𝕜 he₀_ne horth, he₁_norm, he₀_norm, div_one]
  have hlt : (Submodule.span 𝕜 {e₀}).maxPrincipalAngle (Submodule.span 𝕜 {e₀ + e₁}) <
      Real.pi / 2 := by
    rw [maxPrincipalAngle_comm, ← vecAngle_def]
    exact vecAngle_add_lt_pi_div_two_of_inner_eq_zero 𝕜 he₀_ne horth
  have hge : -(Real.pi / 2) <
      (Submodule.span 𝕜 {e₀}).maxPrincipalAngle (Submodule.span 𝕜 {e₀ + e₁}) := by
    linarith [maxPrincipalAngle_nonneg (Submodule.span 𝕜 {e₀}) (Submodule.span 𝕜 {e₀ + e₁}),
      Real.pi_pos]
  exact ⟨by
    have h := congrArg Real.arctan htan
    rwa [Real.arctan_tan hge hlt, Real.arctan_one] at h, htan⟩

/-- Nontrivial `Fin 2` witness with `maxPrincipalAngle = π / 2`: the orthogonal coordinate lines
`𝕜 ∙ e₀` and `𝕜 ∙ e₁` in `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem maxPrincipalAngle_finTwo_pi_div_two_witness :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
    (Submodule.span 𝕜 {e₀}).maxPrincipalAngle (Submodule.span 𝕜 {e₁}) = Real.pi / 2 := by
  dsimp only
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
  have he₁_ne : e₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₁_norm; exact zero_ne_one he₁_norm
  have horth : ⟪e₁, e₀⟫_𝕜 = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have hproj : (Submodule.span 𝕜 {e₁}).starProjection e₀ = 0 :=
    (starProjection_apply_eq_zero_iff _).2 (mem_orthogonal_singleton_iff_inner_right.2 horth)
  have hgap : (Submodule.span 𝕜 {e₀}).projectionGap (Submodule.span 𝕜 {e₁}) = 1 := by
    rw [← sin_maxPrincipalAngle, ← vecAngle_def, sin_vecAngle_eq 𝕜 he₀_ne he₁_ne, hproj,
      sub_zero, he₀_norm, div_one]
  rw [maxPrincipalAngle_def, hgap, Real.arcsin_one]

end Witnesses

end Submodule

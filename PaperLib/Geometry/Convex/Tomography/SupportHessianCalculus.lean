module

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Trace
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Calculus and Matrix Algebra for Smooth Support Functions in `ℝ³`

This module provides coordinate-free calculus and linear-algebra tools for twice continuously
differentiable positively 1-homogeneous convex support functions on `EuclideanSpace ℝ (Fin 3)`:

- Sphere surface area (`toSphere_fin_three_real`: `4 * Real.pi`) and antipodal invariance of the
  spherical integral (`integral_toSphere_neg`).
- Derivatives of the Euclidean norm and radial unit vector `x ↦ ‖x‖⁻¹ • x` in terms of the
  orthogonal projection `orthProjCLM u`.
- Coordinate-free elementary symmetric invariants `trace1 T = tr(T)` and
  `trace2 T = (1 / 2) * (tr(T)^2 - tr(T^2))`, their continuity, their matrix algebra under
  orthonormal bases adapted to `u ∈ S²` (`trace_and_det_algebra`), and positivity under tangential
  uniform convexity (`trace_pos_of_posDef`).
- Euler homogeneity identities, gradient/Hessian convexity bounds, the dual convex body
  `supportBody`, and unique support attainment for smooth support functions.

## Main declarations

- `ConvexBody.toSphere_fin_three_real`: surface area of the unit sphere `S²` equals `4 * π`.
- `ConvexBody.integral_toSphere_neg`: antipodal invariance of integrals over `S²`.
- `ConvexBody.orthProjCLM`: orthogonal projection onto `uᗮ` (`v ↦ v - ⟪u, v⟫ • u`).
- `ConvexBody.trace1`, `ConvexBody.trace2`: coordinate-free trace invariants on `E3 →L[ℝ] E3`.
- `ConvexBody.trace_and_det_algebra`: unified trace/determinant identities for radial and parallel
  Jacobians and antipodal Hessian transforms.
- `ConvexBody.euler_identities`: Euler homogeneity and symmetry identities for `C²` positively
  1-homogeneous functions on `ℝ³ \ {0}`.
- `ConvexBody.supportBody`: convex body cut out by half-spaces `⟪y, v⟫ ≤ h v`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Sphere-area and antipodal-integral helpers -/

/-- The spherical measure `volume.toSphere` of the unit sphere `S² ⊂ ℝ³` is `4 * π`. -/
theorem toSphere_fin_three_real :
    (volume : Measure E3).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]
  have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hP : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hG, hP]
  field_simp [hs]
  ring

/-- The spherical integral on `S² ⊂ ℝ³` is invariant under the antipodal map `u ↦ -u`. -/
theorem integral_toSphere_neg (f : E3 → ℝ) :
    ∫ u : S2, f (-(u : E3)) ∂(volume : Measure E3).toSphere =
      ∫ u : S2, f (u : E3) ∂(volume : Measure E3).toSphere := by
  let negIso : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
  let g : S2 → S2 := Subtype.map negIso fun x hx ↦ by simpa using hx
  have hmap : (volume : Measure E3).toSphere.map g = (volume : Measure E3).toSphere := by
    rw [LinearIsometryEquiv.map_toSphere negIso volume]
    congr 1
    exact negIso.measurePreserving.map_eq
  let hhomeo : S2 ≃ₜ S2 :=
    { toFun := g
      invFun := g
      left_inv := fun u ↦ Subtype.ext (neg_neg (u : E3))
      right_inv := fun u ↦ Subtype.ext (neg_neg (u : E3))
      continuous_toFun := (continuous_neg.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_neg.comp continuous_subtypeVal).subtype_mk _ }
  have hemb : MeasurableEmbedding (hhomeo : S2 → S2) := hhomeo.measurableEmbedding
  have hmp : MeasurePreserving (hhomeo : S2 → S2)
      (volume : Measure E3).toSphere (volume : Measure E3).toSphere :=
    ⟨hemb.measurable, hmap⟩
  exact hmp.integral_comp hemb (fun u : S2 ↦ f (u : E3))

/-! ### Derivatives of the Euclidean norm and orthogonal projection -/

/-- The rank-2 orthogonal projection operator `v ↦ v - ⟪u, v⟫ • u` associated to `u ∈ ℝ³`. -/
def orthProjCLM (u : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (innerSL ℝ u).smulRight u

@[simp]
theorem orthProjCLM_apply (u v : E3) : orthProjCLM u v = v - ⟪u, v⟫ • u := by
  simp [orthProjCLM]

/-- Fréchet derivative of the Euclidean norm on `ℝ³ \ {0}`. -/
theorem hasFDerivAt_norm_e3 {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : E3 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_pos hpos 2).ne'
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  change HasFDerivAt (fun y : E3 ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  have hfun : (fun y : E3 ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E3 ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

/-- The gradient of the Euclidean norm on `ℝ³ \ {0}` is the radial unit vector `‖x‖⁻¹ • x`. -/
theorem gradient_norm_eq {x : E3} (hx : x ≠ 0) :
    gradient (fun y : E3 ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
  have hd := hasFDerivAt_norm_e3 hx
  have hgrad : HasGradientAt (fun y : E3 ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  exact hgrad.gradient

/-- Fréchet derivative of the radial unit-vector map `y ↦ ‖y‖⁻¹ • y` on `ℝ³ \ {0}`. -/
theorem hasFDerivAt_unit_vec {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 ↦ ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • orthProjCLM (‖x‖⁻¹ • x)) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinv : HasFDerivAt (fun y : E3 ↦ ‖y‖⁻¹)
      (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (hasFDerivAt_norm_e3 hx)
  have hsm := hinv.smul (hasFDerivAt_id x)
  change HasFDerivAt (fun y : E3 ↦ ‖y‖⁻¹ • y) _ x at hsm
  convert hsm using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change ‖x‖⁻¹ • orthProjCLM (‖x‖⁻¹ • x) v =
    ‖x‖⁻¹ • v + (-(‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫)) • x
  simp only [orthProjCLM_apply, real_inner_smul_left, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp [hpos.ne']

/-! ### Trace invariants, orthonormal basis, and determinant identities -/

/-- First elementary symmetric invariant (trace) of a continuous linear endomorphism of `ℝ³`. -/
def trace1 (T : E3 →L[ℝ] E3) : ℝ :=
  LinearMap.trace ℝ E3 T.toLinearMap

/-- Second elementary symmetric invariant `(tr(T)^2 - tr(T^2)) / 2` of an endomorphism of `ℝ³`. -/
def trace2 (T : E3 →L[ℝ] E3) : ℝ :=
  (1 / 2 : ℝ) * (trace1 T ^ 2 - trace1 (T.comp T))

/-- Continuity of `trace1` in the operator-norm topology. -/
theorem continuous_trace1 : Continuous trace1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have heq : trace1 = fun T : E3 →L[ℝ] E3 ↦
      ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), T (EuclideanSpace.single 0 1)⟫ +
      ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), T (EuclideanSpace.single 1 1)⟫ +
      ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ), T (EuclideanSpace.single 2 1)⟫ := by
    ext T
    rw [trace1, LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, LinearMap.toMatrix_apply, b,
      EuclideanSpace.inner_single_left]
  rw [heq]
  exact ((continuous_const.inner (ContinuousLinearMap.apply ℝ E3 _).continuous).add
    (continuous_const.inner (ContinuousLinearMap.apply ℝ E3 _).continuous)).add
    (continuous_const.inner (ContinuousLinearMap.apply ℝ E3 _).continuous)

/-- Continuity of `trace2` in the operator-norm topology. -/
theorem continuous_trace2 : Continuous trace2 := by
  unfold trace2
  have hsq : Continuous (fun T : E3 →L[ℝ] E3 ↦ T.comp T) :=
    (ContinuousLinearMap.compL ℝ E3 E3 E3).continuous₂.comp (continuous_id.prodMk continuous_id)
  exact continuous_const.mul ((continuous_trace1.pow 2).sub (continuous_trace1.comp hsq))

private def unitIso (u : E3) : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ (u - EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))ᗮ.reflection

private def unitBasis (u : E3) : Module.Basis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (unitIso u).toLinearEquiv

private lemma unitIso_e0 {u : E3} (hu : ‖u‖ = 1) :
    unitIso u (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = u := by
  set e₀ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h := Submodule.reflection_sub (v := u) (w := e₀) (hu.trans he₀.symm)
  have hsym := Submodule.reflection_reflection (ℝ ∙ (u - e₀))ᗮ u
  rw [h] at hsym
  exact hsym

private lemma unitBasis_zero {u : E3} (hu : ‖u‖ = 1) : unitBasis u 0 = u := by
  simp [unitBasis, EuclideanSpace.basisFun_apply, unitIso_e0 hu]

private lemma unitBasis_inner (u : E3) (i j : Fin 3) :
    ⟪unitBasis u i, unitBasis u j⟫ = if i = j then 1 else 0 := by
  have h1 : unitBasis u i = unitIso u (EuclideanSpace.single i (1 : ℝ)) := by
    simp [unitBasis]
  have h2 : unitBasis u j = unitIso u (EuclideanSpace.single j (1 : ℝ)) := by
    simp [unitBasis]
  rw [h1, h2, (unitIso u).inner_map_map, EuclideanSpace.inner_single_left, PiLp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

private lemma unitBasis_repr (u : E3) (y : E3) (i : Fin 3) :
    (unitBasis u).repr y i = ⟪unitBasis u i, y⟫ := by
  have h : (unitBasis u).repr y i = ((unitIso u).symm y) i := by
    simp [unitBasis, EuclideanSpace.basisFun_repr]
  rw [h]
  have h1 : unitBasis u i = unitIso u (EuclideanSpace.single i (1 : ℝ)) := by
    simp [unitBasis]
  have hinner : ⟪unitBasis u i, y⟫ =
      ⟪EuclideanSpace.single i (1 : ℝ), (unitIso u).symm y⟫ := by
    rw [h1]
    have h2 := (unitIso u).inner_map_map (EuclideanSpace.single i (1 : ℝ)) ((unitIso u).symm y)
    simp only [LinearIsometryEquiv.apply_symm_apply] at h2
    exact h2
  rw [hinner, EuclideanSpace.inner_single_left]
  simp

private lemma toMatrix_unitBasis_entry (u : E3) (T : E3 →L[ℝ] E3) (i j : Fin 3) :
    LinearMap.toMatrix (unitBasis u) (unitBasis u) T.toLinearMap i j =
      ⟪unitBasis u i, T (unitBasis u j)⟫ := by
  rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, unitBasis_repr]

/-- Unified matrix/trace/determinant identities for a symmetric operator `T : E3 →L[ℝ] E3`
satisfying `T u = 0` at a unit vector `u ∈ S²`. -/
theorem trace_and_det_algebra {u : E3} (hu : ‖u‖ = 1) (T : E3 →L[ℝ] E3)
    (hsym : ∀ x y : E3, ⟪T x, y⟫ = ⟪x, T y⟫) (hTu : T u = 0) :
    (∀ (g : E3),
      (LinearMap.det ((innerSL ℝ u).smulRight g + T).toLinearMap) =
        ⟪u, g⟫ * trace2 T) ∧
    (∀ (r : ℝ),
      (LinearMap.det ((innerSL ℝ u).smulRight u +
        r⁻¹ • (T + (r - 1) • orthProjCLM u)).toLinearMap) =
        r⁻¹ ^ 2 * (trace2 T + (r - 1) * trace1 T + (r - 1) ^ 2)) ∧
    (∀ (R : ℝ),
      trace1 (T + R • orthProjCLM u) = trace1 T + 2 * R ∧
      trace2 (T + R • orthProjCLM u) = trace2 T + R * trace1 T + R ^ 2) ∧
    (∀ (w : ℝ),
      trace1 (w • orthProjCLM u - T) = 2 * w - trace1 T ∧
      trace2 (w • orthProjCLM u - T) = w ^ 2 - w * trace1 T + trace2 T) := by
  let b := unitBasis u
  have hb0 : b 0 = u := unitBasis_zero hu
  have horth (i j : Fin 3) : ⟪b i, b j⟫ = if i = j then 1 else 0 := unitBasis_inner u i j
  have hT0 : T (b 0) = 0 := by rw [hb0]; exact hTu
  have h0T (j : Fin 3) : ⟪b 0, T (b j)⟫ = 0 := by
    rw [← hsym, hT0, inner_zero_left]
  have h12 : ⟪b 2, T (b 1)⟫ = ⟪b 1, T (b 2)⟫ := by
    rw [← hsym, real_inner_comm]
  set a : ℝ := ⟪b 1, T (b 1)⟫
  set p : ℝ := ⟪b 1, T (b 2)⟫
  set d : ℝ := ⟪b 2, T (b 2)⟫
  have htr_mat (L : E3 →L[ℝ] E3) :
      trace1 L = ⟪b 0, L (b 0)⟫ + ⟪b 1, L (b 1)⟫ + ⟪b 2, L (b 2)⟫ := by
    rw [trace1, LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    rw [toMatrix_unitBasis_entry, toMatrix_unitBasis_entry, toMatrix_unitBasis_entry]
  have hT_decomp (j : Fin 3) : T (b j) =
      ⟪b 0, T (b j)⟫ • b 0 + ⟪b 1, T (b j)⟫ • b 1 + ⟪b 2, T (b j)⟫ • b 2 := by
    have h := (b.sum_repr (T (b j))).symm
    rw [Fin.sum_univ_three] at h
    rw [unitBasis_repr u (T (b j)) 0, unitBasis_repr u (T (b j)) 1,
      unitBasis_repr u (T (b j)) 2] at h
    exact h
  have hT_b1 : T (b 1) = a • b 1 + p • b 2 := by
    rw [hT_decomp 1, h0T 1, zero_smul, zero_add, h12]
  have hT_b2 : T (b 2) = p • b 1 + d • b 2 := by
    rw [hT_decomp 2, h0T 2, zero_smul, zero_add]
  have htr1 : trace1 T = a + d := by
    rw [htr_mat T, hT0, inner_zero_right, zero_add]
  have htrT2 : trace1 (T.comp T) = a ^ 2 + 2 * p ^ 2 + d ^ 2 := by
    rw [htr_mat (T.comp T)]
    simp only [ContinuousLinearMap.comp_apply, hT0, map_zero, inner_zero_right, zero_add]
    have h1 : ⟪b 1, T (T (b 1))⟫ = a ^ 2 + p ^ 2 := by
      rw [hT_b1, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      ring
    have h2 : ⟪b 2, T (T (b 2))⟫ = p ^ 2 + d ^ 2 := by
      rw [hT_b2, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, h12]
      ring
    rw [h1, h2]
    ring
  have htr2 : trace2 T = a * d - p ^ 2 := by
    rw [trace2, htr1, htrT2]; ring
  have hP0 : orthProjCLM u (b 0) = 0 := by
    rw [orthProjCLM_apply, hb0, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self]
  have hP1 : orthProjCLM u (b 1) = b 1 := by
    rw [orthProjCLM_apply, ← hb0, horth 0 1]; simp
  have hP2 : orthProjCLM u (b 2) = b 2 := by
    rw [orthProjCLM_apply, ← hb0, horth 0 2]; simp
  have hb1_norm : ‖b 1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, horth 1 1]; simp
  have hb2_norm : ‖b 2‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, horth 2 2]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    set L : E3 →L[ℝ] E3 := (innerSL ℝ u).smulRight g + T
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    have hm (i j : Fin 3) :
        LinearMap.toMatrix b b L.toLinearMap i j = ⟪b i, L (b j)⟫ :=
      toMatrix_unitBasis_entry u L i j
    simp only [hm]
    have hL0 : L (b 0) = g := by
      simp [L, hb0, hTu, hu]
    have hL1 : L (b 1) = T (b 1) := by
      simp [L, ← hb0, horth 0 1]
    have hL2 : L (b 2) = T (b 2) := by
      simp [L, ← hb0, horth 0 2]
    rw [hL0, hL1, hL2, h0T 1, h0T 2, h12, hb0, htr2]
    change ⟪u, g⟫ * a * d - ⟪u, g⟫ * p * p - 0 * ⟪b 1, g⟫ * d + 0 * p * ⟪b 2, g⟫ +
      0 * ⟪b 1, g⟫ * p - 0 * a * ⟪b 2, g⟫ = ⟪u, g⟫ * (a * d - p ^ 2)
    ring
  · intro r
    set L : E3 →L[ℝ] E3 := (innerSL ℝ u).smulRight u + r⁻¹ • (T + (r - 1) • orthProjCLM u)
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    have hm (i j : Fin 3) :
        LinearMap.toMatrix b b L.toLinearMap i j = ⟪b i, L (b j)⟫ :=
      toMatrix_unitBasis_entry u L i j
    simp only [hm]
    have hL0 : L (b 0) = b 0 := by
      simp [L, hTu, hb0, hu]
    have hL1 : L (b 1) = r⁻¹ • (T (b 1) + (r - 1) • b 1) := by
      simp [L, ← hb0, horth 0 1]
    have hL2 : L (b 2) = r⁻¹ • (T (b 2) + (r - 1) • b 2) := by
      simp [L, ← hb0, horth 0 2]
    rw [hL0, hL1, hL2]
    simp only [real_inner_smul_right, inner_add_right, h0T 1, h0T 2, h12,
      horth 0 0, horth 0 1, horth 0 2, horth 1 0, horth 1 1, horth 1 2,
      horth 2 0, horth 2 1, horth 2 2]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero, mul_one]
    rw [htr1, htr2]
    ring
  · intro R
    let L : E3 →L[ℝ] E3 := T + R • orthProjCLM u
    have hL0 : L (b 0) = 0 := by simp [L, hT0, hP0]
    have hL1 : L (b 1) = (a + R) • b 1 + p • b 2 := by
      change T (b 1) + R • orthProjCLM u (b 1) = _
      rw [hP1, hT_b1]; module
    have hL2 : L (b 2) = p • b 1 + (d + R) • b 2 := by
      change T (b 2) + R • orthProjCLM u (b 2) = _
      rw [hP2, hT_b2]; module
    have hl1 : trace1 L = (a + R) + (d + R) := by
      rw [htr_mat L, hL0, hL1, hL2]
      simp [inner_add_right, real_inner_smul_right, horth, hb1_norm, hb2_norm]
    have hl2 : trace1 (L.comp L) = (a + R) ^ 2 + 2 * p ^ 2 + (d + R) ^ 2 := by
      rw [htr_mat (L.comp L)]
      simp only [ContinuousLinearMap.comp_apply, hL0, map_zero, inner_zero_right, zero_add]
      have h1 : ⟪b 1, L (L (b 1))⟫ = (a + R) ^ 2 + p ^ 2 := by
        rw [hL1, map_add, map_smul, map_smul, hL1, hL2]
        simp [inner_add_right, real_inner_smul_right, horth, hb1_norm]
        ring
      have h2 : ⟪b 2, L (L (b 2))⟫ = p ^ 2 + (d + R) ^ 2 := by
        rw [hL2, map_add, map_smul, map_smul, hL1, hL2]
        simp [inner_add_right, real_inner_smul_right, horth, hb2_norm]
        ring
      rw [h1, h2]
      ring
    exact ⟨by rw [hl1, htr1]; ring, by rw [trace2, hl1, hl2, htr1, htr2]; ring⟩
  · intro w
    let L : E3 →L[ℝ] E3 := w • orthProjCLM u - T
    have hL0 : L (b 0) = 0 := by simp [L, hT0, hP0]
    have hL1 : L (b 1) = (w - a) • b 1 + (-p) • b 2 := by
      change w • orthProjCLM u (b 1) - T (b 1) = _
      rw [hP1, hT_b1]; module
    have hL2 : L (b 2) = (-p) • b 1 + (w - d) • b 2 := by
      change w • orthProjCLM u (b 2) - T (b 2) = _
      rw [hP2, hT_b2]; module
    have hl1 : trace1 L = (w - a) + (w - d) := by
      rw [htr_mat L, hL0, hL1, hL2]
      simp [inner_add_right, real_inner_smul_right, horth, hb1_norm, hb2_norm]
    have hl2 : trace1 (L.comp L) = (w - a) ^ 2 + 2 * p ^ 2 + (w - d) ^ 2 := by
      rw [htr_mat (L.comp L)]
      simp only [ContinuousLinearMap.comp_apply, hL0, map_zero, inner_zero_right, zero_add]
      have h1 : ⟪b 1, L (L (b 1))⟫ = (w - a) ^ 2 + p ^ 2 := by
        rw [hL1, map_add, map_smul, map_smul, hL1, hL2]
        simp [inner_add_right, real_inner_smul_right, horth, hb1_norm]
        ring
      have h2 : ⟪b 2, L (L (b 2))⟫ = p ^ 2 + (w - d) ^ 2 := by
        rw [hL2, map_add, map_smul, map_smul, hL1, hL2]
        simp [inner_add_right, real_inner_smul_right, horth, hb2_norm]
        ring
      rw [h1, h2]
      ring
    exact ⟨by rw [hl1, htr1]; ring, by rw [trace2, hl1, hl2, htr1, htr2]; ring⟩

/-- Positivity of `trace1 T` and `trace2 T` for a symmetric endomorphism `T` annihilating `u`
that is uniformly positive definite on `uᗮ`. -/
theorem trace_pos_of_posDef {u : E3} (hu : ‖u‖ = 1) (T : E3 →L[ℝ] E3)
    (hsym : ∀ x y : E3, ⟪T x, y⟫ = ⟪x, T y⟫) (hTu : T u = 0)
    {α : ℝ} (hα : 0 < α) (hpos : ∀ v : E3, ⟪u, v⟫ = 0 → α * ‖v‖ ^ 2 ≤ ⟪T v, v⟫) :
    0 < trace1 T ∧ 0 < trace2 T := by
  let b := unitBasis u
  have hb0 : b 0 = u := unitBasis_zero hu
  have horth (i j : Fin 3) : ⟪b i, b j⟫ = if i = j then 1 else 0 := unitBasis_inner u i j
  have hT0 : T (b 0) = 0 := by rw [hb0]; exact hTu
  have h0T (j : Fin 3) : ⟪b 0, T (b j)⟫ = 0 := by rw [← hsym, hT0, inner_zero_left]
  have h12 : ⟪b 2, T (b 1)⟫ = ⟪b 1, T (b 2)⟫ := by rw [← hsym, real_inner_comm]
  set a : ℝ := ⟪b 1, T (b 1)⟫
  set p : ℝ := ⟪b 1, T (b 2)⟫
  set d : ℝ := ⟪b 2, T (b 2)⟫
  have htr_mat (L : E3 →L[ℝ] E3) :
      trace1 L = ⟪b 0, L (b 0)⟫ + ⟪b 1, L (b 1)⟫ + ⟪b 2, L (b 2)⟫ := by
    rw [trace1, LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    rw [toMatrix_unitBasis_entry, toMatrix_unitBasis_entry, toMatrix_unitBasis_entry]
  have hT_decomp (j : Fin 3) : T (b j) =
      ⟪b 0, T (b j)⟫ • b 0 + ⟪b 1, T (b j)⟫ • b 1 + ⟪b 2, T (b j)⟫ • b 2 := by
    have h := (b.sum_repr (T (b j))).symm
    rw [Fin.sum_univ_three] at h
    rw [unitBasis_repr u (T (b j)) 0, unitBasis_repr u (T (b j)) 1,
      unitBasis_repr u (T (b j)) 2] at h
    exact h
  have hT_b1 : T (b 1) = a • b 1 + p • b 2 := by
    rw [hT_decomp 1, h0T 1, zero_smul, zero_add, h12]
  have hT_b2 : T (b 2) = p • b 1 + d • b 2 := by
    rw [hT_decomp 2, h0T 2, zero_smul, zero_add]
  have htr1 : trace1 T = a + d := by
    rw [htr_mat T, hT0, inner_zero_right, zero_add]
  have htrT2 : trace1 (T.comp T) = a ^ 2 + 2 * p ^ 2 + d ^ 2 := by
    rw [htr_mat (T.comp T)]
    simp only [ContinuousLinearMap.comp_apply, hT0, map_zero, inner_zero_right, zero_add]
    have h1 : ⟪b 1, T (T (b 1))⟫ = a ^ 2 + p ^ 2 := by
      rw [hT_b1, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      ring
    have h2 : ⟪b 2, T (T (b 2))⟫ = p ^ 2 + d ^ 2 := by
      rw [hT_b2, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, h12]
      ring
    rw [h1, h2]; ring
  have htr2 : trace2 T = a * d - p ^ 2 := by rw [trace2, htr1, htrT2]; ring
  have ha : α ≤ a := by
    have h1 := hpos (b 1) (by rw [← hb0, horth 0 1]; simp)
    have hnorm : ‖b 1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, horth 1 1]; simp
    rw [hnorm, mul_one, real_inner_comm] at h1
    exact h1
  have hd : α ≤ d := by
    have h2 := hpos (b 2) (by rw [← hb0, horth 0 2]; simp)
    have hnorm : ‖b 2‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, horth 2 2]; simp
    rw [hnorm, mul_one, real_inner_comm] at h2
    exact h2
  have hd_pos : 0 < d := lt_of_lt_of_le hα hd
  have hv_orth : ⟪u, d • b 1 - p • b 2⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← hb0,
      horth 0 1, horth 0 2]
    simp
  have hv_norm : ‖d • b 1 - p • b 2‖ ^ 2 = d ^ 2 + p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right, horth 1 1, horth 1 2, horth 2 1,
      horth 2 2]
    simp only [↓reduceIte, Fin.reduceEq]
    ring
  have hv_T : ⟪T (d • b 1 - p • b 2), d • b 1 - p • b 2⟫ = d * (a * d - p ^ 2) := by
    rw [map_sub, map_smul, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    have hba1 : ⟪T (b 1), b 1⟫ = a := real_inner_comm _ _
    have hba2 : ⟪T (b 1), b 2⟫ = p := by rw [real_inner_comm, h12]
    have hba3 : ⟪T (b 2), b 1⟫ = p := real_inner_comm _ _
    have hba4 : ⟪T (b 2), b 2⟫ = d := real_inner_comm _ _
    rw [hba1, hba2, hba3, hba4]
    ring
  have hdet_pos : 0 < a * d - p ^ 2 := by
    have h := hpos (d • b 1 - p • b 2) hv_orth
    rw [hv_norm, hv_T] at h
    have hdp : 0 < d ^ 2 + p ^ 2 := by positivity
    nlinarith
  exact ⟨by linarith [htr1], by rw [htr2]; exact hdet_pos⟩

/-! ### Smooth strictly convex support functions and Euler homogeneity -/

/-- A `C²` positively 1-homogeneous function on `ℝ³ \ {0}` is bounded above by `M * ‖x‖`. -/
theorem support_lip_of_contDiffOn {h₀ : E3 → ℝ}
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x) :
    ∃ M ≥ 0, ∀ x : E3, h₀ x ≤ M * ‖x‖ := by
  have hcont : ContinuousOn h₀ (sphere (0 : E3) 1) :=
    hh₀_diff.continuousOn.mono fun u hu h0 ↦ by
      rw [Set.mem_singleton_iff] at h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu
      norm_num at hu
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    have h0 : h₀ 0 = 0 := by simpa using hh₀_hom 0 0 le_rfl
    simp [h0]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : E3 := ‖x‖⁻¹ • x
  have hu : u ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hxpos.ne']
  have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
  rw [hxu, hh₀_hom u ‖x‖ hxpos.le, norm_smul, Real.norm_of_nonneg hxpos.le,
    mem_sphere_zero_iff_norm.mp hu, mul_one, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((by simpa using hC u hu : |h₀ u| ≤ C).trans (le_max_left _ _)))
    hxpos.le

/-- Euler homogeneity and Hessian symmetry identities for a `C²` positively 1-homogeneous
function `f` on `ℝ³ \ {0}`. -/
theorem euler_identities {f : E3 → ℝ}
    (hf_diff : ContDiffOn ℝ 2 f ({0}ᶜ : Set E3))
    (hf_hom : ∀ x (c : ℝ), 0 ≤ c → f (c • x) = c * f x) {x : E3} (hx : x ≠ 0) :
    ⟪gradient f x, x⟫ = f x ∧
      (∀ {c : ℝ}, 0 < c → gradient f (c • x) = gradient f x) ∧
      (fderiv ℝ (gradient f) x x = 0) ∧
      (∀ {c : ℝ}, 0 < c → fderiv ℝ (gradient f) (c • x) = c⁻¹ • fderiv ℝ (gradient f) x) ∧
      (∀ v w : E3, ⟪fderiv ℝ (gradient f) x v, w⟫ = ⟪v, fderiv ℝ (gradient f) x w⟫) := by
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have hdiff_at (y : E3) (hy : y ≠ 0) : ContDiffAt ℝ 2 f y :=
    hf_diff.contDiffAt (hopen.mem_nhds hy)
  have hfd_at (y : E3) (hy : y ≠ 0) : DifferentiableAt ℝ f y :=
    (hdiff_at y hy).differentiableAt (by simp)
  have hgrad_diff (y : E3) (hy : y ≠ 0) : DifferentiableAt ℝ (gradient f) y := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := (hdiff_at y hy).fderiv_right le_rfl
    have he : gradient f = (InnerProductSpace.toDual ℝ E3).symm ∘ fderiv ℝ f := rfl
    rw [he]
    exact ((InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt).comp y
      (h1.differentiableAt one_ne_zero)
  have h1 : ⟪gradient f x, x⟫ = f x := by
    have hL : HasDerivAt (fun t : ℝ ↦ f (t • x)) (fderiv ℝ f x x) 1 := by
      have hd : HasFDerivAt f (fderiv ℝ f x) ((1 : ℝ) • x) := by
        rw [one_smul]; exact (hfd_at x hx).hasFDerivAt
      have hray : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
      exact hd.comp_hasDerivAt 1 hray
    have hR : HasDerivAt (fun t : ℝ ↦ t * f x) (f x) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (f x)
    have hev : (fun t : ℝ ↦ t * f x) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ f (t • x) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      exact (hf_hom x t ht.le).symm
    have hfd_eq := (hL.congr_of_eventuallyEq hev).unique hR
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hfd_eq]
  have h2 : ∀ {c : ℝ}, 0 < c → gradient f (c • x) = gradient f x := by
    intro c hc
    have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    have hL : HasFDerivAt (fun y : E3 ↦ f (c • y))
        ((fderiv ℝ f (c • x)).comp (c • ContinuousLinearMap.id ℝ E3)) x :=
      (hfd_at (c • x) hcx).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
    have hR : HasFDerivAt (fun y : E3 ↦ c * f y) (c • fderiv ℝ f x) x :=
      (hfd_at x hx).hasFDerivAt.const_mul c
    have heq : (fun y : E3 ↦ f (c • y)) = fun y : E3 ↦ c * f y :=
      funext fun y ↦ hf_hom y c hc.le
    have hfd := (heq ▸ hL).unique hR
    have hdual : fderiv ℝ f (c • x) = fderiv ℝ f x := by
      ext v
      have hv := DFunLike.congr_fun hfd v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hv
      exact mul_left_cancel₀ hc.ne' hv
    simp [gradient, hdual]
  have h3 : fderiv ℝ (gradient f) x x = 0 := by
    have hL : HasDerivAt (fun t : ℝ ↦ gradient f (t • x)) (fderiv ℝ (gradient f) x x) 1 := by
      have hd : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) ((1 : ℝ) • x) := by
        rw [one_smul]; exact (hgrad_diff x hx).hasFDerivAt
      have hray : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
      exact hd.comp_hasDerivAt 1 hray
    have hR : HasDerivAt (fun _ : ℝ ↦ gradient f x) 0 1 := hasDerivAt_const 1 _
    have hev : (fun _ : ℝ ↦ gradient f x) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ gradient f (t • x) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      exact (h2 ht).symm
    exact (hL.congr_of_eventuallyEq hev).unique hR
  have h4 : ∀ {c : ℝ}, 0 < c → fderiv ℝ (gradient f) (c • x) = c⁻¹ • fderiv ℝ (gradient f) x := by
    intro c hc
    have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    have hL : HasFDerivAt (fun y : E3 ↦ gradient f (c • y))
        ((fderiv ℝ (gradient f) (c • x)).comp (c • ContinuousLinearMap.id ℝ E3)) x :=
      (hgrad_diff (c • x) hcx).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
    have hR : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) x :=
      (hgrad_diff x hx).hasFDerivAt
    have hev : gradient f =ᶠ[𝓝 x] fun y : E3 ↦ gradient f (c • y) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy_ne : y ≠ 0 := hy
      have hcy : c • y ≠ 0 := smul_ne_zero hc.ne' hy_ne
      have hL' : HasFDerivAt (fun z : E3 ↦ f (c • z))
          ((fderiv ℝ f (c • y)).comp (c • ContinuousLinearMap.id ℝ E3)) y :=
        (hfd_at (c • y) hcy).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul c)
      have hR' : HasFDerivAt (fun z : E3 ↦ c * f z) (c • fderiv ℝ f y) y :=
        (hfd_at y hy_ne).hasFDerivAt.const_mul c
      have heq' : (fun z : E3 ↦ f (c • z)) = fun z : E3 ↦ c * f z :=
        funext fun z ↦ hf_hom z c hc.le
      have hfd' := (heq' ▸ hL').unique hR'
      have hdual' : fderiv ℝ f (c • y) = fderiv ℝ f y := by
        ext v
        have hv := DFunLike.congr_fun hfd' v
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hv
        exact mul_left_cancel₀ hc.ne' hv
      simp [gradient, hdual']
    have hfd := (hL.congr_of_eventuallyEq hev).unique hR
    ext v
    have hv := DFunLike.congr_fun hfd v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul] at hv
    rw [smul_apply, ← hv, inv_smul_smul₀ hc.ne']
  have h5 : ∀ v w : E3,
      ⟪fderiv ℝ (gradient f) x v, w⟫ = ⟪v, fderiv ℝ (gradient f) x w⟫ := by
    intro v w
    let e := (InnerProductSpace.toDual ℝ E3).toContinuousLinearEquiv
    have hgrad_fderiv : fderiv ℝ (gradient f) x =
        e.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := (hdiff_at x hx).fderiv_right le_rfl
      have hd := (h1.differentiableAt one_ne_zero).hasFDerivAt
      exact (e.symm.toContinuousLinearMap.hasFDerivAt.comp x hd).fderiv
    have hinner (a b : E3) : ⟪fderiv ℝ (gradient f) x a, b⟫ = fderiv ℝ (fderiv ℝ f) x a b := by
      rw [hgrad_fderiv, ContinuousLinearMap.comp_apply]
      change e (e.symm (fderiv ℝ (fderiv ℝ f) x a)) b = _
      rw [e.apply_symm_apply]
    have hsym := (hdiff_at x hx).isSymmSndFDerivAt (by simp)
    rw [hinner v w, real_inner_comm, hinner w v, hsym v w]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- For a `C²` positively 1-homogeneous subadditive function `f`, the gradient `∇ f x` lies in the
support half-space `{y | ∀ v, ⟪y, v⟫ ≤ f v}`. -/
theorem gradient_inner_le_of_subadd {f : E3 → ℝ}
    (hf_diff : ContDiffOn ℝ 2 f ({0}ᶜ : Set E3))
    (hf_hom : ∀ x (c : ℝ), 0 ≤ c → f (c • x) = c * f x)
    (hf_sub : ∀ x y, f (x + y) ≤ f x + f y) {x : E3} (hx : x ≠ 0) (v : E3) :
    ⟪gradient f x, v⟫ ≤ f v := by
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have hfd : DifferentiableAt ℝ f x :=
    (hf_diff.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪gradient f x, v⟫ 0 := by
    have hray : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      rwa [one_smul] at h1
    have hfd0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hfd.hasFDerivAt
    have h := hfd0.comp_hasDerivAt 0 hray
    have hval : fderiv ℝ f x v = ⟪gradient f x, v⟫ := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    rwa [hval] at h
  have hslope := hderiv.tendsto_slope_zero_right
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_le_iff₀ ht]
  have := hf_sub x (t • v)
  rw [hf_hom v t ht.le] at this
  linarith

/-- Positive semidefiniteness of the Hessian of a `C²` positively 1-homogeneous subadditive
function on `ℝ³ \ {0}`. -/
theorem hessian_nonneg_of_subadd {f : E3 → ℝ}
    (hf_diff : ContDiffOn ℝ 2 f ({0}ᶜ : Set E3))
    (hf_hom : ∀ x (c : ℝ), 0 ≤ c → f (c • x) = c * f x)
    (hf_sub : ∀ x y, f (x + y) ≤ f x + f y) {x : E3} (hx : x ≠ 0) (v : E3) :
    0 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫ := by
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have hgrad_diff : DifferentiableAt ℝ (gradient f) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      (hf_diff.contDiffAt (hopen.mem_nhds hx)).fderiv_right le_rfl
    have he : gradient f = (InnerProductSpace.toDual ℝ E3).symm ∘ fderiv ℝ f := rfl
    rw [he]
    exact ((InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt).comp x
      (h1.differentiableAt one_ne_zero)
  have hderiv : HasDerivAt (fun t : ℝ ↦ ⟪gradient f (x + t • v), v⟫)
      ⟪fderiv ℝ (gradient f) x v, v⟫ 0 := by
    have hray : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      rwa [one_smul] at h1
    have hgd0 : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hgrad_diff.hasFDerivAt
    have h1 := hgd0.comp_hasDerivAt 0 hray
    have h2 := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
    change HasDerivAt (fun t : ℝ ↦ ⟪v, gradient f (x + t • v)⟫) ⟪v, fderiv ℝ (gradient f) x v⟫ 0
      at h2
    have hfn : (fun t : ℝ ↦ ⟪v, gradient f (x + t • v)⟫) =
        fun t : ℝ ↦ ⟪gradient f (x + t • v), v⟫ := funext fun t ↦ real_inner_comm _ _
    rwa [hfn, real_inner_comm] at h2
  have hslope := hderiv.tendsto_slope_zero_right
  refine ge_of_tendsto hslope ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ≠ 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
    have := hcont.eventually (hopen.mem_nhds (by simpa using hx))
    exact nhdsWithin_le_nhds this
  filter_upwards [self_mem_nhdsWithin, hev] with t (ht : 0 < t) hne
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr ht.le) ?_
  have h1 := gradient_inner_le_of_subadd hf_diff hf_hom hf_sub hne x
  have h2 := gradient_inner_le_of_subadd hf_diff hf_hom hf_sub hx (x + t • v)
  have he1 := (euler_identities hf_diff hf_hom hx).1
  have he2 := (euler_identities hf_diff hf_hom hne).1
  have hmul : 0 ≤ t * (⟪gradient f (x + t • v), v⟫ - ⟪gradient f x, v⟫) := by
    have hlin : t * (⟪gradient f (x + t • v), v⟫ - ⟪gradient f x, v⟫) =
        (⟪gradient f (x + t • v), x + t • v⟫ - ⟪gradient f x, x + t • v⟫) +
        (⟪gradient f x, x⟫ - ⟪gradient f (x + t • v), x⟫) := by
      simp only [inner_add_right, real_inner_smul_right]; ring
    linarith
  exact nonneg_of_mul_nonneg_right hmul ht

/-- The convex body `{y : E3 | ∀ v, ⟪y, v⟫ ≤ h v}` defined by a bounded support function `h`. -/
def supportBody (h : E3 → ℝ)
    (hM : ∃ M ≥ 0, ∀ x : E3, h x ≤ M * ‖x‖)
    (hne : {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v}.Nonempty) : ConvexBody E3 where
  carrier := {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v}
  convex' := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab v
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : ⟪y₁, v⟫ ≤ h v := hy₁ v
    have h2 : ⟪y₂, v⟫ ≤ h v := hy₂ v
    calc a * ⟪y₁, v⟫ + b * ⟪y₂, v⟫
        ≤ a * h v + b * h v := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 hb)
      _ = h v := by rw [← add_mul, hab, one_mul]
  isCompact' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have heq : {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v} = ⋂ v : E3, {y : E3 | ⟪y, v⟫ ≤ h v} := by
        ext y; simp
      rw [heq]
      exact isClosed_iInter fun v ↦
        isClosed_le (continuous_id.inner continuous_const) continuous_const
    · obtain ⟨M, hM0, hMb⟩ := hM
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨M, fun y hy ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      by_cases hy0 : y = 0
      · subst hy0; simpa using hM0
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hsq : ‖y‖ ^ 2 ≤ M * ‖y‖ := by
        rw [← real_inner_self_eq_norm_sq]
        exact (hy y).trans (hMb y)
      nlinarith
  nonempty' := hne

@[simp]
theorem coe_supportBody (h : E3 → ℝ)
    (hM : ∃ M ≥ 0, ∀ x : E3, h x ≤ M * ‖x‖)
    (hne : {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v}.Nonempty) :
    ((supportBody h hM hne : ConvexBody E3) : Set E3) = {y : E3 | ∀ v : E3, ⟪y, v⟫ ≤ h v} := by
  rfl

/-- Structural properties of the uniformly convexified support function `h(x) = h₀(x) + α * ‖x‖`
for `α > 0`. -/
theorem smooth_body_props
    {h₀ : E3 → ℝ} {α : ℝ} (hα : 0 < α)
    (hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3))
    (hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x)
    (hh₀_sub : ∀ x y, h₀ (x + y) ≤ h₀ x + h₀ y) :
    let h : E3 → ℝ := fun x ↦ h₀ x + α * ‖x‖
    ContDiffOn ℝ 2 h ({0}ᶜ : Set E3) ∧
    (∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) ∧
    (∀ x y : E3, h (x + y) ≤ h x + h y) ∧
    (∃ M ≥ 0, ∀ x : E3, h x ≤ M * ‖x‖) ∧
    (∀ x : E3, x ≠ 0 → gradient h x = gradient h₀ x + α • (‖x‖⁻¹ • x)) ∧
    (∀ x : E3, x ≠ 0 → fderiv ℝ (gradient h) x =
      fderiv ℝ (gradient h₀) x + (α * ‖x‖⁻¹) • orthProjCLM (‖x‖⁻¹ • x)) := by
  let h : E3 → ℝ := fun x ↦ h₀ x + α * ‖x‖
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have hnorm_diff : ContDiffOn ℝ 2 (fun x : E3 ↦ ‖x‖) ({0}ᶜ : Set E3) := fun x hx ↦
    (contDiffAt_norm (n := 2) ℝ hx).contDiffWithinAt
  have hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3) := hh₀_diff.add (contDiffOn_const.mul hnorm_diff)
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x c hc ↦ by
    simp only [h, hh₀_hom x c hc, norm_smul, Real.norm_of_nonneg hc]; ring
  have hh_sub : ∀ x y : E3, h (x + y) ≤ h x + h y := fun x y ↦ by
    have := hh₀_sub x y
    have := norm_add_le x y
    nlinarith
  obtain ⟨M₀, hM₀0, hM₀⟩ := support_lip_of_contDiffOn hh₀_diff hh₀_hom
  have hM : ∃ M ≥ 0, ∀ x : E3, h x ≤ M * ‖x‖ :=
    ⟨M₀ + α, by linarith, fun x ↦ by dsimp [h]; linarith [hM₀ x]⟩
  have hgrad : ∀ x : E3, x ≠ 0 → gradient h x = gradient h₀ x + α • (‖x‖⁻¹ • x) := by
    intro x hx
    have hd₀ : HasGradientAt h₀ (gradient h₀ x) x :=
      ((hh₀_diff.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasGradientAt
    have hdn : HasGradientAt (fun y : E3 ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hasFDerivAt_norm_e3 hx using 1
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    have hsum : HasGradientAt h (gradient h₀ x + α • (‖x‖⁻¹ • x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul]
      exact hd₀.hasFDerivAt.add (hdn.hasFDerivAt.const_mul α)
    exact hsum.gradient
  have hhess : ∀ x : E3, x ≠ 0 → fderiv ℝ (gradient h) x =
      fderiv ℝ (gradient h₀) x + (α * ‖x‖⁻¹) • orthProjCLM (‖x‖⁻¹ • x) := by
    intro x hx
    have hev : gradient h =ᶠ[𝓝 x] fun y : E3 ↦ gradient h₀ y + α • (‖y‖⁻¹ • y) := by
      filter_upwards [hopen.mem_nhds hx] with y hy using hgrad y hy
    have hd₀ : DifferentiableAt ℝ (gradient h₀) x := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ h₀) x :=
        (hh₀_diff.contDiffAt (hopen.mem_nhds hx)).fderiv_right le_rfl
      have he : gradient h₀ = (InnerProductSpace.toDual ℝ E3).symm ∘ fderiv ℝ h₀ := rfl
      rw [he]
      exact ((InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt).comp x
        (h1.differentiableAt one_ne_zero)
    have hdn := (hasFDerivAt_unit_vec hx).const_smul α
    have hsum : HasFDerivAt (fun y : E3 ↦ gradient h₀ y + α • (‖y‖⁻¹ • y))
        (fderiv ℝ (gradient h₀) x + α • (‖x‖⁻¹ • orthProjCLM (‖x‖⁻¹ • x))) x :=
      hd₀.hasFDerivAt.add hdn
    rw [hev.fderiv_eq, hsum.fderiv, smul_smul]
  exact ⟨hh_diff, hh_hom, hh_sub, hM, hgrad, hhess⟩

/-- If `y` lies in `{z | ∀ v, ⟪z, v⟫ ≤ h v}` and attains equality at `u ≠ 0`, then `y = ∇ h u`. -/
theorem unique_attainment_of_smooth {h : E3 → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E3))
    {y u : E3} (hu : u ≠ 0) (hy : ∀ v : E3, ⟪y, v⟫ ≤ h v) (hatt : ⟪y, u⟫ = h u) :
    y = gradient h u := by
  have hopen : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have hfd : DifferentiableAt ℝ h u :=
    (hh_diff.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp)
  have hmin : IsLocalMin (fun v : E3 ↦ h v - ⟪y, v⟫) u :=
    Filter.Eventually.of_forall fun v ↦ by
      change h u - ⟪y, u⟫ ≤ h v - ⟪y, v⟫
      linarith [hy v, hatt]
  have hzero := hmin.fderiv_eq_zero
  have hd : HasFDerivAt (fun v : E3 ↦ h v - ⟪y, v⟫) (fderiv ℝ h u - innerSL ℝ y) u :=
    hfd.hasFDerivAt.sub (innerSL ℝ y).hasFDerivAt
  rw [hd.fderiv] at hzero
  have heq : fderiv ℝ h u = InnerProductSpace.toDual ℝ E3 y := by
    ext v
    have := DFunLike.congr_fun (sub_eq_zero.mp hzero) v
    simpa [InnerProductSpace.toDual_apply_apply] using this
  have hgrad := congrArg (InnerProductSpace.toDual ℝ E3).symm heq
  simpa [gradient] using hgrad.symm

end ConvexBody

module

public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
public import PaperLib.Geometry.Convex.MixedVolume.NewtonTensor
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Convex.MixedVolume.LocalAleksandrovFenchel
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Weighted Curvature Poincaré Inequality and Squared-Support Newton-Tensor Identity

This module establishes the sharp `C²` weighted curvature Poincaré inequality and its exact `iff`
equality characterization on the round sphere `S^d` (`1 ≤ d`, `1 ≤ k ≤ d`) for `C²_+` convex
bodies in `EuclideanSpace ℝ (Fin (d + 1))`, its specialization to the sharp `C²` spherical Poincaré
inequality on `S^d`, and the squared-support Newton-tensor identity for `‖x‖⁻¹ * h_K(x)²`.

A central analytic feature is that the curvature integration-by-parts identity is proved for `C²`
test functions `f : S^d → ℝ` and `C²_+` convex bodies `K` with zero `C³` assumptions, via an exact
pointwise algebraic cancellation of third-order and cross-gradient terms between the tangential
Hessians of `f̃ h_K` and `f̃² h_K`.

## Main declarations

- `ConvexBody.homogC2OfSphereMul`: positively `1`-homogeneous `C²` product of the `0`-homogeneous
  extension of a `C²` spherical function `f : S^d → ℝ` with `F ∈ homogC2Submodule (d + 1)`, with
  `homogC2OfSphereMul_def`, `coe_homogC2OfSphereMul_zero`, and `coe_homogC2OfSphereMul_sphere`.
- `ConvexBody.homogC2InvNormSq`: positively `1`-homogeneous `C²` squared extension
  `x ↦ ‖x‖⁻¹ * F.1 x ^ 2` for `F ∈ homogC2Submodule n`, with `homogC2InvNormSq_def`,
  `coe_homogC2InvNormSq_zero`, and `coe_homogC2InvNormSq_sphere`.
- `ConvexBody.mul_inner_tangentialHessian_homogC2OfSphereMul_sub_sq_eq`,
  `ConvexBody.integral_mul_innerSupportFun_trace_newtonTensor_homogC2OfSphereMul`: pointwise
  tangential-Hessian quadratic cancellation and spherical curvature integration-by-parts identity.
- `ConvexBody.weighted_poincare_sub_le`, `ConvexBody.weighted_poincare_sub_eq_iff`,
  `ConvexBody.weighted_poincare_le`, `ConvexBody.weighted_poincare_eq_iff`: general-variance and
  zero-mean weighted curvature Poincaré inequalities and exact `iff` equality characterizations.
- `ConvexBody.poincare_sphere_le`, `ConvexBody.poincare_sphere_eq_iff`,
  `ConvexBody.poincare_sphere_sub_avg_le`, `ConvexBody.poincare_sphere_sub_avg_eq_iff`: sharp `C²`
  spherical Poincaré inequalities (zero-mean and centered-mean forms) and `iff` equality
  characterizations on `S^d` (`1 ≤ d`).
- `ConvexBody.neg_mul_integral_innerSupportFun_sq_elemSymm_succ_eq`: squared-support Newton-tensor
  integral identity for `-(k + 1) ∫_{S^d} h_K² σ_{k + 1} dσ`.
- `ConvexBody.weighted_poincare_unitBall_three_eq_witness`,
  `ConvexBody.weighted_poincare_unitBall_three_lt_witness`,
  `ConvexBody.poincare_sphere_two_eq_witness`,
  `ConvexBody.poincare_sphere_two_lt_witness`: concrete `[Nontrivial]` equality and
  strict-inequality witnesses on `S²`.

## References

* Mohammad N. Ivaki, Emanuel Milman, *Uniqueness of solutions to a class of isotropic curvature
  problems*, arXiv:2304.12839 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise

namespace ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Ambient and spherical second-order product-rule helpers -/

section Helpers

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

private abbrev Sph (d : ℕ) := Metric.sphere (0 : Euc d) 1

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h; norm_num at h

private lemma inv_norm_smul_eq_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x = NormedSpace.normalize x := by
  refine (smul_right_inj (norm_pos_iff.mpr hx).ne').mp ?_
  rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne', one_smul,
    NormedSpace.norm_smul_normalize]

private lemma continuous_integrable_toSphere {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_homogC2_sphere {n : ℕ} (F : homogC2Submodule n) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ F.val u.val) :=
  (mem_homogC2Submodule_iff.mp F.property).1.continuousOn.comp_continuous continuous_subtypeVal
    sphere_val_ne_zero

private lemma continuous_trace_newtonTensor_tangentialHessian {d k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ d) {K : ConvexBody (Euc d)} (hK : K.IsC2Plus) (G : homogC2Submodule (d + 1)) :
    Continuous (fun u : Sph d ↦
      LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
        (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
          tangentialHessian G.val u.val)) := by
  have hn1 : 1 ≤ d + 1 := Nat.le_add_left 1 d
  let tup : Fin d → homogC2Submodule (d + 1) := fun j ↦
    if j.val = 0 then G
    else if j.val < k then ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
    else ⟨(closedUnitBall (Euc d)).innerSupportFun,
      unitBall_innerSupportFun_mem_homogC2Submodule (d + 1)⟩
  have hcont_md : Continuous (fun u : Sph d ↦
      LinearMap.mixedDiscriminant fun j ↦
        tangentialHessian (tup (finCongr (finrank_orth_span_sphere hn1 u) j)).val u.val) :=
    continuous_mixedDiscriminant_tangentialHessian (F := fun i ↦ (tup i).val) hn1
      (fun i ↦ (mem_homogC2Submodule_iff.mp (tup i).property).1)
      (fun i x c hc ↦ (mem_homogC2Submodule_iff.mp (tup i).property).2 x c hc)
  refine ((continuous_const (y := (k : ℝ) * (d.choose k : ℝ))).mul hcont_md).congr fun u ↦ ?_
  simp only [Pi.mul_apply]
  have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = d := by
    simpa using finrank_orth_span_sphere hn1 u
  have hkd' : k ≤ Module.finrank ℝ (ℝ ∙ u.val)ᗮ := by rw [hdim]; exact hkd
  have hsym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
  rw [hsym.trace_newtonTensor_comp hk1 hkd' (tangentialHessian G.val u.val),
    show ((Module.finrank ℝ (ℝ ∙ u.val)ᗮ).choose k : ℝ) = (d.choose k : ℝ) by rw [hdim]]
  congr 1
  refine congrArg LinearMap.mixedDiscriminant (funext fun j ↦ ?_)
  have hj : j.val < d := j.isLt.trans_eq hdim
  change tangentialHessian (tup ⟨j.val, hj⟩).val u.val = _
  dsimp only [tup]
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · by_cases hjk : j.val < k
    · simp [hj0, hjk]
    · simp [hj0, hjk, tangentialHessian_closedUnitBall]

private lemma innerSupportFun_pos_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) (u : Metric.sphere (0 : E) 1) :
    0 < K.innerSupportFun u.val := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : (r / 2) • u.val ∈ K := hball (by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg (by positivity)]; linarith)
  have hle : ⟪(r / 2) • u.val, u.val⟫_ℝ ≤ K.innerSupportFun u.val :=
    K.inner_le_innerSupportFun u.val hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
    mul_one] at hle
  linarith

private lemma differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    {x : E} (hx : x ≠ 0) : DifferentiableAt ℝ h x :=
  (hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)

private lemma gradient_differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (gradient h) x :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp x
    (((hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
      le_rfl).differentiableAt one_ne_zero)

private lemma gradient_mul_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ H : E → ℝ}
    (hφ : ContDiffOn ℝ 2 φ ({0}ᶜ : Set E)) (hH : ContDiffOn ℝ 2 H ({0}ᶜ : Set E))
    {x : E} (hx : x ≠ 0) :
    gradient (fun z ↦ φ z * H z) x = φ x • gradient H x + H x • gradient φ x := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  have hd := (differentiableAt_of_contDiffOn hφ hx).hasFDerivAt.mul
    (differentiableAt_of_contDiffOn hH hx).hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, toDual_gradient, map_add, map_smul]

private lemma inner_fderiv_gradient_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ H : E → ℝ}
    (hφ : ContDiffOn ℝ 2 φ ({0}ᶜ : Set E)) (hH : ContDiffOn ℝ 2 H ({0}ᶜ : Set E))
    {x : E} (hx : x ≠ 0) (w : E) :
    ⟪fderiv ℝ (gradient (fun z ↦ φ z * H z)) x w, w⟫_ℝ =
      φ x * ⟪fderiv ℝ (gradient H) x w, w⟫_ℝ +
        H x * ⟪fderiv ℝ (gradient φ) x w, w⟫_ℝ +
        2 * ⟪gradient φ x, w⟫_ℝ * ⟪gradient H x, w⟫_ℝ := by
  have hev : gradient (fun z ↦ φ z * H z) =ᶠ[𝓝 x]
      fun y ↦ φ y • gradient H y + H y • gradient φ y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy using
      gradient_mul_of_contDiffOn hφ hH hy
  have hd : HasFDerivAt (fun y ↦ φ y • gradient H y + H y • gradient φ y)
      ((φ x • fderiv ℝ (gradient H) x + (fderiv ℝ φ x).smulRight (gradient H x)) +
        (H x • fderiv ℝ (gradient φ) x + (fderiv ℝ H x).smulRight (gradient φ x))) x :=
    ((differentiableAt_of_contDiffOn hφ hx).hasFDerivAt.smul
      (gradient_differentiableAt_of_contDiffOn hH hx).hasFDerivAt).add
      ((differentiableAt_of_contDiffOn hH hx).hasFDerivAt.smul
        (gradient_differentiableAt_of_contDiffOn hφ hx).hasFDerivAt)
  have hfφ : fderiv ℝ φ x w = ⟪gradient φ x, w⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hfH : fderiv ℝ H x w = ⟪gradient H x, w⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  rw [hev.fderiv_eq, hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    real_inner_smul_left, hfφ, hfH]
  ring

private lemma gradient_sq_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ}
    (hφ : ContDiffOn ℝ 2 φ ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    gradient (fun z ↦ φ z ^ 2) x = (2 * φ x) • gradient φ x := by
  rw [show (fun z ↦ φ z ^ 2) = fun z ↦ φ z * φ z from funext fun _ ↦ sq _,
    gradient_mul_of_contDiffOn hφ hφ hx, ← add_smul, two_mul]

private lemma inner_fderiv_gradient_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ}
    (hφ : ContDiffOn ℝ 2 φ ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) (w : E) :
    ⟪fderiv ℝ (gradient (fun z ↦ φ z ^ 2)) x w, w⟫_ℝ =
      2 * φ x * ⟪fderiv ℝ (gradient φ) x w, w⟫_ℝ + 2 * ⟪gradient φ x, w⟫_ℝ ^ 2 := by
  rw [show (fun z ↦ φ z ^ 2) = fun z ↦ φ z * φ z from funext fun _ ↦ sq _,
    inner_fderiv_gradient_mul hφ hφ hx w]
  ring

private lemma hasFDerivAt_norm_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1; ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma gradient_inv_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : E} (hx : x ≠ 0) :
    gradient (fun y : E ↦ ‖y‖⁻¹) x = -(‖x‖ ^ 3)⁻¹ • x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  have hd := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (hasFDerivAt_norm_hilbert hx)
  change HasFDerivAt (fun y : E ↦ ‖y‖⁻¹) _ x at hd
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  field_simp [hpos.ne']

private lemma inner_fderiv_gradient_inv_norm_tangential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u w : E} (hu : ‖u‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) :
    ⟪fderiv ℝ (gradient (fun y : E ↦ ‖y‖⁻¹)) u w, w⟫_ℝ = -⟪w, w⟫_ℝ := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hev : gradient (fun y : E ↦ ‖y‖⁻¹) =ᶠ[𝓝 u] fun y : E ↦ -(‖y‖⁻¹ ^ 3) • y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hu_ne] with y hy
    rw [gradient_inv_norm hy, inv_pow]
  have hinv1 : HasFDerivAt (fun y : E ↦ ‖y‖⁻¹)
      (-(‖u‖ ^ 2)⁻¹ • (‖u‖⁻¹ • innerSL ℝ u)) u := by
    change HasFDerivAt (Inv.inv ∘ fun y : E ↦ ‖y‖) _ u
    exact (hasDerivAt_inv (by rw [hu]; exact one_ne_zero)).comp_hasFDerivAt u
      (hasFDerivAt_norm_hilbert hu_ne)
  have hinv3 : HasFDerivAt (fun y : E ↦ -(‖y‖⁻¹ ^ 3)) _ u := (hinv1.pow 3).neg
  have hsm : HasFDerivAt (fun y : E ↦ -(‖y‖⁻¹ ^ 3) • y) _ u :=
    HasFDerivAt.smul (𝕜' := ℝ) hinv3 (hasFDerivAt_id u)
  rw [hev.fderiv_eq, hsm.fderiv]
  simp [hu, huw]

private lemma sphereTangentEquiv_mgradient_comp_coe {d : ℕ} {F : Euc d → ℝ} {x : Sph d}
    (hF : DifferentiableAt ℝ F x.val) :
    TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 d) (F ∘ Subtype.val) x) =
      (ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto (gradient F x.val) := by
  let g_perp : (ℝ ∙ x.val)ᗮ := (ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto (gradient F x.val)
  have heq : TauCeti.Manifold.mgradient (𝓡 d) (F ∘ Subtype.val) x =
      (TauCeti.sphereTangentEquiv x).symm g_perp := by
    refine (TauCeti.Manifold.eq_mgradient_iff.mpr fun v ↦ ?_).symm
    have hι : MDifferentiableAt (𝓡 d) 𝓘(ℝ, Euc d) Subtype.val x :=
      (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
    rw [← (TauCeti.sphereTangentEquiv x).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.inner_starProjection_left_eq_right,
      (ℝ ∙ x.val)ᗮ.starProjection_eq_self_iff.mpr (TauCeti.sphereTangentEquiv x v).property,
      ← TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
      ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hF hι v]
  rw [heq, LinearIsometryEquiv.apply_symm_apply]

private lemma trace_comp_eq_sum_eigenvalues {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {S : W →ₗ[ℝ] W} (hS : S.IsSymmetric)
    (M : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ W (S ∘ₗ M) =
      ∑ i : Fin (Module.finrank ℝ W),
        hS.eigenvalues rfl i *
          ⟪hS.eigenvectorBasis rfl i, M (hS.eigenvectorBasis rfl i)⟫_ℝ := by
  let eb := hS.eigenvectorBasis (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  rw [LinearMap.trace_eq_sum_inner (S ∘ₗ M) eb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, ← hS (eb i) (M (eb i)), hS.apply_eigenvectorBasis rfl i,
    real_inner_smul_left]
  rfl

private lemma inner_apply_self_eq_sum_eigenvalues {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {S : W →ₗ[ℝ] W} (hS : S.IsSymmetric)
    (g : W) :
    ⟪S g, g⟫_ℝ =
      ∑ i : Fin (Module.finrank ℝ W),
        hS.eigenvalues rfl i * ⟪g, hS.eigenvectorBasis rfl i⟫_ℝ ^ 2 := by
  let eb := hS.eigenvectorBasis (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  have hg : S g = ∑ i, ⟪eb i, g⟫_ℝ • S (eb i) := by
    conv_lhs => rw [← eb.sum_repr' g, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul S _ _
  rw [hg, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hS.apply_eigenvectorBasis rfl i, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (eb i) g]
  dsimp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

private def radialExtendSphere {d : ℕ} (f : Sph d → ℝ) (x : Euc d) : ℝ :=
  if hx : x = 0 then 0
  else f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩

private lemma radialExtendSphere_sphere {d : ℕ} (f : Sph d → ℝ) (u : Sph d) :
    radialExtendSphere f u.val = f u := by
  have hu0 : u.val ≠ 0 := sphere_val_ne_zero u
  simp only [radialExtendSphere, hu0, ↓reduceDIte]
  exact congrArg f (Subtype.ext (by dsimp only; rw [norm_eq_of_mem_sphere u, inv_one, one_smul]))

private lemma radialExtendSphere_smul_of_pos {d : ℕ} (f : Sph d → ℝ) {x : Euc d} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) : radialExtendSphere f (c • x) = radialExtendSphere f x := by
  have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
  simp only [radialExtendSphere, hx, hcx, ↓reduceDIte]
  exact congrArg f (Subtype.ext (by
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, mul_smul, inv_smul_smul₀ hc.ne']))

private lemma contDiffOn_radialExtendSphere {d : ℕ} {f : Sph d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    ContDiffOn ℝ 2 (radialExtendSphere f) ({0}ᶜ : Set (Euc d)) := by
  let U : TopologicalSpace.Opens (Euc d) := TauCeti.puncturedSpace (Euc d)
  have hcomp : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ) 2
      (f ∘ fun z : U ↦ (⟨NormedSpace.normalize (z : Euc d),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2
          (TauCeti.mem_puncturedSpace.mp z.property))⟩ : Sph d)) :=
    hf.comp (TauCeti.contMDiff_normalize_sphere (E := Euc d) (n := d) (m := 2))
  have heq : (radialExtendSphere f ∘ (Subtype.val : U → Euc d)) =
      (f ∘ fun z : U ↦ (⟨NormedSpace.normalize (z : Euc d),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2
          (TauCeti.mem_puncturedSpace.mp z.property))⟩ : Sph d)) := by
    funext z
    have hz0 : (z : Euc d) ≠ 0 := TauCeti.mem_puncturedSpace.mp z.property
    simp only [Function.comp_apply, radialExtendSphere, hz0, ↓reduceDIte]
    exact congrArg f (Subtype.ext (inv_norm_smul_eq_normalize hz0))
  intro x hx
  let z : U := ⟨x, TauCeti.mem_puncturedSpace.mpr hx⟩
  have hmd_sub : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ) 2
      (radialExtendSphere f ∘ (Subtype.val : U → Euc d)) z := by
    rw [heq]; exact hcomp.contMDiffAt
  have hmd : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ) 2 (radialExtendSphere f) x :=
    contMDiffAt_subtype_iff.mp hmd_sub
  exact (contMDiffAt_iff_contDiffAt.mp hmd).contDiffWithinAt

private lemma inner_gradient_radialExtendSphere_eq {d : ℕ} {f : Sph d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (u : Sph d) (w : (ℝ ∙ u.val)ᗮ) :
    ⟪gradient (radialExtendSphere f) u.val, w.val⟫_ℝ =
      ⟪TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u), w⟫_ℝ := by
  have hf_diff : DifferentiableAt ℝ (radialExtendSphere f) u.val :=
    differentiableAt_of_contDiffOn (contDiffOn_radialExtendSphere hf) (sphere_val_ne_zero u)
  have hf_comp : radialExtendSphere f ∘ (Subtype.val : Sph d → Euc d) = f :=
    funext (radialExtendSphere_sphere f)
  conv_rhs => rw [← hf_comp]
  rw [sphereTangentEquiv_mgradient_comp_coe hf_diff, Submodule.coe_inner,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.inner_starProjection_left_eq_right,
    (ℝ ∙ u.val)ᗮ.starProjection_eq_self_iff.mpr w.property]

end Helpers

/-! ### Section 2: Homogeneous `C²` spherical product and squared-support extensions -/

section Extensions

/-- Given a `C²` function `f` on the unit sphere `S^d` and `F ∈ homogC2Submodule (d + 1)`,
`homogC2OfSphereMul hf F` packages the positively `1`-homogeneous `C²` product extending
`u ↦ f u * F.1 u.1` via radial `0`-homogeneous extension of `f`. -/
def homogC2OfSphereMul {d : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (F : homogC2Submodule (d + 1)) :
    homogC2Submodule (d + 1) :=
  ⟨fun x ↦ if hx : x = 0 then 0
      else f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ * F.val x,
    mem_homogC2Submodule_iff.mpr
      ⟨((contDiffOn_radialExtendSphere hf).mul (mem_homogC2Submodule_iff.mp F.property).1).congr
          fun x _ ↦ by simp [radialExtendSphere],
        fun x c hc ↦ by
          rcases eq_or_lt_of_le hc with rfl | hc_pos
          · simp
          · by_cases hx : x = 0
            · simp [hx]
            · have hcx : c • x ≠ 0 := smul_ne_zero hc_pos.ne' hx
              have hrad := radialExtendSphere_smul_of_pos f hx hc_pos
              simp only [radialExtendSphere, hx, hcx, ↓reduceDIte] at hrad ⊢
              rw [hrad, (mem_homogC2Submodule_iff.mp F.property).2 x c hc]
              ring⟩⟩

/-- Definitional unfolding of `ConvexBody.homogC2OfSphereMul`. -/
theorem homogC2OfSphereMul_def {d : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (F : homogC2Submodule (d + 1))
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (homogC2OfSphereMul hf F).val x =
      if hx : x = 0 then 0
      else f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ * F.val x := by
  rfl

/-- Evaluation of `ConvexBody.homogC2OfSphereMul` at the origin. -/
@[simp, grind =]
theorem coe_homogC2OfSphereMul_zero {d : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (F : homogC2Submodule (d + 1)) :
    (homogC2OfSphereMul hf F).val 0 = 0 := by
  rw [homogC2OfSphereMul_def]; simp

/-- Evaluation of `ConvexBody.homogC2OfSphereMul` on the unit sphere `S^d`. -/
@[simp, grind =]
theorem coe_homogC2OfSphereMul_sphere {d : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (F : homogC2Submodule (d + 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (homogC2OfSphereMul hf F).val u.val = f u * F.val u.val := by
  have hu0 : u.val ≠ 0 := sphere_val_ne_zero u
  simp only [homogC2OfSphereMul_def, hu0, ↓reduceDIte]
  congr 2
  exact Subtype.ext (by dsimp only; rw [norm_eq_of_mem_sphere u, inv_one, one_smul])

/-- Given `F ∈ homogC2Submodule n`, `homogC2InvNormSq F` packages the positively `1`-homogeneous
`C²` function `x ↦ ‖x‖⁻¹ * F.1 x ^ 2` extending `u ↦ F.1 u.1 ^ 2` from `S^{n-1}`. -/
def homogC2InvNormSq {n : ℕ} (F : homogC2Submodule n) : homogC2Submodule n :=
  let hinv : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖⁻¹)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).contDiffWithinAt
  ⟨fun x ↦ ‖x‖⁻¹ * F.val x ^ 2,
    mem_homogC2Submodule_iff.mpr
      ⟨hinv.mul ((mem_homogC2Submodule_iff.mp F.property).1.pow 2),
        fun x c hc ↦ by
          rcases eq_or_lt_of_le hc with rfl | hc_pos
          · simp [apply_zero_of_mem_homogC2Submodule F.property]
          · by_cases hx : x = 0
            · simp [hx, apply_zero_of_mem_homogC2Submodule F.property]
            · rw [norm_smul, Real.norm_of_nonneg hc,
                (mem_homogC2Submodule_iff.mp F.property).2 x c hc, mul_inv_rev]
              have hc_ne : c ≠ 0 := hc_pos.ne'
              field_simp [hc_ne]⟩⟩

/-- Definitional unfolding of `ConvexBody.homogC2InvNormSq`. -/
theorem homogC2InvNormSq_def {n : ℕ} (F : homogC2Submodule n) (x : EuclideanSpace ℝ (Fin n)) :
    (homogC2InvNormSq F).val x = ‖x‖⁻¹ * F.val x ^ 2 := by
  rfl

/-- Evaluation of `ConvexBody.homogC2InvNormSq` at the origin. -/
@[simp, grind =]
theorem coe_homogC2InvNormSq_zero {n : ℕ} (F : homogC2Submodule n) :
    (homogC2InvNormSq F).val 0 = 0 := by
  rw [homogC2InvNormSq_def, norm_zero, inv_zero, zero_mul]

/-- Evaluation of `ConvexBody.homogC2InvNormSq` on the unit sphere `S^{n-1}`. -/
@[simp, grind =]
theorem coe_homogC2InvNormSq_sphere {n : ℕ} (F : homogC2Submodule n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (homogC2InvNormSq F).val u.val = F.val u.val ^ 2 := by
  rw [homogC2InvNormSq_def, norm_eq_of_mem_sphere u, inv_one, one_mul]

end Extensions

/-! ### Section 3: Tangential-Hessian quadratic cancellation and curvature integration by parts -/

section CurvatureIntegrationByParts

/-- **Pointwise tangential-Hessian quadratic cancellation**: for any `C²` function `f : S^d → ℝ`,
any `F ∈ homogC2Submodule (d + 1)`, `u ∈ S^d`, and `w ∈ (ℝ ∙ u.1)ᗮ`, expanding the second-order
product rule for `f̃ * F` and `f̃² * F` cancels all second derivatives of `f̃` and cross-gradient
terms `∇f̃ · ∇F`: `2 f(u) ⟪w, A[f̃ F](u) w⟫ - ⟪w, A[f̃² F](u) w⟫ =
f(u)² ⟪w, A[F](u) w⟫ - 2 F(u) ⟪∇_{S^d} f(u), w⟫²`. -/
theorem mul_inner_tangentialHessian_homogC2OfSphereMul_sub_sq_eq {d : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (F : homogC2Submodule (d + 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (w : (ℝ ∙ u.val)ᗮ) :
    2 * f u * ⟪w, tangentialHessian (homogC2OfSphereMul hf F).val u.val w⟫_ℝ -
        ⟪w, tangentialHessian (homogC2OfSphereMul (hf.pow 2) F).val u.val w⟫_ℝ =
      f u ^ 2 * ⟪w, tangentialHessian F.val u.val w⟫_ℝ -
        2 * F.val u.val *
          ⟪TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u), w⟫_ℝ ^ 2 := by
  have hu_ne : u.val ≠ 0 := sphere_val_ne_zero u
  have hf_rad : ContDiffOn ℝ 2 (radialExtendSphere f) ({0}ᶜ : Set (Euc d)) :=
    contDiffOn_radialExtendSphere hf
  have hF_c2 : ContDiffOn ℝ 2 F.val ({0}ᶜ : Set (Euc d)) :=
    (mem_homogC2Submodule_iff.mp F.property).1
  have heq₁ : (homogC2OfSphereMul hf F).val = fun z ↦ radialExtendSphere f z * F.val z := by
    funext z; by_cases hz : z = 0 <;> simp [homogC2OfSphereMul_def, radialExtendSphere, hz]
  have heq₂ : (homogC2OfSphereMul (hf.pow 2) F).val =
      fun z ↦ radialExtendSphere f z ^ 2 * F.val z := by
    funext z; by_cases hz : z = 0 <;> simp [homogC2OfSphereMul_def, radialExtendSphere, hz]
  rw [real_inner_comm (tangentialHessian (homogC2OfSphereMul hf F).val u.val w) w,
    real_inner_comm (tangentialHessian (homogC2OfSphereMul (hf.pow 2) F).val u.val w) w,
    real_inner_comm (tangentialHessian F.val u.val w) w,
    inner_tangentialHessian_eq, inner_tangentialHessian_eq, inner_tangentialHessian_eq,
    heq₁, heq₂, inner_fderiv_gradient_mul hf_rad hF_c2 hu_ne w.val,
    inner_fderiv_gradient_mul (hf_rad.pow 2) hF_c2 hu_ne w.val,
    inner_fderiv_gradient_sq hf_rad hu_ne w.val, gradient_sq_of_contDiffOn hf_rad hu_ne,
    real_inner_smul_left, radialExtendSphere_sphere, inner_gradient_radialExtendSphere_eq hf u w]
  ring

/-- **Spherical curvature integration-by-parts identity**: for `1 ≤ d`, `1 ≤ k ≤ d`, a `C²_+`
convex body `K` in `EuclideanSpace ℝ (Fin (d + 1))`, and any `C²` function `f : S^d → ℝ`,
integrating `(f h_K) * tr(S_k(A[h_K]) ∘ A[f̃ h_K])` over `S^d` yields
`k ∫_{S^d} f² h_K σ_k dσ - ∫_{S^d} h_K² ⟪S_k(A[h_K]) ∇_{S^d} f, ∇_{S^d} f⟫ dσ`. -/
theorem integral_mul_innerSupportFun_trace_newtonTensor_homogC2OfSphereMul {d k : ℕ}
    (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (d + 1)))} (hK : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (f u * K.innerSupportFun u.val) * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
          (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
            tangentialHessian
              (homogC2OfSphereMul hf
                ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩).val u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      (k : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          f u ^ 2 * K.innerSupportFun u.val *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) -
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          K.innerSupportFun u.val ^ 2 *
            ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val)
                (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)),
              TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  let hK_sub : homogC2Submodule (d + 1) :=
    ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
  let F₁ : homogC2Submodule (d + 1) := homogC2OfSphereMul hf hK_sub
  let F₂ : homogC2Submodule (d + 1) := homogC2OfSphereMul (hf.pow 2) hK_sub
  let σ : Measure (Sph d) := (volume : Measure (Euc d)).toSphere
  let term₁ (u : Sph d) : ℝ :=
    (f u * K.innerSupportFun u.val) * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
      (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
        tangentialHessian F₁.val u.val)
  let term₂ (u : Sph d) : ℝ :=
    K.innerSupportFun u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
      (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
        tangentialHessian F₂.val u.val)
  let term_sq (u : Sph d) : ℝ :=
    f u ^ 2 * K.innerSupportFun u.val *
      LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
  let term_grad (u : Sph d) : ℝ :=
    K.innerSupportFun u.val ^ 2 *
      ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val)
          (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)),
        TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)⟫_ℝ
  have hpt (u : Sph d) :
      2 * term₁ u - term₂ u = (k : ℝ) * term_sq u - 2 * term_grad u := by
    have hτ_sym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
    have hS_sym := hτ_sym.newtonTensor k
    let eb := hS_sym.eigenvectorBasis (rfl : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = _)
    let μ := hS_sym.eigenvalues (rfl : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = _)
    let g := TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)
    have hsum :
        2 * f u * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
            (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
              tangentialHessian F₁.val u.val) -
          LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
            (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
              tangentialHessian F₂.val u.val) =
        f u ^ 2 * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
            (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
              tangentialHessian K.innerSupportFun u.val) -
          2 * K.innerSupportFun u.val *
            ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) g, g⟫_ℝ := by
      rw [trace_comp_eq_sum_eigenvalues hS_sym (tangentialHessian F₁.val u.val),
        trace_comp_eq_sum_eigenvalues hS_sym (tangentialHessian F₂.val u.val),
        trace_comp_eq_sum_eigenvalues hS_sym (tangentialHessian K.innerSupportFun u.val),
        inner_apply_self_eq_sum_eigenvalues hS_sym g, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hquad := mul_inner_tangentialHessian_homogC2OfSphereMul_sub_sq_eq hf hK_sub u (eb i)
      dsimp only [F₁, F₂, hK_sub, g] at hquad ⊢
      linear_combination μ i * hquad
    rw [← LinearMap.commute_newtonTensor, hτ_sym.trace_comp_newtonTensor] at hsum
    dsimp only [term₁, term₂, term_sq, term_grad, g]
    linear_combination K.innerSupportFun u.val * hsum
  have hc₁ : Continuous term₁ :=
    (hf.continuous.mul (continuous_homogC2_sphere hK_sub)).mul
      (continuous_trace_newtonTensor_tangentialHessian hk1 hkd hK F₁)
  have hc₂ : Continuous term₂ :=
    (continuous_homogC2_sphere hK_sub).mul
      (continuous_trace_newtonTensor_tangentialHessian hk1 hkd hK F₂)
  have hc_sq : Continuous term_sq :=
    ((hf.continuous.pow 2).mul (continuous_homogC2_sphere hK_sub)).mul
      (continuous_elemSymm_tangentialHessian (Nat.le_add_left 1 d) hkd hK)
  have hc_grad : Continuous term_grad := by
    refine (((continuous_const (y := (1 / 2 : ℝ))).mul
      (((continuous_const (y := (k : ℝ))).mul hc_sq).sub
        (((continuous_const (y := (2 : ℝ))).mul hc₁).sub hc₂))).congr fun u ↦ ?_)
    simp only [Pi.mul_apply, Pi.sub_apply]
    linarith [hpt u]
  have hint_lhs :
      ∫ u, (2 * term₁ u - term₂ u) ∂σ = 2 * (∫ u, term₁ u ∂σ) - ∫ u, term₂ u ∂σ := by
    rw [integral_sub ((continuous_integrable_toSphere hc₁).const_mul 2)
      (continuous_integrable_toSphere hc₂), integral_const_mul]
  have hint_rhs :
      ∫ u, ((k : ℝ) * term_sq u - 2 * term_grad u) ∂σ =
        (k : ℝ) * (∫ u, term_sq u ∂σ) - 2 * ∫ u, term_grad u ∂σ := by
    rw [integral_sub ((continuous_integrable_toSphere hc_sq).const_mul (k : ℝ))
      ((continuous_integrable_toSphere hc_grad).const_mul 2),
      integral_const_mul, integral_const_mul]
  have hint_eq : 2 * (∫ u, term₁ u ∂σ) - ∫ u, term₂ u ∂σ =
      (k : ℝ) * (∫ u, term_sq u ∂σ) - 2 * ∫ u, term_grad u ∂σ :=
    hint_lhs.symm.trans ((integral_congr_ae (ae_of_all _ hpt)).trans hint_rhs)
  have hint_F₂ : ∫ u, term₂ u ∂σ = (k : ℝ) * ∫ u, term_sq u ∂σ := by
    dsimp only [term₂, term_sq]
    rw [integral_innerSupportFun_mul_trace_newtonTensor_tangentialHessian
      (by omega : 2 ≤ d + 1) hk1 hkd hK F₂]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      simp [F₂, hK_sub, coe_homogC2OfSphereMul_sphere])
  linarith

end CurvatureIntegrationByParts

/-! ### Section 4: Weighted curvature Poincaré inequality and equality characterization -/

section WeightedPoincare

private lemma integral_homogC2OfSphereMul_trace_eq {d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k)
    (hkd : k ≤ d) {K : ConvexBody (Euc d)} (hK : K.IsC2Plus) {f : Sph d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    let F₁ := homogC2OfSphereMul hf ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
    (∫ u : Sph d, F₁.val u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
        (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
          tangentialHessian F₁.val u.val) ∂(volume : Measure (Euc d)).toSphere) =
      (k : ℝ) * (∫ u : Sph d, f u ^ 2 * K.innerSupportFun u.val *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
          ∂(volume : Measure (Euc d)).toSphere) -
        ∫ u : Sph d, K.innerSupportFun u.val ^ 2 *
          ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val)
              (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)),
            TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)⟫_ℝ
          ∂(volume : Measure (Euc d)).toSphere := by
  intro F₁
  rw [← integral_mul_innerSupportFun_trace_newtonTensor_homogC2OfSphereMul hd hk1 hkd hK hf]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [F₁, coe_homogC2OfSphereMul_sphere])

private lemma integral_homogC2OfSphereMul_elemSymm_eq {d k : ℕ}
    {K : ConvexBody (Euc d)} (hK : K.IsC2Plus) {f : Sph d → ℝ} (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    let F₁ := homogC2OfSphereMul hf ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
    (∫ u : Sph d, F₁.val u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (Euc d)).toSphere) =
      ∫ u : Sph d, f u * K.innerSupportFun u.val *
        LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (Euc d)).toSphere :=
  integral_congr_ae (ae_of_all _ fun u ↦ by simp [coe_homogC2OfSphereMul_sphere])

/-- **Weighted Curvature Poincaré Inequality (general variance form)**: for `1 ≤ d`, `1 ≤ k ≤ d`,
a `C²_+` convex body `K` in `EuclideanSpace ℝ (Fin (d + 1))`, and any `C²` function `f : S^d → ℝ`,
`(∫ h_K σ_k dσ) * (k ∫ f² h_K σ_k dσ - ∫ h_K² ⟪S_k(A[h_K]) ∇f, ∇f⟫ dσ) ≤ k (∫ f h_K σ_k dσ)²`. -/
theorem weighted_poincare_sub_le {d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (d + 1)))} (hK : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        K.innerSupportFun u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) *
      ((k : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          f u ^ 2 * K.innerSupportFun u.val *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) -
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          K.innerSupportFun u.val ^ 2 *
            ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val)
                (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)),
              TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ≤
      (k : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        f u * K.innerSupportFun u.val *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ^ 2 := by
  let F₁ := homogC2OfSphereMul hf ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haf := local_aleksandrovFenchel_le (by omega : 2 ≤ d + 1) hk1 hkd hK F₁
  rw [integral_homogC2OfSphereMul_trace_eq hd hk1 hkd hK hf,
    integral_homogC2OfSphereMul_elemSymm_eq hK hf] at haf
  have hmul := mul_le_mul_of_nonneg_left haf (Nat.cast_nonneg (α := ℝ) k)
  refine le_trans ?_ hmul
  exact le_of_eq (by field_simp [hk0])

/-- **Equality Characterization in the General-Variance Weighted Curvature Poincaré Inequality**:
for `1 ≤ d`, `1 ≤ k ≤ d`, a `C²_+` convex body `K` in `EuclideanSpace ℝ (Fin (d + 1))` with
`0 ∈ interior K`, and `f : S^d → ℝ` of class `C²`, equality holds in `weighted_poincare_sub_le`
if and only if `f u = ⟪u.1, v⟫_ℝ / K.innerSupportFun u.1 + c` for some `v` and `c`. -/
theorem weighted_poincare_sub_eq_iff {d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (d + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        K.innerSupportFun u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) *
      ((k : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          f u ^ 2 * K.innerSupportFun u.val *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) -
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          K.innerSupportFun u.val ^ 2 *
            ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val)
                (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)),
              TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      (k : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        f u * K.innerSupportFun u.val *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ^ 2 ↔
      ∃ (v : EuclideanSpace ℝ (Fin (d + 1))) (c : ℝ),
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          f u = ⟪u.val, v⟫_ℝ / K.innerSupportFun u.val + c := by
  let F₁ := homogC2OfSphereMul hf ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haf_iff := local_aleksandrovFenchel_eq_iff (by omega : 2 ≤ d + 1) hk1 hkd hK h0 F₁
  rw [integral_homogC2OfSphereMul_trace_eq hd hk1 hkd hK hf,
    integral_homogC2OfSphereMul_elemSymm_eq hK hf] at haf_iff
  have hscale_iff : ∀ a b c : ℝ,
      a * b = (k : ℝ) * c ^ 2 ↔ a * ((k : ℝ)⁻¹ * b) = c ^ 2 := fun a b c ↦
    ⟨fun h ↦ mul_left_cancel₀ hk0 (calc
        (k : ℝ) * (a * ((k : ℝ)⁻¹ * b)) = a * b := by field_simp [hk0]
        _ = (k : ℝ) * c ^ 2 := h),
      fun h ↦ calc
        a * b = (k : ℝ) * (a * ((k : ℝ)⁻¹ * b)) := by field_simp [hk0]
        _ = (k : ℝ) * c ^ 2 := by rw [h]⟩
  refine (hscale_iff _ _ _).trans (haf_iff.trans ?_)
  refine ⟨fun ⟨v, c, hvc⟩ ↦ ⟨v, c, fun u ↦ ?_⟩, fun ⟨v, c, hvc⟩ ↦ ⟨v, c, fun u ↦ ?_⟩⟩
  · have hu := hvc u
    rw [coe_homogC2OfSphereMul_sphere, real_inner_comm] at hu
    have hpos : K.innerSupportFun u.val ≠ 0 := (innerSupportFun_pos_of_zero_mem_interior h0 u).ne'
    change f u * K.innerSupportFun u.val = ⟪u.val, v⟫_ℝ + c * K.innerSupportFun u.val at hu
    field_simp [hpos]; linarith
  · rw [coe_homogC2OfSphereMul_sphere, hvc u, real_inner_comm v u.val]
    dsimp only
    have hpos : K.innerSupportFun u.val ≠ 0 := (innerSupportFun_pos_of_zero_mem_interior h0 u).ne'
    field_simp [hpos]

/-- **Sharp Weighted Curvature Poincaré Inequality (zero-mean form)**: for `1 ≤ d`, `1 ≤ k ≤ d`,
a `C²_+` convex body `K` in `EuclideanSpace ℝ (Fin (d + 1))` with `0 ∈ interior K`, and any `C²`
function `f : S^d → ℝ` satisfying `∫_{S^d} f h_K σ_k dσ = 0`,
`k ∫_{S^d} f² h_K σ_k dσ ≤ ∫_{S^d} h_K² ⟪S_k(A[h_K]) ∇_{S^d} f, ∇_{S^d} f⟫ dσ`. -/
theorem weighted_poincare_le {d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (d + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f)
    (hmean : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      f u * K.innerSupportFun u.val *
        LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere = 0) :
    (k : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        f u ^ 2 * K.innerSupportFun u.val *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        K.innerSupportFun u.val ^ 2 *
          ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val)
              (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)),
            TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  have hle := weighted_poincare_sub_le hd hk1 hkd hK hf
  rw [hmean, sq, mul_zero, mul_zero] at hle
  have hpos := integral_innerSupportFun_mul_elemSymm_pos (Nat.le_add_left 1 d) hkd hK h0
  linarith [nonpos_of_mul_nonpos_right hle hpos]

/-- **Equality Characterization in the Weighted Curvature Poincaré Inequality**: under the
hypotheses of `weighted_poincare_le`, equality holds if and only if
`f u = ⟪u.1, v⟫_ℝ / K.innerSupportFun u.1` on `S^d` for some `v` in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem weighted_poincare_eq_iff {d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (d + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f)
    (hmean : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      f u * K.innerSupportFun u.val *
        LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere = 0) :
    (k : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        f u ^ 2 * K.innerSupportFun u.val *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        K.innerSupportFun u.val ^ 2 *
          ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val)
              (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)),
            TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ↔
      ∃ v : EuclideanSpace ℝ (Fin (d + 1)),
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          f u = ⟪u.val, v⟫_ℝ / K.innerSupportFun u.val := by
  have hI₀_pos := integral_innerSupportFun_mul_elemSymm_pos (Nat.le_add_left 1 d) hkd hK h0
  have hsub_iff := weighted_poincare_sub_eq_iff hd hk1 hkd hK h0 hf
  rw [hmean, sq, mul_zero, mul_zero, mul_eq_zero, or_iff_right hI₀_pos.ne', sub_eq_zero] at hsub_iff
  refine hsub_iff.trans ⟨fun ⟨v, c, hvc⟩ ↦ ⟨v, ?_⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, 0, fun u ↦ by rw [hv u, add_zero]⟩⟩
  let σ : Measure (Sph d) := (volume : Measure (Euc d)).toSphere
  let el (u : Sph d) : ℝ := LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
  have hcont_el : Continuous el :=
    continuous_elemSymm_tangentialHessian (Nat.le_add_left 1 d) hkd hK
  have hexp : (fun u : Sph d ↦ f u * K.innerSupportFun u.val * el u) =
      fun u : Sph d ↦ ⟪v, u.val⟫_ℝ * el u + c * (K.innerSupportFun u.val * el u) := by
    funext u
    have hpos : K.innerSupportFun u.val ≠ 0 := (innerSupportFun_pos_of_zero_mem_interior h0 u).ne'
    rw [hvc u, real_inner_comm]
    field_simp [hpos]
  have hc0 : c = 0 := by
    have hm := hmean
    change ∫ u : Sph d, f u * K.innerSupportFun u.val * el u ∂σ = 0 at hm
    rw [hexp, integral_add
      (continuous_integrable_toSphere (f := fun u : Sph d ↦ ⟪v, u.val⟫_ℝ * el u)
        (((innerSL ℝ v).continuous.comp continuous_subtypeVal).mul hcont_el))
      (continuous_integrable_toSphere
        (f := fun u : Sph d ↦ c * (K.innerSupportFun u.val * el u))
        (continuous_const.mul ((continuous_homogC2_sphere
          ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩).mul hcont_el))),
      integral_inner_mul_elemSymm_tangentialHessian_eq_zero (Nat.le_add_left 1 d) k hK v,
      zero_add, integral_const_mul] at hm
    exact (mul_eq_zero.mp hm).resolve_right hI₀_pos.ne'
  intro u; rw [hvc u, hc0, add_zero]

end WeightedPoincare

/-! ### Section 5: Sharp `C²` spherical Poincaré inequality on `S^d` -/

section SphericalPoincare

private lemma elemSymm_one_unitBall_sphere {d : ℕ} (u : Sph d) :
    LinearMap.elemSymm 1 (tangentialHessian (closedUnitBall (Euc d)).innerSupportFun u.val) =
      (d : ℝ) := by
  rw [tangentialHessian_closedUnitBall, LinearMap.elemSymm_id,
    finrank_orth_span_sphere (Nat.le_add_left 1 d) u, Nat.add_sub_cancel, Nat.choose_one_right]

private lemma unitBall_grad_integrand_eq {d : ℕ} {f : Sph d → ℝ} :
    (fun u : Sph d ↦
        (closedUnitBall (Euc d)).innerSupportFun u.val ^ 2 *
          ⟪LinearMap.newtonTensor 1
              (tangentialHessian (closedUnitBall (Euc d)).innerSupportFun u.val)
              (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)),
            TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 d) f u)⟫_ℝ) =
      fun u : Sph d ↦ ‖TauCeti.Manifold.mgradient (𝓡 d) f u‖ ^ 2 := by
  funext u
  rw [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u, one_pow, one_mul,
    LinearMap.newtonTensor_one, LinearMap.id_apply, (TauCeti.sphereTangentEquiv u).inner_map_map,
    real_inner_self_eq_norm_sq]

private lemma integral_one_toSphere_pos (d : ℕ) :
    0 < ∫ _ : Sph d, (1 : ℝ) ∂(volume : Measure (Euc d)).toSphere := by
  rw [integral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

private lemma integral_unitBall_mul_elemSymm_one {d : ℕ} (g : Sph d → ℝ) :
    (∫ u : Sph d, g u * (closedUnitBall (Euc d)).innerSupportFun u.val *
        LinearMap.elemSymm 1 (tangentialHessian (closedUnitBall (Euc d)).innerSupportFun u.val)
        ∂(volume : Measure (Euc d)).toSphere) =
      (d : ℝ) * ∫ u : Sph d, g u ∂(volume : Measure (Euc d)).toSphere := by
  rw [show (fun u : Sph d ↦ g u * (closedUnitBall (Euc d)).innerSupportFun u.val *
        LinearMap.elemSymm 1 (tangentialHessian (closedUnitBall (Euc d)).innerSupportFun u.val)) =
      fun u : Sph d ↦ (d : ℝ) * g u from funext fun u ↦ by
        rw [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u,
          elemSymm_one_unitBall_sphere]; ring,
    integral_const_mul]

private lemma integral_sub_avg_toSphere_eq_zero {d : ℕ} {f : Sph d → ℝ} (hf : Continuous f) :
    ∫ u : Sph d, (f u - (∫ v : Sph d, f v ∂(volume : Measure (Euc d)).toSphere) /
        (∫ _ : Sph d, (1 : ℝ) ∂(volume : Measure (Euc d)).toSphere))
      ∂(volume : Measure (Euc d)).toSphere = 0 := by
  let σ : Measure (Sph d) := (volume : Measure (Euc d)).toSphere
  let avg : ℝ := (∫ v : Sph d, f v ∂σ) / (∫ _ : Sph d, (1 : ℝ) ∂σ)
  have hvol_ne : (∫ _ : Sph d, (1 : ℝ) ∂σ) ≠ 0 := (integral_one_toSphere_pos d).ne'
  rw [integral_sub (continuous_integrable_toSphere hf) (integrable_const avg),
    show (∫ _ : Sph d, avg ∂σ) = avg * ∫ _ : Sph d, (1 : ℝ) ∂σ by
      rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul]; ring,
    div_mul_cancel₀ _ hvol_ne, sub_self]

private lemma mgradient_sub_const_sphere {d : ℕ} {f : Sph d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (c : ℝ) (u : Sph d) :
    TauCeti.Manifold.mgradient (𝓡 d) (fun v ↦ f v - c) u =
      TauCeti.Manifold.mgradient (𝓡 d) f u := by
  have hadd : (fun v : Sph d ↦ f v - c) = f + fun _ : Sph d ↦ -c :=
    funext fun _ ↦ sub_eq_add_neg _ _
  rw [hadd, TauCeti.Manifold.mgradient_add ((hf.of_le one_le_two).mdifferentiable one_ne_zero)
    (contMDiff_const.mdifferentiable one_ne_zero), Pi.add_apply,
    TauCeti.Manifold.mgradient_const, Pi.zero_apply, add_zero]

/-- **Sharp `C²` Spherical Poincaré Inequality (zero-mean form)**: for `1 ≤ d` and any `C²`
function `f : S^d → ℝ` with `∫_{S^d} f dσ = 0`,
`d ∫_{S^d} f² dσ ≤ ∫_{S^d} ‖∇_{S^d} f‖² dσ`. -/
theorem poincare_sphere_le {d : ℕ} (hd : 1 ≤ d)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f)
    (hmean : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      f u ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere = 0) :
    (d : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        f u ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ‖TauCeti.Manifold.mgradient (𝓡 d) f u‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  have hmean_B : ∫ u : Sph d, f u * (closedUnitBall (Euc d)).innerSupportFun u.val *
      LinearMap.elemSymm 1 (tangentialHessian (closedUnitBall (Euc d)).innerSupportFun u.val)
      ∂(volume : Measure (Euc d)).toSphere = 0 := by
    rw [integral_unitBall_mul_elemSymm_one, hmean, mul_zero]
  have hle := weighted_poincare_le hd le_rfl hd (isC2Plus_closedUnitBall (d + 1))
    (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall) hf hmean_B
  rwa [Nat.cast_one, one_mul, integral_unitBall_mul_elemSymm_one (fun u ↦ f u ^ 2),
    unitBall_grad_integrand_eq] at hle

/-- **Equality Characterization in the Sharp `C²` Spherical Poincaré Inequality**: under the
hypotheses of `poincare_sphere_le`, equality holds if and only if `f u = ⟪u.1, v⟫_ℝ` on `S^d` for
some `v ∈ EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem poincare_sphere_eq_iff {d : ℕ} (hd : 1 ≤ d)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f)
    (hmean : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      f u ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere = 0) :
    (d : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        f u ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ‖TauCeti.Manifold.mgradient (𝓡 d) f u‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ↔
      ∃ v : EuclideanSpace ℝ (Fin (d + 1)),
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, f u = ⟪u.val, v⟫_ℝ := by
  have hmean_B : ∫ u : Sph d, f u * (closedUnitBall (Euc d)).innerSupportFun u.val *
      LinearMap.elemSymm 1 (tangentialHessian (closedUnitBall (Euc d)).innerSupportFun u.val)
      ∂(volume : Measure (Euc d)).toSphere = 0 := by
    rw [integral_unitBall_mul_elemSymm_one, hmean, mul_zero]
  have hiff := weighted_poincare_eq_iff hd le_rfl hd (isC2Plus_closedUnitBall (d + 1))
    (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall) hf hmean_B
  rw [Nat.cast_one, one_mul, integral_unitBall_mul_elemSymm_one (fun u ↦ f u ^ 2),
    unitBall_grad_integrand_eq] at hiff
  refine hiff.trans ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun u ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, fun u ↦ ?_⟩⟩
  · simpa [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u] using hv u
  · simp [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u, hv u]

/-- **Sharp `C²` Spherical Poincaré Inequality (centered-mean form)**: for `1 ≤ d` and any `C²`
function `f : S^d → ℝ`,
`d ∫_{S^d} (f - (∫ f dσ) / (∫ 1 dσ))² dσ ≤ ∫_{S^d} ‖∇_{S^d} f‖² dσ`. -/
theorem poincare_sphere_sub_avg_le {d : ℕ} (hd : 1 ≤ d)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    (d : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (f u -
          (∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
              f v ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) /
            (∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
              (1 : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ‖TauCeti.Manifold.mgradient (𝓡 d) f u‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  simpa only [mgradient_sub_const_sphere hf] using
    poincare_sphere_le hd (hf.sub contMDiff_const) (integral_sub_avg_toSphere_eq_zero hf.continuous)

/-- **Equality Characterization in the Centered-Mean Spherical Poincaré Inequality**: for `1 ≤ d`
and any `C²` function `f : S^d → ℝ`, equality holds in `poincare_sphere_sub_avg_le` if and only if
`f u = c + ⟪u.1, v⟫_ℝ` on `S^d` for some `c : ℝ` and `v ∈ EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem poincare_sphere_sub_avg_eq_iff {d : ℕ} (hd : 1 ≤ d)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    (d : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (f u -
          (∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
              f v ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) /
            (∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
              (1 : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ‖TauCeti.Manifold.mgradient (𝓡 d) f u‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ↔
      ∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))),
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, f u = c + ⟪u.val, v⟫_ℝ := by
  let σ : Measure (Sph d) := (volume : Measure (Euc d)).toSphere
  let avg : ℝ := (∫ v : Sph d, f v ∂σ) / (∫ _ : Sph d, (1 : ℝ) ∂σ)
  have hvol_ne : (∫ _ : Sph d, (1 : ℝ) ∂σ) ≠ 0 := (integral_one_toSphere_pos d).ne'
  have hiff := poincare_sphere_eq_iff hd (hf.sub contMDiff_const)
    (integral_sub_avg_toSphere_eq_zero hf.continuous)
  simp_rw [mgradient_sub_const_sphere hf] at hiff
  refine hiff.trans ⟨fun ⟨v, hv⟩ ↦ ⟨avg, v, fun u ↦ by linarith [hv u]⟩, fun ⟨c, v, hcv⟩ ↦ ?_⟩
  have hint_lin : ∫ u : Sph d, ⟪u.val, v⟫_ℝ ∂σ = 0 := by
    have h0 := integral_inner_mul_elemSymm_tangentialHessian_eq_zero (Nat.le_add_left 1 d) 0
      (isC2Plus_closedUnitBall (d + 1)) v
    simpa [LinearMap.elemSymm_zero, real_inner_comm] using h0
  have havg_eq : avg = c := by
    dsimp only [avg]
    rw [show f = fun u : Sph d ↦ c + ⟪u.val, v⟫_ℝ from funext hcv,
      integral_add (integrable_const c)
        (continuous_integrable_toSphere (continuous_subtypeVal.inner continuous_const)),
      hint_lin, add_zero,
      show (∫ _ : Sph d, c ∂σ) = c * ∫ _ : Sph d, (1 : ℝ) ∂σ by
        rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul]; ring,
      mul_div_cancel_right₀ c hvol_ne]
  exact ⟨v, fun u ↦ by change f u - avg = ⟪u.val, v⟫_ℝ; rw [hcv u, havg_eq, add_sub_cancel_left]⟩

end SphericalPoincare

/-! ### Section 6: Squared-support Newton-tensor identity -/

section SquaredSupportIdentity

private lemma inner_tangentialHessian_homogC2InvNormSq_eq {d : ℕ}
    {K : ConvexBody (Euc d)} (hK : K.IsC2Plus) (u : Sph d) (w : (ℝ ∙ u.val)ᗮ) :
    ⟪w, tangentialHessian
        (homogC2InvNormSq ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩).val
        u.val w⟫_ℝ =
      2 * K.innerSupportFun u.val * ⟪w, tangentialHessian K.innerSupportFun u.val w⟫_ℝ -
        K.innerSupportFun u.val ^ 2 * ⟪w, w⟫_ℝ +
        2 * ⟪TauCeti.sphereTangentEquiv u
              (TauCeti.Manifold.mgradient (𝓡 d) (K.innerSupportFun ∘ Subtype.val) u),
            w⟫_ℝ ^ 2 := by
  have hu_ne : u.val ≠ 0 := sphere_val_ne_zero u
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc d)) := (isC2Plus_iff.mp hK).1
  have hinv_c2 : ContDiffOn ℝ 2 (fun z : Euc d ↦ ‖z‖⁻¹) ({0}ᶜ : Set (Euc d)) := fun z hz ↦
    ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).contDiffWithinAt
  have horth_grad : ⟪gradient (fun z : Euc d ↦ ‖z‖⁻¹) u.val, w.val⟫_ℝ = 0 := by
    rw [gradient_inv_norm hu_ne, norm_eq_of_mem_sphere u, one_pow, inv_one, neg_one_smul,
      inner_neg_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, neg_zero]
  have hgrad_proj : ⟪gradient K.innerSupportFun u.val, w.val⟫_ℝ =
      ⟪TauCeti.sphereTangentEquiv u
          (TauCeti.Manifold.mgradient (𝓡 d) (K.innerSupportFun ∘ Subtype.val) u), w⟫_ℝ := by
    rw [sphereTangentEquiv_mgradient_comp_coe (differentiableAt_of_contDiffOn hK2 hu_ne),
      Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.inner_starProjection_left_eq_right,
      (ℝ ∙ u.val)ᗮ.starProjection_eq_self_iff.mpr w.property]
  rw [real_inner_comm (tangentialHessian _ u.val w) w,
    real_inner_comm (tangentialHessian K.innerSupportFun u.val w) w,
    inner_tangentialHessian_eq, inner_tangentialHessian_eq,
    show (homogC2InvNormSq ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩).val =
      fun z : Euc d ↦ ‖z‖⁻¹ * K.innerSupportFun z ^ 2 from rfl,
    inner_fderiv_gradient_mul hinv_c2 (hK2.pow 2) hu_ne w.val,
    inner_fderiv_gradient_sq hK2 hu_ne w.val,
    inner_fderiv_gradient_inv_norm_tangential (norm_eq_of_mem_sphere u)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property),
    horth_grad, norm_eq_of_mem_sphere u, inv_one, hgrad_proj,
    show ⟪w.val, w.val⟫_ℝ = ⟪w, w⟫_ℝ from rfl]
  ring

/-- **Squared-support Newton-tensor identity**: for arbitrary `d, k : ℕ` and any `C²_+`
convex body `K` in `EuclideanSpace ℝ (Fin (d + 1))`,
`-(k + 1) ∫_{S^d} h_K² σ_{k + 1} dσ =
  -∫_{S^d} h_K³ tr(S_{k + 1}(A[h_K])) dσ +
    2 ∫_{S^d} h_K ⟪S_{k + 1}(A[h_K]) ∇_{S^d} h_K, ∇_{S^d} h_K⟫ dσ`. -/
theorem neg_mul_integral_innerSupportFun_sq_elemSymm_succ_eq {d : ℕ} (k : ℕ)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (d + 1)))} (hK : K.IsC2Plus) :
    -((k + 1 : ℕ) : ℝ) *
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          K.innerSupportFun u.val ^ 2 *
            LinearMap.elemSymm (k + 1) (tangentialHessian K.innerSupportFun u.val)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      -(∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          K.innerSupportFun u.val ^ 3 *
            LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
              (LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) +
        2 * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          K.innerSupportFun u.val *
            ⟪LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val)
                (TauCeti.sphereTangentEquiv u
                  (TauCeti.Manifold.mgradient (𝓡 d) (K.innerSupportFun ∘ Subtype.val) u)),
              TauCeti.sphereTangentEquiv u
                (TauCeti.Manifold.mgradient (𝓡 d) (K.innerSupportFun ∘ Subtype.val) u)⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  let σ : Measure (Sph d) := (volume : Measure (Euc d)).toSphere
  rcases lt_or_ge k d with hkd | hdk
  · let hK_sub : homogC2Submodule (d + 1) :=
      ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
    let F_sq : homogC2Submodule (d + 1) := homogC2InvNormSq hK_sub
    let term_lhs (u : Sph d) : ℝ :=
      K.innerSupportFun u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
        (LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val) ∘ₗ
          tangentialHessian F_sq.val u.val)
    let term_el (u : Sph d) : ℝ :=
      K.innerSupportFun u.val ^ 2 *
        LinearMap.elemSymm (k + 1) (tangentialHessian K.innerSupportFun u.val)
    let term_tr (u : Sph d) : ℝ :=
      K.innerSupportFun u.val ^ 3 * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
        (LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val))
    let term_grad (u : Sph d) : ℝ :=
      K.innerSupportFun u.val *
        ⟪LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val)
            (TauCeti.sphereTangentEquiv u
              (TauCeti.Manifold.mgradient (𝓡 d) (K.innerSupportFun ∘ Subtype.val) u)),
          TauCeti.sphereTangentEquiv u
            (TauCeti.Manifold.mgradient (𝓡 d) (K.innerSupportFun ∘ Subtype.val) u)⟫_ℝ
    have hpt (u : Sph d) :
        term_lhs u = 2 * ((k + 1 : ℕ) : ℝ) * term_el u - term_tr u + 2 * term_grad u := by
      have hτ_sym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
      have hS_sym := hτ_sym.newtonTensor (k + 1)
      let eb := hS_sym.eigenvectorBasis (rfl : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = _)
      let μ := hS_sym.eigenvalues (rfl : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = _)
      let g := TauCeti.sphereTangentEquiv u
        (TauCeti.Manifold.mgradient (𝓡 d) (K.innerSupportFun ∘ Subtype.val) u)
      have hsum :
          LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
              (LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val) ∘ₗ
                tangentialHessian F_sq.val u.val) =
            2 * K.innerSupportFun u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
                (LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val) ∘ₗ
                  tangentialHessian K.innerSupportFun u.val) -
              K.innerSupportFun u.val ^ 2 * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
                (LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val) ∘ₗ
                  LinearMap.id) +
              2 * ⟪LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val) g,
                g⟫_ℝ := by
        rw [trace_comp_eq_sum_eigenvalues hS_sym (tangentialHessian F_sq.val u.val),
          trace_comp_eq_sum_eigenvalues hS_sym (tangentialHessian K.innerSupportFun u.val),
          trace_comp_eq_sum_eigenvalues hS_sym LinearMap.id,
          inner_apply_self_eq_sum_eigenvalues hS_sym g, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hquad := inner_tangentialHessian_homogC2InvNormSq_eq hK u (eb i)
        dsimp only [F_sq, hK_sub, g, LinearMap.id_apply] at hquad ⊢
        linear_combination μ i * hquad
      rw [LinearMap.comp_id, ← LinearMap.commute_newtonTensor,
        hτ_sym.trace_comp_newtonTensor] at hsum
      dsimp only [term_lhs, term_el, term_tr, term_grad, g]
      linear_combination K.innerSupportFun u.val * hsum
    have hc_lhs : Continuous term_lhs :=
      (continuous_homogC2_sphere hK_sub).mul
        (continuous_trace_newtonTensor_tangentialHessian (Nat.le_add_left 1 k) (by omega) hK F_sq)
    have hc_el : Continuous term_el :=
      ((continuous_homogC2_sphere hK_sub).pow 2).mul
        (continuous_elemSymm_tangentialHessian (Nat.le_add_left 1 d) (by omega) hK)
    have hc_tr : Continuous term_tr := by
      refine (((continuous_homogC2_sphere hK_sub).pow 3).mul
        (((continuous_const (y := ((d - k : ℕ) : ℝ))).mul
          (continuous_elemSymm_tangentialHessian (Nat.le_add_left 1 d) hkd.le hK)).congr
          fun u ↦ ?_))
      have hτ_sym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
      have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = d :=
        finrank_orth_span_sphere (Nat.le_add_left 1 d) u
      rw [Pi.mul_apply,
        hτ_sym.trace_newtonTensor_succ (by omega : k ≤ Module.finrank ℝ (ℝ ∙ u.val)ᗮ), hdim]
    have hc_grad : Continuous term_grad := by
      refine (((continuous_const (y := (1 / 2 : ℝ))).mul
        ((hc_lhs.sub ((continuous_const (y := 2 * ((k + 1 : ℕ) : ℝ))).mul hc_el)).add hc_tr)).congr
        fun u ↦ ?_)
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
      linarith [hpt u]
    have hint_split :
        ∫ u, term_lhs u ∂σ =
          2 * ((k + 1 : ℕ) : ℝ) * (∫ u, term_el u ∂σ) - (∫ u, term_tr u ∂σ) +
            2 * ∫ u, term_grad u ∂σ := by
      have hint_el := (continuous_integrable_toSphere hc_el).const_mul (2 * ((k + 1 : ℕ) : ℝ))
      have hint_tr := continuous_integrable_toSphere hc_tr
      have hint_gr := (continuous_integrable_toSphere hc_grad).const_mul 2
      rw [integral_congr_ae (ae_of_all _ hpt),
        integral_add (f := fun u ↦ 2 * ((k + 1 : ℕ) : ℝ) * term_el u - term_tr u)
          (g := fun u ↦ 2 * term_grad u) (hint_el.sub hint_tr) hint_gr,
        integral_sub (f := fun u ↦ 2 * ((k + 1 : ℕ) : ℝ) * term_el u) (g := term_tr)
          hint_el hint_tr,
        integral_const_mul, integral_const_mul]
    have hint_ibp : ∫ u, term_lhs u ∂σ = ((k + 1 : ℕ) : ℝ) * ∫ u, term_el u ∂σ := by
      dsimp only [term_lhs, term_el]
      rw [integral_innerSupportFun_mul_trace_newtonTensor_tangentialHessian
        (by omega : 2 ≤ d + 1) (Nat.le_add_left 1 k) (by omega) hK F_sq]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        simp [F_sq, hK_sub, coe_homogC2InvNormSq_sphere])
    linarith
  · have hel0 : ∫ u : Sph d, K.innerSupportFun u.val ^ 2 *
        LinearMap.elemSymm (k + 1) (tangentialHessian K.innerSupportFun u.val) ∂σ = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun u ↦ by
        have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = d :=
          finrank_orth_span_sphere (Nat.le_add_left 1 d) u
        simp [LinearMap.elemSymm_of_gt (by omega : Module.finrank ℝ (ℝ ∙ u.val)ᗮ < k + 1)])
    have htr0 : ∫ u : Sph d, K.innerSupportFun u.val ^ 3 *
        LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
          (LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val)) ∂σ = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun u ↦ by
        have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = d :=
          finrank_orth_span_sphere (Nat.le_add_left 1 d) u
        have hsym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
        simp [hsym.newtonTensor_eq_zero_of_gt (by omega : Module.finrank ℝ (ℝ ∙ u.val)ᗮ < k + 1)])
    have hgr0 : ∫ u : Sph d, K.innerSupportFun u.val *
        ⟪LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.val)
            (TauCeti.sphereTangentEquiv u
              (TauCeti.Manifold.mgradient (𝓡 d) (K.innerSupportFun ∘ Subtype.val) u)),
          TauCeti.sphereTangentEquiv u
            (TauCeti.Manifold.mgradient (𝓡 d) (K.innerSupportFun ∘ Subtype.val) u)⟫_ℝ ∂σ = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun u ↦ by
        have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = d :=
          finrank_orth_span_sphere (Nat.le_add_left 1 d) u
        have hsym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
        simp [hsym.newtonTensor_eq_zero_of_gt (by omega : Module.finrank ℝ (ℝ ∙ u.val)ᗮ < k + 1)])
    rw [hel0, htr0, hgr0]; ring

end SquaredSupportIdentity

/-! ### Section 7: Concrete `[Nontrivial]` witnesses on `S²` (`d = 2`) -/

section Witnesses

private lemma contMDiff_coord_sphere_three (i : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ) 2
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.val i) := by
  have heq : (fun u : Sph 2 ↦ u.val i) =
      fun u : Sph 2 ↦ ⟪EuclideanSpace.single i (1 : ℝ), u.val⟫_ℝ :=
    funext fun u ↦ by rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  rw [heq]
  exact ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contMDiff.comp
    contMDiff_coe_sphere).of_le le_top

private lemma integral_coord_zero_sq_sphere_three_pos :
    0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      u.val 0 ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  let S := Sph 2
  let σ : Measure S := (volume : Measure (Euc 2)).toSphere
  let g : S → ℝ := fun u ↦ u.val 0 ^ 2
  have hg_cont : Continuous g := (contMDiff_coord_sphere_three 0).continuous.pow 2
  refine lt_of_le_of_ne (integral_nonneg fun u ↦ sq_nonneg (u.val 0)) fun h0 ↦ ?_
  have hae : g =ᵐ[σ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (f := g) (μ := σ)
      (Eventually.of_forall fun u ↦ sq_nonneg (u.val 0))
      (continuous_integrable_toSphere hg_cont)).mp h0.symm
  have hall := congrFun ((hg_cont.ae_eq_iff_eq σ continuous_zero).mp hae)
  let e₀ : S := ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  have he0 : g e₀ = 1 := by simp [g, e₀]
  have hz0 : g e₀ = 0 := hall e₀
  linarith

private lemma integral_sub_coord_sq_sphere_three_eq_zero :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (u.val 0 ^ 2 - u.val 1 ^ 2) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
  let S := Sph 2
  let σ : Measure S := (volume : Measure (Euc 2)).toSphere
  let L : Euc 2 ≃ₗᵢ[ℝ] Euc 2 :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)
  let φ : S → S := fun u ↦
    ⟨L u.val, mem_sphere_zero_iff_norm.mpr (by rw [L.norm_map, norm_eq_of_mem_sphere u])⟩
  have hmap : Measure.map φ σ = σ := by
    have hm := L.map_toSphere (μ := (volume : Measure (Euc 2)))
    rwa [L.measurePreserving.map_eq] at hm
  have hmeas : Measurable φ := (L.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  have hc0 : Continuous (fun u : S ↦ u.val 0 ^ 2) :=
    (contMDiff_coord_sphere_three 0).continuous.pow 2
  have hc1 : Continuous (fun u : S ↦ u.val 1 ^ 2) :=
    (contMDiff_coord_sphere_three 1).continuous.pow 2
  have heq : (∫ u : S, u.val 0 ^ 2 ∂σ) = ∫ u : S, u.val 1 ^ 2 ∂σ := by
    calc ∫ u : S, u.val 0 ^ 2 ∂σ = ∫ v : S, v.val 0 ^ 2 ∂(Measure.map φ σ) := by rw [hmap]
      _ = ∫ u : S, (φ u).val 0 ^ 2 ∂σ := integral_map hmeas.aemeasurable hc0.aestronglyMeasurable
      _ = ∫ u : S, u.val 1 ^ 2 ∂σ := integral_congr_ae (ae_of_all _ fun u ↦ by
            simp [φ, L, LinearIsometryEquiv.piLpCongrLeft_apply])
  rw [integral_sub (continuous_integrable_toSphere hc0) (continuous_integrable_toSphere hc1),
    heq, sub_self]

/-- Concrete `[Nontrivial]` positive equality witness for `poincare_sphere_le` on `S²` (`d = 2`):
the coordinate height function `u ↦ u.1 0` is `C²`, has zero spherical mean and strictly positive
Dirichlet energy, and attains exact equality `2 ∫ f² dσ = ∫ ‖∇_{S²} f‖² dσ`. -/
theorem poincare_sphere_two_eq_witness :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun u ↦ u.val 0
    ContMDiff (𝓡 2) 𝓘(ℝ) 2 f ∧
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          f u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0) ∧
      0 < (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖TauCeti.Manifold.mgradient (𝓡 2) f u‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) ∧
      ((2 : ℕ) : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          f u ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖TauCeti.Manifold.mgradient (𝓡 2) f u‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  intro f
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) 2 f := contMDiff_coord_sphere_three 0
  let e₀ : Euc 2 := EuclideanSpace.single 0 1
  have hf_inner : ∀ u : Sph 2, f u = ⟪u.val, e₀⟫_ℝ := fun u ↦ by
    simp [f, e₀, EuclideanSpace.inner_single_right]
  have hmean : ∫ u : Sph 2, f u ∂(volume : Measure (Euc 2)).toSphere = 0 := by
    have h0 := integral_inner_mul_elemSymm_tangentialHessian_eq_zero (by decide : 1 ≤ 3) 0
      (isC2Plus_closedUnitBall 3) e₀
    refine (integral_congr_ae (ae_of_all _ fun u ↦ ?_)).trans h0
    rw [hf_inner u, LinearMap.elemSymm_zero, mul_one, real_inner_comm]
  have heq := (poincare_sphere_eq_iff (by decide : 1 ≤ 2) hf hmean).mpr ⟨e₀, hf_inner⟩
  refine ⟨hf, hmean, ?_, heq⟩
  rw [← heq]
  exact mul_pos (by norm_num) integral_coord_zero_sq_sphere_three_pos

/-- Concrete `[Nontrivial]` strict-inequality witness for `poincare_sphere_le` on `S²` (`d = 2`):
the quadratic spherical harmonic `u ↦ u.1 0 ^ 2 - u.1 1 ^ 2` is `C²`, has zero spherical mean, and
satisfies the strict inequality `2 ∫ f² dσ < ∫ ‖∇_{S²} f‖² dσ`. -/
theorem poincare_sphere_two_lt_witness :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun u ↦ u.val 0 ^ 2 - u.val 1 ^ 2
    ContMDiff (𝓡 2) 𝓘(ℝ) 2 f ∧
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          f u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0) ∧
      ((2 : ℕ) : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          f u ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) <
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖TauCeti.Manifold.mgradient (𝓡 2) f u‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  intro f
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) 2 f :=
    ((contMDiff_coord_sphere_three 0).pow 2).sub ((contMDiff_coord_sphere_three 1).pow 2)
  have hmean : ∫ u : Sph 2, f u ∂(volume : Measure (Euc 2)).toSphere = 0 :=
    integral_sub_coord_sq_sphere_three_eq_zero
  refine ⟨hf, hmean, lt_of_le_of_ne (poincare_sphere_le (by decide : 1 ≤ 2) hf hmean) fun heq ↦ ?_⟩
  obtain ⟨v, hv⟩ := (poincare_sphere_eq_iff (by decide : 1 ≤ 2) hf hmean).mp heq
  let e₀ : Sph 2 := ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  let ne₀ : Sph 2 := ⟨-EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  have h1 := hv e₀
  have h2 := hv ne₀
  simp only [f, e₀, ne₀, inner_neg_left, PiLp.neg_apply, PiLp.single_apply] at h1 h2
  have hv0 : ⟪(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Euc 2), v⟫_ℝ = v 0 := by
    simp [EuclideanSpace.inner_single_left]
  rw [hv0] at h1 h2
  norm_num at h1 h2
  linarith

/-- Concrete `[Nontrivial]` positive equality witness for `weighted_poincare_le` on
`closedUnitBall (EuclideanSpace ℝ (Fin 3))` (`d = 2`, `1 ≤ k ≤ 2`): for `f(u) = u.1 0`, `f` has
zero `σ_k`-weighted mean, strictly positive weighted Newton-tensor energy, and attains exact
equality. -/
theorem weighted_poincare_unitBall_three_eq_witness :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun u ↦ u.val 0
    let B : ConvexBody (EuclideanSpace ℝ (Fin 3)) := closedUnitBall (EuclideanSpace ℝ (Fin 3))
    ContMDiff (𝓡 2) 𝓘(ℝ) 2 f ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            f u * B.innerSupportFun u.val *
              LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0) ∧
        0 < (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            B.innerSupportFun u.val ^ 2 *
              ⟪LinearMap.newtonTensor k (tangentialHessian B.innerSupportFun u.val)
                  (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 2) f u)),
                TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 2) f u)⟫_ℝ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) ∧
        (k : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            f u ^ 2 * B.innerSupportFun u.val *
              LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            B.innerSupportFun u.val ^ 2 *
              ⟪LinearMap.newtonTensor k (tangentialHessian B.innerSupportFun u.val)
                  (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 2) f u)),
                TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 2) f u)⟫_ℝ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  intro f B
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) 2 f := contMDiff_coord_sphere_three 0
  let e₀ : Euc 2 := EuclideanSpace.single 0 1
  have hf_inner : ∀ u : Sph 2, f u = ⟪u.val, e₀⟫_ℝ := fun u ↦ by
    simp [f, e₀, EuclideanSpace.inner_single_right]
  refine ⟨hf, fun k hk1 hk2 ↦ ?_⟩
  have hmean : ∫ u : Sph 2, f u * B.innerSupportFun u.val *
      LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
      ∂(volume : Measure (Euc 2)).toSphere = 0 := by
    have h0 := integral_inner_mul_elemSymm_tangentialHessian_eq_zero (by decide : 1 ≤ 3) k
      (isC2Plus_closedUnitBall 3) e₀
    refine (integral_congr_ae (ae_of_all _ fun u ↦ ?_)).trans h0
    rw [hf_inner u, innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u, mul_one,
      real_inner_comm]
  have heq := (weighted_poincare_eq_iff (by decide : 1 ≤ 2) hk1 hk2 (isC2Plus_closedUnitBall 3)
    (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall) hf hmean).mpr
    ⟨e₀, fun u ↦ by simp [hf_inner u, innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u]⟩
  refine ⟨hmean, ?_, heq⟩
  rw [← heq]
  have hel_eq : ∀ u : Sph 2,
      LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val) =
        ((2 : ℕ).choose k : ℝ) := fun u ↦ by
    rw [tangentialHessian_closedUnitBall, LinearMap.elemSymm_id,
      finrank_orth_span_sphere (by decide : 1 ≤ 3) u]
  rw [show (fun u : Sph 2 ↦ f u ^ 2 * B.innerSupportFun u.val *
        LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)) =
      fun u : Sph 2 ↦ ((2 : ℕ).choose k : ℝ) * u.val 0 ^ 2 from funext fun u ↦ by
        rw [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u, hel_eq u]; dsimp [f]; ring,
    integral_const_mul]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < ((2 : ℕ).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk2)
  exact mul_pos hk_pos (mul_pos hch_pos integral_coord_zero_sq_sphere_three_pos)

/-- Concrete `[Nontrivial]` strict-inequality witness for `weighted_poincare_le` on
`closedUnitBall (EuclideanSpace ℝ (Fin 3))` (`d = 2`, `1 ≤ k ≤ 2`): the quadratic spherical
harmonic `u ↦ u.1 0 ^ 2 - u.1 1 ^ 2` has zero `σ_k`-weighted mean and satisfies strict
inequality. -/
theorem weighted_poincare_unitBall_three_lt_witness :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun u ↦ u.val 0 ^ 2 - u.val 1 ^ 2
    let B : ConvexBody (EuclideanSpace ℝ (Fin 3)) := closedUnitBall (EuclideanSpace ℝ (Fin 3))
    ContMDiff (𝓡 2) 𝓘(ℝ) 2 f ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            f u * B.innerSupportFun u.val *
              LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0) ∧
        (k : ℝ) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            f u ^ 2 * B.innerSupportFun u.val *
              LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) <
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            B.innerSupportFun u.val ^ 2 *
              ⟪LinearMap.newtonTensor k (tangentialHessian B.innerSupportFun u.val)
                  (TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 2) f u)),
                TauCeti.sphereTangentEquiv u (TauCeti.Manifold.mgradient (𝓡 2) f u)⟫_ℝ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  intro f B
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) 2 f :=
    ((contMDiff_coord_sphere_three 0).pow 2).sub ((contMDiff_coord_sphere_three 1).pow 2)
  refine ⟨hf, fun k hk1 hk2 ↦ ?_⟩
  have hel_eq : ∀ u : Sph 2,
      LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val) =
        ((2 : ℕ).choose k : ℝ) := fun u ↦ by
    rw [tangentialHessian_closedUnitBall, LinearMap.elemSymm_id,
      finrank_orth_span_sphere (by decide : 1 ≤ 3) u]
  have hmean : ∫ u : Sph 2, f u * B.innerSupportFun u.val *
      LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
      ∂(volume : Measure (Euc 2)).toSphere = 0 := by
    rw [show (fun u : Sph 2 ↦ f u * B.innerSupportFun u.val *
          LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)) =
        fun u : Sph 2 ↦ ((2 : ℕ).choose k : ℝ) * (u.val 0 ^ 2 - u.val 1 ^ 2) from funext fun u ↦ by
          rw [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u, hel_eq u]; dsimp [f]; ring,
      integral_const_mul, integral_sub_coord_sq_sphere_three_eq_zero, mul_zero]
  refine ⟨hmean, lt_of_le_of_ne (weighted_poincare_le (by decide : 1 ≤ 2) hk1 hk2
    (isC2Plus_closedUnitBall 3) (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall) hf
    hmean) fun heq ↦ ?_⟩
  obtain ⟨v, hv⟩ := (weighted_poincare_eq_iff (by decide : 1 ≤ 2) hk1 hk2
    (isC2Plus_closedUnitBall 3) (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall) hf
    hmean).mp heq
  let e₀ : Sph 2 := ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  let ne₀ : Sph 2 := ⟨-EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  have h1 := hv e₀
  have h2 := hv ne₀
  rw [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere, div_one] at h1 h2
  simp only [f, e₀, ne₀, inner_neg_left, PiLp.neg_apply, PiLp.single_apply] at h1 h2
  have hv0 : ⟪(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Euc 2), v⟫_ℝ = v 0 := by
    simp [EuclideanSpace.inner_single_left]
  rw [hv0] at h1 h2
  norm_num at h1 h2
  linarith

end Witnesses

end ConvexBody

end

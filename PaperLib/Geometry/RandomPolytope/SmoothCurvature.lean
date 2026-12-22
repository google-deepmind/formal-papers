module

public import PaperLib.Geometry.Convex.MixedVolume.SupportCalculus
public import PaperLib.Geometry.Convex.SmoothBody
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Smooth Curvature, Walther's Lipschitz Gauss Map, and Deterministic Covering Bounds

This module develops `C³_+` convex bodies, Gauss–Kronecker curvature on smooth convex boundaries,
Walther's global Lipschitz outer unit normal bound, the uniform interior rolling-ball condition,
lower Ahlfors regularity of `C²_+` boundaries, continuity and strict positivity of Gauss–Kronecker
curvature, and the Dümbgen–Walther deterministic `δ`-net quadratic Hausdorff approximation bound.

## Main declarations

- **Class `C³_+` and curvature**: `ConvexBody.IsC3Plus`, `ConvexBody.isC3Plus_def`,
  `ConvexBody.isC3Plus_iff`, `ConvexBody.IsC3Plus.contDiffOn`, `ConvexBody.IsC3Plus.isC2Plus`,
  `ConvexBody.IsC3Plus.closedBall`, `ConvexBody.IsC3Plus.add`, `ConvexBody.IsC3Plus.smul`,
  `ConvexBody.IsC3Plus.vadd`, `ConvexBody.gaussKroneckerCurvature`,
  `ConvexBody.gaussKroneckerCurvature_def`.
- **Regularity, Gauss map, rolling ball, and lower Ahlfors regularity**:
  `ConvexBody.IsC2Plus.exists_add_closedBall_eq`, `ConvexBody.IsC2Plus.width_pos`,
  `ConvexBody.IsC2Plus.nonempty_interior`,
  `ConvexBody.IsC2Plus.euclideanHausdorffMeasure_frontier_pos_and_lt_top`,
  `ConvexBody.IsC2Plus.isOuterNormal_gradient`, `ConvexBody.IsC2Plus.mem_frontier_gradient`,
  `ConvexBody.IsC2Plus.eq_gradient_of_isOuterNormal`,
  `ConvexBody.IsC2Plus.isOuterNormal_iff_eq_gradient`, `ConvexBody.IsC2Plus.isSmooth`,
  `ConvexBody.IsC2Plus.gradient_outerNormal`, `ConvexBody.IsC2Plus.outerNormal_gradient`,
  `ConvexBody.IsC2Plus.strictConvex`, `ConvexBody.IsC2Plus.homeomorphSphereFrontier`,
  `ConvexBody.IsC2Plus.exists_lipschitz_outerNormal`,
  `ConvexBody.IsC2Plus.exists_rolling_closedBall`,
  `ConvexBody.IsC2Plus.exists_frontier_lower_ahlfors`.
- **Curvature continuity, positivity, extrema, spheres, covering, and witnesses**:
  `ConvexBody.IsC2Plus.continuousOn_gaussKroneckerCurvature`,
  `ConvexBody.IsC2Plus.gaussKroneckerCurvature_pos`,
  `ConvexBody.IsC2Plus.exists_isMinOn_isMaxOn_gaussKroneckerCurvature`,
  `ConvexBody.IsSmooth.vadd`, `ConvexBody.isSmooth_closedBall`,
  `ConvexBody.gaussKroneckerCurvature_closedBall`,
  `ConvexBody.hausdorffDist_convexHull_le_of_lipschitz_outerNormal`,
  `ConvexBody.isC3Plus_closedBall_zero_one_fin_two`,
  `ConvexBody.gaussKroneckerCurvature_closedBall_zero_one_fin_two`,
  `ConvexBody.not_isC3Plus_unitSquareEuclideanFinTwo`.

## References

* Joscha Prochno, Carsten Schütt, Mathias Sonnleitner, Elisabeth M. Werner, *Random
  approximation of convex bodies in Hausdorff metric*, arXiv:2404.02870 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### 1. `C³_+` Convex Bodies and Gauss–Kronecker Curvature -/

section NormCalculus
private lemma sphere_val_ne_zero' {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiffOn_norm_two' : ContDiffOn ℝ 2 (fun x : E ↦ ‖x‖) ({0}ᶜ : Set E) :=
  fun _ hx ↦ (contDiffAt_norm (n := 2) ℝ hx).contDiffWithinAt

private lemma contDiffOn_norm_three : ContDiffOn ℝ 3 (fun x : E ↦ ‖x‖) ({0}ᶜ : Set E) :=
  fun _ hx ↦ (contDiffAt_norm (n := 3) ℝ hx).contDiffWithinAt

private lemma differentiableAt_of_contDiffOn_two {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) : DifferentiableAt ℝ h x :=
  (hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)

private lemma hasFDerivAt_norm_ne_zero {x : E} (hx : x ≠ 0) :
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

private lemma isOuterNormal_of_forall_inner_le {K : ConvexBody E} {x u : E}
    (hxK : x ∈ (K : Set E)) (hu : ‖u‖ = 1) (hle : ∀ y ∈ (K : Set E), ⟪u, y⟫ ≤ ⟪u, x⟫) :
    K.IsOuterNormal x u := by
  refine isOuterNormal_iff.mpr ⟨⟨subset_closure hxK, fun hx_int ↦ ?_⟩, hu, hle⟩
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hpert : x + (ε / 2) • u ∈ (K : Set E) := interior_subset <| hε_ball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hε_pos).le, hu, mul_one]; exact half_lt_self hε_pos
  have h := hle _ hpert
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h; linarith
end NormCalculus

section C3Plus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma innerSupportFun_add_fun (K L : ConvexBody E) :
    (K + L).innerSupportFun = fun x ↦ K.innerSupportFun x + L.innerSupportFun x := by
  ext x; rw [innerSupportFun_eq_supportFun_toDual, supportFun_add,
    ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]

private lemma innerSupportFun_smul_nonneg_fun {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) :
    (c • K).innerSupportFun = fun x ↦ c * K.innerSupportFun x := by
  ext x; rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg hc,
    ← innerSupportFun_eq_supportFun_toDual]

private lemma gradient_differentiableAt_of_contDiffOn_two {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (gradient h) x :=
  ((hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).gradient_right
    (m := 1) le_rfl).differentiableAt one_ne_zero

private lemma gradient_norm_ne_zero {x : E} (hx : x ≠ 0) :
    gradient (fun y : E ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hasFDerivAt_norm_ne_zero hx using 1; ext v; simp [InnerProductSpace.toDual_apply_apply]

private lemma fderiv_gradient_add_two {h₁ h₂ : E → ℝ}
    (h₁_diff : ContDiffOn ℝ 2 h₁ ({0}ᶜ : Set E)) (h₂_diff : ContDiffOn ℝ 2 h₂ ({0}ᶜ : Set E))
    {x : E} (hx : x ≠ 0) :
    fderiv ℝ (gradient (fun y ↦ h₁ y + h₂ y)) x =
      fderiv ℝ (gradient h₁) x + fderiv ℝ (gradient h₂) x := by
  have hev : gradient (fun y ↦ h₁ y + h₂ y) =ᶠ[𝓝 x] fun y ↦ gradient h₁ y + gradient h₂ y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy using
      TauCeti.gradient_add (f := h₁) (g := h₂) (differentiableAt_of_contDiffOn_two h₁_diff hy)
        (differentiableAt_of_contDiffOn_two h₂_diff hy)
  rw [hev.fderiv_eq]
  exact ((gradient_differentiableAt_of_contDiffOn_two h₁_diff hx).hasFDerivAt.add
    (gradient_differentiableAt_of_contDiffOn_two h₂_diff hx).hasFDerivAt).fderiv

private lemma fderiv_gradient_const_mul_two {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) (c : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (gradient (fun y ↦ c * h y)) x = c • fderiv ℝ (gradient h) x := by
  have hev : gradient (fun y ↦ c * h y) =ᶠ[𝓝 x] fun y ↦ c • gradient h y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y _
    simpa [Pi.smul_def] using TauCeti.gradient_const_smul (f := h) (x := y) c
  rw [hev.fderiv_eq]
  exact ((gradient_differentiableAt_of_contDiffOn_two hh_diff hx).hasFDerivAt.const_smul c).fderiv

private lemma continuousOn_fderiv_gradient_two {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) :
    ContinuousOn (fun u : E ↦ fderiv ℝ (gradient h) u) ({0}ᶜ : Set E) := fun _ hu ↦
  ((hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)).continuousAt_fderiv_gradient
    le_rfl).continuousWithinAt

/-- A convex body `K` in a real Hilbert space `E` is of class `C³_+` if its inner support function
is `C³` on `E \ {0}` and `K` is of class `C²_+`. -/
def IsC3Plus (K : ConvexBody E) : Prop :=
  ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E) ∧ K.IsC2Plus

/-- Definitional unfolding of `ConvexBody.IsC3Plus`. -/
theorem isC3Plus_def (K : ConvexBody E) :
    K.IsC3Plus = (ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E) ∧ K.IsC2Plus) := (rfl)

@[simp, grind =]
theorem isC3Plus_iff {K : ConvexBody E} :
    K.IsC3Plus ↔ ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E) ∧ K.IsC2Plus := Iff.rfl

/-- The inner support function of a `C³_+` convex body is `C³` on `E \ {0}`. -/
theorem IsC3Plus.contDiffOn {K : ConvexBody E} (hK : K.IsC3Plus) :
    ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E) := hK.1

/-- Every `C³_+` convex body is `C²_+`. -/
theorem IsC3Plus.isC2Plus {K : ConvexBody E} (hK : K.IsC3Plus) : K.IsC2Plus := hK.2

/-- The Minkowski sum of two `C³_+` convex bodies is `C³_+`. -/
theorem IsC3Plus.add {K L : ConvexBody E} (hK : K.IsC3Plus) (hL : L.IsC3Plus) :
    (K + L).IsC3Plus := by
  rw [isC3Plus_iff, innerSupportFun_add_fun]
  exact ⟨hK.contDiffOn.add hL.contDiffOn, hK.isC2Plus.add hL.isC2Plus⟩

/-- A strictly positive scalar multiple of a `C³_+` convex body is `C³_+`. -/
theorem IsC3Plus.smul {K : ConvexBody E} (hK : K.IsC3Plus) {c : ℝ} (hc : 0 < c) :
    (c • K).IsC3Plus := by
  rw [isC3Plus_iff, innerSupportFun_smul_nonneg_fun hc.le]
  exact ⟨contDiffOn_const.mul hK.contDiffOn, hK.isC2Plus.smul hc⟩

/-- Any translate of a `C³_+` convex body is `C³_+`. -/
theorem IsC3Plus.vadd {K : ConvexBody E} (hK : K.IsC3Plus) (w : E) : (w +ᵥ K).IsC3Plus := by
  rw [isC3Plus_iff, show (w +ᵥ K).innerSupportFun = fun x ↦ ⟪w, x⟫ + K.innerSupportFun x from
    funext fun x ↦ innerSupportFun_vadd w K x]
  exact ⟨((InnerProductSpace.toDual ℝ E w).contDiff.contDiffOn).add hK.contDiffOn,
    hK.isC2Plus.vadd w⟩
end C3Plus

section C3PlusFinDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma innerSupportFun_closedBall_fun (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x₀ _ hr).innerSupportFun = fun x ↦ ⟪x₀, x⟫ + r * ‖x‖ := by
  ext x; rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall,
    InnerProductSpace.toDual_apply_apply, real_inner_comm, LinearIsometryEquiv.norm_map]

/-- Every closed Euclidean ball of strictly positive radius in a finite-dimensional real inner
product space is of class `C³_+`. -/
theorem IsC3Plus.closedBall (x₀ : E) {r : ℝ} (hr : 0 < r) :
    (ConvexBody.closedBall x₀ _ hr.le).IsC3Plus := by
  rw [isC3Plus_iff, innerSupportFun_closedBall_fun x₀ hr.le]
  exact ⟨((InnerProductSpace.toDual ℝ E x₀).contDiff.contDiffOn).add
    (contDiffOn_const.mul contDiffOn_norm_three), IsC2Plus.closedBall x₀ hr⟩
end C3PlusFinDim

/-! ### 2. Regularity, Walther's Lipschitz Gauss Map, Rolling Ball, and Curvature Positivity -/

section C2PlusRegularity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The *Gauss–Kronecker curvature* `κ_K(x) = (det H_K(N_K(x)))⁻¹` of a smooth convex body `K` at
`x : E`, defined as the reciprocal of the determinant of the tangential Hessian of
`K.innerSupportFun` at the outer unit normal `K.outerNormal hSmooth x`. -/
noncomputable def gaussKroneckerCurvature (K : ConvexBody E) (hSmooth : K.IsSmooth) (x : E) : ℝ :=
  (LinearMap.det (tangentialHessian K.innerSupportFun (K.outerNormal hSmooth x)))⁻¹

/-- Definitional unfolding of `ConvexBody.gaussKroneckerCurvature`. -/
theorem gaussKroneckerCurvature_def (K : ConvexBody E) (hSmooth : K.IsSmooth) (x : E) :
    K.gaussKroneckerCurvature hSmooth x =
      (LinearMap.det (tangentialHessian K.innerSupportFun (K.outerNormal hSmooth x)))⁻¹ := (rfl)

/-- **Closed-ball Minkowski summand of a `C²_+` convex body**: in dimension `≥ 2`, every `C²_+`
convex body `K` decomposes as `L + closedBall 0 R` for some `R > 0` and some convex body `L` with
`C²` inner support function `x ↦ K.innerSupportFun x - R * ‖x‖` on `E \ {0}`. -/
theorem IsC2Plus.exists_add_closedBall_eq {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ (R : ℝ) (hR : 0 < R) (L : ConvexBody E),
      ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set E) ∧
        L.innerSupportFun = (fun x ↦ K.innerSupportFun x - R * ‖x‖) ∧
        L + ConvexBody.closedBall 0 _ hR.le = K := by
  have hKdiff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have hKpos := (isC2Plus_iff.mp hK).2
  let UTB : Set (E × E) :=
    (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1) ∩ {p : E × E | ⟪p.1, p.2⟫ = 0}
  have hUTB_cpt : IsCompact UTB :=
    ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).inter_right
      (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const)
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hUTB_ne : UTB.Nonempty := ⟨(b i₀, b i₁), ⟨mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i₀),
    mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i₁)⟩, b.orthonormal.2 (by simp [i₀, i₁])⟩
  let φ : E × E → ℝ := fun p ↦ ⟪fderiv ℝ (gradient K.innerSupportFun) p.1 p.2, p.2⟫
  have hφ_cont : ContinuousOn φ UTB := by
    have h1 : ContinuousOn (fun p : E × E ↦ fderiv ℝ (gradient K.innerSupportFun) p.1) UTB :=
      (continuousOn_fderiv_gradient_two hKdiff).comp continuous_fst.continuousOn fun p hp ↦
        sphere_val_ne_zero' ⟨p.1, hp.1.1⟩
    exact (h1.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hUTB_cpt.exists_isMinOn hUTB_ne hφ_cont
  have hp₀_pos : 0 < φ p₀ := by
    let u₀ : Metric.sphere (0 : E) 1 := ⟨p₀.1, hp₀_mem.1.1⟩
    let v₀ : (ℝ ∙ (u₀ : E))ᗮ :=
      ⟨p₀.2, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp₀_mem.2⟩
    refine hKpos u₀ v₀ fun h0 ↦ ?_; have hn := mem_sphere_zero_iff_norm.mp hp₀_mem.1.2
    rw [show p₀.2 = (v₀ : E) from rfl, h0, Submodule.coe_zero, norm_zero] at hn; norm_num at hn
  let R : ℝ := φ p₀ / 2
  have hR : 0 < R := half_pos hp₀_pos
  let g : E → ℝ := fun x ↦ K.innerSupportFun x + (-R) * ‖x‖
  have hrnorm_diff : ContDiffOn ℝ 2 (fun x : E ↦ (-R) * ‖x‖) ({0}ᶜ : Set E) :=
    contDiffOn_const.mul contDiffOn_norm_two'
  have hg_diff : ContDiffOn ℝ 2 g ({0}ᶜ : Set E) := hKdiff.add hrnorm_diff
  have hg_hom : ∀ x (c : ℝ), 0 ≤ c → g (c • x) = c * g x := fun x c hc ↦ by
    dsimp only [g]; rw [K.innerSupportFun_smul_of_nonneg x hc, norm_smul, Real.norm_of_nonneg hc]
    ring
  have hg_psd : ∀ u : Metric.sphere (0 : E) 1, ∀ v : (ℝ ∙ (u : E))ᗮ,
      0 ≤ ⟪fderiv ℝ (gradient g) (u : E) (v : E), (v : E)⟫ := fun u v ↦ by
    have hnorm_id : ⟪fderiv ℝ (gradient (fun y : E ↦ ‖y‖)) (u : E) (v : E), (v : E)⟫ =
        ‖(v : E)‖ ^ 2 := by
      rw [← inner_tangentialHessian_eq, tangentialHessian_norm_eq_id (norm_eq_of_mem_sphere u)]
      exact real_inner_self_eq_norm_sq v
    rw [fderiv_gradient_add_two hKdiff hrnorm_diff (sphere_val_ne_zero' u),
      fderiv_gradient_const_mul_two contDiffOn_norm_two' (-R) (sphere_val_ne_zero' u),
      add_apply, smul_apply, inner_add_left, real_inner_smul_left, hnorm_id]
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv)
      let w : E := ‖(v : E)‖⁻¹ • (v : E)
      have hw_sph : w ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have huw : ⟪(u : E), w⟫ = 0 := by
        rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property,
          mul_zero]
      have hmin : φ p₀ ≤ φ (u.val, w) :=
          isMinOn_iff.mp hp₀_min (u.val, w) ⟨⟨u.property, hw_sph⟩, huw⟩
      have hscale : φ (u.val, w) * ‖(v : E)‖ ^ 2 =
          ⟪fderiv ℝ (gradient K.innerSupportFun) (u : E) (v : E), (v : E)⟫ := by
        dsimp only [φ, w]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hv_pos.ne']
      have hqv := (mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖(v : E)‖)).trans_eq hscale
      dsimp only [R]; nlinarith [sq_nonneg ‖(v : E)‖]
  have hg_sub := subadd_of_tangentialHessian_nonneg hdim hg_diff hg_hom hg_psd
  let L : ConvexBody E := ofInnerSupportFun g hg_hom hg_sub
  have hL_sup : L.innerSupportFun = fun x ↦ K.innerSupportFun x - R * ‖x‖ := by
    rw [innerSupportFun_ofInnerSupportFun g hg_hom hg_sub]; ext x; dsimp only [g]; ring
  have hL_diff : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set E) := by
    rw [hL_sup]; exact hKdiff.sub (contDiffOn_const.mul contDiffOn_norm_two')
  refine ⟨R, hR, L, hL_diff, hL_sup, ?_⟩
  rw [eq_iff_innerSupportFun_eq, innerSupportFun_add_fun, hL_sup,
    innerSupportFun_closedBall_fun 0 hR.le]; ext x; simp

/-- Every `C²_+` convex body in dimension `≥ 2` has strictly positive directional width in every
unit direction `u`. -/
theorem IsC2Plus.width_pos {K : ConvexBody E} (hK : K.IsC2Plus) (hdim : 2 ≤ Module.finrank ℝ E)
    {u : E} (hu : ‖u‖ = 1) : 0 < K.innerSupportFun u + K.innerSupportFun (-u) := by
  obtain ⟨R, hR, L, -, hL_sup, -⟩ := hK.exists_add_closedBall_eq hdim
  have hsub := L.innerSupportFun_add_le u (-u)
  rw [add_neg_cancel, L.innerSupportFun_zero, hL_sup] at hsub
  dsimp only at hsub; rw [norm_neg, hu, mul_one] at hsub; linarith

/-- Every `C²_+` convex body in dimension `≥ 2` has nonempty interior. -/
theorem IsC2Plus.nonempty_interior {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) : (interior (K : Set E)).Nonempty := by
  obtain ⟨R, hR, L, -, -, hsum⟩ := hK.exists_add_closedBall_eq hdim
  obtain ⟨z₀, hz₀⟩ := L.nonempty
  refine ⟨z₀, mem_interior.mpr ⟨Metric.ball z₀ R, fun y hy ↦ ?_, isOpen_ball, mem_ball_self hR⟩⟩
  rw [← hsum, coe_add, coe_closedBall]
  exact ⟨z₀, hz₀, y - z₀, mem_closedBall_zero_iff.mpr (mem_ball_iff_norm.mp hy).le,
    add_sub_cancel z₀ y⟩

/-- The boundary `∂K` of any `C²_+` convex body in dimension `≥ 2` has strictly positive and finite
`(dim E - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem IsC2Plus.euclideanHausdorffMeasure_frontier_pos_and_lt_top [MeasurableSpace E]
    [BorelSpace E] {K : ConvexBody E} (hK : K.IsC2Plus) (hdim : 2 ≤ Module.finrank ℝ E) :
    0 < μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)) ∧
      μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)) < ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hK.nonempty_interior hdim
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  obtain ⟨M, -, hsub_ball⟩ := K.isBounded.subset_ball_lt 0 z₀
  refine ⟨?_, (K.convex.euclideanHausdorffMeasure_frontier_le hsub_ball isBounded_ball
    (Module.finrank ℝ E - 1)).trans_lt
      ((convex_ball z₀ M).euclideanHausdorffMeasure_frontier_lt_top isBounded_ball)⟩
  refine lt_of_lt_of_le ?_
    ((convex_ball z₀ r).euclideanHausdorffMeasure_frontier_le (hball_sub.trans interior_subset)
      K.isBounded (Module.finrank ℝ E - 1))
  rw [← (convex_ball z₀ r).perimeter_eq_euclideanHausdorffMeasure_frontier_of_isOpen isOpen_ball,
    TauCeti.perimeter_ball hr, pos_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne') (measure_ball_pos volume (0 : E) one_pos).ne'

/-- For a `C²_+` body `K` and unit `u`, `gradient K.innerSupportFun u` has outer normal `u`. -/
theorem IsC2Plus.isOuterNormal_gradient {K : ConvexBody E} (hK : K.IsC2Plus) {u : E}
    (hu : ‖u‖ = 1) : K.IsOuterNormal (gradient K.innerSupportFun u) u := by
  have hKdiff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → K.innerSupportFun (c • x) = c * K.innerSupportFun x :=
    fun x _ hc ↦ K.innerSupportFun_smul_of_nonneg x hc
  refine isOuterNormal_of_forall_inner_le ?_ hu fun y hy ↦ ?_
  · rw [coe_eq_halfspaces]
    exact fun v ↦ inner_gradient_le_of_subadd hKdiff hh_hom K.innerSupportFun_add_le hu_ne v
  · rw [real_inner_comm (gradient K.innerSupportFun u) u,
      inner_gradient_self_eq hKdiff hh_hom hu_ne, real_inner_comm y u]
    exact K.inner_le_innerSupportFun u hy

/-- For a `C²_+` convex body `K` and unit `u`, `gradient K.innerSupportFun u ∈ frontier K`. -/
theorem IsC2Plus.mem_frontier_gradient {K : ConvexBody E} (hK : K.IsC2Plus) {u : E}
    (hu : ‖u‖ = 1) : gradient K.innerSupportFun u ∈ frontier (K : Set E) :=
  (hK.isOuterNormal_gradient hu).mem_frontier

/-- If `u` is an outer unit normal to a `C²_+` convex body `K` at `x`, then
`x = gradient K.innerSupportFun u`. -/
theorem IsC2Plus.eq_gradient_of_isOuterNormal {K : ConvexBody E} (hK : K.IsC2Plus) {x u : E}
    (hu : K.IsOuterNormal x u) : x = gradient K.innerSupportFun u := by
  have hu_norm : ‖u‖ = 1 := hu.norm_eq_one
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hdiff := differentiableAt_of_contDiffOn_two (isC2Plus_iff.mp hK).1 hu_ne
  have hux : K.innerSupportFun u = ⟪x, u⟫ := le_antisymm
    (K.innerSupportFun_le_iff.mpr fun y hy ↦ by
      rw [real_inner_comm u y, real_inner_comm u x]; exact hu.inner_le hy)
    (K.inner_le_innerSupportFun u hu.mem)
  have hneg : -x = gradient (-K.innerSupportFun) u :=
    TauCeti.eq_gradient_of_forall_le univ_mem hdiff.neg fun v _ ↦ by
      simp only [Pi.neg_apply, inner_sub_right, inner_neg_left]
      linarith [K.inner_le_innerSupportFun v hu.mem]
  rw [TauCeti.gradient_neg] at hneg; exact neg_inj.mp hneg

/-- `K.IsOuterNormal x u` holds iff `‖u‖ = 1` and `x = gradient K.innerSupportFun u`. -/
theorem IsC2Plus.isOuterNormal_iff_eq_gradient {K : ConvexBody E} (hK : K.IsC2Plus) {x u : E} :
    K.IsOuterNormal x u ↔ ‖u‖ = 1 ∧ x = gradient K.innerSupportFun u :=
  ⟨fun h ↦ ⟨h.norm_eq_one, hK.eq_gradient_of_isOuterNormal h⟩,
    fun ⟨hu, hx⟩ ↦ hx ▸ hK.isOuterNormal_gradient hu⟩

private lemma gradient_injOn_sphere_c2Plus {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) {u₁ u₂ : E} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1)
    (heq : gradient K.innerSupportFun u₁ = gradient K.innerSupportFun u₂) : u₁ = u₂ := by
  obtain ⟨z₀, hz₀⟩ := hK.nonempty_interior hdim
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  let K₀ : ConvexBody E := (-z₀) +ᵥ K
  have hK₀_pos : ∀ u : E, ‖u‖ = 1 → 0 < K₀.innerSupportFun u := fun u hu ↦ by
    have hmem : (r / 2) • u ∈ K₀ := by
      rw [mem_vadd, neg_neg]; refine interior_subset (hball ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, hu, mul_one]; exact half_lt_self hr
    have hle := K₀.inner_le_innerSupportFun u hmem
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at hle; linarith
  have hgrad_shift : ∀ {u : E}, u ≠ 0 →
      gradient K₀.innerSupportFun u = -z₀ + gradient K.innerSupportFun u := fun {u} hu ↦ by
    have hlin_diff : DifferentiableAt ℝ (fun v : E ↦ ⟪-z₀, v⟫) u :=
      (InnerProductSpace.toDual ℝ E (-z₀)).differentiableAt
    have hsup : K₀.innerSupportFun = (fun v : E ↦ ⟪-z₀, v⟫) + K.innerSupportFun :=
      funext fun v ↦ innerSupportFun_vadd (-z₀) K v
    have hlin : gradient (fun v : E ↦ ⟪-z₀, v⟫) u = -z₀ :=
      (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ E (-z₀)).hasFDerivAt).gradient
    rw [hsup, TauCeti.gradient_add hlin_diff
      (differentiableAt_of_contDiffOn_two (isC2Plus_iff.mp hK).1 hu), hlin]
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1; norm_num at h1
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h2; norm_num at h2
  refine (hK.vadd (-z₀)).gradient_injOn_sphere hK₀_pos h1 h2 ?_
  rw [hgrad_shift hu₁_ne, hgrad_shift hu₂_ne, heq]

/-- Every `C²_+` convex body in dimension `≥ 2` is smooth: it has nonempty interior and every
boundary point admits a unique outer unit normal. -/
theorem IsC2Plus.isSmooth {K : ConvexBody E} (hK : K.IsC2Plus) (hdim : 2 ≤ Module.finrank ℝ E) :
    K.IsSmooth := by
  have hInt := hK.nonempty_interior hdim
  refine isSmooth_iff.mpr ⟨hInt, fun x hx ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := K.exists_isOuterNormal hInt hx
  exact ⟨u₀, hu₀, fun u hu ↦ gradient_injOn_sphere_c2Plus hK hdim hu.norm_eq_one hu₀.norm_eq_one
    ((hK.eq_gradient_of_isOuterNormal hu).symm.trans (hK.eq_gradient_of_isOuterNormal hu₀))⟩

/-- `gradient K.innerSupportFun` is left-inverse to `K.outerNormal` on `frontier (K : Set E)`. -/
theorem IsC2Plus.gradient_outerNormal {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) {x : E} (hx : x ∈ frontier (K : Set E)) :
    gradient K.innerSupportFun (K.outerNormal (hK.isSmooth hdim) x) = x :=
  (hK.eq_gradient_of_isOuterNormal (K.isOuterNormal_outerNormal (hK.isSmooth hdim) hx)).symm

/-- `K.outerNormal` is left-inverse to `gradient K.innerSupportFun` on the unit sphere. -/
theorem IsC2Plus.outerNormal_gradient {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) {u : E} (hu : ‖u‖ = 1) :
    K.outerNormal (hK.isSmooth hdim) (gradient K.innerSupportFun u) = u :=
  (K.eq_outerNormal_of_isOuterNormal (hK.isSmooth hdim) (hK.isOuterNormal_gradient hu)).symm

/-- Every `C²_+` convex body in dimension `≥ 2` is strictly convex. -/
theorem IsC2Plus.strictConvex {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) : StrictConvex ℝ (K : Set E) := by
  rw [K.strictConvex_iff_no_segment_frontier]
  intro x hx y hy hseg
  let m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_fr : m ∈ frontier (K : Set E) :=
    hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  let u : E := K.outerNormal (hK.isSmooth hdim) m
  have hu : K.IsOuterNormal m u := K.isOuterNormal_outerNormal (hK.isSmooth hdim) hm_fr
  have hux := hu.inner_le ((frontier_subset_closure.trans_eq K.isClosed.closure_eq) hx)
  have huy := hu.inner_le ((frontier_subset_closure.trans_eq K.isClosed.closure_eq) hy)
  have hum : ⟪u, m⟫ = (1 / 2 : ℝ) * ⟪u, x⟫ + (1 / 2 : ℝ) * ⟪u, y⟫ := by
    simp [m, inner_add_right, real_inner_smul_right]
  have hx_norm : K.IsOuterNormal x u :=
    isOuterNormal_iff.mpr ⟨hx, hu.norm_eq_one, fun z hz ↦ (hu.inner_le hz).trans (by linarith)⟩
  have hy_norm : K.IsOuterNormal y u :=
    isOuterNormal_iff.mpr ⟨hy, hu.norm_eq_one, fun z hz ↦ (hu.inner_le hz).trans (by linarith)⟩
  exact (hK.eq_gradient_of_isOuterNormal hx_norm).trans
    (hK.eq_gradient_of_isOuterNormal hy_norm).symm

/-- The Gauss-map homeomorphism `S(0, 1) ≃ₜ frontier (K : Set E)` of a `C²_+` convex body `K`. -/
noncomputable def IsC2Plus.homeomorphSphereFrontier {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) : Metric.sphere (0 : E) 1 ≃ₜ frontier (K : Set E) where
  toFun u := ⟨gradient K.innerSupportFun (u : E),
    hK.mem_frontier_gradient (norm_eq_of_mem_sphere u)⟩
  invFun x := ⟨K.outerNormal (hK.isSmooth hdim) (x : E),
    mem_sphere_zero_iff_norm.mpr (K.norm_outerNormal (hK.isSmooth hdim) x.property)⟩
  left_inv u := Subtype.ext (hK.outerNormal_gradient hdim (norm_eq_of_mem_sphere u))
  right_inv x := Subtype.ext (hK.gradient_outerNormal hdim x.property)
  continuous_toFun := by
    have hcont : ContinuousOn (gradient K.innerSupportFun) ({0}ᶜ : Set E) := fun _ hu ↦
      (((isC2Plus_iff.mp hK).1.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hu)).gradient_right
          (m := 1) le_rfl).continuousAt.continuousWithinAt
    exact Continuous.subtype_mk ((hcont.mono fun u hu ↦ sphere_val_ne_zero' ⟨u, hu⟩).comp_continuous
      continuous_subtypeVal fun u ↦ u.property) _
  continuous_invFun := Continuous.subtype_mk ((K.continuousOn_outerNormal
    (hK.isSmooth hdim)).comp_continuous continuous_subtypeVal fun x ↦ x.property) _

/-- Definitional unfolding of `ConvexBody.IsC2Plus.homeomorphSphereFrontier`. -/
theorem IsC2Plus.homeomorphSphereFrontier_def {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    (hK.homeomorphSphereFrontier hdim : Metric.sphere (0 : E) 1 → frontier (K : Set E)) =
      fun u ↦ ⟨gradient K.innerSupportFun (u : E),
        hK.mem_frontier_gradient (norm_eq_of_mem_sphere u)⟩ := (rfl)

@[simp, grind =]
theorem IsC2Plus.coe_homeomorphSphereFrontier_apply {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) (u : Metric.sphere (0 : E) 1) :
    ((hK.homeomorphSphereFrontier hdim u : frontier (K : Set E)) : E) =
      gradient K.innerSupportFun (u : E) := (rfl)

@[simp, grind =]
theorem IsC2Plus.coe_homeomorphSphereFrontier_symm_apply {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) (x : frontier (K : Set E)) :
    (((hK.homeomorphSphereFrontier hdim).symm x : Metric.sphere (0 : E) 1) : E) =
      K.outerNormal (hK.isSmooth hdim) (x : E) := (rfl)

private lemma summand_sub_outerNormal_props {K L : ConvexBody E} {R : ℝ} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hL_diff : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set E))
    (hL_sup : L.innerSupportFun = fun x ↦ K.innerSupportFun x - R * ‖x‖)
    {x : E} (hx : x ∈ frontier (K : Set E)) :
    let u := K.outerNormal (hK.isSmooth hdim) x
    x - R • u ∈ (L : Set E) ∧ ⟪x - R • u, u⟫ = L.innerSupportFun u := by
  intro u
  have hu : ‖u‖ = 1 := K.norm_outerNormal (hK.isSmooth hdim) hx
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hL_hom : ∀ w (c : ℝ), 0 ≤ c → L.innerSupportFun (c • w) = c * L.innerSupportFun w :=
    fun w _ hc ↦ L.innerSupportFun_smul_of_nonneg w hc
  have hrnorm_diff : DifferentiableAt ℝ (R • fun z : E ↦ ‖z‖) u :=
    (differentiableAt_of_contDiffOn_two contDiffOn_norm_two' hu_ne).const_smul R
  have hsub_eq : L.innerSupportFun = K.innerSupportFun - (R • fun z : E ↦ ‖z‖) := by
    ext z; simp [hL_sup, smul_eq_mul]
  have hgrad : gradient L.innerSupportFun u = x - R • u := by
    rw [hsub_eq, TauCeti.gradient_sub
      (differentiableAt_of_contDiffOn_two (isC2Plus_iff.mp hK).1 hu_ne) hrnorm_diff,
      TauCeti.gradient_const_smul (f := fun z : E ↦ ‖z‖) R, RCLike.conj_to_real,
      gradient_norm_ne_zero hu_ne, hu, inv_one, one_smul, hK.gradient_outerNormal hdim hx]
  refine ⟨?_, by rw [← hgrad]; exact inner_gradient_self_eq hL_diff hL_hom hu_ne⟩
  rw [← hgrad, coe_eq_halfspaces]
  exact fun v ↦ inner_gradient_le_of_subadd hL_diff hL_hom L.innerSupportFun_add_le hu_ne v

/-- **Walther's global Lipschitz outer normal bound**: for any `C²_+` convex body `K` in dimension
`≥ 2`, there exists `ℓ > 0` such that on `frontier (K : Set E)` the Gauss map `K.outerNormal` is
`ℓ`-Lipschitz and satisfies the quadratic supporting-plane bounds
`⟪y - x, N_K(x)⟫ ≤ (ℓ / 2) * ‖y - x‖ ^ 2` and `⟪x - y, N_K(x)⟫ ≤ (ℓ / 2) * ‖x - y‖ ^ 2`. -/
theorem IsC2Plus.exists_lipschitz_outerNormal {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ x ∈ frontier (K : Set E), ∀ y ∈ frontier (K : Set E),
      ‖K.outerNormal (hK.isSmooth hdim) x - K.outerNormal (hK.isSmooth hdim) y‖ ≤
          ℓ * ‖x - y‖ ∧
        ⟪y - x, K.outerNormal (hK.isSmooth hdim) x⟫ ≤ (ℓ / 2) * ‖y - x‖ ^ 2 ∧
        ⟪x - y, K.outerNormal (hK.isSmooth hdim) x⟫ ≤ (ℓ / 2) * ‖x - y‖ ^ 2 := by
  obtain ⟨R, hR, L, hL_diff, hL_sup, -⟩ := hK.exists_add_closedBall_eq hdim
  refine ⟨2 * R⁻¹, by positivity, fun x hx y hy ↦ ?_⟩
  set ux := K.outerNormal (hK.isSmooth hdim) x
  set uy := K.outerNormal (hK.isSmooth hdim) y
  obtain ⟨hzx_mem, hzx_eq⟩ := summand_sub_outerNormal_props hK hdim hL_diff hL_sup hx
  obtain ⟨hzy_mem, hzy_eq⟩ := summand_sub_outerNormal_props hK hdim hL_diff hL_sup hy
  have hxy_le : ⟪x - R • ux, uy⟫ ≤ ⟪y - R • uy, uy⟫ :=
    (L.inner_le_innerSupportFun uy hzx_mem).trans_eq hzy_eq.symm
  have hyx_le : ⟪y - R • uy, ux⟫ ≤ ⟪x - R • ux, ux⟫ :=
    (L.inner_le_innerSupportFun ux hzy_mem).trans_eq hzx_eq.symm
  have hmon : 0 ≤ ⟪(x - R • ux) - (y - R • uy), ux - uy⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_comm ux uy] at *
    linarith
  have hexp : ⟪(x - R • ux) - (y - R • uy), ux - uy⟫ = ⟪x - y, ux - uy⟫ - R * ‖ux - uy‖ ^ 2 := by
    rw [show (x - R • ux) - (y - R • uy) = (x - y) - R • (ux - uy) by module,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hR_lip : ‖ux - uy‖ ≤ R⁻¹ * ‖x - y‖ := by
    by_cases heq : ux = uy
    · rw [heq, sub_self, norm_zero]; positivity
    · have hpos : 0 < ‖ux - uy‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hdiv : R * ‖ux - uy‖ ≤ ‖x - y‖ := by
        nlinarith [hexp, real_inner_le_norm (x - y) (ux - uy)]
      calc ‖ux - uy‖ = R⁻¹ * (R * ‖ux - uy‖) := by field_simp [hR.ne']
        _ ≤ R⁻¹ * ‖x - y‖ := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hR.le)
  have hx_mem : x ∈ (K : Set E) := (frontier_subset_closure.trans_eq K.isClosed.closure_eq) hx
  have hy_mem : y ∈ (K : Set E) := (frontier_subset_closure.trans_eq K.isClosed.closure_eq) hy
  refine ⟨by linarith [mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg (x - y))], ?_, ?_⟩
  · have hsupp : ⟪y - x, ux⟫ ≤ 0 := by
      rw [inner_sub_left, real_inner_comm ux y, real_inner_comm ux x]
      linarith [K.inner_le_outerNormal (hK.isSmooth hdim) hx hy_mem]
    exact hsupp.trans (by positivity)
  · have hsupp_y : ⟪x - y, uy⟫ ≤ 0 := by
      rw [inner_sub_left, real_inner_comm uy x, real_inner_comm uy y]
      linarith [K.inner_le_outerNormal (hK.isSmooth hdim) hy hx_mem]
    have hsplit : ⟪x - y, ux⟫ = ⟪x - y, uy⟫ + ⟪x - y, ux - uy⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    have hcs : ⟪x - y, ux - uy⟫ ≤ R⁻¹ * ‖x - y‖ ^ 2 := by
      calc ⟪x - y, ux - uy⟫ ≤ ‖x - y‖ * ‖ux - uy‖ := real_inner_le_norm _ _
        _ ≤ ‖x - y‖ * (R⁻¹ * ‖x - y‖) := mul_le_mul_of_nonneg_left hR_lip (norm_nonneg _)
        _ = R⁻¹ * ‖x - y‖ ^ 2 := by ring
    linarith [show (2 * R⁻¹) / 2 = R⁻¹ by ring]

/-- **Uniform interior rolling-ball property**: for any `C²_+` convex body `K` in dimension `≥ 2`,
there exists `R > 0` such that `closedBall (x - R • N_K(x)) R ⊆ K` for every `x ∈ ∂K`. -/
theorem IsC2Plus.exists_rolling_closedBall {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ frontier (K : Set E),
      Metric.closedBall (x - R • K.outerNormal (hK.isSmooth hdim) x) R ⊆ (K : Set E) := by
  obtain ⟨R, hR, L, hL_diff, hL_sup, hsum⟩ := hK.exists_add_closedBall_eq hdim
  refine ⟨R, hR, fun x hx w hw ↦ ?_⟩
  rw [← hsum, coe_add, coe_closedBall]
  exact ⟨_, (summand_sub_outerNormal_props hK hdim hL_diff hL_sup hx).1,
    w - (x - R • K.outerNormal (hK.isSmooth hdim) x),
    mem_closedBall_zero_iff.mpr (by rwa [← dist_eq_norm, ← Metric.mem_closedBall]),
    add_sub_cancel _ w⟩

/-- **Lower Ahlfors regularity of `C²_+` boundaries**: for any `C²_+` convex body `K` in dimension
`d = dim E ≥ 2`, there exist `r₀ > 0` and `γ₀ > 0` such that
`μHE[d - 1] (∂K ∩ closedBall x r) ≥ γ₀ * r ^ (d - 1)` for all `x ∈ ∂K` and `0 < r ≤ r₀`. -/
theorem IsC2Plus.exists_frontier_lower_ahlfors [MeasurableSpace E] [BorelSpace E]
    {K : ConvexBody E} (hK : K.IsC2Plus) (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ r₀ γ₀ : ℝ, 0 < r₀ ∧ 0 < γ₀ ∧
      ∀ x ∈ frontier (K : Set E), ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ENNReal.ofReal (γ₀ * r ^ (Module.finrank ℝ E - 1)) ≤
          μHE[Module.finrank ℝ E - 1] (frontier (K : Set E) ∩ Metric.closedBall x r) := by
  obtain ⟨R, hR, hroll⟩ := hK.exists_rolling_closedBall hdim
  set k : ℕ := Module.finrank ℝ E - 1
  have hk_pos : 0 < k := by omega
  set ωk : ℝ := Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1)
  have hωk_pos : 0 < ωk :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) k) (Real.Gamma_pos_of_pos (by positivity))
  set γ₀ : ℝ := (Real.sqrt 3 / 2) ^ k * ωk
  refine ⟨R, γ₀, hR, mul_pos (pow_pos (by positivity) k) hωk_pos, fun x hx r hr hrR ↦ ?_⟩
  set u := K.outerNormal (hK.isSmooth hdim) x
  have hu_norm : ‖u‖ = 1 := K.norm_outerNormal (hK.isSmooth hdim) hx
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  let H : Submodule ℝ E := (ℝ ∙ u)ᗮ
  have hfin_H : Module.finrank ℝ H = k := by
    change Module.finrank ℝ (ℝ ∙ u)ᗮ = k
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne] at hsum; omega
  have : Nontrivial H := Module.nontrivial_of_finrank_pos (hfin_H ▸ hk_pos)
  let π : E → H := fun y ↦ H.orthogonalProjectionOnto (y - x)
  have hiso : Isometry fun y : E ↦ y - x := Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm]
  have hπ_lip : LipschitzWith 1 π := by
    simpa only [one_mul, Function.comp_def] using
      H.lipschitzWith_orthogonalProjectionOnto.comp hiso.lipschitzWith
  set ρ : ℝ := (Real.sqrt 3 / 2) * r
  have hρ_pos : 0 < ρ := mul_pos (by positivity) hr
  have hsurj : Metric.closedBall (0 : H) ρ ⊆
      π '' (frontier (K : Set E) ∩ Metric.closedBall x r) := fun v hv ↦ by
    have hv_norm : ‖(v : E)‖ ≤ ρ := by simpa [mem_closedBall_zero_iff] using hv
    have hvu : ⟪(v : E), u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
    have hvn_sq : ‖(v : E)‖ ^ 2 ≤ (3 / 4 : ℝ) * r ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2).trans_eq ?_
      dsimp only [ρ]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    let γ : ℝ → E := fun t ↦ x + (v : E) + t • u
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_in : γ (-r / 2) ∈ (K : Set E) := hroll x hx <| by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hvec : γ (-r / 2) - (x - R • u) = (v : E) + (R - r / 2) • u := by dsimp only [γ]; module
      have hsq : ‖γ (-r / 2) - (x - R • u)‖ ^ 2 ≤ R ^ 2 := by
        rw [hvec, norm_add_sq_real, norm_smul, real_inner_smul_right, hvu, mul_zero, mul_zero,
          add_zero, mul_pow, Real.norm_eq_abs, sq_abs, hu_norm, one_pow, mul_one]; nlinarith
      nlinarith [norm_nonneg (γ (-r / 2) - (x - R • u))]
    have hγ_out : ∀ t : ℝ, 0 < t → γ t ∉ (K : Set E) := fun t ht hmem ↦ by
      have hle := K.inner_le_outerNormal (hK.isSmooth hdim) hx hmem; dsimp only [γ] at hle
      rw [inner_add_right, inner_add_right, real_inner_comm (v : E) u, hvu, add_zero,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm] at hle; linarith
    let A : Set ℝ := Icc (-r / 2) 1 ∩ γ ⁻¹' (K : Set E)
    have hA_cpt : IsCompact A := isCompact_Icc.inter_right (K.isClosed.preimage hγ_cont)
    set t₀ : ℝ := sSup A
    have ht₀_mem : t₀ ∈ A := hA_cpt.sSup_mem ⟨-r / 2, ⟨le_rfl, by linarith⟩, hγ_in⟩
    have ht₀_ub : t₀ ≤ 0 := by by_contra hgt; push Not at hgt; exact hγ_out t₀ hgt ht₀_mem.2
    have hq_fr : γ t₀ ∈ frontier (K : Set E) := ⟨subset_closure ht₀_mem.2, fun hq_int ↦ by
      obtain ⟨δ, hδ_pos, hδ_nhds⟩ := Metric.mem_nhds_iff.mp
        (hγ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq_int))
      set s : ℝ := t₀ + min (δ / 2) (1 / 2)
      have hs_gt : t₀ < s := lt_add_of_pos_right t₀ (lt_min (half_pos hδ_pos) (by norm_num))
      have hs_in_K : γ s ∈ (K : Set E) := interior_subset <| hδ_nhds <| by
        rw [mem_ball, Real.dist_eq, show s - t₀ = min (δ / 2) (1 / 2) by dsimp only [s]; ring,
          abs_of_pos (lt_min (half_pos hδ_pos) (by norm_num))]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      exact hs_gt.not_ge (le_csSup hA_cpt.bddAbove ⟨⟨ht₀_mem.1.1.trans hs_gt.le, by
        dsimp only [s]; linarith [min_le_right (δ / 2) (1 / 2)]⟩, hs_in_K⟩)⟩
    have hq_ball : γ t₀ ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show γ t₀ - x = (v : E) + t₀ • u by dsimp only [γ]; abel]
      have hsq : ‖(v : E) + t₀ • u‖ ^ 2 ≤ r ^ 2 := by
        rw [norm_add_sq_real, norm_smul, real_inner_smul_right, hvu, mul_zero, mul_zero,
          add_zero, mul_pow, Real.norm_eq_abs, sq_abs, hu_norm, one_pow, mul_one]
        nlinarith [ht₀_mem.1.1]
      nlinarith [norm_nonneg ((v : E) + t₀ • u)]
    refine ⟨γ t₀, ⟨hq_fr, hq_ball⟩, Subtype.ext ?_⟩
    change H.starProjection (γ t₀ - x) = (v : E)
    rw [show γ t₀ - x = (v : E) + t₀ • u by dsimp only [γ]; abel, map_add, map_smul,
      H.starProjection_eq_self_iff.mpr v.property, H.starProjection_apply_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal (ℝ ∙ u) (Submodule.mem_span_singleton_self u)),
      smul_zero, add_zero]
  have hmeas_lip : μHE[k] (π '' (frontier (K : Set E) ∩ Metric.closedBall x r)) ≤
      μHE[k] (frontier (K : Set E) ∩ Metric.closedBall x r) := by
    rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure k,
      TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure k, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul]; gcongr
    simpa using hπ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg k)
      (frontier (K : Set E) ∩ Metric.closedBall x r)
  have hvol_H : μHE[k] (Metric.closedBall (0 : H) ρ) = ENNReal.ofReal (γ₀ * r ^ k) := by
    rw [← hfin_H, InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      InnerProductSpace.volume_closedBall, hfin_H, ← ENNReal.ofReal_pow hρ_pos.le,
      ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le k)]
    congr 1; dsimp only [ρ, γ₀, ωk]; rw [mul_pow]; ring
  exact (hvol_H ▸ measure_mono hsurj).trans hmeas_lip

private lemma det_tangentialHessian_eq_det_ambient {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) {u : E} (hu : ‖u‖ = 1) :
    LinearMap.det (tangentialHessian h u) =
      (fderiv ℝ (gradient h) u + (innerSL ℝ u).smulRight u).det := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  let A : E →L[ℝ] E := fderiv ℝ (gradient h) u + (innerSL ℝ u).smulRight u
  let e := Submodule.prodEquivOfIsCompl (ℝ ∙ u) (ℝ ∙ u)ᗮ (ℝ ∙ u).isCompl_orthogonal
  let P := LinearMap.prodMap (LinearMap.id : (ℝ ∙ u) →ₗ[ℝ] (ℝ ∙ u)) (tangentialHessian h u)
  have hconj : (e : _ →ₗ[ℝ] E) ∘ₗ P ∘ₗ (e.symm : E →ₗ[ℝ] _) = A.toLinearMap :=
    LinearMap.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := e.surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp p.1.property
      have hp1 : A (p.1 : E) = (p.1 : E) := by
        rw [← hc, map_smul]; congr 1; dsimp only [A]
        rw [add_apply, fderiv_gradient_self hh_diff hh_hom hu_ne, zero_add,
          smulRight_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_smul]
      have hp2 : A (p.2 : E) = ((tangentialHessian h u p.2 : (ℝ ∙ u)ᗮ) : E) := by
        dsimp only [A]; rw [add_apply, smulRight_apply, innerSL_apply_apply,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.2.property, zero_smul, add_zero,
          coe_tangentialHessian_eq hh_diff hh_hom hu_ne p.2]
      change (p.1 : E) + ((tangentialHessian h u p.2 : (ℝ ∙ u)ᗮ) : E) = A ((p.1 : E) + (p.2 : E))
      rw [map_add, hp1, hp2]
  change LinearMap.det (tangentialHessian h u) = LinearMap.det A.toLinearMap
  rw [← hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- The Gauss–Kronecker curvature of a `C²_+` convex body in dimension `≥ 2` is continuous on
`frontier (K : Set E)`. -/
theorem IsC2Plus.continuousOn_gaussKroneckerCurvature {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ContinuousOn (K.gaussKroneckerCurvature (hK.isSmooth hdim)) (frontier (K : Set E)) := by
  have hKdiff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → K.innerSupportFun (c • x) = c * K.innerSupportFun x :=
    fun x _ hc ↦ K.innerSupportFun_smul_of_nonneg x hc
  let F : E → ℝ := fun u ↦
    (fderiv ℝ (gradient K.innerSupportFun) u + (innerSL ℝ u).smulRight u).det
  have hproj_cont : Continuous (fun u : E ↦ (innerSL ℝ u).smulRight u) :=
    (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous.comp
      (innerSL ℝ (E := E)).continuous).clm_apply continuous_id :
        Continuous fun u : E ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (innerSL ℝ u) u)
  have hF_cont : ContinuousOn F (Metric.sphere (0 : E) 1) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (((continuousOn_fderiv_gradient_two hKdiff).mono fun u hu ↦
        sphere_val_ne_zero' ⟨u, hu⟩).add hproj_cont.continuousOn)
  have hcomp : ContinuousOn (fun x : E ↦ (F (K.outerNormal (hK.isSmooth hdim) x))⁻¹)
      (frontier (K : Set E)) :=
    ContinuousOn.inv₀ (hF_cont.comp (K.continuousOn_outerNormal (hK.isSmooth hdim)) fun x hx ↦
      mem_sphere_zero_iff_norm.mpr (K.norm_outerNormal (hK.isSmooth hdim) hx)) fun x hx ↦ by
        have hu := K.norm_outerNormal (hK.isSmooth hdim) hx
        dsimp only [F]; rw [← det_tangentialHessian_eq_det_ambient hKdiff hh_hom hu]
        exact (hK.det_tangentialHessian_pos ⟨_, mem_sphere_zero_iff_norm.mpr hu⟩).ne'
  exact hcomp.congr fun x hx ↦ by
    rw [gaussKroneckerCurvature_def, det_tangentialHessian_eq_det_ambient hKdiff hh_hom
      (K.norm_outerNormal (hK.isSmooth hdim) hx)]

/-- The Gauss–Kronecker curvature of a `C²_+` convex body in dimension `≥ 2` is strictly positive
on `∂K`. -/
theorem IsC2Plus.gaussKroneckerCurvature_pos {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) {x : E} (hx : x ∈ frontier (K : Set E)) :
    0 < K.gaussKroneckerCurvature (hK.isSmooth hdim) x :=
  inv_pos.mpr <| hK.det_tangentialHessian_pos ⟨K.outerNormal (hK.isSmooth hdim) x,
    mem_sphere_zero_iff_norm.mpr (K.norm_outerNormal (hK.isSmooth hdim) hx)⟩

/-- On the compact nonempty boundary `∂K` of any `C²_+` convex body `K` in dimension `≥ 2`, the
Gauss–Kronecker curvature attains a strictly positive global minimum and a finite global maximum. -/
theorem IsC2Plus.exists_isMinOn_isMaxOn_gaussKroneckerCurvature {K : ConvexBody E}
    (hK : K.IsC2Plus) (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ x_min ∈ frontier (K : Set E), ∃ x_max ∈ frontier (K : Set E),
      IsMinOn (K.gaussKroneckerCurvature (hK.isSmooth hdim)) (frontier (K : Set E)) x_min ∧
        IsMaxOn (K.gaussKroneckerCurvature (hK.isSmooth hdim)) (frontier (K : Set E)) x_max ∧
        0 < K.gaussKroneckerCurvature (hK.isSmooth hdim) x_min ∧
        K.gaussKroneckerCurvature (hK.isSmooth hdim) x_min ≤
          K.gaussKroneckerCurvature (hK.isSmooth hdim) x_max := by
  have hfr_cpt : IsCompact (frontier (K : Set E)) := K.isCompact.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans_eq K.isClosed.closure_eq)
  let b := stdOrthonormalBasis ℝ E
  have hfr_ne : (frontier (K : Set E)).Nonempty :=
    ⟨gradient K.innerSupportFun (b ⟨0, by omega⟩), hK.mem_frontier_gradient (b.orthonormal.1 _)⟩
  obtain ⟨x_min, hxmin, hmin⟩ :=
    hfr_cpt.exists_isMinOn hfr_ne (hK.continuousOn_gaussKroneckerCurvature hdim)
  obtain ⟨x_max, hxmax, hmax⟩ :=
    hfr_cpt.exists_isMaxOn hfr_ne (hK.continuousOn_gaussKroneckerCurvature hdim)
  exact ⟨x_min, hxmin, x_max, hxmax, hmin, hmax, hK.gaussKroneckerCurvature_pos hdim hxmin,
    isMinOn_iff.mp hmin x_max hxmax⟩
end C2PlusRegularity

section ClosedBallCurvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any translate of a smooth convex body is smooth. -/
theorem IsSmooth.vadd {K : ConvexBody E} (hK : K.IsSmooth) (w : E) : (w +ᵥ K).IsSmooth := by
  obtain ⟨c, hc⟩ := hK.nonempty_interior
  have hfr : frontier ((w +ᵥ K : ConvexBody E) : Set E) = w +ᵥ frontier (K : Set E) := by
    rw [coe_vadd]; exact ((Homeomorph.addLeft w).image_frontier _).symm
  refine isSmooth_iff.mpr ⟨⟨w + c, by rw [coe_vadd, interior_vadd]; exact ⟨c, hc, rfl⟩⟩,
    fun x hx ↦ ?_⟩
  rw [hfr] at hx; obtain ⟨y, hy, rfl⟩ := hx
  change ∃! u : E, (w +ᵥ K).IsOuterNormal (w + y) u
  obtain ⟨u₀, hu₀, huniq⟩ := hK.existsUnique_isOuterNormal hy
  have hshift : ∀ u : E, (w +ᵥ K).IsOuterNormal (w + y) u ↔ K.IsOuterNormal y u := fun u ↦ by
    rw [isOuterNormal_iff, isOuterNormal_iff, hfr]
    refine ⟨fun ⟨_, hun, hle⟩ ↦ ⟨hy, hun, fun z hz ↦ ?_⟩,
      fun ⟨_, hun, hle⟩ ↦ ⟨⟨y, hy, rfl⟩, hun, fun z hz ↦ ?_⟩⟩
    · have h1 := hle (w + z) (by rw [coe_vadd]; exact ⟨z, hz, rfl⟩)
      rw [inner_add_right, inner_add_right] at h1; linarith
    · rw [coe_vadd] at hz; obtain ⟨z, hz, rfl⟩ := hz; change ⟪u, w + z⟫ ≤ ⟪u, w + y⟫
      rw [inner_add_right, inner_add_right]; linarith [hle z hz]
  exact ⟨u₀, (hshift u₀).mpr hu₀, fun u hu ↦ huniq u ((hshift u).mp hu)⟩

/-- Every closed ball of strictly positive radius in a finite-dimensional real inner product space
is smooth. -/
theorem isSmooth_closedBall [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 < r) :
    (ConvexBody.closedBall x₀ _ hr.le).IsSmooth := by
  have hvadd : ConvexBody.closedBall x₀ _ hr.le = x₀ +ᵥ ConvexBody.closedBall (0 : E) _ hr.le := by
    rw [eq_iff_innerSupportFun_eq, innerSupportFun_closedBall_fun]
    ext y; simp [innerSupportFun_vadd, innerSupportFun_closedBall_fun]
  exact hvadd ▸ (isSmooth_closedBall_zero hr).vadd x₀

/-- At every boundary point of `closedBall x₀ r` (`r > 0`), the Gauss–Kronecker curvature equals
`(r ^ (Module.finrank ℝ E - 1))⁻¹`. -/
theorem gaussKroneckerCurvature_closedBall [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hSmooth : (ConvexBody.closedBall x₀ _ hr.le).IsSmooth) {x : E}
    (hx : x ∈ frontier (ConvexBody.closedBall x₀ _ hr.le : Set E)) :
    (ConvexBody.closedBall x₀ _ hr.le).gaussKroneckerCurvature hSmooth x =
      (r ^ (Module.finrank ℝ E - 1))⁻¹ := by
  set u := (ConvexBody.closedBall x₀ _ hr.le).outerNormal hSmooth x
  have hu : ‖u‖ = 1 := (ConvexBody.closedBall x₀ _ hr.le).norm_outerNormal hSmooth hx
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hgrad_lin : fderiv ℝ (gradient (fun y : E ↦ ⟪x₀, y⟫)) u = 0 := by
    rw [show gradient (fun y : E ↦ ⟪x₀, y⟫) = fun _ ↦ x₀ from funext fun _ ↦
      (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ E x₀).hasFDerivAt).gradient]
    exact fderiv_const_apply x₀
  have hlin_diff : ContDiffOn ℝ 2 (fun y : E ↦ ⟪x₀, y⟫) ({0}ᶜ : Set E) :=
    (InnerProductSpace.toDual ℝ E x₀).contDiff.contDiffOn
  have hH_eq : tangentialHessian (ConvexBody.closedBall x₀ _ hr.le).innerSupportFun u =
      r • (LinearMap.id : (ℝ ∙ u)ᗮ →ₗ[ℝ] (ℝ ∙ u)ᗮ) := by
    rw [innerSupportFun_closedBall_fun x₀ hr.le]; ext v
    rw [tangentialHessian_apply, fderiv_gradient_add_two hlin_diff
      (contDiffOn_const.mul contDiffOn_norm_two') hu_ne, hgrad_lin, zero_add,
      fderiv_gradient_const_mul_two contDiffOn_norm_two' r hu_ne, smul_apply, map_smul,
      ← tangentialHessian_apply, tangentialHessian_norm_eq_id hu]; rfl
  have hfin : Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne] at hsum; omega
  rw [gaussKroneckerCurvature_def, hH_eq, LinearMap.det_smul, LinearMap.det_id, mul_one, hfin]

/-! ### 3. Dümbgen–Walther Deterministic `δ`-Net Covering Bound -/

/-- **Dümbgen–Walther deterministic `δ`-net quadratic bound**: if `K` is a smooth convex body whose
outer unit normal map `K.outerNormal hSmooth` is `ℓ`-Lipschitz on `frontier (K : Set E)` (`ℓ ≥ 0`),
and `S ⊆ frontier (K : Set E)` is a nonempty `δ`-covering of `frontier (K : Set E)`, then
`Metric.hausdorffDist (K : Set E) (convexHull ℝ S) ≤ ℓ * δ ^ 2`. -/
theorem hausdorffDist_convexHull_le_of_lipschitz_outerNormal (K : ConvexBody E)
    (hSmooth : K.IsSmooth) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlip : ∀ x ∈ frontier (K : Set E), ∀ y ∈ frontier (K : Set E),
      ‖K.outerNormal hSmooth x - K.outerNormal hSmooth y‖ ≤ ℓ * ‖x - y‖)
    {S : Set E} (hSne : S.Nonempty) (hS : S ⊆ frontier (K : Set E))
    {δ : ℝ} (hcov : frontier (K : Set E) ⊆ ⋃ z ∈ S, Metric.closedBall z δ) :
    Metric.hausdorffDist (K : Set E) (convexHull ℝ S) ≤ ℓ * δ ^ 2 := by
  let C : Set E := convexHull ℝ S
  let L : Set E := closure C
  have hCK : C ⊆ (K : Set E) :=
    convexHull_min (hS.trans (frontier_subset_closure.trans_eq K.isClosed.closure_eq)) K.convex
  have hLK : L ⊆ (K : Set E) := closure_minimal hCK K.isClosed
  have hL_conv : Convex ℝ L := (convex_convexHull ℝ S).closure
  have hL_cpt : IsCompact L := K.isCompact.of_isClosed_subset isClosed_closure hLK
  refine Metric.hausdorffDist_le_of_infDist (mul_nonneg hℓ (sq_nonneg δ)) (fun w hw ↦ ?_)
    fun y hy ↦ by rw [Metric.infDist_zero_of_mem (hCK hy)]; exact mul_nonneg hℓ (sq_nonneg δ)
  rw [← Metric.infDist_closure]
  obtain ⟨p, hpL, hp_min⟩ :=
    hL_cpt.exists_isMinOn hSne.convexHull.closure (continuous_const.dist continuous_id).continuousOn
  by_cases hwp : w = p
  · subst hwp; exact (Metric.infDist_le_dist_of_mem hpL).trans (by rw [dist_self]; positivity)
  have hwp_pos : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwp)
  have hproj : ∀ z ∈ L, ⟪w - p, z - p⟫ ≤ 0 := fun z hz ↦ by
    by_contra hpos_inner; push Not at hpos_inner
    set t : ℝ := min 1 (⟪w - p, z - p⟫ / (‖z - p‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos_inner (by positivity))
    have hcomb_mem : (1 - t) • p + t • z ∈ L :=
      hL_conv hpL hz (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
    have hmin_d : dist w p ≤ dist w ((1 - t) • p + t • z) := isMinOn_iff.mp hp_min _ hcomb_mem
    rw [dist_eq_norm, dist_eq_norm] at hmin_d
    have hsq_le : ‖w - p‖ ^ 2 ≤ ‖w - ((1 - t) • p + t • z)‖ ^ 2 := by
      nlinarith [norm_nonneg (w - p)]
    have hexp : ‖w - ((1 - t) • p + t • z)‖ ^ 2 =
        ‖w - p‖ ^ 2 - 2 * t * ⟪w - p, z - p⟫ + t ^ 2 * ‖z - p‖ ^ 2 := by
      rw [show w - ((1 - t) • p + t • z) = (w - p) - t • (z - p) by module,
        norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have ht_bound : t * (‖z - p‖ ^ 2 + 1) ≤ ⟪w - p, z - p⟫ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [sq_nonneg ‖z - p‖]
  set u : E := ‖w - p‖⁻¹ • (w - p)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwp_pos.le), inv_mul_cancel₀ hwp_pos.ne']
  obtain ⟨x, hxK, hx_max⟩ := K.isCompact.exists_isMaxOn K.nonempty
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
  have hx_on : K.IsOuterNormal x u :=
    isOuterNormal_of_forall_inner_le hxK hu_norm fun y hy ↦ isMaxOn_iff.mp hx_max y hy
  have hx_fr : x ∈ frontier (K : Set E) := hx_on.mem_frontier
  have hu_eq : u = K.outerNormal hSmooth x := K.eq_outerNormal_of_isOuterNormal hSmooth hx_on
  obtain ⟨z, hzS, hxz_ball⟩ := mem_iUnion₂.mp (hcov hx_fr)
  have hxz : ‖x - z‖ ≤ δ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hxz_ball
  have huz_le : ⟪u, z⟫ ≤ ⟪u, p⟫ := by
    have h2 : ⟪u, z - p⟫ ≤ 0 := by
      dsimp only [u]; rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hwp_pos.le)
        (hproj z (subset_closure (subset_convexHull ℝ S hzS)))
    rw [inner_sub_right] at h2; linarith
  have huw_le : ⟪u, w⟫ ≤ ⟪u, x⟫ := isMaxOn_iff.mp hx_max w hw
  have hwp_eq : ‖w - p‖ = ⟪u, w⟫ - ⟪u, p⟫ := by
    rw [← inner_sub_right]; dsimp only [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hwp_pos.ne']
  have hsupp_z : ⟪K.outerNormal hSmooth z, x - z⟫ ≤ 0 := by
    rw [inner_sub_right]; linarith [K.inner_le_outerNormal hSmooth (hS hzS) hxK]
  have hlip_xz := hlip x hx_fr z (hS hzS)
  have huxz : ⟪u, x - z⟫ ≤ ℓ * δ ^ 2 := by
    rw [hu_eq, show ⟪K.outerNormal hSmooth x, x - z⟫ = ⟪K.outerNormal hSmooth z, x - z⟫ +
      ⟪K.outerNormal hSmooth x - K.outerNormal hSmooth z, x - z⟫ by
        rw [← inner_add_left, add_sub_cancel]]
    have hcs : ⟪K.outerNormal hSmooth x - K.outerNormal hSmooth z, x - z⟫ ≤ ℓ * ‖x - z‖ ^ 2 := by
      calc ⟪K.outerNormal hSmooth x - K.outerNormal hSmooth z, x - z⟫
          ≤ ‖K.outerNormal hSmooth x - K.outerNormal hSmooth z‖ * ‖x - z‖ := real_inner_le_norm _ _
        _ ≤ (ℓ * ‖x - z‖) * ‖x - z‖ := mul_le_mul_of_nonneg_right hlip_xz (norm_nonneg _)
        _ = ℓ * ‖x - z‖ ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxz 2) hℓ]
  calc Metric.infDist w L ≤ dist w p := Metric.infDist_le_dist_of_mem hpL
    _ = ‖w - p‖ := dist_eq_norm w p
    _ ≤ ⟪u, x - z⟫ := by rw [hwp_eq, inner_sub_right]; linarith
    _ ≤ ℓ * δ ^ 2 := huxz
end ClosedBallCurvature

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: the closed unit disk `closedBall 0 1` in `ℝ²` is `C³_+`. -/
theorem isC3Plus_closedBall_zero_one_fin_two :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).IsC3Plus :=
  IsC3Plus.closedBall 0 zero_lt_one

/-- Positive witness: on the unit circle in `ℝ²`, `closedBall 0 1` has curvature `1`. -/
theorem gaussKroneckerCurvature_closedBall_zero_one_fin_two
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).gaussKroneckerCurvature
      (isSmooth_closedBall_zero zero_lt_one) x = 1 := by
  have hx_fr : x ∈ frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_closedBall, frontier_closedBall 0 one_ne_zero, mem_sphere_zero_iff_norm]; exact hx
  rw [gaussKroneckerCurvature_closedBall 0 zero_lt_one _ hx_fr, finrank_euclideanSpace_fin]
  norm_num

/-- Negative witness: the closed unit square `[-1, 1]²` in `ℝ²` is not of class `C³_+`. -/
theorem not_isC3Plus_unitSquareEuclideanFinTwo :
    ¬ unitSquareEuclideanFinTwo.IsC3Plus := fun hC3 ↦
  not_isSmooth_unitSquareEuclideanFinTwo (hC3.isC2Plus.isSmooth (by simp))

end Witnesses
end ConvexBody

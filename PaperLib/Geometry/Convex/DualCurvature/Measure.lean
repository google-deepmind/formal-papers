module

public import PaperLib.Geometry.Convex.DualCurvature.Basic
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.RadialArea
public import PaperLib.Geometry.Convex.SmoothBody
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Gauss Map, Dual Curvature Measures, and $L_p$ Dual Curvature Measures

This module develops the dual Brunn–Minkowski measure theory on the unit sphere $S_E$ of a
finite-dimensional real inner product space $E$:

- **Reverse radial Gauss image (`Convex.reverseRadialGaussImage`)**:
  $\boldsymbol{\alpha}_K^*(\eta) = \{u \in S_E \mid \exists v \in \eta,\,
  \mathrm{IsOuterNormal}_K(\rho_K(u)u, v)\}$, closed for closed $\eta$ when $0 \in \mathrm{int}(K)$,
  $O(E)$-equivariant, with a.e. uniqueness of outer normals via `Convex.radialExt`.
- **Radial Gauss map (`Convex.radialGaussMap`)**: selector $\alpha_K : S_E \to S_E$ choosing an
  outer unit normal at $\rho_K(u) u$, a.e.-measurable via closedness of
  $\boldsymbol{\alpha}_K^*(F)$.
- **Dual and $L_p$ dual curvature measures (`Convex.dualCurvatureMeasure`,
  `Convex.lpDualCurvatureMeasure`)**: $\widetilde{C}_q(K, Q; \cdot)$ as the pushforward by
  $\alpha_K$ of $\frac{1}{\dim E} \rho_K^q \rho_Q^{\dim E - q}\,d\sigma$ and
  $d\widetilde{C}_{p,q}(K, Q; \cdot) = h_K^{-p}\,d\widetilde{C}_q(K, Q; \cdot)$, with finiteness,
  Borel evaluation, integration formulas, $\widetilde{C}_0(K, Q; S_E) = \mathrm{vol}(Q)$,
  $O(E)$-equivariance, $(q - p)$-homogeneity, the $\mathrm{SL}(E)$ transformation formula, and
  explicit `EuclideanSpace ℝ (Fin 2)` witnesses.

## Main declarations

- `Convex.reverseRadialGaussImage`, `Convex.reverseRadialGaussImage_def`,
  `Convex.mem_reverseRadialGaussImage_iff`, `Convex.isClosed_reverseRadialGaussImage`,
  `Convex.reverseRadialGaussImage_map_linearIsometryEquiv`
- `Convex.eq_of_isOuterNormal_radialBoundaryMap_of_differentiableAt`,
  `Convex.ae_differentiableAt_radialExt_of_finiteDimensional`,
  `Convex.ae_existsUnique_isOuterNormal_radialBoundaryMap`
- `Convex.radialGaussMap`, `Convex.radialGaussMap_def`, `Convex.isOuterNormal_radialGaussMap`,
  `Convex.radialGaussMap_eq_of_isOuterNormal`,
  `Convex.reverseRadialGaussImage_ae_eq_preimage_radialGaussMap`,
  `Convex.aemeasurable_radialGaussMap`
- `Convex.dualCurvatureMeasure`, `Convex.dualCurvatureMeasure_def`,
  `Convex.dualCurvatureMeasure_of_notMem`,
  `Convex.lpDualCurvatureMeasure`, `Convex.lpDualCurvatureMeasure_def`,
  `Convex.isFiniteMeasure_dualCurvatureMeasure`, `Convex.isFiniteMeasure_lpDualCurvatureMeasure`,
  `Convex.dualCurvatureMeasure_apply`, `Convex.dualCurvatureMeasure_real_apply`,
  `Convex.integral_dualCurvatureMeasure`, `Convex.integral_lpDualCurvatureMeasure`,
  `Convex.dualCurvatureMeasure_zero_univ`, `Convex.lpDualCurvatureMeasure_zero_left`,
  `Convex.lpDualCurvatureMeasure_smul_left`,
  `Convex.dualCurvatureMeasure_map_linearIsometryEquiv`,
  `Convex.lpDualCurvatureMeasure_map_linearIsometryEquiv`,
  `Convex.lpSurfaceAreaMeasure`, `Convex.lpSurfaceAreaMeasure_def`,
  `Convex.lpIntegralCurvatureMeasure`, `Convex.lpIntegralCurvatureMeasure_def`,
  `Convex.dualQuermassMeasure`, `Convex.dualQuermassMeasure_def`
- `Convex.norm_adjoint_linearEquiv_inv_smul`,
  `Convex.integral_lpDualCurvatureMeasure_map_linearEquiv`
- `Convex.dualCurvatureMeasure_closedBall_finTwo`,
  `Convex.dualCurvatureMeasure_closedBall_finTwo_univ`,
  `Convex.lpDualCurvatureMeasure_closedBall_finTwo`,
  `Convex.dualCurvatureMeasure_zero_degenerate_finTwo`
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### Private analytic helpers -/

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma norm_sphere_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u

private lemma zero_mem_interior_homeomorph_image {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [Zero E] [Zero F] (h : E ≃ₜ F) (h0_eq : h 0 = 0) {K : Set E}
    (h0 : (0 : E) ∈ interior K) : (0 : F) ∈ interior (h '' K) := by
  rw [← h.image_interior K]; exact ⟨0, h0, h0_eq⟩

private lemma zero_mem_interior_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (h0 : (0 : E) ∈ interior (K : Set E)) (f : E ≃L[ℝ] E) :
    (0 : E) ∈ interior ((K.map f.toContinuousLinearMap : ConvexBody E) : Set E) := by
  rw [ConvexBody.coe_map]; exact zero_mem_interior_homeomorph_image f.toHomeomorph (map_zero f) h0

private lemma innerSupportFun_pos_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (u : sphere (0 : E) 1) : 0 < K.innerSupportFun u.val := by
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : r • u.val ∈ (K : Set E) := hrK <| by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, norm_sphere_one u, mul_one]
  calc 0 < r := hr
    _ = ⟪r • u.val, u.val⟫ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, norm_sphere_one u,
          mul_one, mul_one]
    _ ≤ K.innerSupportFun u.val := K.inner_le_innerSupportFun u.val hmem

private lemma continuous_innerSupportFun_sphere_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) (p : ℝ) :
    Continuous (fun v : sphere (0 : E) 1 ↦ K.innerSupportFun v.val ^ p) :=
  (continuous_innerSupportFun_sphere K).rpow_const fun v ↦
    Or.inl (innerSupportFun_pos_of_zero_mem_interior K h0 v).ne'

private lemma radialFun_image_linearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Set E) (φ : E ≃ₗ[ℝ] E) {u : E} (hu : u ≠ 0) :
    radialFun (φ '' L) (‖φ u‖⁻¹ • φ u) = ‖φ u‖ * radialFun L u := by
  have hφu : ‖φ u‖ ≠ 0 := norm_ne_zero_iff.mpr (φ.map_ne_zero_iff.mpr hu)
  have hpos : 0 < ‖φ u‖ := norm_pos_iff.mpr (φ.map_ne_zero_iff.mpr hu)
  have himg : {t : ℝ | 0 ≤ t ∧ t • (‖φ u‖⁻¹ • φ u) ∈ φ '' L} =
      (fun s ↦ ‖φ u‖ * s) '' {s : ℝ | 0 ≤ s ∧ s • u ∈ L} := by
    ext t; simp only [mem_ofPred_eq, mem_image]; constructor
    · rintro ⟨ht, x, hxL, hxeq⟩
      refine ⟨t / ‖φ u‖, ⟨div_nonneg ht hpos.le, ?_⟩, mul_div_cancel₀ t hφu⟩
      have hφeq : φ ((t / ‖φ u‖) • u) = φ x := by
        rw [map_smul, div_eq_mul_inv, ← smul_smul, ← hxeq]
      rwa [φ.injective hφeq]
    · rintro ⟨s, ⟨hs, hsL⟩, rfl⟩
      refine ⟨mul_nonneg hpos.le hs, s • u, hsL, ?_⟩
      rw [map_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hφu, one_mul]
  rw [radialFun_def, radialFun_def, himg, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hpos.le]; rfl

private lemma isOuterNormal_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : ConvexBody E) (g : E ≃ₗᵢ[ℝ] E)
    (u v : sphere (0 : E) 1) :
    (K.map g.toContinuousLinearMap).IsOuterNormal
        (radialBoundaryMap (K.map g.toContinuousLinearMap : Set E) (toHomeomorphSphere g u))
        (toHomeomorphSphere g v).val ↔
      K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val := by
  have hfr : frontier (g '' (K : Set E)) = g '' frontier (K : Set E) :=
    (g.toHomeomorph.image_frontier (K : Set E)).symm
  have hrad : radialBoundaryMap (K.map g.toContinuousLinearMap : Set E) (toHomeomorphSphere g u) =
      g (radialBoundaryMap (K : Set E) u) := by
    rw [radialBoundaryMap_def, radialBoundaryMap_def, ConvexBody.coe_map, toHomeomorphSphere_apply]
    have hrf := radialFun_image_linearIsometryEquiv (K : Set E) g (g u.val)
    rw [g.symm_apply_apply] at hrf
    change radialFun (g '' (K : Set E)) (g u.val) • g u.val =
        g (radialFun (K : Set E) u.val • u.val)
    rw [hrf, map_smul]
  rw [ConvexBody.isOuterNormal_iff, ConvexBody.isOuterNormal_iff, hrad, ConvexBody.coe_map]
  change (g (radialBoundaryMap (K : Set E) u) ∈ frontier (g '' (K : Set E)) ∧
    ‖(toHomeomorphSphere g v).val‖ = 1 ∧ ∀ y ∈ g '' (K : Set E), _) ↔ _
  rw [hfr, g.injective.mem_set_image, toHomeomorphSphere_apply, g.norm_map]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h y hy ↦ by simpa [g.inner_map_map] using h (g y) (mem_image_of_mem g hy),
     fun h _ hz ↦ by obtain ⟨y, hy, rfl⟩ := hz; simpa [g.inner_map_map] using h y hy⟩

/-! ### Section 1: Reverse radial Gauss image and a.e. uniqueness of outer normals -/

section ReverseGauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The reverse radial Gauss image $\boldsymbol{\alpha}_K^*(\eta) \subseteq S_E$: unit directions
$u \in S_E$ at which $\rho_K(u) u$ admits an outer unit normal $v \in \eta$. -/
def reverseRadialGaussImage (K : ConvexBody E) (η : Set (sphere (0 : E) 1)) :
    Set (sphere (0 : E) 1) :=
  {u | ∃ v ∈ η, K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val}

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `Convex.reverseRadialGaussImage`. -/
theorem reverseRadialGaussImage_def (K : ConvexBody E) (η : Set (sphere (0 : E) 1)) :
    reverseRadialGaussImage K η =
      {u | ∃ v ∈ η, K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val} := rfl

omit [FiniteDimensional ℝ E] in
/-- Membership characterization for `Convex.reverseRadialGaussImage`. -/
@[simp, grind =]
theorem mem_reverseRadialGaussImage_iff {K : ConvexBody E} {η : Set (sphere (0 : E) 1)}
    {u : sphere (0 : E) 1} :
    u ∈ reverseRadialGaussImage K η ↔
      ∃ v ∈ η, K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val := Iff.rfl

/-- For a convex body $K$ with $0 \in \mathrm{int}(K)$ and a closed set $\eta \subseteq S_E$, the
reverse radial Gauss image $\boldsymbol{\alpha}_K^*(\eta)$ is closed in $S_E$. -/
theorem isClosed_reverseRadialGaussImage (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {η : Set (sphere (0 : E) 1)} (hη : IsClosed η) :
    IsClosed (reverseRadialGaussImage K η) := by
  have hstar : IsStarBody (K : Set E) := isStarBody_of_isCompact_convex K.isCompact K.convex h0
  let Z : Set (sphere (0 : E) 1 × sphere (0 : E) 1) :=
    {p | p.2 ∈ η ∧ ⟪radialBoundaryMap (K : Set E) p.1, p.2.val⟫ = K.innerSupportFun p.2.val}
  have hZ_closed : IsClosed Z := (hη.preimage continuous_snd).inter <| isClosed_eq
    (((hstar.continuous_radialFun.smul continuous_subtypeVal).comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd))
    ((continuous_innerSupportFun_sphere K).comp continuous_snd)
  have heq : reverseRadialGaussImage K η = Prod.fst '' Z := by
    ext u; simp only [mem_reverseRadialGaussImage_iff, mem_image, Prod.exists, Z, mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hnor⟩
      refine ⟨u, v, ⟨hv, le_antisymm (K.inner_le_innerSupportFun v.val hnor.mem) ?_⟩, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ := K.exists_mem_inner_eq_innerSupportFun v.val
      rw [← hy_eq, real_inner_comm v.val y, real_inner_comm v.val _]; exact hnor.inner_le hy
    · rintro ⟨a, v, ⟨hv, hinner⟩, rfl⟩
      refine ⟨v, hv, ConvexBody.isOuterNormal_iff.mpr
        ⟨range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self a, norm_sphere_one v,
          fun y hy ↦ ?_⟩⟩
      rw [real_inner_comm y v.val, real_inner_comm (radialBoundaryMap (K : Set E) a) v.val, hinner]
      exact K.inner_le_innerSupportFun v.val hy
  rw [heq]
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact (hZ_closed.isCompact.image continuous_fst).isClosed

/-- Orthogonal equivariance of the reverse radial Gauss image:
$\boldsymbol{\alpha}_{g K}^*(g(\eta)) = g(\boldsymbol{\alpha}_K^*(\eta))$. -/
theorem reverseRadialGaussImage_map_linearIsometryEquiv (K : ConvexBody E) (g : E ≃ₗᵢ[ℝ] E)
    (η : Set (sphere (0 : E) 1)) :
    reverseRadialGaussImage (K.map g.toContinuousLinearMap) (toHomeomorphSphere g '' η) =
      toHomeomorphSphere g '' reverseRadialGaussImage K η := by
  ext w; simp only [mem_reverseRadialGaussImage_iff, mem_image]; constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hnor⟩
    obtain ⟨u, rfl⟩ := (toHomeomorphSphere g).surjective w
    exact ⟨u, ⟨v, hv, (isOuterNormal_map_linearIsometryEquiv K g u v).mp hnor⟩, rfl⟩
  · rintro ⟨u, ⟨v, hv, hnor⟩, rfl⟩
    exact ⟨toHomeomorphSphere g v, ⟨v, hv, rfl⟩,
      (isOuterNormal_map_linearIsometryEquiv K g u v).mpr hnor⟩

/-- At any differentiability point $u \in S_E$ of `Convex.radialExt (K : Set E)` for a convex body
$K$ with $0 \in \mathrm{int}(K)$, the outer unit normal at $\rho_K(u) u$ is unique. -/
theorem eq_of_isOuterNormal_radialBoundaryMap_of_differentiableAt (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {u : sphere (0 : E) 1}
    (hd : DifferentiableAt ℝ (radialExt (K : Set E)) u.val) {v₁ v₂ : sphere (0 : E) 1}
    (hv₁ : K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v₁.val)
    (hv₂ : K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v₂.val) : v₁ = v₂ := by
  have hsupp : ∀ v : sphere (0 : E) 1, K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val →
      ⟪u.val, v.val⟫ = radialCosAngle (K : Set E) u := fun v hv ↦
    (radialCosAngle_eq_inner_of_support K.isCompact h0 hd (norm_sphere_one v) fun y hy ↦ by
      rw [inner_sub_left, sub_nonpos, real_inner_comm v.val y, real_inner_comm v.val _]
      exact hv.inner_le hy).symm
  have hinner_eq : ⟪u.val, v₁.val⟫ = ⟪u.val, v₂.val⟫ := (hsupp v₁ hv₁).trans (hsupp v₂ hv₂).symm
  let w : E := v₁.val - v₂.val
  let γ : ℝ → E := fun t ↦ u.val + t • w
  let ψ : ℝ → E := fun t ↦ ‖γ t‖⁻¹ • γ t
  have hγ0 : γ 0 = u.val := by simp [γ]
  have hγ_norm0 : ‖γ 0‖ = 1 := hγ0 ▸ norm_sphere_one u
  have hγ_deriv : HasDerivAt γ w 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u.val
  have hnorm_deriv : HasDerivAt (fun t ↦ ‖γ t‖) 0 0 := by
    have hwu : ⟪u.val, w⟫ = 0 := by simp [w, inner_sub_right, hinner_eq]
    have hsq : HasDerivAt (fun t ↦ ‖γ t‖ ^ 2) 0 0 := by
      simpa only [real_inner_self_eq_norm_sq, hγ0, hwu, real_inner_comm u.val w, add_zero] using
        hγ_deriv.inner ℝ hγ_deriv
    simpa only [zero_div] using (hsq.sqrt (by rw [hγ_norm0]; norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (Real.sqrt_sq (norm_nonneg (γ t))).symm)
  have hψ_deriv : HasDerivAt ψ w 0 := by
    have hinv : HasDerivAt (fun t ↦ ‖γ t‖⁻¹) 0 0 := by
      simpa only [neg_zero, zero_div] using
        (show HasDerivAt (fun t ↦ ‖γ t‖⁻¹) (-0 / ‖γ 0‖ ^ 2) 0 from
          hnorm_deriv.inv (by rw [hγ_norm0]; norm_num))
    simpa only [hγ_norm0, inv_one, one_smul, zero_smul, add_zero] using
      (show HasDerivAt ψ (‖γ 0‖⁻¹ • w + (0 : ℝ) • γ 0) 0 from hinv.smul hγ_deriv)
  set g : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (radialExt (K : Set E)) u.val)
  have hρ_deriv : HasDerivAt (fun t ↦ radialExt (K : Set E) (γ t)) ⟪g, w⟫ 0 := by
    have hd' : HasFDerivAt (radialExt (K : Set E)) (fderiv ℝ (radialExt (K : Set E)) u.val) (γ 0) :=
      hγ0 ▸ hd.hasFDerivAt
    simpa only [Function.comp_def, InnerProductSpace.toDual_symm_apply, g] using
      hd'.comp_hasDerivAt 0 hγ_deriv
  set ρ : ℝ := radialFun (K : Set E) u.val
  have hsmul : HasDerivAt (fun t ↦ radialExt (K : Set E) (γ t) • ψ t) (⟪g, w⟫ • u.val +
      ρ • w) 0 := by
    have hψ0 : ψ (0 : ℝ) = u.val := by simp [ψ, hγ0]
    have hρ0 : radialExt (K : Set E) (γ 0) = ρ :=
      hγ0 ▸ radialExt_of_mem_sphere _ (norm_sphere_one u)
    exact (hρ_deriv.smul hψ_deriv).congr_deriv (by rw [hψ0, hρ0, add_comm])
  have hderiv_zero : ∀ v : sphere (0 : E) 1,
      K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val →
        ⟪g, w⟫ * ⟪u.val, v.val⟫ + ρ * ⟪w, v.val⟫ = 0 := fun v hv ↦ by
    let φ : ℝ → ℝ := fun t ↦ ⟪radialExt (K : Set E) (γ t) • ψ t, v.val⟫
    have hφ_deriv : HasDerivAt φ (⟪g, w⟫ * ⟪u.val, v.val⟫ + ρ * ⟪w, v.val⟫) 0 := by
      convert (innerSL ℝ v.val).hasFDerivAt.comp_hasDerivAt 0 hsmul using 1 <;>
        [ext t; simp [inner_add_right, inner_smul_right, real_inner_comm]]
      simp [φ, real_inner_comm]
    have hmax : IsLocalMax φ 0 := by
      filter_upwards [hγ_deriv.continuousAt.eventually
        (isOpen_ne.mem_nhds (hγ0 ▸ ne_zero_of_sphere u))] with t ht
      have hmem : radialExt (K : Set E) (γ t) • ψ t ∈ (K : Set E) := by
        rw [radialExt_def]
        exact radialFun_smul_mem K.isCompact (interior_subset h0)
          (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr ht)) ht)
      have hφ0 : φ 0 = ⟪v.val, radialBoundaryMap (K : Set E) u⟫ := by
        simp [φ, ψ, hγ0, radialBoundaryMap_def, real_inner_comm]
      change ⟪radialExt (K : Set E) (γ t) • ψ t, v.val⟫ ≤ φ 0
      rw [hφ0, real_inner_comm v.val (radialExt (K : Set E) (γ t) • ψ t)]; exact hv.inner_le hmem
    exact hmax.hasDerivAt_eq_zero hφ_deriv
  have heq1 := hderiv_zero v₁ hv₁; have heq2 := hderiv_zero v₂ hv₂
  have hρ_pos : 0 < ρ := radialFun_pos_of_zero_mem_interior K.isCompact h0 (ne_zero_of_sphere u)
  have hnorm_sq : ‖v₁.val - v₂.val‖ ^ 2 = 0 := by
    rw [sq, ← real_inner_self_eq_norm_mul_norm]
    have hsub : ρ * ⟪w, w⟫ = 0 := by
      change ρ * ⟪w, v₁.val - v₂.val⟫ = 0
      have hgw : ⟪g, w⟫ * ⟪u.val, v₁.val⟫ = ⟪g, w⟫ * ⟪u.val, v₂.val⟫ := by rw [hinner_eq]
      rw [inner_sub_right, mul_sub]; linarith
    exact (mul_eq_zero.mp hsub).resolve_left hρ_pos.ne'
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)))

/-- Almost-everywhere differentiability of `Convex.radialExt (K : Set E)` on the unit sphere of an
arbitrary finite-dimensional real inner product space $E$ when $0 \in \mathrm{int}(K)$. -/
theorem ae_differentiableAt_radialExt_of_finiteDimensional [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∀ᵐ u : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      DifferentiableAt ℝ (radialExt (K : Set E)) u.val := by
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  let K' := e.symm '' (K : Set E)
  have h0' : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈ interior K' :=
    zero_mem_interior_homeomorph_image e.symm.toHomeomorph (map_zero e.symm) h0
  have hae_euc := ae_differentiableAt_radialExt (K.isCompact.image e.symm.continuous)
    (K.convex.linear_image e.symm.toLinearMap) h0'
  have hμ'_haar : ((volume : Measure E).map e.symm).IsAddHaarMeasure :=
    (e.symm.toLinearEquiv : E ≃+ EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).isAddHaarMeasure_map
      volume e.symm.continuous e.continuous
  have hhaar_eq := Measure.isAddLeftInvariant_eq_smul ((volume : Measure E).map e.symm) volume
  have hsmul_toSphere : ((volume : Measure E).map e.symm).toSphere =
      Measure.addHaarScalarFactor ((volume : Measure E).map e.symm) volume •
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere := by
    ext s hs
    rw [Measure.toSphere_apply' ((volume : Measure E).map e.symm) hs,
      smul_apply, Measure.toSphere_apply' volume hs]
    conv_lhs => rw [hhaar_eq]
    rw [smul_apply, mul_smul_comm]
  have hae_μ' : ∀ᵐ w ∂((volume : Measure E).map e.symm).toSphere,
      DifferentiableAt ℝ (radialExt K') w.val := by
    rw [hsmul_toSphere, ae_iff, smul_apply, ae_iff.mp hae_euc, smul_zero]
  rw [← e.symm.map_toSphere (volume : Measure E)] at hae_μ'
  filter_upwards [ae_of_ae_map (e.symm.continuous.measurable.subtype_map _).aemeasurable hae_μ']
    with u hu
  have hfun : radialExt (K : Set E) = radialExt K' ∘ e.symm := funext fun x ↦ by
    rw [Function.comp_apply, radialExt_def, radialExt_def, radialFun_def, radialFun_def]
    congr 1; ext t
    have hsm : t • (‖e.symm x‖⁻¹ • e.symm x) = e.symm (t • (‖x‖⁻¹ • x)) := by
      rw [map_smul, map_smul, e.symm.norm_map]
    simp only [mem_ofPred_eq, K', hsm, e.symm.injective.mem_set_image]
  rw [hfun]; exact hu.comp u.val e.symm.toLinearEquiv.toContinuousLinearEquiv.differentiableAt

/-- Almost-everywhere uniqueness of the outer unit normal at $\rho_K(u) u$ for any convex body
$K$ with $0 \in \mathrm{int}(K)$ in a finite-dimensional real inner product space $E$. -/
theorem ae_existsUnique_isOuterNormal_radialBoundaryMap [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∀ᵐ u : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      ∃! v : sphere (0 : E) 1, K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val := by
  filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
  obtain ⟨v, hv⟩ := K.exists_isOuterNormal ⟨0, h0⟩
    (range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u)
  exact ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv.norm_eq_one⟩, hv, fun _ hw ↦
    eq_of_isOuterNormal_radialBoundaryMap_of_differentiableAt K h0 hu hw hv⟩

end ReverseGauss

/-! ### Section 2: The radial Gauss map and a.e.-measurability -/

section RadialGaussMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The radial Gauss map $\alpha_K : S_E \to S_E$, selecting an outer unit normal at
$\rho_K(u) u$ when $0 \in \mathrm{int}(K)$ and returning $u$ otherwise. -/
def radialGaussMap (K : ConvexBody E) (u : sphere (0 : E) 1) : sphere (0 : E) 1 := by
  classical
  exact if h0 : (0 : E) ∈ interior (K : Set E) then
    let hex := K.exists_isOuterNormal ⟨0, h0⟩
      (range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u)
    ⟨hex.choose, mem_sphere_zero_iff_norm.mpr hex.choose_spec.norm_eq_one⟩
  else u

/-- Definitional unfolding of `Convex.radialGaussMap`. -/
theorem radialGaussMap_def (K : ConvexBody E) (u : sphere (0 : E) 1) :
    radialGaussMap K u =
      by
        classical
        exact if h0 : (0 : E) ∈ interior (K : Set E) then
          let hex := K.exists_isOuterNormal ⟨0, h0⟩
            (range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u)
          ⟨hex.choose, mem_sphere_zero_iff_norm.mpr hex.choose_spec.norm_eq_one⟩
        else u := rfl

/-- When $0 \in \mathrm{int}(K)$, $\alpha_K(u)$ is an outer unit normal of $K$ at
$\rho_K(u) u$ for every $u \in S_E$. -/
theorem isOuterNormal_radialGaussMap (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (u : sphere (0 : E) 1) :
    K.IsOuterNormal (radialBoundaryMap (K : Set E) u) (radialGaussMap K u).val := by
  classical
  rw [radialGaussMap_def]; split_ifs
  exact (K.exists_isOuterNormal ⟨0, h0⟩
    (range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u)).choose_spec

/-- At any differentiability point $u \in S_E$ of `radialExt (K : Set E)`, any outer unit normal
$v$ at $\rho_K(u) u$ agrees with $\alpha_K(u)$. -/
theorem radialGaussMap_eq_of_isOuterNormal (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {u v : sphere (0 : E) 1} (hd : DifferentiableAt ℝ (radialExt (K : Set E)) u.val)
    (hv : K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val) :
    radialGaussMap K u = v :=
  eq_of_isOuterNormal_radialBoundaryMap_of_differentiableAt K h0 hd
    (isOuterNormal_radialGaussMap K h0 u) hv

/-- For any $\eta \subseteq S_E$, $\boldsymbol{\alpha}_K^*(\eta)$ agrees $\sigma$-a.e. with
$\alpha_K^{-1}(\eta)$. -/
theorem reverseRadialGaussImage_ae_eq_preimage_radialGaussMap [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (η : Set (sphere (0 : E) 1)) :
    (reverseRadialGaussImage K η : Set (sphere (0 : E) 1))
      =ᵐ[(volume : Measure E).toSphere] radialGaussMap K ⁻¹' η := by
  filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
  refine ⟨fun ⟨v, hv, hnor⟩ ↦ ?_, fun hmem ↦
    ⟨radialGaussMap K u, hmem, isOuterNormal_radialGaussMap K h0 u⟩⟩
  change radialGaussMap K u ∈ η; rwa [radialGaussMap_eq_of_isOuterNormal K h0 hu hnor]

/-- The radial Gauss map $\alpha_K : S_E \to S_E$ is $\sigma$-a.e.-measurable whenever
$0 \in \mathrm{int}(K)$. -/
theorem aemeasurable_radialGaussMap [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    AEMeasurable (radialGaussMap K) (volume : Measure E).toSphere := by
  refine NullMeasurable.aemeasurable fun s hs ↦ ?_
  let m : MeasurableSpace (sphere (0 : E) 1) :=
    { MeasurableSet' := fun t ↦
        NullMeasurableSet (radialGaussMap K ⁻¹' t) (volume : Measure E).toSphere
      measurableSet_empty := by simp
      measurableSet_compl := fun t ht ↦ ht.compl
      measurableSet_iUnion := fun f hf ↦ by
        simpa [preimage_iUnion] using NullMeasurableSet.iUnion hf }
  have hBorel : @BorelSpace (sphere (0 : E) 1) _ Subtype.instMeasurableSpace := Subtype.borelSpace _
  have hb : (Subtype.instMeasurableSpace : MeasurableSpace (sphere (0 : E) 1)) =
      MeasurableSpace.generateFrom {F : Set (sphere (0 : E) 1) | IsClosed F} := by
    rw [hBorel.measurable_eq, borel_eq_generateFrom_isClosed]
  have hle : (Subtype.instMeasurableSpace : MeasurableSpace (sphere (0 : E) 1)) ≤ m := by
    rw [hb]
    refine MeasurableSpace.generateFrom_le fun F hF ↦ ?_
    have hF_meas : @MeasurableSet (sphere (0 : E) 1) Subtype.instMeasurableSpace
        (reverseRadialGaussImage K F) := by
      rw [hb]
      exact MeasurableSpace.measurableSet_generateFrom (isClosed_reverseRadialGaussImage K h0 hF)
    exact hF_meas.nullMeasurableSet.congr
      (reverseRadialGaussImage_ae_eq_preimage_radialGaussMap K h0 F)
  exact hle s hs

end RadialGaussMap

/-! ### Section 3: Dual curvature measures and $L_p$ dual curvature measures -/

section Measures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The $q$-th dual curvature measure $\widetilde{C}_q(K, Q; \cdot)$ on $S_E$, defined for
$0 \in \mathrm{int}(K)$ as the pushforward by a measurable version of $\alpha_K$ of
$\frac{1}{\dim E} \rho_K(u)^q \rho_Q(u)^{\dim E - q}\,d\sigma(u)$ (and $0$ otherwise). -/
def dualCurvatureMeasure (q : ℝ) (K : ConvexBody E) (Q : Set E) : Measure (sphere (0 : E) 1) := by
  classical
  exact if h0 : (0 : E) ∈ interior (K : Set E) then
    Measure.map ((aemeasurable_radialGaussMap K h0).mk (radialGaussMap K))
      ((volume : Measure E).toSphere.withDensity fun u ↦ ENNReal.ofReal
        ((Module.finrank ℝ E : ℝ)⁻¹ *
          (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))))
  else 0

/-- Definitional unfolding of `Convex.dualCurvatureMeasure` when $0 \in \mathrm{int}(K)$. -/
theorem dualCurvatureMeasure_def (q : ℝ) (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (Q : Set E) :
    dualCurvatureMeasure q K Q =
      Measure.map ((aemeasurable_radialGaussMap K h0).mk (radialGaussMap K))
        ((volume : Measure E).toSphere.withDensity fun u ↦ ENNReal.ofReal
          ((Module.finrank ℝ E : ℝ)⁻¹ *
            (radialFun (K : Set E) u.val ^ q *
              radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)))) := by
  classical simp [dualCurvatureMeasure, h0]

/-- When $0 \notin \mathrm{int}(K)$, `Convex.dualCurvatureMeasure q K Q` vanishes identically. -/
@[simp, grind =]
theorem dualCurvatureMeasure_of_notMem (q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∉ interior (K : Set E)) (Q : Set E) :
    dualCurvatureMeasure q K Q = 0 := by
  classical simp [dualCurvatureMeasure, h0]

/-- The $L_p$ dual curvature measure $\widetilde{C}_{p,q}(K, Q; \cdot)$ on $S_E$:
$d\widetilde{C}_{p,q}(K, Q; \cdot) = h_K^{-p}\,d\widetilde{C}_q(K, Q; \cdot)$. -/
def lpDualCurvatureMeasure (p q : ℝ) (K : ConvexBody E) (Q : Set E) :
    Measure (sphere (0 : E) 1) :=
  (dualCurvatureMeasure q K Q).withDensity fun v ↦ ENNReal.ofReal (K.innerSupportFun v.val ^ (-p))

/-- Definitional unfolding of `Convex.lpDualCurvatureMeasure`. -/
theorem lpDualCurvatureMeasure_def (p q : ℝ) (K : ConvexBody E) (Q : Set E) :
    lpDualCurvatureMeasure p q K Q =
      (dualCurvatureMeasure q K Q).withDensity
        fun v ↦ ENNReal.ofReal (K.innerSupportFun v.val ^ (-p)) := rfl

private lemma isFiniteMeasure_withDensity_dualCurvature (q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {Q : Set E} (hQ : IsStarBody Q) :
    IsFiniteMeasure ((volume : Measure E).toSphere.withDensity fun u ↦ ENNReal.ofReal
      ((Module.finrank ℝ E : ℝ)⁻¹ *
        (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)))) :=
  isFiniteMeasure_withDensity_ofReal ((integrable_radialFun_rpow_mul
    (isStarBody_of_isCompact_convex K.isCompact K.convex h0) hQ q).const_mul _).2

/-- Finiteness of `Convex.dualCurvatureMeasure` for any star body $Q$. -/
theorem isFiniteMeasure_dualCurvatureMeasure (q : ℝ) (K : ConvexBody E) {Q : Set E}
    (hQ : IsStarBody Q) : IsFiniteMeasure (dualCurvatureMeasure q K Q) := by
  classical
  by_cases h0 : (0 : E) ∈ interior (K : Set E)
  · rw [dualCurvatureMeasure_def q K h0 Q]
    have := isFiniteMeasure_withDensity_dualCurvature q K h0 hQ
    exact Measure.isFiniteMeasure_map _ _
  · have hzero : dualCurvatureMeasure q K Q = 0 := by simp [dualCurvatureMeasure, h0]
    rw [hzero]; infer_instance

/-- Finiteness of `Convex.lpDualCurvatureMeasure` for any star body $Q$. -/
theorem isFiniteMeasure_lpDualCurvatureMeasure (p q : ℝ) (K : ConvexBody E) {Q : Set E}
    (hQ : IsStarBody Q) : IsFiniteMeasure (lpDualCurvatureMeasure p q K Q) := by
  classical
  by_cases h0 : (0 : E) ∈ interior (K : Set E)
  · have := isFiniteMeasure_dualCurvatureMeasure q K hQ
    exact isFiniteMeasure_withDensity_ofReal
      ((continuous_innerSupportFun_sphere_rpow K h0 (-p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).2
  · have hzero : dualCurvatureMeasure q K Q = 0 := by simp [dualCurvatureMeasure, h0]
    rw [lpDualCurvatureMeasure_def, hzero, withDensity_zero_left]; infer_instance

/-- Evaluation of `Convex.dualCurvatureMeasure` on a measurable set $\eta \subseteq S_E$ as the
$\sigma$-lintegral over $\boldsymbol{\alpha}_K^*(\eta)$. -/
theorem dualCurvatureMeasure_apply (q : ℝ) (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (Q : Set E) {η : Set (sphere (0 : E) 1)} (hη : MeasurableSet η) :
    dualCurvatureMeasure q K Q η =
      ∫⁻ u in reverseRadialGaussImage K η, ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
        (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)))
        ∂(volume : Measure E).toSphere := by
  have hm := aemeasurable_radialGaussMap K h0
  have hae : (reverseRadialGaussImage K η : Set (sphere (0 : E) 1))
      =ᵐ[(volume : Measure E).toSphere] hm.mk (radialGaussMap K) ⁻¹' η :=
    (reverseRadialGaussImage_ae_eq_preimage_radialGaussMap K h0 η).trans
      (hm.ae_eq_mk.mono fun u hu ↦ by simp [hu])
  rw [dualCurvatureMeasure_def q K h0 Q, Measure.map_apply hm.measurable_mk hη,
    ← measure_congr (hae.filter_mono (withDensity_absolutelyContinuous _ _).ae_le),
    withDensity_apply']

/-- Real-valued evaluation of `Convex.dualCurvatureMeasure` on a measurable set $\eta \subseteq S_E$
as the spherical integral over $\boldsymbol{\alpha}_K^*(\eta)$. -/
theorem dualCurvatureMeasure_real_apply (q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {Q : Set E} (hQ : IsStarBody Q)
    {η : Set (sphere (0 : E) 1)} (hη : MeasurableSet η) :
    (dualCurvatureMeasure q K Q).real η = (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u in reverseRadialGaussImage K η,
        radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)
          ∂(volume : Measure E).toSphere := by
  have hK : IsStarBody (K : Set E) := isStarBody_of_isCompact_convex K.isCompact K.convex h0
  let f : sphere (0 : E) 1 → ℝ := fun u ↦ (Module.finrank ℝ E : ℝ)⁻¹ *
    (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (mul_nonneg (rpow_nonneg (radialFun_nonneg _ _) _) (rpow_nonneg (radialFun_nonneg _ _) _))
  rw [Measure.real, dualCurvatureMeasure_apply q K h0 Q hη]
  change (∫⁻ u in reverseRadialGaussImage K η, ENNReal.ofReal (f u)
    ∂(volume : Measure E).toSphere).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal
      (((integrable_radialFun_rpow_mul hK hQ q).const_mul _).integrableOn)
      (Filter.Eventually.of_forall hf_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hf_nonneg)]
  exact integral_const_mul _ _

/-- Integration against `Convex.dualCurvatureMeasure`:
$\int_{S_E} g(v)\,d\widetilde{C}_q(K, Q; v) = \frac{1}{\dim E}\int_{S_E}
g(\alpha_K(u)) \rho_K(u)^q \rho_Q(u)^{\dim E - q}\,d\sigma(u)$. -/
theorem integral_dualCurvatureMeasure (q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {Q : Set E} (hQ : IsStarBody Q)
    {g : sphere (0 : E) 1 → ℝ} (hg : AEStronglyMeasurable g (dualCurvatureMeasure q K Q)) :
    ∫ v, g v ∂(dualCurvatureMeasure q K Q) = (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u : sphere (0 : E) 1, g (radialGaussMap K u) *
        (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))
          ∂(volume : Measure E).toSphere := by
  have hm := aemeasurable_radialGaussMap K h0
  have hK : IsStarBody (K : Set E) := isStarBody_of_isCompact_convex K.isCompact K.convex h0
  let w : sphere (0 : E) 1 → ℝ := fun u ↦ (Module.finrank ℝ E : ℝ)⁻¹ *
    (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))
  have hw_meas : Measurable fun u ↦ ENNReal.ofReal (w u) :=
    ((continuous_const.mul ((continuous_radialFun_rpow hK q).mul
      (continuous_radialFun_rpow hQ _))).measurable).ennreal_ofReal
  have hg' : AEStronglyMeasurable g (Measure.map (hm.mk (radialGaussMap K))
      ((volume : Measure E).toSphere.withDensity fun u ↦ ENNReal.ofReal (w u))) := by
    rwa [← dualCurvatureMeasure_def q K h0 Q]
  rw [dualCurvatureMeasure_def q K h0 Q, integral_map hm.measurable_mk.aemeasurable hg',
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae : (fun u ↦ (ENNReal.ofReal (w u)).toReal • g (hm.mk (radialGaussMap K) u))
      =ᵐ[(volume : Measure E).toSphere]
      fun u ↦ (Module.finrank ℝ E : ℝ)⁻¹ * (g (radialGaussMap K u) *
        (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) -
            q))) := by
    filter_upwards [hm.ae_eq_mk] with u hu
    have hw_nonneg : 0 ≤ w u := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (rpow_nonneg (radialFun_nonneg _ _) _) (rpow_nonneg (radialFun_nonneg _ _) _))
    rw [← hu, ENNReal.toReal_ofReal hw_nonneg, smul_eq_mul]
    change w u * g (radialGaussMap K u) = _; dsimp only [w]; ring
  rw [integral_congr_ae hae, integral_const_mul]

/-- Integration against `Convex.lpDualCurvatureMeasure`:
$\int_{S_E} g(v)\,d\widetilde{C}_{p,q}(K, Q; v) = \frac{1}{\dim E}\int_{S_E}
g(\alpha_K(u)) h_K(\alpha_K(u))^{-p} \rho_K(u)^q \rho_Q(u)^{\dim E - q}\,d\sigma(u)$. -/
theorem integral_lpDualCurvatureMeasure (p q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {Q : Set E} (hQ : IsStarBody Q)
    {g : sphere (0 : E) 1 → ℝ} (hg : AEStronglyMeasurable g (lpDualCurvatureMeasure p q K Q)) :
    ∫ v, g v ∂(lpDualCurvatureMeasure p q K Q) = (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u : sphere (0 : E) 1,
        g (radialGaussMap K u) * K.innerSupportFun (radialGaussMap K u).val ^ (-p) *
          (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))
            ∂(volume : Measure E).toSphere := by
  let dens : sphere (0 : E) 1 → ℝ≥0 := fun v ↦ ⟨K.innerSupportFun v.val ^ (-p),
    rpow_nonneg (innerSupportFun_pos_of_zero_mem_interior K h0 v).le _⟩
  have hdens_coe : (fun v ↦ ENNReal.ofReal (K.innerSupportFun v.val ^ (-p))) =
      fun v ↦ (dens v : ℝ≥0∞) := funext fun v ↦
    ENNReal.ofReal_eq_coe_nnreal
      (rpow_nonneg (innerSupportFun_pos_of_zero_mem_interior K h0 v).le _)
  have hg_prod : AEStronglyMeasurable (fun v ↦ K.innerSupportFun v.val ^ (-p) * g v)
      (dualCurvatureMeasure q K Q) := by
    rw [lpDualCurvatureMeasure_def, hdens_coe] at hg
    exact (aestronglyMeasurable_withDensity_iff
      ((continuous_innerSupportFun_sphere_rpow K h0 (-p)).nonnegMk _).measurable).mp hg
  rw [lpDualCurvatureMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_innerSupportFun_sphere_rpow K h0 (-p)).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hprod : (fun v ↦ (ENNReal.ofReal (K.innerSupportFun v.val ^ (-p))).toReal • g v) =
      fun v ↦ K.innerSupportFun v.val ^ (-p) * g v := funext fun v ↦ by
    rw [ENNReal.toReal_ofReal (rpow_nonneg (innerSupportFun_pos_of_zero_mem_interior K h0 v).le _),
      smul_eq_mul]
  rw [hprod, integral_dualCurvatureMeasure q K h0 hQ hg_prod]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); ring

/-- At $q = 0$, the total mass of `Convex.dualCurvatureMeasure 0 K Q` equals $\mathrm{vol}(Q)$. -/
theorem dualCurvatureMeasure_zero_univ [Nontrivial E] (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {Q : Set E} (hQ : IsStarBody Q) :
    (dualCurvatureMeasure 0 K Q).real univ = volume.real Q := by
  have huniv : reverseRadialGaussImage K univ = univ := by
    ext u; simp only [mem_reverseRadialGaussImage_iff, mem_univ, true_and, iff_true]
    obtain ⟨v, hv⟩ := K.exists_isOuterNormal ⟨0, h0⟩
      (range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u)
    exact ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv.norm_eq_one⟩, hv⟩
  rw [dualCurvatureMeasure_real_apply 0 K h0 hQ MeasurableSet.univ, huniv, Measure.restrict_univ,
    ← dualMixedVolume_def 0 (K : Set E) Q, dualMixedVolume_zero_eq_volumeReal (K : Set E) hQ]

/-- At $p = 0$, the $L_p$ dual curvature measure reduces to `Convex.dualCurvatureMeasure`. -/
@[simp, grind =]
theorem lpDualCurvatureMeasure_zero_left (q : ℝ) (K : ConvexBody E) (Q : Set E) :
    lpDualCurvatureMeasure 0 q K Q = dualCurvatureMeasure q K Q := by
  simp [lpDualCurvatureMeasure_def]

/-- Positive homogeneity in $K$: $\widetilde{C}_{p, q}(c K, Q; \cdot) =
c^{q - p} \widetilde{C}_{p, q}(K, Q; \cdot)$ for $c > 0$ and $0 \in \mathrm{int}(K)$. -/
theorem lpDualCurvatureMeasure_smul_left (p q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (Q : Set E) {c : ℝ} (hc : 0 < c) :
    lpDualCurvatureMeasure p q (c • K) Q =
      ENNReal.ofReal (c ^ (q - p)) • lpDualCurvatureMeasure p q K Q := by
  let hsmul : E ≃ₜ E := Homeomorph.smulOfNeZero c hc.ne'
  have hsmul_img (s : Set E) : c • s = hsmul '' s := by ext x; simp [hsmul, mem_smul_set]
  have hc0 : (0 : E) ∈ interior ((c • K : ConvexBody E) : Set E) := by
    rw [ConvexBody.coe_smul, hsmul_img]
    exact zero_mem_interior_homeomorph_image hsmul (smul_zero c) h0
  have hsmul_outer : ∀ u v : sphere (0 : E) 1,
      (c • K).IsOuterNormal (radialBoundaryMap (c • K : Set E) u) v.val ↔
        K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val := fun u v ↦ by
    have hrad : radialBoundaryMap (c • K : Set E) u = c • radialBoundaryMap (K : Set E) u := by
      rw [radialBoundaryMap_def, radialBoundaryMap_def]
      change radialFun ((c • K : ConvexBody E) : Set E) u.val • u.val = _
      rw [ConvexBody.coe_smul, radialFun_smul_set_pos (K : Set E) hc u.val, mul_smul]
    have hfr : frontier (c • (K : Set E)) = c • frontier (K : Set E) := by
      rw [hsmul_img, hsmul_img]; exact (hsmul.image_frontier (K : Set E)).symm
    rw [ConvexBody.isOuterNormal_iff, ConvexBody.isOuterNormal_iff, hrad, ConvexBody.coe_smul, hfr,
      smul_mem_smul_set_iff₀ hc.ne']
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have h' := h (c • y) (smul_mem_smul_set hy)
      rw [real_inner_smul_right, real_inner_smul_right] at h'; exact le_of_mul_le_mul_left h' hc
    · obtain ⟨z, hz, rfl⟩ := mem_smul_set.mp hy
      rw [real_inner_smul_right, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (h z hz) hc.le
  have hae_rgm : radialGaussMap (c • K) =ᵐ[(volume : Measure E).toSphere] radialGaussMap K := by
    filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
    exact (radialGaussMap_eq_of_isOuterNormal K h0 hu ((hsmul_outer u _).mp
      (isOuterNormal_radialGaussMap (c • K) hc0 u))).symm
  have hm_c := aemeasurable_radialGaussMap (c • K) hc0
  have hm := aemeasurable_radialGaussMap K h0
  have hd_eq : dualCurvatureMeasure q (c • K) Q =
      ENNReal.ofReal (c ^ q) • dualCurvatureMeasure q K Q := by
    rw [dualCurvatureMeasure_def q (c • K) hc0 Q, dualCurvatureMeasure_def q K h0 Q,
      Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_eq
        (hm_c.ae_eq_mk.symm.trans (hae_rgm.trans hm.ae_eq_mk))),
      ← Measure.map_smul _ hm.measurable_mk.aemeasurable]
    refine congr_arg (Measure.map (hm.mk (radialGaussMap K))) ?_
    rw [← withDensity_smul' (ENNReal.ofReal (c ^ q)) _ ENNReal.ofReal_ne_top]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, ConvexBody.coe_smul]
    rw [radialFun_smul_set_pos (K : Set E) hc u.val, mul_rpow hc.le (radialFun_nonneg _ _),
      ← ENNReal.ofReal_mul (rpow_nonneg hc.le q)]; congr 1; ring
  rw [lpDualCurvatureMeasure_def, lpDualCurvatureMeasure_def, hd_eq, withDensity_smul_measure]
  have hd_supp : ((dualCurvatureMeasure q K Q).withDensity fun v ↦
      ENNReal.ofReal ((c • K).innerSupportFun v.val ^ (-p))) =
      ENNReal.ofReal (c ^ (-p)) • (dualCurvatureMeasure q K Q).withDensity fun v ↦
        ENNReal.ofReal (K.innerSupportFun v.val ^ (-p)) := by
    rw [← withDensity_smul' (ENNReal.ofReal (c ^ (-p))) _ ENNReal.ofReal_ne_top]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have hsupp : (c • K).innerSupportFun v.val = c * K.innerSupportFun v.val := by
      rw [← supportFun_eq_innerSupportFun, ConvexBody.coe_smul,
        supportFun_smul_set_of_nonneg K.nonempty K.isCompact.isBounded hc.le v.val,
        supportFun_eq_innerSupportFun]
    simp only [Pi.smul_apply, smul_eq_mul, hsupp,
      mul_rpow hc.le (innerSupportFun_pos_of_zero_mem_interior K h0 v).le,
      ← ENNReal.ofReal_mul (rpow_nonneg hc.le (-p))]
  rw [hd_supp, smul_smul, ← ENNReal.ofReal_mul (rpow_nonneg hc.le q), ← rpow_add hc, sub_eq_add_neg]

/-- Orthogonal equivariance of `Convex.dualCurvatureMeasure`:
$\widetilde{C}_q(g K, g Q; \cdot) = g_* \widetilde{C}_q(K, Q; \cdot)$ for $g \in O(E)$. -/
theorem dualCurvatureMeasure_map_linearIsometryEquiv (q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (Q : Set E) (g : E ≃ₗᵢ[ℝ] E) :
    dualCurvatureMeasure q (K.map g.toContinuousLinearMap) (g '' Q) =
      (dualCurvatureMeasure q K Q).map (toHomeomorphSphere g) := by
  have hg0 := zero_mem_interior_map h0 g.toContinuousLinearEquiv
  have hmp : MeasurePreserving (toHomeomorphSphere g) (volume : Measure E).toSphere
      (volume : Measure E).toSphere :=
    ⟨measurable_toHomeomorphSphere g,
      (toSphere_addHaar_isGroupInvariantMeasure (volume : Measure E) ⊤).map_eq (Subgroup.mem_top g)⟩
  let wK : sphere (0 : E) 1 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
    (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)))
  let wgK : sphere (0 : E) 1 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
    (radialFun (K.map g.toContinuousLinearMap : Set E) u.val ^ q *
      radialFun (g '' Q) u.val ^ ((Module.finrank ℝ E : ℝ) - q)))
  have hwd : (volume : Measure E).toSphere.withDensity wgK =
      ((volume : Measure E).toSphere.withDensity wK).map (toHomeomorphSphere g) := by
    ext η hη
    rw [Measure.map_apply (measurable_toHomeomorphSphere g) hη,
      withDensity_apply _ hη, withDensity_apply _ (measurable_toHomeomorphSphere g hη),
      ← lintegral_indicator hη, ← lintegral_indicator (measurable_toHomeomorphSphere g hη),
      ← hmp.lintegral_comp_emb (toHomeomorphSphere g).measurableEmbedding (η.indicator wgK)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : toHomeomorphSphere g u ∈ η
    · rw [indicator_of_mem hu, indicator_of_mem (mem_preimage.mpr hu)]
      have hK_rad := radialFun_image_linearIsometryEquiv (K : Set E) g (g u.val)
      have hQ_rad := radialFun_image_linearIsometryEquiv Q g (g u.val)
      rw [g.symm_apply_apply] at hK_rad hQ_rad
      simp only [wgK, wK, ConvexBody.coe_map, toHomeomorphSphere_apply]
      change ENNReal.ofReal (_ * (radialFun (g '' (K : Set E)) (g u.val) ^ q * _)) = _
      rw [hK_rad, hQ_rad]
    · rw [indicator_of_notMem hu, indicator_of_notMem (fun h ↦ hu (mem_preimage.mp h))]
  have hae_rgm : (radialGaussMap (K.map g.toContinuousLinearMap) ∘ toHomeomorphSphere g)
      =ᵐ[(volume : Measure E).toSphere] toHomeomorphSphere g ∘ radialGaussMap K := by
    filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
    have hpull : K.IsOuterNormal (radialBoundaryMap (K : Set E) u)
        ((toHomeomorphSphere g).symm (radialGaussMap (K.map g.toContinuousLinearMap)
          (toHomeomorphSphere g u))).val :=
      (isOuterNormal_map_linearIsometryEquiv K g u _).mp <| by
        simpa using
          isOuterNormal_radialGaussMap (K.map g.toContinuousLinearMap) hg0 (toHomeomorphSphere g u)
    simpa using (congrArg (toHomeomorphSphere g)
      (radialGaussMap_eq_of_isOuterNormal K h0 hu hpull)).symm
  have hm_gK := aemeasurable_radialGaussMap (K.map g.toContinuousLinearMap) hg0
  have hm_K := aemeasurable_radialGaussMap K h0
  have hae_mk : (hm_gK.mk (radialGaussMap (K.map g.toContinuousLinearMap)) ∘ toHomeomorphSphere g)
      =ᵐ[(volume : Measure E).toSphere.withDensity wK]
      (toHomeomorphSphere g ∘ hm_K.mk (radialGaussMap K)) := by
    apply (withDensity_absolutelyContinuous _ _).ae_eq
    have hmk : ∀ᵐ w ∂(volume : Measure E).toSphere.map (toHomeomorphSphere g),
        hm_gK.mk (radialGaussMap (K.map g.toContinuousLinearMap)) w =
          radialGaussMap (K.map g.toContinuousLinearMap) w :=
      hmp.map_eq.symm ▸ hm_gK.ae_eq_mk.symm
    exact Filter.EventuallyEq.trans
      (ae_of_ae_map (measurable_toHomeomorphSphere g).aemeasurable hmk)
      (hae_rgm.trans (hm_K.ae_eq_mk.mono fun _ hu ↦ congrArg (toHomeomorphSphere g) hu))
  rw [dualCurvatureMeasure_def q (K.map g.toContinuousLinearMap) hg0 (g '' Q),
    dualCurvatureMeasure_def q K h0 Q]
  change Measure.map (hm_gK.mk _) ((volume : Measure E).toSphere.withDensity wgK) = _
  rw [hwd, Measure.map_map hm_gK.measurable_mk (measurable_toHomeomorphSphere g),
    Measure.map_congr hae_mk,
    ← Measure.map_map (measurable_toHomeomorphSphere g) hm_K.measurable_mk]

/-- Orthogonal equivariance of `Convex.lpDualCurvatureMeasure`:
$\widetilde{C}_{p, q}(g K, g Q; \cdot) = g_* \widetilde{C}_{p, q}(K, Q; \cdot)$ for $g \in O(E)$. -/
theorem lpDualCurvatureMeasure_map_linearIsometryEquiv (p q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (Q : Set E) (g : E ≃ₗᵢ[ℝ] E) :
    lpDualCurvatureMeasure p q (K.map g.toContinuousLinearMap) (g '' Q) =
      (lpDualCurvatureMeasure p q K Q).map (toHomeomorphSphere g) := by
  have hg_meas : Measurable (toHomeomorphSphere g) := measurable_toHomeomorphSphere g
  have hsupp : ∀ v : sphere (0 : E) 1,
      (K.map g.toContinuousLinearMap).innerSupportFun (toHomeomorphSphere g v).val =
        K.innerSupportFun v.val := fun v ↦ by
    rw [← supportFun_eq_innerSupportFun, ← supportFun_eq_innerSupportFun, ConvexBody.coe_map,
      supportFun_def, supportFun_def, toHomeomorphSphere_apply]
    congr 1; ext r; simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by simpa [g.inner_map_map] using hr⟩,
      fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by simpa [g.inner_map_map] using hr⟩⟩
  ext η hη
  rw [lpDualCurvatureMeasure_def, lpDualCurvatureMeasure_def,
    dualCurvatureMeasure_map_linearIsometryEquiv q K h0 Q g, Measure.map_apply hg_meas hη,
    withDensity_apply _ hη, withDensity_apply _ (hg_meas hη), ← lintegral_indicator hη,
    ← lintegral_indicator (hg_meas hη), lintegral_map ((continuous_innerSupportFun_sphere_rpow
      (K.map g.toContinuousLinearMap) (zero_mem_interior_map h0 g.toContinuousLinearEquiv)
      (-p)).measurable.ennreal_ofReal.indicator hη) hg_meas]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : toHomeomorphSphere g v ∈ η
  · rw [indicator_of_mem hv, indicator_of_mem (mem_preimage.mpr hv), hsupp]
  · rw [indicator_of_notMem hv, indicator_of_notMem (fun h ↦ hv (mem_preimage.mp h))]

/-- The $L_p$ surface area measure
$S_p(K, \cdot) = (\dim E)\,\widetilde{C}_{p, \dim E}(K, B, \cdot)$ on $S_E$,
where $B = \overline{B}(0, 1)$. -/
def lpSurfaceAreaMeasure (p : ℝ) (K : ConvexBody E) : Measure (sphere (0 : E) 1) :=
  (Module.finrank ℝ E : ℝ≥0∞) •
    lpDualCurvatureMeasure p (Module.finrank ℝ E : ℝ) K (closedBall (0 : E) 1)

/-- Definitional unfolding of `Convex.lpSurfaceAreaMeasure`. -/
theorem lpSurfaceAreaMeasure_def (p : ℝ) (K : ConvexBody E) :
    lpSurfaceAreaMeasure p K =
      (Module.finrank ℝ E : ℝ≥0∞) •
        lpDualCurvatureMeasure p (Module.finrank ℝ E : ℝ) K (closedBall (0 : E) 1) := rfl

/-- Finiteness of `Convex.lpSurfaceAreaMeasure`. -/
theorem isFiniteMeasure_lpSurfaceAreaMeasure (p : ℝ) (K : ConvexBody E) :
    IsFiniteMeasure (lpSurfaceAreaMeasure p K) := by
  have := isFiniteMeasure_lpDualCurvatureMeasure p (Module.finrank ℝ E : ℝ) K
    (isStarBody_closedBall (E := E) zero_lt_one)
  rw [lpSurfaceAreaMeasure_def]
  exact ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩

/-- The $L_p$ integral curvature measure
$J_p(K, \cdot) = (\dim E)\,\widetilde{C}_{p, 0}(K^\circ, B, \cdot)$ on $S_E$ for a convex body
$K$ with $0 \in \mathrm{int}(K)$, where $B = \overline{B}(0, 1)$. -/
def lpIntegralCurvatureMeasure (p : ℝ) (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    Measure (sphere (0 : E) 1) :=
  (Module.finrank ℝ E : ℝ≥0∞) •
    lpDualCurvatureMeasure p 0 (K.polarBody h0) (closedBall (0 : E) 1)

/-- Definitional unfolding of `Convex.lpIntegralCurvatureMeasure`. -/
theorem lpIntegralCurvatureMeasure_def (p : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    lpIntegralCurvatureMeasure p K h0 =
      (Module.finrank ℝ E : ℝ≥0∞) •
        lpDualCurvatureMeasure p 0 (K.polarBody h0) (closedBall (0 : E) 1) := rfl

/-- Finiteness of `Convex.lpIntegralCurvatureMeasure`. -/
theorem isFiniteMeasure_lpIntegralCurvatureMeasure (p : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    IsFiniteMeasure (lpIntegralCurvatureMeasure p K h0) := by
  have := isFiniteMeasure_lpDualCurvatureMeasure p 0 (K.polarBody h0)
    (isStarBody_closedBall (E := E) zero_lt_one)
  rw [lpIntegralCurvatureMeasure_def]
  exact ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩

/-- The $q$-th dual quermass measure $\widetilde{C}_q(K, \cdot) = \widetilde{C}_{0, q}(K, B, \cdot)$
on $S_E$, where $B = \overline{B}(0, 1)$. -/
def dualQuermassMeasure (q : ℝ) (K : ConvexBody E) : Measure (sphere (0 : E) 1) :=
  lpDualCurvatureMeasure 0 q K (closedBall (0 : E) 1)

/-- Definitional unfolding of `Convex.dualQuermassMeasure`. -/
theorem dualQuermassMeasure_def (q : ℝ) (K : ConvexBody E) :
    dualQuermassMeasure q K = lpDualCurvatureMeasure 0 q K (closedBall (0 : E) 1) := rfl

/-- Finiteness of `Convex.dualQuermassMeasure`. -/
theorem isFiniteMeasure_dualQuermassMeasure (q : ℝ) (K : ConvexBody E) :
    IsFiniteMeasure (dualQuermassMeasure q K) :=
  isFiniteMeasure_lpDualCurvatureMeasure 0 q K (isStarBody_closedBall (E := E) zero_lt_one)

end Measures

/-! ### Section 4: The $\mathrm{SL}(E)$ transformation formula -/

section SLTransformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For $\varphi \in \mathrm{GL}(E)$ and $v \in S_E$, the normalized adjoint vector
$\|\varphi^{-*} v\|^{-1} \varphi^{-*} v$ lies on the unit sphere $S_E$. -/
theorem norm_adjoint_linearEquiv_inv_smul (φ : E ≃ₗ[ℝ] E) (v : sphere (0 : E) 1) :
    ‖‖LinearMap.adjoint φ.symm.toLinearMap v.val‖⁻¹ •
      LinearMap.adjoint φ.symm.toLinearMap v.val‖ = 1 := by
  have hne : LinearMap.adjoint φ.symm.toLinearMap v.val ≠ 0 := fun h0 ↦ by
    have h1 : ⟪v.val, v.val⟫ = 0 := calc
      ⟪v.val, v.val⟫ = ⟪φ.symm (φ v.val), v.val⟫ := by rw [φ.symm_apply_apply]
      _ = ⟪φ v.val, LinearMap.adjoint φ.symm.toLinearMap v.val⟫ :=
          (LinearMap.adjoint_inner_right φ.symm.toLinearMap (φ v.val) v.val).symm
      _ = 0 := by rw [h0, inner_zero_right]
    rw [real_inner_self_eq_norm_sq, norm_sphere_one v] at h1; norm_num at h1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

section MeasureTrans

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private noncomputable def sphereProject (u₀ : sphere (0 : E) 1) (y : E) :
    sphere (0 : E) 1 := by
  classical
  exact if hy : y = 0 then u₀ else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩

omit [FiniteDimensional ℝ E] in
private lemma sphereProject_smul (u₀ : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : E) 1) : sphereProject u₀ (r • u.val) = u := by
  classical
  have hru : r • u.val ≠ 0 := smul_ne_zero hr.ne' (ne_zero_of_sphere u)
  apply Subtype.ext; simp only [sphereProject, hru, ↓reduceDIte]
  rw [norm_smul, Real.norm_of_nonneg hr.le, norm_sphere_one u, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

variable [MeasureSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma measurable_sphereProject (u₀ : sphere (0 : E) 1) :
    Measurable (sphereProject u₀) := by
  classical
  let f : ({(0 : E)}ᶜ : Set E) → sphere (0 : E) 1 := fun y ↦ ⟨‖y.val‖⁻¹ • y.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.property)]⟩
  have hf_cont : Continuous f :=
    ((continuous_subtypeVal.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr y.property).smul
      continuous_subtypeVal).subtype_mk _
  intro s hs
  have hpre : sphereProject u₀ ⁻¹' s =
      (if u₀ ∈ s then ({(0 : E)} : Set E) else ∅) ∪ ((↑) '' (f ⁻¹' s)) := by
    ext y; by_cases hy : y = 0
    · subst hy; simp [sphereProject]
    · simp only [mem_preimage, sphereProject, hy, ↓reduceDIte, mem_union, mem_image, Subtype.exists]
      refine ⟨fun h ↦ Or.inr ⟨y, hy, h, rfl⟩, ?_⟩
      rintro (h0 | ⟨z, hz, hmem, rfl⟩)
      · split_ifs at h0 <;> simp_all
      · exact hmem
  rw [hpre]
  exact MeasurableSet.union (by split_ifs <;> simp)
    ((MeasurableEmbedding.subtypeVal isOpen_ne.measurableSet).measurableSet_image.mpr
      (hf_cont.measurable hs))

variable [(volume : Measure E).IsAddHaarMeasure]

private lemma lintegral_sphere_mul_radialFun_pow_eq_lintegral [Nontrivial E]
    (u₀ : sphere (0 : E) 1) {K₁ K₂ : Set E} (hK₁ : IsStarBody K₁) (hK₂ : IsStarBody K₂)
    (q : ℝ) {F : sphere (0 : E) 1 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u : sphere (0 : E) 1, F u * ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
        (radialFun K₁ u.val ^ q * radialFun K₂ u.val ^ ((Module.finrank ℝ E : ℝ) - q)))
        ∂(volume : Measure E).toSphere =
      ∫⁻ y : E, ({(0 : E)}ᶜ : Set E).indicator (fun y ↦
          F (sphereProject u₀ y) * ENNReal.ofReal
            (radialFun K₁ (sphereProject u₀ y).val ^ q * radialFun K₂ (sphereProject u₀ y).val ^
                (-q)) *
            K₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) y ∂(volume : Measure E) := by
  set d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  let Ψ : E → ℝ≥0∞ := ({(0 : E)}ᶜ : Set E).indicator fun y ↦ F (sphereProject u₀ y) *
    ENNReal.ofReal (radialFun K₁ (sphereProject u₀ y).val ^ q *
      radialFun K₂ (sphereProject u₀ y).val ^ (-q)) * K₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) y
  have hΨ_meas : Measurable Ψ := (((hF.comp (measurable_sphereProject u₀)).mul
      ((ENNReal.continuous_ofReal.comp ((continuous_radialFun_rpow hK₁ q).mul
        (continuous_radialFun_rpow hK₂ (-q)))).measurable.comp (measurable_sphereProject u₀))).mul
      (measurable_const.indicator hK₂.isClosed.measurableSet)).indicator isOpen_ne.measurableSet
  change _ = ∫⁻ y : E, Ψ y ∂(volume : Measure E)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hΨ_meas]
  refine lintegral_congr fun u ↦ ?_
  have hr_fun : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * Ψ (r • u.val) =
      (F u * ENNReal.ofReal (radialFun K₁ u.val ^ q * radialFun K₂ u.val ^ (-q))) *
        (Iic (radialFun K₂ u.val)).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (d - 1))) r := by
    intro r hr
    have hru_ne : r • u.val ∈ ({(0 : E)}ᶜ : Set E) := smul_ne_zero hr.out.ne' (ne_zero_of_sphere u)
    have hiff := smul_mem_iff_le_radialFun hK₂.isCompact hK₂.starConvex hK₂.zero_mem
      (ne_zero_of_sphere u) hr.out.le
    dsimp only [Ψ]; rw [indicator_of_mem hru_ne, sphereProject_smul u₀ hr.out u]
    by_cases hm : r • u.val ∈ K₂
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm : r ∈ Iic _), mul_one]; ring
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (hiff.mpr h)), mul_zero,
        mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hr_fun, lintegral_const_mul _
    ((Measurable.ennreal_ofReal (continuous_pow (d - 1)).measurable).indicator measurableSet_Iic),
    setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  have hIoc_eq : ∫⁻ r in Ioc (0 : ℝ) (radialFun K₂ u.val), ENNReal.ofReal (r ^ (d - 1)) ∂volume =
      ENNReal.ofReal ((d : ℝ)⁻¹ * radialFun K₂ u.val ^ d) := by
    have hint : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1)) (Ioc 0 (radialFun K₂ u.val)) volume :=
      ((continuous_pow (d - 1)).intervalIntegrable 0 (radialFun K₂ u.val)).1.mono_set (by simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ pow_nonneg hr.1.le _),
      ← intervalIntegral.integral_of_le (radialFun_nonneg K₂ u.val), integral_pow, hd_sub,
      show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by exact_mod_cast hd_sub,
      zero_pow hd.ne', sub_zero, div_eq_inv_mul]
  rw [hIoc_eq, mul_assoc]; congr 1
  have hr₂ := hK₂.radialFun_pos (ne_zero_of_sphere u)
  rw [← ENNReal.ofReal_mul
    (mul_nonneg (rpow_nonneg (radialFun_nonneg _ _) _) (rpow_nonneg hr₂.le _))]
  congr 1
  have hr_pow : radialFun K₂ u.val ^ ((d : ℝ) - q) =
      radialFun K₂ u.val ^ (-q) * radialFun K₂ u.val ^ d := by
    rw [← rpow_natCast (radialFun K₂ u.val) d, ← rpow_add hr₂, add_comm (-q), sub_eq_add_neg]
  rw [hr_pow]; ring

private lemma ae_sphereProject_notMem [Nontrivial E] (u₀ : sphere (0 : E) 1)
    {N : Set (sphere (0 : E) 1)} (hN : (volume : Measure E).toSphere N = 0) :
    ∀ᵐ y ∂(volume : Measure E), y ≠ 0 ∧ sphereProject u₀ y ∉ N := by
  obtain ⟨M, hNM, hM_meas, hM⟩ := exists_measurable_superset_of_null hN
  let G : E → ℝ≥0∞ :=
    ({(0 : E)}ᶜ : Set E).indicator fun y ↦ M.indicator (fun _ ↦ 1) (sphereProject u₀ y)
  have hG_meas : Measurable G :=
    ((measurable_const.indicator hM_meas).comp (measurable_sphereProject u₀)).indicator
      isOpen_ne.measurableSet
  have hG_int : ∫⁻ y, G y ∂(volume : Measure E) = 0 := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG_meas]
    have hray : ∀ u : sphere (0 : E) 1,
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * G (r • u.val) ∂volume =
          M.indicator (fun _ ↦ ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) ∂volume) u := fun u ↦ by
      by_cases hu : u ∈ M
      · rw [indicator_of_mem hu]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hru : r • u.val ∈ ({(0 : E)}ᶜ : Set E) := smul_ne_zero hr.out.ne' (ne_zero_of_sphere u)
        simp [G, hru, sphereProject_smul u₀ hr.out u, hu]
      · rw [indicator_of_notMem hu, ← lintegral_zero]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hru : r • u.val ∈ ({(0 : E)}ᶜ : Set E) := smul_ne_zero hr.out.ne' (ne_zero_of_sphere u)
        simp [G, hru, sphereProject_smul u₀ hr.out u, hu]
    simp_rw [hray, lintegral_indicator hM_meas, setLIntegral_const, hM, mul_zero]
  have hae0 : ∀ᵐ y ∂(volume : Measure E), y ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae0, (lintegral_eq_zero_iff hG_meas).mp hG_int] with y hy0 hyG
  refine ⟨hy0, fun hyN ↦ ?_⟩
  have hyM : sphereProject u₀ y ∈ M := hNM hyN
  simp [G, show y ∈ ({(0 : E)}ᶜ : Set E) from hy0, hyM] at hyG

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
private lemma isStarBody_image_linearEquiv {Q : Set E} (hQ : IsStarBody Q) (φ : E ≃ₗ[ℝ] E) :
    IsStarBody (φ '' Q) := by
  let φE := φ.toContinuousLinearEquiv
  let S' : sphere (0 : E) 1 → sphere (0 : E) 1 := fun w ↦ ⟨‖φ.symm w.val‖⁻¹ • φ.symm w.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (φ.symm.map_ne_zero_iff.mpr (ne_zero_of_sphere w)))]⟩
  have hinv : (fun w : sphere (0 : E) 1 ↦ radialFun (φ '' Q) w.val) = fun w ↦
      ‖φ.symm w.val‖⁻¹ * radialFun Q (S' w).val := funext fun w ↦ by
    have hnw : ‖φ.symm w.val‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (φ.symm.map_ne_zero_iff.mpr (ne_zero_of_sphere w))
    have hφu : φ (S' w).val = ‖φ.symm w.val‖⁻¹ • w.val := by simp [S', map_smul, φ.apply_symm_apply]
    have hnorm_φu : ‖φ (S' w).val‖ = ‖φ.symm w.val‖⁻¹ := by
      rw [hφu, norm_smul, norm_inv, norm_norm, norm_sphere_one w, mul_one]
    have hdir : ‖φ (S' w).val‖⁻¹ • φ (S' w).val = w.val := by
      rw [hnorm_φu, inv_inv, hφu, smul_smul, mul_inv_cancel₀ hnw, one_smul]
    have hrad := radialFun_image_linearEquiv Q φ (ne_zero_of_sphere (S' w))
    rwa [hdir, hnorm_φu] at hrad
  have hS'_cont : Continuous S' := Continuous.subtype_mk
    (((φE.symm.continuous.comp continuous_subtypeVal).norm.inv₀ fun w ↦
      norm_ne_zero_iff.mpr (φ.symm.map_ne_zero_iff.mpr (ne_zero_of_sphere w))).smul
      (φE.symm.continuous.comp continuous_subtypeVal)) _
  refine ⟨hQ.isCompact.image φE.continuous, by simpa using hQ.starConvex.linear_image φ.toLinearMap,
    zero_mem_interior_homeomorph_image φE.toHomeomorph (map_zero φE) hQ.zero_mem_interior,
    hinv ▸ (((φE.symm.continuous.comp continuous_subtypeVal).norm.inv₀ fun w ↦
      norm_ne_zero_iff.mpr (φ.symm.map_ne_zero_iff.mpr (ne_zero_of_sphere w))).mul
      (hQ.continuous_radialFun.comp hS'_cont))⟩

private lemma lintegral_lpDualCurvatureMeasure_eq (p q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {Q : Set E} (hQ : IsStarBody Q)
    {F : sphere (0 : E) 1 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v ∂(lpDualCurvatureMeasure p q K Q) =
      ∫⁻ u : sphere (0 : E) 1,
        (F ((aemeasurable_radialGaussMap K h0).mk (radialGaussMap K) u) *
          ENNReal.ofReal (K.innerSupportFun
            ((aemeasurable_radialGaussMap K h0).mk (radialGaussMap K) u).val ^ (-p))) *
          ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
            (radialFun (K : Set E) u.val ^ q *
              radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)))
          ∂(volume : Measure E).toSphere := by
  have hm := aemeasurable_radialGaussMap K h0
  have hK : IsStarBody (K : Set E) := isStarBody_of_isCompact_convex K.isCompact K.convex h0
  have hdens_meas : Measurable fun v : sphere (0 : E) 1 ↦
      ENNReal.ofReal (K.innerSupportFun v.val ^ (-p)) :=
    (continuous_innerSupportFun_sphere_rpow K h0 (-p)).measurable.ennreal_ofReal
  have hw_meas : Measurable fun u : sphere (0 : E) 1 ↦ ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
      (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))) :=
    (continuous_const.mul ((continuous_radialFun_rpow hK q).mul
      (continuous_radialFun_rpow hQ _))).measurable.ennreal_ofReal
  rw [lpDualCurvatureMeasure_def]
  refine (lintegral_withDensity_eq_lintegral_mul _ hdens_meas hF).trans ?_
  rw [dualCurvatureMeasure_def q K h0 Q, lintegral_map (hdens_meas.mul hF) hm.measurable_mk]
  refine (lintegral_withDensity_eq_lintegral_mul _ hw_meas
    ((hdens_meas.mul hF).comp hm.measurable_mk)).trans (lintegral_congr fun u ↦ ?_)
  dsimp only [Function.comp_apply, Pi.mul_apply]; ring

/-- $\mathrm{SL}(E)$ transformation formula for `Convex.lpDualCurvatureMeasure`: if
$\varphi \in \mathrm{GL}(E)$ satisfies $|\det \varphi| = 1$ and $0 \in \mathrm{int}(K)$, then
$$\int_{S_E} g(v)\,d\widetilde{C}_{p, q}(\varphi K, \varphi Q; v) =
\int_{S_E} g\!\left(\frac{\varphi^{-*} v}{\|\varphi^{-*} v\|}\right)
\|\varphi^{-*} v\|^p\,d\widetilde{C}_{p, q}(K, Q; v).$$ -/
theorem integral_lpDualCurvatureMeasure_map_linearEquiv (p q : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {Q : Set E} (hQ : IsStarBody Q)
    (φ : E ≃ₗ[ℝ] E) (hdet : |LinearMap.det φ.toLinearMap| = 1)
    {g : sphere (0 : E) 1 → ℝ}
    (hg : AEStronglyMeasurable g
      (lpDualCurvatureMeasure p q
        (K.map φ.toContinuousLinearEquiv.toContinuousLinearMap) (φ '' Q))) :
    ∫ v, g v ∂(lpDualCurvatureMeasure p q
        (K.map φ.toContinuousLinearEquiv.toContinuousLinearMap) (φ '' Q)) =
      ∫ v, g ⟨‖LinearMap.adjoint φ.symm.toLinearMap v.val‖⁻¹ •
          LinearMap.adjoint φ.symm.toLinearMap v.val,
          mem_sphere_zero_iff_norm.mpr (norm_adjoint_linearEquiv_inv_smul φ v)⟩ *
        ‖LinearMap.adjoint φ.symm.toLinearMap v.val‖ ^ p
        ∂(lpDualCurvatureMeasure p q K Q) := by
  classical
  by_cases hnt : Nontrivial E
  · let φE := φ.toContinuousLinearEquiv
    let Kφ := K.map φE.toContinuousLinearMap
    let Qφ := φ '' Q
    have hKφ_coe : (Kφ : Set E) = φ '' (K : Set E) := by rw [ConvexBody.coe_map]; rfl
    let A := LinearMap.adjoint φ.symm.toLinearMap
    let B := LinearMap.adjoint φ.toLinearMap
    have hK : IsStarBody (K : Set E) := isStarBody_of_isCompact_convex K.isCompact K.convex h0
    have hφ0 : (0 : E) ∈ interior (Kφ : Set E) := zero_mem_interior_map h0 φE
    have hKφ : IsStarBody (Kφ : Set E) := isStarBody_of_isCompact_convex Kφ.isCompact Kφ.convex hφ0
    have hQφ : IsStarBody Qφ := isStarBody_image_linearEquiv hQ φ
    let ψ : sphere (0 : E) 1 → sphere (0 : E) 1 := fun v ↦
      ⟨‖A v.val‖⁻¹ • A v.val, mem_sphere_zero_iff_norm.mpr (norm_adjoint_linearEquiv_inv_smul φ v)⟩
    have hA_ne : ∀ v : sphere (0 : E) 1, A v.val ≠ 0 := fun v h ↦ by
      have h1 := norm_adjoint_linearEquiv_inv_smul φ v
      rw [h, smul_zero, norm_zero] at h1; exact one_ne_zero h1.symm
    have hψ_cont : Continuous ψ := Continuous.subtype_mk
      (((A.continuous_of_finiteDimensional.comp continuous_subtypeVal).norm.inv₀
        fun v ↦ norm_ne_zero_iff.mpr (hA_ne v)).smul
        (A.continuous_of_finiteDimensional.comp continuous_subtypeVal)) _
    let S : sphere (0 : E) 1 → sphere (0 : E) 1 := fun u ↦ ⟨‖φ u.val‖⁻¹ • φ u.val, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (φ.map_ne_zero_iff.mpr (ne_zero_of_sphere u)))]⟩
    have hsupp_ψ : ∀ v : sphere (0 : E) 1,
        Kφ.innerSupportFun (ψ v).val = ‖A v.val‖⁻¹ * K.innerSupportFun v.val := fun v ↦ by
      rw [← supportFun_eq_innerSupportFun, ← supportFun_eq_innerSupportFun, hKφ_coe,
        supportFun_def, supportFun_def]
      have himg : (fun y : E ↦ ⟪y, (ψ v).val⟫) '' (φ '' (K : Set E)) =
          (fun t : ℝ ↦ ‖A v.val‖⁻¹ * t) '' ((fun x : E ↦ ⟪x, v.val⟫) '' (K : Set E)) := by
        ext r; simp only [mem_image, exists_exists_and_eq_and, ψ]
        exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by
            simpa [A, real_inner_smul_right, LinearMap.adjoint_inner_right] using hr⟩,
          fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by
            simpa [A, real_inner_smul_right, LinearMap.adjoint_inner_right] using hr⟩⟩
      rw [himg, ← smul_eq_mul,
        ← Real.sSup_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg (A v.val)))]; rfl
    have hrgm_eq : ∀ u : sphere (0 : E) 1, DifferentiableAt ℝ (radialExt (K : Set E)) u.val →
        radialGaussMap Kφ (S u) = ψ (radialGaussMap K u) := fun u hu ↦ by
      set w := radialGaussMap Kφ (S u)
      have hnor := isOuterNormal_radialGaussMap Kφ hφ0 (S u)
      have hrad : radialBoundaryMap (Kφ : Set E) (S u) = φ (radialBoundaryMap (K : Set E) u) := by
        rw [radialBoundaryMap_def, radialBoundaryMap_def, hKφ_coe]
        change radialFun (φ '' (K : Set E)) (‖φ u.val‖⁻¹ • φ u.val) • (‖φ u.val‖⁻¹ • φ u.val) = _
        rw [radialFun_image_linearEquiv (K : Set E) φ (ne_zero_of_sphere u), smul_smul,
          mul_comm (‖φ u.val‖), mul_assoc, mul_inv_cancel₀
            (norm_ne_zero_iff.mpr (φ.map_ne_zero_iff.mpr (ne_zero_of_sphere u))),
          mul_one, ← map_smul]
      have hBw_ne : B w.val ≠ 0 := fun h0w ↦ by
        have h1 : ⟪w.val, w.val⟫ = 0 := calc
          ⟪w.val, w.val⟫ = ⟪φ (φ.symm w.val), w.val⟫ := by rw [φ.apply_symm_apply]
          _ = ⟪φ.symm w.val, B w.val⟫ :=
              (LinearMap.adjoint_inner_right φ.toLinearMap (φ.symm w.val) w.val).symm
          _ = 0 := by rw [h0w, inner_zero_right]
        rw [real_inner_self_eq_norm_sq, norm_sphere_one w] at h1; norm_num at h1
      let v₀ : sphere (0 : E) 1 := ⟨‖B w.val‖⁻¹ • B w.val, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hBw_ne)]⟩
      have hv₀_nor : K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v₀.val := by
        rw [ConvexBody.isOuterNormal_iff]
        refine ⟨range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u,
          norm_sphere_one v₀, fun y hy ↦ ?_⟩
        have hle := hnor.inner_le (show φ y ∈ (Kφ : Set E) by rw [hKφ_coe]; exact ⟨y, hy, rfl⟩)
        rw [hrad] at hle
        change ⟪‖B w.val‖⁻¹ • B w.val, y⟫ ≤ ⟪‖B w.val‖⁻¹ • B w.val, radialBoundaryMap (K : Set E) u⟫
        rw [real_inner_smul_left, real_inner_smul_left]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg (B w.val)))
        dsimp only [B]
        calc ⟪LinearMap.adjoint φ.toLinearMap w.val, y⟫
              = ⟪y, LinearMap.adjoint φ.toLinearMap w.val⟫ := real_inner_comm _ _
          _ = ⟪φ y, w.val⟫ := LinearMap.adjoint_inner_right φ.toLinearMap y w.val
          _ = ⟪w.val, φ y⟫ := real_inner_comm _ _
          _ ≤ ⟪w.val, φ (radialBoundaryMap (K : Set E) u)⟫ := hle
          _ = ⟪φ (radialBoundaryMap (K : Set E) u), w.val⟫ := real_inner_comm _ _
          _ = ⟪radialBoundaryMap (K : Set E) u, LinearMap.adjoint φ.toLinearMap w.val⟫ :=
              (LinearMap.adjoint_inner_right φ.toLinearMap _ w.val).symm
          _ = ⟪LinearMap.adjoint φ.toLinearMap w.val, radialBoundaryMap (K : Set E) u⟫ :=
              real_inner_comm _ _
      have hAB : A (B w.val) = w.val := by
        have hcomp : φ.toLinearMap.comp φ.symm.toLinearMap = LinearMap.id := by ext x; simp
        calc A (B w.val) = (LinearMap.adjoint (φ.toLinearMap.comp φ.symm.toLinearMap)) w.val := by
              rw [LinearMap.adjoint_comp]; rfl
          _ = w.val := by rw [hcomp, LinearMap.adjoint_id]; rfl
      have hψv₀ : ψ v₀ = w := by
        ext
        have hAv₀ : A v₀.val = ‖B w.val‖⁻¹ • w.val := by
          change A (‖B w.val‖⁻¹ • B w.val) = _; rw [map_smul, hAB]
        have hnorm_Av₀ : ‖A v₀.val‖ = ‖B w.val‖⁻¹ := by
          rw [hAv₀, norm_smul, norm_inv, norm_norm, norm_sphere_one w, mul_one]
        change ‖A v₀.val‖⁻¹ • A v₀.val = w.val
        rw [hnorm_Av₀, inv_inv, hAv₀, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hBw_ne), one_smul]
      rw [radialGaussMap_eq_of_isOuterNormal K h0 hu hv₀_nor, hψv₀]
    have hAm : Measurable fun v : sphere (0 : E) 1 ↦ ENNReal.ofReal (‖A v.val‖ ^ p) :=
      (ENNReal.continuous_ofReal.comp
        (((A.continuous_of_finiteDimensional.comp continuous_subtypeVal).norm).rpow_const
          fun v ↦ Or.inl (norm_pos_iff.mpr (hA_ne v)).ne')).measurable
    have hmeas_eq : lpDualCurvatureMeasure p q Kφ Qφ =
        ((lpDualCurvatureMeasure p q K Q).withDensity
          fun v ↦ ENNReal.ofReal (‖A v.val‖ ^ p)).map ψ := by
      have hm_Kφ := aemeasurable_radialGaussMap Kφ hφ0
      have hm_K := aemeasurable_radialGaussMap K h0
      have hdet_ne : LinearMap.det φ.toLinearMap ≠ 0 := fun h0 ↦ by simp [h0] at hdet
      have hmp : MeasurePreserving φE (volume : Measure E) (volume : Measure E) := by
        refine ⟨φE.continuous.measurable, ?_⟩
        change Measure.map φ.toLinearMap volume = volume
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hdet_ne,
          abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul]
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
      let u₀ : sphere (0 : E) 1 := ⟨‖x₀‖⁻¹ • x₀, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]⟩
      ext η hη
      have hF₁ : Measurable fun u : sphere (0 : E) 1 ↦
          (η.indicator (fun _ ↦ (1 : ℝ≥0∞))) (hm_Kφ.mk (radialGaussMap Kφ) u) *
            ENNReal.ofReal (Kφ.innerSupportFun (hm_Kφ.mk (radialGaussMap Kφ) u).val ^ (-p)) :=
        ((measurable_const.indicator hη).comp hm_Kφ.measurable_mk).mul
          ((continuous_innerSupportFun_sphere_rpow Kφ hφ0 (-p)).measurable.ennreal_ofReal.comp
            hm_Kφ.measurable_mk)
      have hF₂ : Measurable fun u : sphere (0 : E) 1 ↦
          ((ψ ⁻¹' η).indicator (fun v ↦ ENNReal.ofReal (‖A v.val‖ ^ p)))
            (hm_K.mk (radialGaussMap K) u) *
            ENNReal.ofReal (K.innerSupportFun (hm_K.mk (radialGaussMap K) u).val ^ (-p)) :=
        ((hAm.indicator (hψ_cont.measurable hη)).comp hm_K.measurable_mk).mul
          ((continuous_innerSupportFun_sphere_rpow K h0 (-p)).measurable.ennreal_ofReal.comp
            hm_K.measurable_mk)
      have hLHS_eq : lpDualCurvatureMeasure p q Kφ Qφ η =
          ∫⁻ u : sphere (0 : E) 1,
            ((η.indicator (fun _ ↦ (1 : ℝ≥0∞))) (hm_Kφ.mk (radialGaussMap Kφ) u) *
              ENNReal.ofReal (Kφ.innerSupportFun (hm_Kφ.mk (radialGaussMap Kφ) u).val ^ (-p))) *
              ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
                (radialFun (Kφ : Set E) u.val ^ q *
                  radialFun Qφ u.val ^ ((Module.finrank ℝ E : ℝ) - q)))
            ∂(volume : Measure E).toSphere := by
        rw [← lintegral_indicator_one hη]
        exact lintegral_lpDualCurvatureMeasure_eq p q Kφ hφ0 hQφ (measurable_const.indicator hη)
      have hRHS_eq : ((lpDualCurvatureMeasure p q K Q).withDensity
            fun v ↦ ENNReal.ofReal (‖A v.val‖ ^ p)).map ψ η =
          ∫⁻ u : sphere (0 : E) 1,
            (((ψ ⁻¹' η).indicator (fun v ↦ ENNReal.ofReal (‖A v.val‖ ^ p)))
                (hm_K.mk (radialGaussMap K) u) *
              ENNReal.ofReal (K.innerSupportFun (hm_K.mk (radialGaussMap K) u).val ^ (-p))) *
              ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
                (radialFun (K : Set E) u.val ^ q *
                  radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)))
            ∂(volume : Measure E).toSphere := by
        rw [Measure.map_apply hψ_cont.measurable hη, withDensity_apply _ (hψ_cont.measurable hη),
          ← lintegral_indicator (hψ_cont.measurable hη)]
        exact lintegral_lpDualCurvatureMeasure_eq p q K h0 hQ
          (hAm.indicator (hψ_cont.measurable hη))
      rw [hLHS_eq, hRHS_eq, lintegral_sphere_mul_radialFun_pow_eq_lintegral u₀ hKφ hQφ q hF₁,
        lintegral_sphere_mul_radialFun_pow_eq_lintegral u₀ hK hQ q hF₂,
        ← hmp.lintegral_comp_emb φE.toHomeomorph.measurableEmbedding]
      have hae₁ := ae_sphereProject_notMem u₀
        (ae_iff.mp (ae_differentiableAt_radialExt_of_finiteDimensional K h0))
      have hae₂ := ae_sphereProject_notMem u₀ (ae_iff.mp hm_K.ae_eq_mk)
      have hae₃ : ∀ᵐ x ∂(volume : Measure E), φ x ≠ 0 ∧
          sphereProject u₀ (φ x) ∉ {w | radialGaussMap Kφ w ≠ hm_Kφ.mk (radialGaussMap Kφ) w} :=
        ae_of_ae_map φE.continuous.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact ae_sphereProject_notMem u₀ (ae_iff.mp hm_Kφ.ae_eq_mk))
      refine lintegral_congr_ae ?_
      filter_upwards [hae₁, hae₂, hae₃] with x ⟨hx0, hx_diff⟩ ⟨_, hx_mk⟩ ⟨hφx0, hφx_mk⟩
      have hx_diff' : DifferentiableAt ℝ (radialExt (K : Set E)) (sphereProject u₀ x).val :=
        by simpa using hx_diff
      have hx_mk' : hm_K.mk (radialGaussMap K) (sphereProject u₀ x) =
          radialGaussMap K (sphereProject u₀ x) := (not_not.mp hx_mk).symm
      have hφx_mk' : hm_Kφ.mk (radialGaussMap Kφ) (sphereProject u₀ (φ x)) =
          radialGaussMap Kφ (sphereProject u₀ (φ x)) := (not_not.mp hφx_mk).symm
      have hsph_eq : sphereProject u₀ (φ x) = S (sphereProject u₀ x) := by
        have hx_eq : x = ‖x‖ • (sphereProject u₀ x).val := by
          simp only [sphereProject, hx0, ↓reduceDIte]
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
        have hr : 0 < ‖x‖ * ‖φ (sphereProject u₀ x).val‖ := mul_pos (norm_pos_iff.mpr hx0)
          (norm_pos_iff.mpr (φ.map_ne_zero_iff.mpr (ne_zero_of_sphere _)))
        have hφ_eq : φ x = (‖x‖ * ‖φ (sphereProject u₀ x).val‖) • (S (sphereProject u₀ x)).val := by
          conv_lhs => rw [hx_eq, map_smul]
          simp only [S, smul_smul, mul_assoc, mul_inv_cancel₀
            (norm_ne_zero_iff.mpr (φ.map_ne_zero_iff.mpr (ne_zero_of_sphere _))), mul_one]
        rw [hφ_eq, sphereProject_smul u₀ hr]
      have hrgm' : hm_Kφ.mk (radialGaussMap Kφ) (sphereProject u₀ (φ x)) =
          ψ (hm_K.mk (radialGaussMap K) (sphereProject u₀ x)) := by
        rw [hφx_mk', hsph_eq, hx_mk', hrgm_eq _ hx_diff']
      have hsupp' : ENNReal.ofReal (Kφ.innerSupportFun
            (ψ (hm_K.mk (radialGaussMap K) (sphereProject u₀ x))).val ^ (-p)) =
          ENNReal.ofReal (‖A (hm_K.mk (radialGaussMap K) (sphereProject u₀ x)).val‖ ^ p) *
            ENNReal.ofReal (K.innerSupportFun
              (hm_K.mk (radialGaussMap K) (sphereProject u₀ x)).val ^ (-p)) := by
        rw [hsupp_ψ, mul_rpow (inv_nonneg.mpr (norm_nonneg _))
          (innerSupportFun_pos_of_zero_mem_interior K h0 _).le,
          inv_rpow (norm_nonneg _), ← rpow_neg (norm_nonneg _), neg_neg,
          ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)]
      have hrad' : radialFun (Kφ : Set E) (sphereProject u₀ (φ x)).val ^ q *
          radialFun Qφ (sphereProject u₀ (φ x)).val ^ (-q) =
          radialFun (K : Set E) (sphereProject u₀ x).val ^ q *
            radialFun Q (sphereProject u₀ x).val ^ (-q) := by
        rw [hsph_eq, hKφ_coe]; dsimp only [Qφ, S]
        have hK_r := radialFun_image_linearEquiv (K : Set E) φ
          (ne_zero_of_sphere (sphereProject u₀ x))
        have hQ_r := radialFun_image_linearEquiv Q φ (ne_zero_of_sphere (sphereProject u₀ x))
        rw [hK_r, hQ_r, mul_rpow (norm_nonneg _) (radialFun_nonneg _ _),
          mul_rpow (norm_nonneg _) (radialFun_nonneg _ _)]
        have hnorm_pos : 0 < ‖φ (sphereProject u₀ x).val‖ :=
          norm_pos_iff.mpr (φ.map_ne_zero_iff.mpr (ne_zero_of_sphere _))
        calc (‖φ _‖ ^ q * radialFun (K : Set E) _ ^ q) * (‖φ _‖ ^ (-q) * radialFun Q _ ^ (-q))
            = (‖φ _‖ ^ q * ‖φ _‖ ^ (-q)) * (radialFun (K : Set E) _ ^ q * radialFun Q _ ^ (-q)) :=
              by ring
          _ = radialFun (K : Set E) _ ^ q * radialFun Q _ ^ (-q) := by
              rw [← rpow_add hnorm_pos, add_neg_cancel, rpow_zero, one_mul]
      have hind' : Qφ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (φ x) =
          Q.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        by_cases hxq : x ∈ Q
        · rw [indicator_of_mem hxq, indicator_of_mem (show φ x ∈ Qφ from ⟨x, hxq, rfl⟩)]
        · rw [indicator_of_notMem hxq,
            indicator_of_notMem (fun hmem ↦ hxq (φ.injective.mem_set_image.mp hmem))]
      simp only [indicator_of_mem (show x ∈ ({(0 : E)}ᶜ : Set E) from hx0),
        indicator_of_mem (show (φE x : E) ∈ ({(0 : E)}ᶜ : Set E) from hφx0)]
      change ((η.indicator (fun _ ↦ (1 : ℝ≥0∞)))
            (hm_Kφ.mk (radialGaussMap Kφ) (sphereProject u₀ (φ x))) *
          ENNReal.ofReal (Kφ.innerSupportFun
            (hm_Kφ.mk (radialGaussMap Kφ) (sphereProject u₀ (φ x))).val ^ (-p))) *
          ENNReal.ofReal (radialFun (Kφ : Set E) (sphereProject u₀ (φ x)).val ^ q *
            radialFun Qφ (sphereProject u₀ (φ x)).val ^ (-q)) *
          Qφ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (φ x) = _
      rw [hrgm', hsupp', hrad', hind']
      by_cases hψm : ψ (hm_K.mk (radialGaussMap K) (sphereProject u₀ x)) ∈ η
      · rw [indicator_of_mem hψm, indicator_of_mem (mem_preimage.mpr hψm), one_mul]
      · simp [hψm, mem_preimage]
    rw [hmeas_eq, integral_map hψ_cont.measurable.aemeasurable (by rwa [← hmeas_eq]),
      integral_withDensity_eq_integral_toReal_smul hAm
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (rpow_nonneg (norm_nonneg _) _), smul_eq_mul, mul_comm]
  · have : IsEmpty (sphere (0 : E) 1) := ⟨fun u ↦ by
      have hu : u.val = 0 := (not_nontrivial_iff_subsingleton.mp hnt).elim u.val 0
      exact ne_zero_of_sphere u hu⟩
    rw [integral_of_isEmpty, integral_of_isEmpty]

end MeasureTrans

end SLTransformation

/-! ### Section 5: Positive and degenerate witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Closed-ball evaluation of `Convex.dualCurvatureMeasure` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dualCurvatureMeasure_closedBall_finTwo {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂)
    (q : ℝ) :
    dualCurvatureMeasure q (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hr₁.le)
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ * (r₁ ^ q * r₂ ^ ((2 : ℝ) - q))) •
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  let K := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hr₁.le
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ConvexBody.coe_closedBall, interior_closedBall _ hr₁.ne', mem_ball_zero_iff, norm_zero]
    exact hr₁
  have hrgm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, radialGaussMap K u = u := fun u ↦ by
    have hnor := isOuterNormal_radialGaussMap K h0 u
    have hrad : radialBoundaryMap (K : Set (EuclideanSpace ℝ (Fin 2))) u = r₁ • u.val := by
      rw [radialBoundaryMap_def, ConvexBody.coe_closedBall,
        radialFun_closedBall hr₁.le (norm_sphere_one u)]
    rw [hrad, ConvexBody.isOuterNormal_closedBall_zero_iff hr₁] at hnor
    exact Subtype.ext (by simpa [inv_smul_smul₀ hr₁.ne'] using hnor.2)
  have hm := aemeasurable_radialGaussMap K h0
  rw [dualCurvatureMeasure_def q K h0 (closedBall 0 r₂),
    Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_eq
      (hm.ae_eq_mk.symm.trans (ae_of_all _ hrgm))),
    show (fun a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ a) = id from rfl, Measure.map_id]
  have hconst : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ENNReal.ofReal
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ *
        (radialFun (K : Set (EuclideanSpace ℝ (Fin 2))) u.val ^ q *
          radialFun (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂) u.val ^
            ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - q)))) =
      fun _ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ * (r₁ ^ q * r₂ ^ ((2 : ℝ) - q))) := by
    ext u
    rw [finrank_euclideanSpace_fin, ConvexBody.coe_closedBall,
      radialFun_closedBall hr₁.le (norm_sphere_one u),
      radialFun_closedBall hr₂ (norm_sphere_one u)]
    norm_num
  rw [hconst, withDensity_const]

/-- Positive witness: total mass of `Convex.dualCurvatureMeasure` on centered closed balls in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem dualCurvatureMeasure_closedBall_finTwo_univ {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂)
    (q : ℝ) :
    (dualCurvatureMeasure q (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hr₁.le)
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂)).real univ =
      r₁ ^ q * r₂ ^ ((2 : ℝ) - q) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hdmv := dualMixedVolume_closedBall (E := EuclideanSpace ℝ (Fin 2)) q zero_le_one zero_le_one
  rw [dualMixedVolume_def, finrank_euclideanSpace_fin] at hdmv
  have h1 : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      radialFun (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) u.val ^ q *
        radialFun (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) u.val ^
          ((2 : ℝ) - q)) = fun _ ↦ 1 := by
    ext u; rw [radialFun_closedBall zero_le_one (norm_sphere_one u), one_rpow, one_rpow, mul_one]
  simp only [Nat.cast_ofNat, one_rpow, one_mul] at hdmv
  rw [h1, integral_const, smul_eq_mul, mul_one] at hdmv
  rw [Measure.real, dualCurvatureMeasure_closedBall_finTwo hr₁ hr₂ q, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (mul_nonneg (rpow_nonneg hr₁.le q) (rpow_nonneg hr₂ _))),
    ← Measure.real_def, ← hdmv]; ring

/-- Closed-ball evaluation of `Convex.lpDualCurvatureMeasure` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lpDualCurvatureMeasure_closedBall_finTwo {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂)
    (p q : ℝ) :
    lpDualCurvatureMeasure p q (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hr₁.le)
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ * r₁ ^ (q - p) * r₂ ^ ((2 : ℝ) - q)) •
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  have hsupp : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hr₁.le).innerSupportFun v.val =
          r₁ := by
    intro v
    rw [← supportFun_eq_innerSupportFun, ConvexBody.coe_closedBall,
      supportFun_closedBall hr₁.le v.val, norm_sphere_one v, mul_one]
  rw [lpDualCurvatureMeasure_def, dualCurvatureMeasure_closedBall_finTwo hr₁ hr₂ q,
    withDensity_smul_measure]
  have hdens : (fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ENNReal.ofReal
        ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hr₁.le).innerSupportFun
          v.val ^ (-p))) = fun _ ↦ ENNReal.ofReal (r₁ ^ (-p)) := funext fun v ↦ by rw [hsupp v]
  rw [hdens, withDensity_const, smul_smul,
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num)
      (mul_nonneg (rpow_nonneg hr₁.le q) (rpow_nonneg hr₂ _)))]
  congr 2
  rw [show (2 : ℝ)⁻¹ * (r₁ ^ q * r₂ ^ ((2 : ℝ) - q)) * r₁ ^ (-p) =
      (2 : ℝ)⁻¹ * (r₁ ^ q * r₁ ^ (-p)) * r₂ ^ ((2 : ℝ) - q) by ring,
    ← rpow_add hr₁, ← sub_eq_add_neg]

/-- Negative/degenerate witness: when $0 \notin \mathrm{int}(K)$ (e.g., $K = \{0\}$),
`Convex.dualCurvatureMeasure` vanishes identically. -/
theorem dualCurvatureMeasure_zero_degenerate_finTwo (q : ℝ) :
    dualCurvatureMeasure q (0 : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
  classical
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      interior ((0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [show ((0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      {(0 : EuclideanSpace ℝ (Fin 2))} from ConvexBody.coe_zero, interior_singleton]
    exact notMem_empty _
  rw [dualCurvatureMeasure]; split_ifs with h
  · exact absurd h h0
  · rfl

end Witnesses

end Convex

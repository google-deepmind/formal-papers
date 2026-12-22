module

public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
public import PaperLib.Geometry.Convex.MixedVolume.NewtonTensor

import PaperLib.Geometry.Convex.MixedVolume.MixedDiscriminantHyperbolicity
import PaperLib.Geometry.Convex.MixedVolume.SmoothBilinear
import PaperLib.Geometry.Convex.MixedVolume.SphericalHarmonicTrace
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Local Aleksandrov–Fenchel Inequality and Equality Characterization

This module proves the sharp infinitesimal (local) Aleksandrov–Fenchel inequality and its exact
`iff` equality characterization on the positively `1`-homogeneous `C²` space
`ConvexBody.homogC2Submodule n` for `C²_+` convex bodies in `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`,
`1 ≤ k ≤ n - 1`), together with the spherical Newton-tensor trace representation, symmetry, and
moment identities for `ConvexBody.localAFTuple` used in downstream weighted curvature Poincaré
estimates.

## Main declarations

- `ConvexBody.localAFTuple`: the `(n - 2)`-tuple `(K[k - 1], closedUnitBall[n - 1 - k])` underlying
  the `k`-th local Aleksandrov–Fenchel form, with `localAFTuple_def`, `localAFTuple_apply`,
  `isC2Plus_localAFTuple`, and `zero_mem_interior_localAFTuple`.
- `ConvexBody.continuous_elemSymm_tangentialHessian`: continuity of
  `u ↦ LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1)` on `S^{n-1}`.
- `ConvexBody.mixedC2BilinForm_localAFTuple_eq_trace`,
  `ConvexBody.mixedC2BilinForm_localAFTuple_right_innerSupportFun`,
  `ConvexBody.integral_mul_trace_newtonTensor_tangentialHessian_comm`,
  `ConvexBody.integral_innerSupportFun_mul_trace_newtonTensor_tangentialHessian`: spherical
  Newton-tensor trace and `σ_k`-moment identities and self-adjointness on `homogC2Submodule n`.
- `ConvexBody.integral_innerSupportFun_mul_elemSymm_pos`,
  `ConvexBody.tangentialHessian_inner_left_eq_zero`,
  `ConvexBody.mixedC2BilinForm_inner_left_eq_zero_of_isC2Plus`,
  `ConvexBody.integral_inner_mul_elemSymm_tangentialHessian_eq_zero`: strict positivity of
  `∫_{S^{n-1}} h_K σ_k dσ` when `0 ∈ interior K` and vanishing of linear-form pairings.
- `ConvexBody.local_aleksandrovFenchel_le`, `ConvexBody.local_aleksandrovFenchel_eq_iff`: sharp
  local Aleksandrov–Fenchel inequality with prefactor `k⁻¹` and exact `iff` equality
  characterization (`F(u) = ⟪v, u⟫ + c h_K(u)` on `S^{n-1}`).
- `ConvexBody.local_aleksandrovFenchel_unitBall_three_eq_witness`,
  `ConvexBody.local_aleksandrovFenchel_unitBall_three_lt_witness`: concrete `[Nontrivial]`
  positive equality and strict-inequality witnesses on the closed unit ball in `ℝ³` (`k ∈ {1, 2}`).

## References

* Mohammad N. Ivaki, Emanuel Milman, *Uniqueness of solutions to a class of isotropic curvature
  problems*, arXiv:2304.12839 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Spherical density, strict positivity, and vanishing tangential Hessians -/

section Preliminaries

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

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

private lemma continuous_mixedDiscriminant_homogC2 {n : ℕ} (hn : 1 ≤ n)
    (T : Fin (n - 1) → homogC2Submodule n) :
    Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      LinearMap.mixedDiscriminant fun j ↦
        tangentialHessian (T (finCongr (finrank_orth_span_sphere hn u) j)).val u.val :=
  continuous_mixedDiscriminant_tangentialHessian (F := fun i ↦ (T i).val) hn
    (fun i ↦ (mem_homogC2Submodule_iff.mp (T i).property).1)
    (fun i x c hc ↦ (mem_homogC2Submodule_iff.mp (T i).property).2 x c hc)

private lemma integral_toSphere_linearIsometryEquiv {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f ⟨L u.val, mem_sphere_zero_iff_norm.mpr (by rw [L.norm_map, norm_eq_of_mem_sphere u])⟩
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let g : S → S := fun u ↦
    ⟨L u.val, mem_sphere_zero_iff_norm.mpr (by rw [L.norm_map, norm_eq_of_mem_sphere u])⟩
  have hg_meas : Measurable g := (L.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  have hmap : Measure.map g σ = σ := by
    have hm := L.map_toSphere (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rwa [L.measurePreserving.map_eq] at hm
  calc ∫ u : S, f (g u) ∂σ = ∫ v : S, f v ∂(Measure.map g σ) :=
        (integral_map hg_meas.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ u : S, f u ∂σ := by rw [hmap]

private lemma eq_zero_of_continuous_of_nonneg_of_integral_toSphere_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g)
    (hnn : ∀ u, 0 ≤ g u)
    (hint : ∫ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0) :
    ∀ u, g u = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hae : g =ᵐ[(volume : Measure E).toSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
      (continuous_integrable_toSphere hg)).mp hint
  exact congrFun ((hg.ae_eq_iff_eq ((volume : Measure E).toSphere) continuous_zero).mp hae)

private lemma integral_toSphere_pos_of_continuous_of_pos {n : ℕ} (hn : 1 ≤ n)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g)
    (hpos : ∀ u, 0 < g u) :
    0 < ∫ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  refine lt_of_le_of_ne (integral_nonneg fun u ↦ (hpos u).le) fun h0 ↦ ?_
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  exact (hpos u₀).ne'
    (eq_zero_of_continuous_of_nonneg_of_integral_toSphere_eq_zero hn hg (fun u ↦ (hpos u).le)
      h0.symm u₀)

private lemma eq_zero_of_forall_homogC2_integral_mul_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g)
    (horth : ∀ H : homogC2Submodule n,
      ∫ u, H.val u.val * g u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0) :
    ∀ u, g u = 0 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont_int : Continuous (fun φ : C(S, ℝ) ↦ ∫ u, φ u * g u ∂σ) := by
    rw [Metric.continuous_iff]
    intro φ ε hε
    let M : ℝ := (‖(⟨g, hg⟩ : C(S, ℝ))‖ + 1) * (σ.real Set.univ + 1)
    have hM : 0 < M := by positivity
    refine ⟨ε / M, div_pos hε hM, fun ψ hψ ↦ ?_⟩
    have hsub_int : (∫ u, ψ u * g u ∂σ) - (∫ u, φ u * g u ∂σ) =
        ∫ u, (ψ u * g u - φ u * g u) ∂σ :=
      (integral_sub (continuous_integrable_toSphere (f := fun u ↦ ψ u * g u) (ψ.continuous.mul hg))
        (continuous_integrable_toSphere (f := fun u ↦ φ u * g u) (φ.continuous.mul hg))).symm
    rw [Real.dist_eq, ← Real.norm_eq_abs, hsub_int]
    have hpt (u : S) : ‖ψ u * g u - φ u * g u‖ ≤ dist ψ φ * (‖(⟨g, hg⟩ : C(S, ℝ))‖ + 1) := by
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (ψ u - φ u), ← Real.dist_eq]
      have hgu : ‖g u‖ ≤ ‖(⟨g, hg⟩ : C(S, ℝ))‖ :=
        ContinuousMap.norm_coe_le_norm (⟨g, hg⟩ : C(S, ℝ)) u
      exact mul_le_mul (ContinuousMap.dist_apply_le_dist u) (by linarith) (norm_nonneg _)
        dist_nonneg
    calc ‖∫ u, (ψ u * g u - φ u * g u) ∂σ‖
        ≤ (dist ψ φ * (‖(⟨g, hg⟩ : C(S, ℝ))‖ + 1)) * σ.real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)
      _ ≤ dist ψ φ * M := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (by linarith [measureReal_nonneg (μ := σ) (s := Set.univ)]) (by positivity))
            dist_nonneg
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hψ hM
      _ = ε := div_mul_cancel₀ ε hM.ne'
  have hall : ∀ φ : C(S, ℝ), ∫ u, φ u * g u ∂σ = 0 :=
    Dense.induction (dense_range_homogC2RestrictSphere n)
      (by
        rintro _ ⟨H, rfl⟩
        refine (integral_congr_ae (ae_of_all _ fun u ↦ ?_)).trans (horth H)
        rw [homogC2RestrictSphere_apply])
      (isClosed_eq hcont_int continuous_const)
  have hsq : ∫ u, g u ^ 2 ∂σ = 0 := by simpa [sq] using hall ⟨g, hg⟩
  exact fun u ↦ sq_eq_zero_iff.mp
    (eq_zero_of_continuous_of_nonneg_of_integral_toSphere_eq_zero hn (hg.pow 2)
      (fun v ↦ sq_nonneg (g v)) hsq u)

private lemma innerSupportFun_pos_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) (u : Metric.sphere (0 : E) 1) :
    0 < K.innerSupportFun u.val := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : (r / 2) • u.val ∈ K := hball (by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg (by positivity)]; linarith)
  have hle : ⟪(r / 2) • u.val, u.val⟫ ≤ K.innerSupportFun u.val :=
    K.inner_le_innerSupportFun u.val hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
    mul_one] at hle
  linarith

private lemma linearMap_eq_zero_of_finrank_eq_one_of_trace_eq_zero {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hW : Module.finrank ℝ W = 1) {T : W →ₗ[ℝ] W} (htr : LinearMap.trace ℝ W T = 0) :
    T = 0 := by
  let b : OrthonormalBasis (Fin 1) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  rw [LinearMap.trace_eq_sum_inner T b, Finset.univ_unique, Finset.sum_singleton] at htr
  ext v
  rw [LinearMap.zero_apply, ← b.sum_repr' v, Finset.univ_unique, Finset.sum_singleton, map_smul,
    ← b.sum_repr' (T (b default)), Finset.univ_unique, Finset.sum_singleton, htr, zero_smul,
    smul_zero]

private lemma exists_inner_eq_of_tangentialHessian_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {G : homogC2Submodule n}
    (hG0 : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      tangentialHessian G.val u.val = 0) :
    ∃ v : EuclideanSpace ℝ (Fin n), ∀ x : EuclideanSpace ℝ (Fin n), G.val x = ⟪v, x⟫ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨hG_diff, hG_hom⟩ := mem_homogC2Submodule_iff.mp G.property
  have hfderiv_sphere : ∀ u : Metric.sphere (0 : E) 1, fderiv ℝ (gradient G.val) u.val = 0 := by
    intro u; ext w
    let w_perp : (ℝ ∙ u.val)ᗮ := (ℝ ∙ u.val)ᗮ.orthogonalProjectionOnto w
    have hw_decomp : w = (w_perp : E) + ⟪u.val, w⟫ • u.val := by
      have hsub : w - ⟪u.val, w⟫ • u.val ∈ (ℝ ∙ u.val)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
          mul_one, sub_self]
      have h1 := (ℝ ∙ u.val)ᗮ.starProjection_eq_self_iff.mpr hsub
      have hu_orth : u.val ∈ (ℝ ∙ u.val)ᗮᗮ :=
        Submodule.le_orthogonal_orthogonal (ℝ ∙ u.val) (Submodule.mem_span_singleton_self u.val)
      rw [map_sub, map_smul, (ℝ ∙ u.val)ᗮ.starProjection_apply_eq_zero_iff.mpr hu_orth,
        smul_zero, sub_zero] at h1
      change w = (ℝ ∙ u.val)ᗮ.starProjection w + _; rw [h1]; abel
    rw [hw_decomp, map_add, map_smul,
      ← coe_tangentialHessian_eq hG_diff hG_hom (sphere_val_ne_zero u) w_perp,
      hG0 u, LinearMap.zero_apply, Submodule.coe_zero,
      fderiv_gradient_self hG_diff hG_hom (sphere_val_ne_zero u), smul_zero, add_zero, zero_apply]
  have hfderiv_compl : ({0}ᶜ : Set E).EqOn (fderiv ℝ (gradient G.val)) 0 := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx
    let u : Metric.sphere (0 : E) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx0)⟩
    have hx_eq : x = ‖x‖ • u.val := by
      simp [u, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx0).ne']
    rw [hx_eq, fderiv_gradient_smul_of_pos hG_diff hG_hom (sphere_val_ne_zero u)
      (norm_pos_iff.mpr hx0), hfderiv_sphere u, smul_zero, Pi.zero_apply]
  have hgrad_diff : DifferentiableOn ℝ (gradient G.val) ({0}ᶜ : Set E) := fun x hx ↦
    (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp x
      (((hG_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
        le_rfl).differentiableAt one_ne_zero)).differentiableWithinAt
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank ℝ E, finrank_euclideanSpace_fin]; exact_mod_cast hn
  obtain ⟨v, hv⟩ := isClosed_singleton.isOpen_compl.exists_is_const_of_fderiv_eq_zero
    (isConnected_compl_singleton_of_one_lt_rank hrank (0 : E)).isPreconnected
    hgrad_diff hfderiv_compl
  refine ⟨v, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; rw [apply_zero_of_mem_homogC2Submodule G.property, inner_zero_right]
  · rw [← inner_gradient_self_eq hG_diff hG_hom hx, hv x hx]

/-- The tangential Hessian of a linear form `x ↦ ⟪v, x⟫` vanishes identically. -/
@[simp, grind =]
theorem tangentialHessian_inner_left_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v u : E) :
    tangentialHessian (fun x : E ↦ ⟪v, x⟫) u = 0 := by
  ext w
  rw [tangentialHessian_apply, show gradient (fun x : E ↦ ⟪v, x⟫) = fun _ ↦ v from
    funext fun _ ↦
      (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ E v).hasFDerivAt).gradient,
    fderiv_const_apply, zero_apply, map_zero]
  rfl

/-- Pairing any `F ∈ homogC2Submodule n` against a linear form `x ↦ ⟪v, x⟫` in
`mixedC2BilinForm` with `C²_+` parameter bodies vanishes (`2 ≤ n`). -/
theorem mixedC2BilinForm_inner_left_eq_zero_of_isC2Plus {n : ℕ} (hn : 2 ≤ n)
    {A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))} (hA : ∀ r, (A r).IsC2Plus)
    (v : EuclideanSpace ℝ (Fin n)) (F : homogC2Submodule n) :
    mixedC2BilinForm hn A F ⟨fun x ↦ ⟪v, x⟫, inner_left_mem_homogC2Submodule v⟩ = 0 := by
  rw [mixedC2BilinForm_eq_integral_of_isC2Plus hn hA F _]
  have hint0 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      F.val u.val * LinearMap.mixedDiscriminant (fun j ↦
        let idx := finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n) u) j
        if h0 : idx.val = 0 then tangentialHessian (fun x ↦ ⟪v, x⟫) u.val
        else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.zero_apply]
    let j₀ : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) :=
      ⟨0, by rw [finrank_orth_span_sphere (by omega : 1 ≤ n) u]; omega⟩
    let f : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) → (ℝ ∙ u.val)ᗮ →ₗ[ℝ] (ℝ ∙ u.val)ᗮ := fun j ↦
      let idx := finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n) u) j
      if h0 : idx.val = 0 then tangentialHessian (fun x ↦ ⟪v, x⟫) u.val
      else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val
    have hf0 : f j₀ = 0 := by simp [f, j₀]
    change F.val u.val * LinearMap.mixedDiscriminant f = 0
    rw [← Function.update_eq_self j₀ f, hf0, LinearMap.mixedDiscriminant_update_zero, mul_zero]
  rw [hint0, mul_zero]

end Preliminaries

/-! ### Section 2: `localAFTuple`, Newton-tensor identities, and local Aleksandrov–Fenchel -/

section LocalAleksandrovFenchel

/-- The `(n - 2)`-tuple `(K[k - 1], closedUnitBall (EuclideanSpace ℝ (Fin n))[n - 1 - k])` of
convex bodies in `EuclideanSpace ℝ (Fin n)` underlying the `k`-th local Aleksandrov–Fenchel
bilinear form. -/
def localAFTuple {n : ℕ} (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun r ↦ if r.val < k - 1 then K else closedUnitBall (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `ConvexBody.localAFTuple`. -/
theorem localAFTuple_def {n : ℕ} (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    localAFTuple k K =
      fun r ↦ if r.val < k - 1 then K else closedUnitBall (EuclideanSpace ℝ (Fin n)) := by rfl

/-- Pointwise evaluation of `ConvexBody.localAFTuple`. -/
@[simp, grind =]
theorem localAFTuple_apply {n : ℕ} (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (r : Fin (n - 2)) :
    localAFTuple k K r =
      if r.val < k - 1 then K else closedUnitBall (EuclideanSpace ℝ (Fin n)) := by rfl

/-- Every entry of `localAFTuple k K` is `C²_+` whenever `K` is `C²_+`. -/
theorem isC2Plus_localAFTuple {n : ℕ} (k : ℕ) {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : K.IsC2Plus) (r : Fin (n - 2)) : (localAFTuple k K r).IsC2Plus := by
  rw [localAFTuple_apply]; split_ifs; · exact hK
  exact isC2Plus_closedUnitBall n

/-- Every entry of `localAFTuple k K` contains `0` in its interior whenever `K` does. -/
theorem zero_mem_interior_localAFTuple {n : ℕ} (k : ℕ)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (r : Fin (n - 2)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (localAFTuple k K r : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [localAFTuple_apply]; split_ifs; · exact h0
  exact zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall

/-- For `1 ≤ n`, `k ≤ n - 1`, and a `C²_+` convex body `K`, the `k`-th elementary symmetric
curvature `u ↦ LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1)` is continuous on
`S^{n-1}`. -/
theorem continuous_elemSymm_tangentialHessian {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hkn : k ≤ n - 1)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)) := by
  let tup : Fin (n - 1) → homogC2Submodule n := fun i ↦
    if i.val < k then ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
    else ⟨(closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun,
      unitBall_innerSupportFun_mem_homogC2Submodule n⟩
  refine ((continuous_const (y := (((n - 1).choose k : ℝ))).mul
    (continuous_mixedDiscriminant_homogC2 hn tup)).congr fun u ↦ ?_)
  simp only [Pi.mul_apply]
  have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = n - 1 := finrank_orth_span_sphere hn u
  rw [LinearMap.elemSymm_of_le (by omega : k ≤ Module.finrank ℝ (ℝ ∙ u.val)ᗮ),
    show ((Module.finrank ℝ (ℝ ∙ u.val)ᗮ).choose k : ℝ) = ((n - 1).choose k : ℝ) by rw [hdim]]
  congr 1; refine congrArg LinearMap.mixedDiscriminant (funext fun j ↦ ?_)
  have hj := j.isLt; change tangentialHessian (tup ⟨j.val, by omega⟩).val u.val = _
  dsimp only [tup]; split_ifs
  · rfl
  · rw [tangentialHessian_closedUnitBall]

/-- Spherical Newton-tensor trace representation of `mixedC2BilinForm` at `localAFTuple k K`:
for `2 ≤ n`, `1 ≤ k ≤ n - 1`, `K.IsC2Plus`, and `F, G ∈ homogC2Submodule n`,
`n * k * \binom{n - 1}{k} * mixedC2BilinForm (localAFTuple k K) F G =
  ∫_{S^{n-1}} F(u) tr(S_k(A[h_K](u)) ∘ A[G](u)) dσ(u)`. -/
theorem mixedC2BilinForm_localAFTuple_eq_trace {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (F G : homogC2Submodule n) :
    ((n : ℝ) * (k : ℝ) * ((n - 1).choose k : ℝ)) *
        mixedC2BilinForm hn (localAFTuple k K) F G =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
          (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
            tangentialHessian G.val u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mixedC2BilinForm_eq_integral_of_isC2Plus hn (isC2Plus_localAFTuple k hK) F G, ← mul_assoc,
    show ((n : ℝ) * (k : ℝ) * ((n - 1).choose k : ℝ)) * (n : ℝ)⁻¹ =
      (k : ℝ) * ((n - 1).choose k : ℝ) by field_simp [hn0],
    ← integral_const_mul ((k : ℝ) * ((n - 1).choose k : ℝ))]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = n - 1 := finrank_orth_span_sphere hn1 u
  have hsym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
  rw [hsym.trace_newtonTensor_comp hk1 (by omega : k ≤ Module.finrank ℝ (ℝ ∙ u.val)ᗮ)
    (tangentialHessian G.val u.val),
    show ((Module.finrank ℝ (ℝ ∙ u.val)ᗮ).choose k : ℝ) = ((n - 1).choose k : ℝ) by rw [hdim]]
  have htuple : (fun j : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) ↦
      let idx := finCongr (finrank_orth_span_sphere hn1 u) j
      if h0 : idx.val = 0 then tangentialHessian G.val u.val
      else tangentialHessian (localAFTuple k K ⟨idx.val - 1, by omega⟩).innerSupportFun u.val) =
    fun j ↦ if j.val = 0 then tangentialHessian G.val u.val
      else if j.val < k then tangentialHessian K.innerSupportFun u.val else LinearMap.id := by
    funext j; have hj := j.isLt
    change (if h0 : j.val = 0 then tangentialHessian G.val u.val
      else tangentialHessian (localAFTuple k K ⟨j.val - 1, by omega⟩).innerSupportFun u.val) = _
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, localAFTuple_apply]
      by_cases hjk : j.val < k
      · simp [hjk, show j.val - 1 < k - 1 by omega]
      · simp [hjk, show ¬(j.val - 1 < k - 1) by omega, tangentialHessian_closedUnitBall]
  rw [htuple]; ring

/-- Pairing `F ∈ homogC2Submodule n` against `K.innerSupportFun` in
`mixedC2BilinForm (localAFTuple k K)` yields the `σ_k`-weighted spherical integral of `F`:
`n * \binom{n - 1}{k} * mixedC2BilinForm (localAFTuple k K) F h_K =
  ∫_{S^{n-1}} F(u) σ_k(u) dσ(u)`. -/
theorem mixedC2BilinForm_localAFTuple_right_innerSupportFun {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (F : homogC2Submodule n) :
    ((n : ℝ) * ((n - 1).choose k : ℝ)) *
        mixedC2BilinForm hn (localAFTuple k K) F
          ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩ =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine mul_left_cancel₀ hk0 ?_
  let hK_sub : homogC2Submodule n := ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
  rw [show (k : ℝ) * (((n : ℝ) * ((n - 1).choose k : ℝ)) *
        mixedC2BilinForm hn (localAFTuple k K) F hK_sub) =
      ((n : ℝ) * (k : ℝ) * ((n - 1).choose k : ℝ)) *
        mixedC2BilinForm hn (localAFTuple k K) F hK_sub by ring,
    mixedC2BilinForm_localAFTuple_eq_trace hn hk1 hkn hK F hK_sub, ← integral_const_mul (k : ℝ)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only [hK_sub]
  have hsym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
  rw [← LinearMap.commute_newtonTensor, hsym.trace_comp_newtonTensor]; ring

/-- Symmetry (self-adjointness) of the spherical Newton-tensor tangential-Hessian pairing on
`homogC2Submodule n` (`2 ≤ n`, `1 ≤ k ≤ n - 1`, `K.IsC2Plus`). -/
theorem integral_mul_trace_newtonTensor_tangentialHessian_comm {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (F G : homogC2Submodule n) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
          (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
            tangentialHessian G.val u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        G.val u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
          (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
            tangentialHessian F.val u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [← mixedC2BilinForm_localAFTuple_eq_trace hn hk1 hkn hK F G,
    ← mixedC2BilinForm_localAFTuple_eq_trace hn hk1 hkn hK G F,
    (mixedC2BilinForm_isSymm hn (localAFTuple k K)).eq F G]

/-- Integrating `h_K(u) * tr(S_k(A[h_K](u)) ∘ A[F](u))` over `S^{n-1}` equals
`k * ∫_{S^{n-1}} F(u) σ_k(A[h_K](u)) dσ(u)` (`2 ≤ n`, `1 ≤ k ≤ n - 1`, `K.IsC2Plus`). -/
theorem integral_innerSupportFun_mul_trace_newtonTensor_tangentialHessian {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (F : homogC2Submodule n) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
          (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
            tangentialHessian F.val u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      (k : ℝ) * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let hK_sub : homogC2Submodule n := ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
  rw [← mixedC2BilinForm_localAFTuple_eq_trace hn hk1 hkn hK hK_sub F,
    (mixedC2BilinForm_isSymm hn (localAFTuple k K)).eq hK_sub F,
    ← mixedC2BilinForm_localAFTuple_right_innerSupportFun hn hk1 hkn hK F]; ring

/-- For `1 ≤ n`, `k ≤ n - 1`, and a `C²_+` convex body `K` with `0 ∈ interior K`, the `σ_k`-moment
`∫_{S^{n-1}} h_K(u) σ_k(A[h_K](u)) dσ(u)` is strictly positive. -/
theorem integral_innerSupportFun_mul_elemSymm_pos {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n - 1)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  refine integral_toSphere_pos_of_continuous_of_pos hn
    ((continuous_homogC2_sphere ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩).mul
      (continuous_elemSymm_tangentialHessian hn hkn hK)) fun u ↦ ?_
  have hsym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
  have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = n - 1 := finrank_orth_span_sphere hn u
  refine mul_pos (innerSupportFun_pos_of_zero_mem_interior h0 u)
    (hsym.elemSymm_pos_of_pos (fun v hv ↦ ?_) (by omega))
  rw [real_inner_comm]; exact hK.tangentialHessian_pos u hv

/-- Every linear function `u ↦ ⟪v, u⟫` is orthogonal on `S^{n-1}` to the `k`-th elementary
symmetric curvature `σ_k(A[h_K](u))` of a `C²_+` convex body `K` (`1 ≤ n`, arbitrary `k : ℕ`). -/
theorem integral_inner_mul_elemSymm_tangentialHessian_eq_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪v, u.val⟫ * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  rcases eq_zero_or_pos k with rfl | hk_pos
  · simp only [LinearMap.elemSymm_zero, mul_one]
    let negIso : E ≃ₗᵢ[ℝ] E := { toLinearEquiv := LinearEquiv.neg ℝ, norm_map' := norm_neg }
    have hinv := integral_toSphere_linearIsometryEquiv negIso (f := fun u : S ↦ ⟪v, u.val⟫)
      ((innerSL ℝ v).continuous.comp continuous_subtypeVal)
    have hneg : (∫ u : S, ⟪v, negIso u.val⟫ ∂(volume : Measure E).toSphere) =
        -(∫ u : S, ⟪v, u.val⟫ ∂(volume : Measure E).toSphere) := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun u ↦ inner_neg_right v u.val)
    dsimp only at hinv; linarith
  · rcases le_or_gt k (n - 1) with hkn | hgt
    · have hn2 : 2 ≤ n := by omega
      let Lv : homogC2Submodule n := ⟨fun x ↦ ⟪v, x⟫, inner_left_mem_homogC2Submodule v⟩
      let hK_sub : homogC2Submodule n :=
        ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
      rw [← mixedC2BilinForm_localAFTuple_right_innerSupportFun hn2 hk_pos hkn hK Lv,
        (mixedC2BilinForm_isSymm hn2 (localAFTuple k K)).eq Lv hK_sub,
        mixedC2BilinForm_inner_left_eq_zero_of_isC2Plus hn2 (isC2Plus_localAFTuple k hK) v hK_sub,
        mul_zero]
    · refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
      simp only [Pi.zero_apply]
      have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = n - 1 := finrank_orth_span_sphere hn u
      rw [LinearMap.elemSymm_of_gt (by omega), mul_zero]

/-- **Sharp Local Aleksandrov–Fenchel Inequality**: for `2 ≤ n`, `1 ≤ k ≤ n - 1`, a `C²_+` convex
body `K` in `EuclideanSpace ℝ (Fin n)`, and any positively `1`-homogeneous `C²` function
`F ∈ homogC2Submodule n`,
$$\left(\int_{S^{n-1}} h_K(u)\, \sigma_k(u)\, d\sigma(u)\right) \cdot
  \left(\frac{1}{k} \int_{S^{n-1}} F(u)\,
    \mathrm{tr}\bigl(S_k(A[h_K](u)) \circ A[F](u)\bigr)\, d\sigma(u)\right)
  \le \left(\int_{S^{n-1}} F(u)\, \sigma_k(u)\, d\sigma(u)\right)^2.$$ -/
theorem local_aleksandrovFenchel_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (F : homogC2Submodule n) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
      ((k : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
          (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
            tangentialHessian F.val u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ≤
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ^ 2 := by
  let hK_sub : homogC2Submodule n := ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mixedC2BilinForm_localAFTuple_right_innerSupportFun hn hk1 hkn hK hK_sub,
    ← mixedC2BilinForm_localAFTuple_eq_trace hn hk1 hkn hK F F,
    ← mixedC2BilinForm_localAFTuple_right_innerSupportFun hn hk1 hkn hK F,
    show (k : ℝ)⁻¹ * (((n : ℝ) * (k : ℝ) * ((n - 1).choose k : ℝ)) *
        mixedC2BilinForm hn (localAFTuple k K) F F) =
      ((n : ℝ) * ((n - 1).choose k : ℝ)) * mixedC2BilinForm hn (localAFTuple k K) F F by
      field_simp [hk0]]
  convert mul_le_mul_of_nonneg_left
    (mixedC2BilinForm_mul_self_le_sq_innerSupportFun hn (localAFTuple k K) F hK)
    (sq_nonneg ((n : ℝ) * ((n - 1).choose k : ℝ))) using 1 <;> ring

private lemma mdTuple_eq_dite {W : Type*} [AddCommGroup W] [Module ℝ W]
    (X Y : W →ₗ[ℝ] W) (P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W)
    (j : Fin (Module.finrank ℝ W)) :
    LinearMap.mdTuple X Y P j =
      if hj0 : j.val = 0 then X
      else if hj1 : j.val = 1 then Y
      else P ⟨j.val - 2, by have := j.isLt; omega⟩ := by
  split_ifs with hj0 hj1
  · rw [show j = ⟨0, by have := j.isLt; omega⟩ from Fin.ext hj0, LinearMap.mdTuple_zero]
  · rw [show j = ⟨1, by have := j.isLt; omega⟩ from Fin.ext hj1, LinearMap.mdTuple_one]
  · let r : Fin (Module.finrank ℝ W - 2) := ⟨j.val - 2, by have := j.isLt; omega⟩
    have hj : j = ⟨r.val + 2, by dsimp [r]; have := j.isLt; omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [show (⟨j.val - 2, _⟩ : Fin _) = r from rfl, hj, LinearMap.mdTuple_add_two]

private lemma radical_tangentialHessian_eq_zero {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {G : homogC2Submodule n}
    (hrad : ∀ H : homogC2Submodule n, mixedC2BilinForm hn (localAFTuple k K) H G = 0) :
    ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, tangentialHessian G.val u.val = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have hn1 : 1 ≤ n := by omega
  let A := localAFTuple k K
  have hA : ∀ r, (A r).IsC2Plus := isC2Plus_localAFTuple k hK
  let g : S → ℝ := fun u ↦ LinearMap.mixedDiscriminant (fun j ↦
    let idx := finCongr (finrank_orth_span_sphere hn1 u) j
    if h0 : idx.val = 0 then tangentialHessian G.val u.val
    else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val)
  have hg_cont : Continuous g := by
    let tup : Fin (n - 1) → homogC2Submodule n := fun i ↦
      if hi : i.val = 0 then G
      else ⟨(A ⟨i.val - 1, by omega⟩).innerSupportFun, (hA _).innerSupportFun_mem_homogC2Submodule⟩
    exact (continuous_mixedDiscriminant_homogC2 hn1 tup).congr fun u ↦
      congrArg LinearMap.mixedDiscriminant (funext fun j ↦ by
        have hdim := finrank_orth_span_sphere hn1 u
        have hj := j.isLt
        change tangentialHessian (tup ⟨j.val, by omega⟩).val u.val =
          if h0 : j.val = 0 then tangentialHessian G.val u.val
          else tangentialHessian (A ⟨j.val - 1, by omega⟩).innerSupportFun u.val
        dsimp only [tup]; split_ifs <;> rfl)
  have hg_zero : ∀ u : S, g u = 0 :=
    eq_zero_of_forall_homogC2_integral_mul_eq_zero hn1 hg_cont fun H ↦ by
      have hH := hrad H
      rw [mixedC2BilinForm_eq_integral_of_isC2Plus hn hA H G] at hH
      exact (mul_eq_zero.mp hH).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  rcases eq_or_lt_of_le hn with rfl | hn3
  · intro u
    have hk_eq : k = 1 := by omega
    subst hk_eq
    have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = 1 := finrank_orth_span_sphere (by decide : 1 ≤ 2) u
    have hsym := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero u)
    have htr : LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ (tangentialHessian G.val u.val) = 0 := by
      have h1 := hsym.trace_newtonTensor_comp (by decide : 1 ≤ 1) (by omega)
        (tangentialHessian G.val u.val)
      rw [LinearMap.newtonTensor_one, LinearMap.id_comp] at h1
      have heq_tup : (fun j : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) ↦
          if j.val = 0 then tangentialHessian G.val u.val
          else if j.val < 1 then tangentialHessian K.innerSupportFun u.val else LinearMap.id) =
        fun j ↦
          let idx := finCongr (finrank_orth_span_sphere (by decide : 1 ≤ 2) u) j
          if h0 : idx.val = 0 then tangentialHessian G.val u.val
          else tangentialHessian (A ⟨idx.val - 1, by omega⟩).innerSupportFun u.val := by
        funext j
        have hj0 : j.val = 0 := by have := j.isLt; omega
        change (if j.val = 0 then _ else _) = (if h0 : j.val = 0 then _ else _)
        simp [hj0]
      rw [heq_tup] at h1; change _ = _ * g u at h1
      rw [hg_zero u, mul_zero] at h1; exact h1
    exact linearMap_eq_zero_of_finrank_eq_one_of_trace_eq_zero hdim htr
  · let L : ConvexBody E := A ⟨0, by omega⟩
    have hL : L.IsC2Plus := hA ⟨0, by omega⟩
    have h0L : (0 : E) ∈ interior (L : Set E) := zero_mem_interior_localAFTuple k h0 ⟨0, by omega⟩
    let P_body : Fin (n - 3) → ConvexBody E := fun r ↦ A ⟨r.val + 1, by omega⟩
    have hP_c2 : ∀ r, (P_body r).IsC2Plus := fun r ↦ hA ⟨r.val + 1, by omega⟩
    let P_op (u : S) : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ - 2) → (ℝ ∙ u.val)ᗮ →ₗ[ℝ] (ℝ ∙ u.val)ᗮ :=
      fun r ↦ tangentialHessian
        (P_body ⟨r.val, Nat.lt_of_lt_of_eq r.isLt
          (by rw [finrank_orth_span_sphere hn1 u]; omega)⟩).innerSupportFun u.val
    have hP_sym (u : S) (r : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ - 2)) : (P_op u r).IsSymmetric :=
      tangentialHessian_isSymmetric (isC2Plus_iff.mp (hP_c2 _)).1 (sphere_val_ne_zero u)
    have hP_pos (u : S) (r : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ - 2)) (v : (ℝ ∙ u.val)ᗮ)
        (hv : v ≠ 0) :
        0 < ⟪v, P_op u r v⟫ := by rw [real_inner_comm]; exact (hP_c2 _).tangentialHessian_pos u hv
    let d_XL (u : S) : ℝ := LinearMap.mixedDiscriminant
      (LinearMap.mdTuple (tangentialHessian G.val u.val) (tangentialHessian L.innerSupportFun u.val)
        (P_op u))
    let d_LL (u : S) : ℝ := LinearMap.mixedDiscriminant
      (LinearMap.mdTuple (tangentialHessian L.innerSupportFun u.val)
        (tangentialHessian L.innerSupportFun u.val) (P_op u))
    let d_XX (u : S) : ℝ := LinearMap.mixedDiscriminant
      (LinearMap.mdTuple (tangentialHessian G.val u.val) (tangentialHessian G.val u.val) (P_op u))
    have hmd_XL (u : S) : d_XL u = g u := by
      have hdim := finrank_orth_span_sphere hn1 u
      refine congrArg LinearMap.mixedDiscriminant (funext fun j ↦ ?_)
      have hj := j.isLt; rw [mdTuple_eq_dite]
      change (if hj0 : j.val = 0 then tangentialHessian G.val u.val
        else if hj1 : j.val = 1 then tangentialHessian L.innerSupportFun u.val
        else P_op u ⟨j.val - 2, _⟩) =
        (if h0 : j.val = 0 then tangentialHessian G.val u.val
        else tangentialHessian (A ⟨j.val - 1, by omega⟩).innerSupportFun u.val)
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · by_cases hj1 : j.val = 1
        · simp [hj1, L]
        · simp only [hj0, hj1, ↓reduceDIte, P_op, P_body]; congr 3; apply Fin.ext; dsimp; omega
    have hLL_pos (u : S) : 0 < d_LL u := LinearMap.mixedDiscriminant_pos_of_isSymmetric_pos
      (fun j ↦ by
        rw [mdTuple_eq_dite]; split_ifs
        · exact tangentialHessian_isSymmetric (isC2Plus_iff.mp hL).1 (sphere_val_ne_zero u)
        · exact tangentialHessian_isSymmetric (isC2Plus_iff.mp hL).1 (sphere_val_ne_zero u)
        · exact hP_sym u _)
      (fun j v hv ↦ by
        rw [mdTuple_eq_dite]; split_ifs
        · exact hL.tangentialHessian_pos u hv
        · exact hL.tangentialHessian_pos u hv
        · rw [real_inner_comm]; exact hP_pos u _ v hv)
    have hXX_nonpos (u : S) : d_XX u ≤ 0 := by
      have hdim : 2 ≤ Module.finrank ℝ (ℝ ∙ u.val)ᗮ := by
        rw [finrank_orth_span_sphere hn1 u]; omega
      have hle := LinearMap.mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef hdim
        (X := tangentialHessian G.val u.val) (Y := tangentialHessian L.innerSupportFun u.val)
        (P := P_op u)
        (tangentialHessian_isSymmetric (mem_homogC2Submodule_iff.mp G.property).1
          (sphere_val_ne_zero u))
        (tangentialHessian_isSymmetric (isC2Plus_iff.mp hL).1 (sphere_val_ne_zero u))
        (fun v ↦ by
          by_cases hv : v = 0; · subst hv; simp
          · rw [real_inner_comm]; exact (hL.tangentialHessian_pos u hv).le)
        (fun r ↦ ⟨hP_sym u r, fun v ↦ by
          by_cases hv : v = 0; · subst hv; simp
          · exact (hP_pos u r v hv).le⟩)
      change d_XX u * d_LL u ≤ d_XL u ^ 2 at hle
      rw [hmd_XL u, hg_zero u, sq, mul_zero] at hle
      exact nonpos_of_mul_nonpos_left hle (hLL_pos u)
    let L_sub : homogC2Submodule n := ⟨L.innerSupportFun, hL.innerSupportFun_mem_homogC2Submodule⟩
    let H_swap : Fin (n - 2) → homogC2Submodule n := fun r ↦
      if hr : r.val = 0 then G
      else ⟨(A r).innerSupportFun, (hA r).innerSupportFun_mem_homogC2Submodule⟩
    have hint_XX_zero :
        ∫ u : S, L.innerSupportFun u.val * d_XX u ∂(volume : Measure E).toSphere = 0 := by
      have hcomm := integral_mul_mixedDiscriminant_tangentialHessian_comm hn G L_sub H_swap
      have hGG : ∫ u : S, G.val u.val * LinearMap.mixedDiscriminant (fun j ↦
          let idx := finCongr (finrank_orth_span_sphere hn1 u) j
          if h0 : idx.val = 0 then tangentialHessian L_sub.val u.val
          else tangentialHessian (H_swap ⟨idx.val - 1, by omega⟩).val u.val)
          ∂(volume : Measure E).toSphere = 0 := by
        have hBGG := hrad G
        rw [mixedC2BilinForm_eq_integral_of_isC2Plus hn hA G G] at hBGG
        rw [← (mul_eq_zero.mp hBGG).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only; congr 1
        have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = n - 1 := finrank_orth_span_sphere hn1 u
        let j₀ : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) := ⟨0, by omega⟩
        let j₁ : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) := ⟨1, by omega⟩
        rw [← LinearMap.mixedDiscriminant_comp_perm _ (Equiv.swap j₀ j₁)]
        refine congrArg LinearMap.mixedDiscriminant (funext fun j ↦ ?_)
        have hj := j.isLt; rw [Function.comp_apply]
        by_cases hj0 : j = j₀
        · rw [hj0, Equiv.swap_apply_left]
          change (if h0 : (1 : ℕ) = 0 then _ else tangentialHessian (H_swap ⟨0, _⟩).val u.val) =
            (if h0 : (0 : ℕ) = 0 then _ else _); simp [H_swap]
        · by_cases hj1 : j = j₁
          · rw [hj1, Equiv.swap_apply_right]
            change (if h0 : (0 : ℕ) = 0 then tangentialHessian L_sub.val u.val else _) =
              (if h0 : (1 : ℕ) = 0 then _ else tangentialHessian (A ⟨0, _⟩).innerSupportFun u.val)
            simp [L_sub, L]
          · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
            have hne0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hne1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            have hm1 : j.val - 1 ≠ 0 := by omega
            change (if h0 : j.val = 0 then _
                else tangentialHessian (H_swap ⟨j.val - 1, _⟩).val u.val) =
              (if h0 : j.val = 0 then _ else _); simp [hne0, H_swap, hm1]
      rw [hGG] at hcomm
      refine (integral_congr_ae (ae_of_all _ fun u ↦ ?_)).trans hcomm.symm
      have hdim := finrank_orth_span_sphere hn1 u
      dsimp only [L_sub, d_XX]; congr 1
      refine congrArg LinearMap.mixedDiscriminant (funext fun j ↦ ?_)
      have hj := j.isLt; rw [mdTuple_eq_dite]
      change _ = (if h0 : j.val = 0 then tangentialHessian G.val u.val
        else tangentialHessian (H_swap ⟨j.val - 1, by omega⟩).val u.val)
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · by_cases hj1 : j.val = 1
        · simp [hj1, H_swap]
        · have hm1 : j.val - 1 ≠ 0 := by omega
          simp only [hj0, hj1, ↓reduceDIte, P_op, P_body, H_swap, hm1]
          congr 3; apply Fin.ext; dsimp; omega
    have hcont_XX : Continuous (fun u : S ↦ L.innerSupportFun u.val * d_XX u) := by
      let tup : Fin (n - 1) → homogC2Submodule n := fun i ↦
        if hi0 : i.val = 0 then G else if hi1 : i.val = 1 then G
        else ⟨(A ⟨i.val - 1, by omega⟩).innerSupportFun,
          (hA _).innerSupportFun_mem_homogC2Submodule⟩
      refine (continuous_homogC2_sphere L_sub).mul
        ((continuous_mixedDiscriminant_homogC2 hn1 tup).congr fun u ↦ ?_)
      have hdim := finrank_orth_span_sphere hn1 u
      refine congrArg LinearMap.mixedDiscriminant (funext fun j ↦ ?_)
      have hj := j.isLt; rw [mdTuple_eq_dite]
      change tangentialHessian (tup ⟨j.val, by omega⟩).val u.val =
        if hj0 : j.val = 0 then _ else if hj1 : j.val = 1 then _ else _
      dsimp only [tup]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · by_cases hj1 : j.val = 1
        · simp [hj1]
        · simp only [hj0, hj1, ↓reduceDIte, P_op, P_body]; congr 3; apply Fin.ext; dsimp; omega
    have hXX_eq_zero : ∀ u : S, d_XX u = 0 := by
      have hneg := eq_zero_of_continuous_of_nonneg_of_integral_toSphere_eq_zero hn1 hcont_XX.neg
        (fun u ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (innerSupportFun_pos_of_zero_mem_interior h0L u).le (hXX_nonpos u)))
        (by change ∫ u : S, -(L.innerSupportFun u.val * d_XX u) ∂(volume : Measure E).toSphere = 0
            rw [integral_neg, hint_XX_zero, neg_zero])
      exact fun u ↦ (mul_eq_zero.mp (neg_eq_zero.mp (hneg u))).resolve_left
        (innerSupportFun_pos_of_zero_mem_interior h0L u).ne'
    intro u
    have hdim : 2 ≤ Module.finrank ℝ (ℝ ∙ u.val)ᗮ := by
      rw [finrank_orth_span_sphere hn1 u]; omega
    have heq_iff := LinearMap.mixedDiscriminant_mdTuple_mul_eq_sq_iff hdim
      (X := tangentialHessian G.val u.val) (H := tangentialHessian L.innerSupportFun u.val)
      (P := P_op u)
      (tangentialHessian_isSymmetric (mem_homogC2Submodule_iff.mp G.property).1
        (sphere_val_ne_zero u))
      (tangentialHessian_isSymmetric (isC2Plus_iff.mp hL).1 (sphere_val_ne_zero u))
      (fun v hv ↦ by rw [real_inner_comm]; exact hL.tangentialHessian_pos u hv)
      (fun r ↦ ⟨hP_sym u r, hP_pos u r⟩)
    obtain ⟨c, hc⟩ := heq_iff.mp (by
      change d_XX u * d_LL u = d_XL u ^ 2
      rw [hXX_eq_zero u, zero_mul, hmd_XL u, hg_zero u, sq, mul_zero])
    have hXL_smul :
        LinearMap.mixedDiscriminant
          (LinearMap.mdTuple (c • tangentialHessian L.innerSupportFun u.val)
            (tangentialHessian L.innerSupportFun u.val) (P_op u)) = c * d_LL u := by
      let j₀ : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) := ⟨0, by omega⟩
      have hupd (X : (ℝ ∙ u.val)ᗮ →ₗ[ℝ] (ℝ ∙ u.val)ᗮ) :
          LinearMap.mdTuple X (tangentialHessian L.innerSupportFun u.val) (P_op u) =
            Function.update
              (LinearMap.mdTuple (tangentialHessian L.innerSupportFun u.val)
                (tangentialHessian L.innerSupportFun u.val) (P_op u)) j₀ X := by
        funext j; by_cases hj : j = j₀
        · subst hj; simp [j₀]
        · rw [Function.update_of_ne hj, mdTuple_eq_dite, mdTuple_eq_dite]
          have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [hj0]
      rw [hupd (c • _), LinearMap.mixedDiscriminant_update_smul, ← hupd]
    have hc0 : c = 0 := by
      have h0_eq : d_XL u = 0 := (hmd_XL u).trans (hg_zero u)
      dsimp only [d_XL] at h0_eq
      rw [hc, hXL_smul] at h0_eq
      exact (mul_eq_zero.mp h0_eq).resolve_right (hLL_pos u).ne'
    rw [hc, hc0, zero_smul]

/-- **Equality Characterization in the Local Aleksandrov–Fenchel Inequality**: for `2 ≤ n`,
`1 ≤ k ≤ n - 1`, a `C²_+` convex body `K` in `EuclideanSpace ℝ (Fin n)` with `0 ∈ interior K`, and
`F ∈ homogC2Submodule n`, equality holds in `local_aleksandrovFenchel_le` if and only if there
exist `v : EuclideanSpace ℝ (Fin n)` and `c : ℝ` such that
`F(u) = ⟪v, u⟫ + c h_K(u)` for every `u ∈ S^{n-1}`. -/
theorem local_aleksandrovFenchel_eq_iff {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (F : homogC2Submodule n) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
      ((k : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
          (LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.val) ∘ₗ
            tangentialHessian F.val u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val * LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ^ 2 ↔
    ∃ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F.val u.val = ⟪v, u.val⟫ + c * K.innerSupportFun u.val := by
  let B := mixedC2BilinForm hn (localAFTuple k K)
  have hB_symm : B.IsSymm := mixedC2BilinForm_isSymm hn (localAFTuple k K)
  let hK_sub : homogC2Submodule n := ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC_pos : 0 < (n : ℝ) * ((n - 1).choose k : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  have h1 := mixedC2BilinForm_localAFTuple_right_innerSupportFun hn hk1 hkn hK hK_sub
  have h2 := mixedC2BilinForm_localAFTuple_eq_trace hn hk1 hkn hK F F
  have h3 := mixedC2BilinForm_localAFTuple_right_innerSupportFun hn hk1 hkn hK F
  rw [← h1, ← h2, ← h3,
    show (k : ℝ)⁻¹ * (((n : ℝ) * (k : ℝ) * ((n - 1).choose k : ℝ)) * B F F) =
      ((n : ℝ) * ((n - 1).choose k : ℝ)) * B F F by field_simp [hk0],
    show (((n : ℝ) * ((n - 1).choose k : ℝ)) * B hK_sub hK_sub) *
        (((n : ℝ) * ((n - 1).choose k : ℝ)) * B F F) =
      (((n : ℝ) * ((n - 1).choose k : ℝ)) * B F hK_sub) ^ 2 ↔
      B F F * B hK_sub hK_sub = B F hK_sub ^ 2 from
      ⟨fun heq ↦ mul_left_cancel₀ (pow_pos hC_pos 2).ne' (by linarith),
        fun heq ↦ by linear_combination ((n : ℝ) * ((n - 1).choose k : ℝ)) ^ 2 * heq⟩]
  constructor
  · intro heq
    have hBKK_pos : 0 < B hK_sub hK_sub := by
      have hpos := integral_innerSupportFun_mul_elemSymm_pos (by omega) hkn hK h0
      rw [← h1] at hpos
      exact pos_of_mul_pos_right hpos hC_pos.le
    let c : ℝ := B F hK_sub / B hK_sub hK_sub
    let G : homogC2Submodule n := F - c • hK_sub
    have hGK : B G hK_sub = 0 := by
      simp only [G, c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hBKK_pos.ne', sub_self]
    have hGG : B G G = 0 := by
      have hexp : B G G * B hK_sub hK_sub = 0 := by
        simp only [G, c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hB_symm.eq hK_sub F]
        have hnz := hBKK_pos.ne'
        field_simp [hnz]; linarith
      exact (mul_eq_zero.mp hexp).resolve_right hBKK_pos.ne'
    have horth : ∀ W : homogC2Submodule n, B W hK_sub = 0 → B W W ≤ 0 := fun W hW ↦ by
      have hle := mixedC2BilinForm_mul_self_le_sq_innerSupportFun hn (localAFTuple k K) W hK
      change B W W * B hK_sub hK_sub ≤ B W hK_sub ^ 2 at hle
      rw [hW, sq, mul_zero] at hle
      exact nonpos_of_mul_nonpos_left hle hBKK_pos
    have hrad : ∀ H : homogC2Submodule n, B H G = 0 := fun H ↦
      (hB_symm.eq H G).trans
        (hB_symm.eq_zero_of_nonpos_ker_of_self_eq_zero hBKK_pos horth hGK hGG H)
    obtain ⟨v, hv⟩ := exists_inner_eq_of_tangentialHessian_eq_zero hn
      (radical_tangentialHessian_eq_zero hn hk1 hkn hK h0 hrad)
    refine ⟨v, c, fun u ↦ ?_⟩
    have hu := hv u.val
    change F.val u.val - c * K.innerSupportFun u.val = ⟪v, u.val⟫ at hu
    linarith
  · rintro ⟨v, c, hF⟩
    let Lv : homogC2Submodule n := ⟨fun x ↦ ⟪v, x⟫, inner_left_mem_homogC2Submodule v⟩
    have hF_eq : F = Lv + c • hK_sub := homogC2Submodule_ext_sphere fun u ↦ hF u
    have hLv_right (H : homogC2Submodule n) : B H Lv = 0 :=
      mixedC2BilinForm_inner_left_eq_zero_of_isC2Plus hn (isC2Plus_localAFTuple k hK) v H
    have hLv_left (H : homogC2Submodule n) : B Lv H = 0 := (hB_symm.eq Lv H).trans (hLv_right H)
    rw [hF_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hLv_left, hLv_right]
    ring

end LocalAleksandrovFenchel

/-! ### Section 3: Concrete `[Nontrivial]` witnesses on the closed unit ball in `ℝ³` -/

section Witnesses

private def quadHarmonicThree : homogC2Submodule 3 :=
  let p : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  have hp_hom : p.IsHomogeneous 2 := ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow 2).sub
    ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow 2)
  ⟨MvPolynomial.homogPolyExt 2 p, mem_homogC2Submodule_iff.mpr
    ⟨MvPolynomial.contDiffOn_homogPolyExt 2 p,
      fun x _ hc ↦ MvPolynomial.homogPolyExt_smul_of_nonneg hp_hom x hc⟩⟩

/-- Concrete `[Nontrivial]` positive equality witness for `local_aleksandrovFenchel_le` on
`closedUnitBall (EuclideanSpace ℝ (Fin 3))`: for
`F(x) = ⟪single 0 1, x⟫ + 2 * (closedUnitBall _).innerSupportFun x` and `1 ≤ k ≤ 2`,
`F ≠ 0`, the right-hand side is strictly positive, and exact equality holds. -/
theorem local_aleksandrovFenchel_unitBall_three_eq_witness :
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let B : ConvexBody (EuclideanSpace ℝ (Fin 3)) := closedUnitBall (EuclideanSpace ℝ (Fin 3))
    let F : homogC2Submodule 3 := ⟨fun x ↦ ⟪v, x⟫, inner_left_mem_homogC2Submodule v⟩ +
      (2 : ℝ) • ⟨B.innerSupportFun, unitBall_innerSupportFun_mem_homogC2Submodule 3⟩
    F ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      0 < (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          F.val u.val * LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) ^ 2 ∧
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          B.innerSupportFun u.val *
            LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
        ((k : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          F.val u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
            (LinearMap.newtonTensor k (tangentialHessian B.innerSupportFun u.val) ∘ₗ
              tangentialHessian F.val u.val)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          F.val u.val * LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) ^ 2 := by
  intro v B F; refine ⟨fun h0 ↦ ?_, fun k hk1 hk2 ↦ ⟨?_, ?_⟩⟩
  · have hv_val : F.val v = 3 := by
      change ⟪v, v⟫ + 2 * B.innerSupportFun v = 3
      rw [real_inner_self_eq_norm_sq, innerSupportFun_closedUnitBall]
      simp [v, PiLp.norm_single]; norm_num
    have hzero : F.val v = 0 := by simp [h0]
    linarith
  · let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    let el (u : S) : ℝ := LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
    have hcont_el : Continuous el :=
      continuous_elemSymm_tangentialHessian (by decide : 1 ≤ 3) (by omega)
        (isC2Plus_closedUnitBall 3)
    have hint_F : (∫ u : S, F.val u.val * el u ∂σ) =
        2 * ∫ u : S, B.innerSupportFun u.val * el u ∂σ := by
      have hexp : (fun u : S ↦ F.val u.val * el u) =
          fun u : S ↦ ⟪v, u.val⟫ * el u + 2 * (B.innerSupportFun u.val * el u) := by
        funext u; change (⟪v, u.val⟫ + 2 * B.innerSupportFun u.val) * el u = _; ring
      rw [hexp, integral_add
        (continuous_integrable_toSphere (f := fun u : S ↦ ⟪v, u.val⟫ * el u)
          (((innerSL ℝ v).continuous.comp continuous_subtypeVal).mul hcont_el))
        (continuous_integrable_toSphere
          (f := fun u : S ↦ 2 * (B.innerSupportFun u.val * el u)) (continuous_const.mul
            ((continuous_homogC2_sphere ⟨B.innerSupportFun,
              unitBall_innerSupportFun_mem_homogC2Submodule 3⟩).mul hcont_el))),
        integral_inner_mul_elemSymm_tangentialHessian_eq_zero (by decide : 1 ≤ 3) k
          (isC2Plus_closedUnitBall 3) v, zero_add, integral_const_mul]
    change 0 < (∫ u : S, F.val u.val * el u ∂σ) ^ 2; rw [hint_F]
    exact sq_pos_of_pos (mul_pos zero_lt_two (integral_innerSupportFun_mul_elemSymm_pos
      (by decide : 1 ≤ 3) (by omega) (isC2Plus_closedUnitBall 3)
      (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall)))
  · exact (local_aleksandrovFenchel_eq_iff (by decide : 2 ≤ 3) hk1 (by omega)
      (isC2Plus_closedUnitBall 3) (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall)
      F).mpr ⟨v, 2, fun _ ↦ rfl⟩

/-- Concrete `[Nontrivial]` strict-inequality witness for `local_aleksandrovFenchel_le` on
`closedUnitBall (EuclideanSpace ℝ (Fin 3))`: the positively `1`-homogeneous extension
`F ∈ homogC2Submodule 3` of the quadratic spherical harmonic `u ↦ u₀² - u₁²` on `S²` satisfies
strict inequality for `1 ≤ k ≤ 2`. -/
theorem local_aleksandrovFenchel_unitBall_three_lt_witness :
    let B : ConvexBody (EuclideanSpace ℝ (Fin 3)) := closedUnitBall (EuclideanSpace ℝ (Fin 3))
    ∃ F : homogC2Submodule 3,
      (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        F.val u.val = u.val 0 ^ 2 - u.val 1 ^ 2) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            B.innerSupportFun u.val *
              LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
          ((k : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            F.val u.val * LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ
              (LinearMap.newtonTensor k (tangentialHessian B.innerSupportFun u.val) ∘ₗ
                tangentialHessian F.val u.val)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) <
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            F.val u.val * LinearMap.elemSymm k (tangentialHessian B.innerSupportFun u.val)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) ^ 2 := by
  intro B
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hF_sphere (u : S) : quadHarmonicThree.val u.val = u.val 0 ^ 2 - u.val 1 ^ 2 := by
    change MvPolynomial.homogPolyExt 2
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) u.val = _
    rw [MvPolynomial.homogPolyExt_sphere]; simp [MvPolynomial.sphereEval_apply]
  refine ⟨quadHarmonicThree, hF_sphere, fun k hk1 hk2 ↦ lt_of_le_of_ne
    (local_aleksandrovFenchel_le (by decide : 2 ≤ 3) hk1 (by omega)
      (isC2Plus_closedUnitBall 3) quadHarmonicThree) fun heq ↦ ?_⟩
  obtain ⟨v, c, hvc⟩ := (local_aleksandrovFenchel_eq_iff (by decide : 2 ≤ 3) hk1 (by omega)
    (isC2Plus_closedUnitBall 3) (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall)
    quadHarmonicThree).mp heq
  let mkS (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) : S := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  let e₀ : S := mkS (EuclideanSpace.single 0 1) (by simp [PiLp.norm_single])
  let ne₀ : S := mkS (-EuclideanSpace.single 0 1) (by simp [PiLp.norm_single])
  let e₁ : S := mkS (EuclideanSpace.single 1 1) (by simp [PiLp.norm_single])
  let ne₁ : S := mkS (-EuclideanSpace.single 1 1) (by simp [PiLp.norm_single])
  have h_e0 := hvc e₀; have h_ne0 := hvc ne₀; have h_e1 := hvc e₁; have h_ne1 := hvc ne₁
  rw [hF_sphere, innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere, mul_one]
    at h_e0 h_ne0 h_e1 h_ne1
  simp only [e₀, ne₀, e₁, ne₁, mkS, inner_neg_right, EuclideanSpace.inner_single_right,
    PiLp.neg_apply, PiLp.single_apply] at h_e0 h_ne0 h_e1 h_ne1
  norm_num at h_e0 h_ne0 h_e1 h_ne1; linarith

end Witnesses

end ConvexBody

module

public import PaperLib.Geometry.Convex.PseudoCone.SphericalMap
public import PaperLib.Geometry.Convex.PseudoCone.Wulff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Wulff Shape Radial Duality and Radial Integral Transformation for $C$-Pseudo-Cones

This module establishes the radial-function representation of cone Wulff shapes and the exact
integral change-of-variables formula relating $(n - 1)$-dimensional Euclidean Hausdorff integrals
over the inner frontier $\partial_i K$ of a $C$-pseudo-cone $K$ to spherical integrals over
$\Omega_C$:

- **Wulff shape radial duality**: $\varrho_{[h]}(v)^{-1} = \min_{u \in \omega} |\langle v, u
  \rangle| / h(u)$ for $v \in \Omega_C$ (`Convex.isLeast_inv_pseudoRadialFun_coneWulffShape`,
  `Convex.inv_pseudoRadialFun_coneWulffShape`).
- **Radial boundary bijection & support–normal identity**: `pseudoRadialMap K` maps `omegaCone C`
  bijectively onto `innerFrontier C K` (`Convex.pseudoRadialMap_image_omegaCone_eq_innerFrontier`),
  with $\langle v, \alpha_K(v) \rangle < 0$ and $\overline{h}_K(\alpha_K(v)) = \varrho_K(v)
  |\langle v, \alpha_K(v) \rangle| > 0$.
- **Radial integral transformation formula**: pushforward measure identity on $\partial_i K$
  (`Convex.restrict_euclideanHausdorffMeasure_innerFrontier_eq_map`), together with `ENNReal`
  (`lintegral`) and Bochner (`IntegrableOn`, `integral`) forms.
- **$\mathbb{R}^2$ witnesses**: explicit radial-function evaluation on `diagWulffFinTwo` and exact
  boundary-length evaluation $\sqrt{2}$ on `truncatedQuadrantFinTwo`.

## Main declarations

- `Convex.isLeast_inv_pseudoRadialFun_coneWulffShape`, `Convex.inv_pseudoRadialFun_coneWulffShape`.
- `Convex.pseudoRadialMap_image_omegaCone_eq_innerFrontier`, `Convex.inner_radialGaussMapPC_neg`,
  `Convex.abs_inner_radialGaussMapPC_pos`, `Convex.absPseudoSupportFun_radialGaussMapPC_eq`,
  `Convex.absPseudoSupportFun_radialGaussMapPC_pos`.
- `Convex.euclideanHausdorffMeasure_pseudoRadialMap_image`,
  `Convex.restrict_euclideanHausdorffMeasure_innerFrontier_eq_map`,
  `Convex.lintegral_innerFrontier_eq_lintegral_omegaCone`,
  `Convex.lintegral_innerFrontier_eq_lintegral_omegaCone_absSupport`,
  `Convex.integrableOn_innerFrontier_iff_integrableOn_omegaCone`,
  `Convex.integrableOn_innerFrontier_iff_integrableOn_omegaCone_absSupport`,
  `Convex.integral_innerFrontier_eq_integral_omegaCone`,
  `Convex.integral_innerFrontier_eq_integral_omegaCone_absSupport`.
- `Convex.pseudoRadialFun_diagWulffFinTwo_posDiag`,
  `Convex.euclideanHausdorffMeasure_innerFrontier_truncatedQuadrantFinTwo`,
  `Convex.lintegral_omegaCone_truncatedQuadrantFinTwo`,
  `Convex.integral_omegaCone_truncatedQuadrantFinTwo`.

## References

* Rolf Schneider, *A weighted Minkowski theorem for pseudo-cones*, arXiv:2310.19562 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Module Set Topology TauCeti
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic and geometric helpers -/

private lemma ne_zero_of_mem_unit_sphere {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : u.val ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma nontrivial_of_isPseudoCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK : IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

private lemma finrank_orthogonal_span_eq_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v₀ : E} (hv₀ : ‖v₀‖ = 1) :
    finrank ℝ (ℝ ∙ v₀)ᗮ = finrank ℝ E - 1 := by
  have h := (ℝ ∙ v₀).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (by rintro rfl; simp at hv₀)] at h; omega

private lemma inner_inv_smul_eq_neg_of_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : E →L[ℝ] ℝ) {x₀ u : E} (hLx₀ : L x₀ = 1) (hx₀u : ⟪x₀, u⟫ < 0)
    (hcone : ∀ z : E, 0 < L z → ⟪z, u⟫ ≤ 0) (w : E) : ⟪w, (-⟪x₀, u⟫)⁻¹ • u⟫ = -L w := by
  have hker : ∀ z : E, L z = 0 → ⟪z, u⟫ = 0 := fun z hz0 ↦ by
    have hside : ∀ s : E, L s = 0 → ⟪s, u⟫ ≤ 0 := fun s hs0 ↦ by
      have htend : Tendsto (fun ε : ℝ ↦ ⟪s + ε • x₀, u⟫) (𝓝[>] 0) (𝓝 ⟪s, u⟫) :=
        (by simp : ⟪s + (0 : ℝ) • x₀, u⟫ = ⟪s, u⟫) ▸
          (((continuous_const.add (continuous_id.smul continuous_const)).inner
            continuous_const).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hcone _ ?_)
      rw [map_add, map_smul, smul_eq_mul, hs0, hLx₀, zero_add, mul_one]; exact hε
    have hle0 := hside z hz0; have hge0 := hside (-z) (by rw [map_neg, hz0, neg_zero])
    rw [inner_neg_left] at hge0; linarith
  have hw_in := hker (w - L w • x₀)
    (by rw [map_sub, map_smul, smul_eq_mul, hLx₀, mul_one, sub_self])
  rw [inner_sub_left, real_inner_smul_left, sub_eq_zero] at hw_in
  rw [real_inner_smul_right, hw_in, inv_neg]; field_simp [hx₀u.ne]

private lemma normDet_radial_tangent {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u g : E} (hu : ‖u‖ = 1) (hgu : ⟪g, u⟫ = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (T : W →ₗ[ℝ] E) (hT_orth : ∀ w, ⟪u, T w⟫ = 0)
    (hW1 : 1 ≤ finrank ℝ W) (hdim : finrank ℝ W + 1 = finrank ℝ E) :
    (LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp T) u + ρ • T).normDet =
      ρ ^ (finrank ℝ W - 1) * Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) * T.normDet := by
  let U : Submodule ℝ E := (ℝ ∙ u)ᗮ
  let T₀ : W →ₗ[ℝ] U := T.codRestrict U fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hT_orth w)
  have hU_dim : finrank ℝ U = finrank ℝ W := by
    have h := finrank_orthogonal_span_eq_sub_one hu; dsimp [U]; omega
  let S : U →ₗ[ℝ] E :=
    LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp U.subtype) u + ρ • U.subtype
  have hcomp : LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp T) u + ρ • T = S ∘ₗ T₀ := by
    ext w; simp [S, T₀]
  rw [hcomp, LinearMap.normDet_comp_of_finrank_eq T₀ S hU_dim.symm, LinearMap.normDet_codRestrict]
  congr 1
  let A : U →L[ℝ] ℝ := (ρ⁻¹ • innerSL ℝ g).comp U.subtypeL
  let P : WithLp 2 (ℝ × U) →ₗᵢ[ℝ] E :=
    { toLinearMap := (LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
        (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
      norm_map' := fun p ↦ by
        rcases p with ⟨⟨t, v⟩⟩
        have hvu : ⟪u, (v : E)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        change ‖t • u + (v : E)‖ ^ 2 = ‖WithLp.toLp 2 (t, v)‖ ^ 2
        rw [@norm_add_sq_real, inner_smul_left, hvu, mul_zero, mul_zero, add_zero, norm_smul, hu,
          mul_one, WithLp.prod_norm_sq_eq_of_L2]; rfl }
  have hS_eq : S = ρ • (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap) := by
    ext v
    have h2 : (ρ • (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap)) v = ρ • (A v • u + (v : E)) := by
      simp only [P, LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        A.coe_normalGraphL, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
        Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
      have hfst : ((WithLp.linearEquiv 2 ℝ (ℝ × U)) (TauCeti.normalGraphEmbedding A v)).1 = A v :=
        TauCeti.normalGraphEmbedding_fst A v
      have hsnd : ((WithLp.linearEquiv 2 ℝ (ℝ × U)) (TauCeti.normalGraphEmbedding A v)).2 = v :=
        TauCeti.normalGraphEmbedding_snd A v
      rw [hfst, hsnd]
    rw [show S v = ⟪g, (v : E)⟫ • u + ρ • (v : E) from rfl, h2, smul_add, smul_smul]; congr 1
    exact congrArg (· • u) (mul_inv_cancel_left₀ hρ.ne' ⟪g, (v : E)⟫).symm
  have hS_normDet : S.normDet = ρ ^ finrank ℝ U * Real.sqrt (1 + ‖A‖ ^ 2) := by
    have hP_comp : (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap).normDet =
        A.normalGraphL.toLinearMap.normDet := by
      let b := stdOrthonormalBasis ℝ U
      have hsq : (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap).normDet ^ 2 =
          A.normalGraphL.toLinearMap.normDet ^ 2 := by
        have h1 := (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap).normDet_sq_eq_det_gram b
        have h2 := A.normalGraphL.toLinearMap.normDet_sq_eq_det_gram b
        simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
        rw [h1, h2]; congr 1; ext i j
        simp [Matrix.gram_apply, P.inner_map_map]
      exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (LinearMap.normDet_nonneg _)).mp hsq
    rw [hS_eq, LinearMap.normDet_smul, Real.norm_of_nonneg hρ.le, hP_comp,
      ContinuousLinearMap.normDet_normalGraphL]
  have hA_norm : ‖A‖ = ρ⁻¹ * ‖g‖ := by
    let gU : U := ⟨g, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hgu⟩
    have hA_eq : A = innerSL ℝ (ρ⁻¹ • gU) := by
      ext v; change ρ⁻¹ * ⟪g, (v : E)⟫ = ⟪ρ⁻¹ • gU, v⟫; rw [inner_smul_left]; rfl
    rw [hA_eq, innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]; rfl
  rw [hS_normDet, hU_dim, hA_norm,
    show ρ ^ finrank ℝ W = ρ ^ (finrank ℝ W - 1) * ρ from by
      conv_lhs => rw [← Nat.sub_add_cancel hW1, pow_succ], mul_assoc]
  congr 1; rw [← Real.sqrt_sq hρ.le, ← Real.sqrt_mul (sq_nonneg ρ)]; congr 1
  field_simp [hρ.ne']; rw [Real.sq_sqrt (sq_nonneg ρ)]

private lemma lipschitzWith_stereoInvFunAux_comp_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    LipschitzWith 1 (stereoInvFunAux v ∘ ((↑) : (ℝ ∙ v)ᗮ → E)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set p₁ : E := stereoInvFunAux v (w₁ : E); set p₂ : E := stereoInvFunAux v (w₂ : E)
  have hn₁ : ‖p₁‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w₁.property)
  have hn₂ : ‖p₂‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w₂.property)
  have hw₁v : ⟪(w₁ : E), v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w₁.property
  have hvw₂ : ⟪v, (w₂ : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₂.property
  set a₁ : ℝ := ‖(w₁ : E)‖ ^ 2 + 4; set a₂ : ℝ := ‖(w₂ : E)‖ ^ 2 + 4
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hinner : ⟪p₁, p₂⟫ = (a₁ * a₂)⁻¹ * (16 * ⟪(w₁ : E), (w₂ : E)⟫ +
      (‖(w₁ : E)‖ ^ 2 - 4) * (‖(w₂ : E)‖ ^ 2 - 4)) := by
    rw [show p₁ = a₁⁻¹ • ((4 : ℝ) • (w₁ : E) + (‖(w₁ : E)‖ ^ 2 - 4) • v) from
        stereoInvFunAux_apply (v := v) (w₁ : E),
      show p₂ = a₂⁻¹ • ((4 : ℝ) • (w₂ : E) + (‖(w₂ : E)‖ ^ 2 - 4) • v) from
        stereoInvFunAux_apply (v := v) (w₂ : E),
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hw₁v, hvw₂,
      real_inner_self_eq_norm_sq, hv]
    simp only [RCLike.conj_to_real]; field_simp [ha₁.ne', ha₂.ne']; ring
  have hdist_sq : ‖p₁ - p₂‖ ^ 2 = (16 / (a₁ * a₂)) * ‖(w₁ : E) - (w₂ : E)‖ ^ 2 := by
    rw [@norm_sub_sq_real, @norm_sub_sq_real, hn₁, hn₂, hinner]
    dsimp only [a₁, a₂]; field_simp [ha₁.ne', ha₂.ne']; ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  change ‖p₁ - p₂‖ ^ 2 ≤ ‖(w₁ : E) - (w₂ : E)‖ ^ 2; rw [hdist_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (mul_pos ha₁ ha₂)).mpr
    (by nlinarith [sq_nonneg ‖(w₁ : E)‖, sq_nonneg ‖(w₂ : E)‖]))

/-! ### Section 1: Wulff shape radial duality -/

section WulffRadialDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Wulff shape radial duality (`IsLeast` form)**: for a nonempty compact dual set
`ω ⊆ omegaDualCone C`, a positive continuous function `h` on `ω`, and `v ∈ omegaCone C`,
`(pseudoRadialFun (coneWulffShape C ω h) v.1)⁻¹` is the minimum of `|⟪v.1, u.1⟫| / h u` on `ω`. -/
theorem isLeast_inv_pseudoRadialFun_coneWulffShape {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    IsLeast ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v.val, u.val⟫| / h u) '' ω)
      (pseudoRadialFun (coneWulffShape C ω h) v.val)⁻¹ := by
  have hvC : v.val ∈ C := interior_subset hv; have hv0 : v.val ≠ 0 := ne_zero_of_mem_unit_sphere v
  have hset : {r : ℝ | 0 < r ∧ r • v.val ∈ coneWulffShape C ω h} =
      {r : ℝ | r • v.val ∈ coneWulffShape C ω h} := by
    ext r; simp only [mem_ofPred_eq]; refine ⟨fun h ↦ h.2, fun hr ↦ ⟨?_, hr⟩⟩
    obtain ⟨u₀, hu₀⟩ := hω_ne
    have h1 : r * ⟪v.val, u₀.val⟫ ≤ -h u₀ := by
      have := (mem_coneWulffShape.mp hr).2 u₀ hu₀; rwa [real_inner_smul_left] at this
    have hvu : ⟪v.val, u₀.val⟫ < 0 := by
      rw [real_inner_comm]; exact (interior_polarCone_iff C u₀.val).mp (hω_sub hu₀) v.val hvC hv0
    nlinarith [hh_pos u₀ hu₀]
  rw [pseudoRadialFun_def, hset]
  exact isLeast_div_of_coneWulffShape hω_ne hω_cpt hω_sub hh_cont hh_pos hvC hv0

/-- **Wulff shape radial duality (`sInf` form)**:
`(pseudoRadialFun (coneWulffShape C ω h) v.1)⁻¹ = sInf ((fun u ↦ |⟪v.1, u.1⟫| / h u) '' ω)`. -/
theorem inv_pseudoRadialFun_coneWulffShape {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    (pseudoRadialFun (coneWulffShape C ω h) v.val)⁻¹ =
      sInf ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v.val, u.val⟫| / h u) '' ω) :=
  (isLeast_inv_pseudoRadialFun_coneWulffShape hω_ne hω_cpt hω_sub hh_cont hh_pos hv).csInf_eq.symm

end WulffRadialDuality

/-! ### Section 2: Radial bijection and support–normal identities -/

section RadialBijectionAndSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a $C$-pseudo-cone `K`, `pseudoRadialMap K` maps `omegaCone C` onto `innerFrontier C K`. -/
theorem pseudoRadialMap_image_omegaCone_eq_innerFrontier {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) : pseudoRadialMap K '' omegaCone C = innerFrontier C K := by
  refine Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact pseudoRadialMap_mem_innerFrontier hK hv)
    fun y hy ↦ ?_
  have hyK : y ∈ K := hK.isClosed.frontier_subset hy.1
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ hK.zero_notMem (h0 ▸ hyK)
  let v : Metric.sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']⟩
  have hv_om : v ∈ omegaCone C := smul_mem_interior_cone (inv_pos.mpr hnorm_pos) hy.2
  have hv_dom : v.val ∈ radialConeDomain C K := interior_cone_subset_radialConeDomain hK hv_om
  have hny_v : ‖y‖ • v.val = y := smul_inv_smul₀ hnorm_pos.ne' y
  have hle : pseudoRadialFun K v.val ≤ ‖y‖ :=
    (smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone hv_dom hnorm_pos).mp (hny_v.symm ▸ hyK)
  have hge : ‖y‖ ≤ pseudoRadialFun K v.val := by
    by_contra hlt; push Not at hlt
    obtain ⟨_, hr_mem, _⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone hv_dom
    exact hy.1.2 <| interior_maximal
      (by rintro _ ⟨z, hz, rfl⟩; exact hK.add_mem_of_mem_cone hr_mem (interior_subset hz))
      ((Homeomorph.addLeft _).isOpenMap _ isOpen_interior)
      ⟨(‖y‖ - pseudoRadialFun K v.val) • v.val, smul_mem_interior_cone (sub_pos.mpr hlt) hv_om, by
        dsimp only [Homeomorph.coe_addLeft]; rw [← add_smul, add_sub_cancel, hny_v]⟩
  exact ⟨v, hv_om, by rw [pseudoRadialMap_def, le_antisymm hle hge, hny_v]⟩

variable [FiniteDimensional ℝ E]

/-- On `omegaCone C`, the inner product `⟪v.1, (radialGaussMapPC K v).1⟫` is strictly negative. -/
theorem inner_radialGaussMapPC_neg {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    ⟪v.val, (radialGaussMapPC K v).val⟫ < 0 :=
  (interior_polarCone_iff (polarCone C) v.val).mp (by rw [polarCone_polarCone]; exact hv)
    (radialGaussMapPC K v).val ((isPseudoOuterNormal_radialGaussMapPC hK hv).mem_polarCone hK)
    (ne_zero_of_mem_unit_sphere (radialGaussMapPC K v))

/-- On `omegaCone C`, `|⟪v.1, (radialGaussMapPC K v).1⟫|` is strictly positive. -/
theorem abs_inner_radialGaussMapPC_pos {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    0 < |⟪v.val, (radialGaussMapPC K v).val⟫| :=
  abs_pos.mpr (inner_radialGaussMapPC_neg hK hv).ne

/-- On `omegaCone C`, `absPseudoSupportFun K (radialGaussMapPC K v).1 =
pseudoRadialFun K v.1 * |⟪v.1, (radialGaussMapPC K v).1⟫|`. -/
theorem absPseudoSupportFun_radialGaussMapPC_eq {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    absPseudoSupportFun K (radialGaussMapPC K v).val =
      pseudoRadialFun K v.val * |⟪v.val, (radialGaussMapPC K v).val⟫| := by
  have hnor := isPseudoOuterNormal_radialGaussMapPC hK hv
  rw [absPseudoSupportFun_def, ← hnor.eq_pseudoSupportFun hK, pseudoRadialMap_def,
    real_inner_smul_left, ← mul_neg, abs_of_neg (inner_radialGaussMapPC_neg hK hv)]

/-- On `omegaCone C`, `absPseudoSupportFun K (radialGaussMapPC K v).1` is strictly positive. -/
theorem absPseudoSupportFun_radialGaussMapPC_pos {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    0 < absPseudoSupportFun K (radialGaussMapPC K v).val := by
  rw [absPseudoSupportFun_radialGaussMapPC_eq hK hv]
  exact mul_pos (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK hv)).1 (abs_inner_radialGaussMapPC_pos hK hv)

end RadialBijectionAndSupport

/-! ### Section 3: Differentiability, local Lipschitzness, and radial area formula -/

section RadialIntegralFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma radialDensity_eq_absSupport {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    pseudoRadialFun K v.val ^ (finrank ℝ E - 1) / |⟪v.val, (radialGaussMapPC K v).val⟫| =
      pseudoRadialFun K v.val ^ finrank ℝ E / absPseudoSupportFun K (radialGaussMapPC K v).val := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  have hdim1 : 1 ≤ finrank ℝ E := Module.finrank_pos
  have hρ : 0 < pseudoRadialFun K v.val := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK hv)).1
  have habs : 0 < |⟪v.val, (radialGaussMapPC K v).val⟫| := abs_inner_radialGaussMapPC_pos hK hv
  have hpow : pseudoRadialFun K v.val ^ finrank ℝ E =
      pseudoRadialFun K v.val ^ (finrank ℝ E - 1) * pseudoRadialFun K v.val := by
    conv_lhs => rw [← Nat.sub_add_cancel hdim1, pow_succ]
  rw [absPseudoSupportFun_radialGaussMapPC_eq hK hv, hpow]; field_simp [hρ.ne', habs.ne']

private lemma measurableEmbedding_domRestrict_pseudoRadialMap [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    MeasurableEmbedding ((omegaCone C).domRestrict (pseudoRadialMap K)) :=
  (continuousOn_pseudoRadialMap hK).measurableEmbedding (isOpen_omegaCone C).measurableSet
    ((pseudoRadialMap_injOn hK.isPseudoCone).mono (omegaCone_subset_omegaConeSet hK))

private lemma ae_toSphere_differentiableAt_inv_pseudoRadialFun [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    ∀ᵐ v : Metric.sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      v.val ∈ interior (C : Set E) →
        DifferentiableAt ℝ (fun x ↦ (pseudoRadialFun K x)⁻¹) v.val :=
  ae_toSphere_differentiableAt_of_concaveOn_homogeneous (μ := (volume : Measure E)) (p := 1)
    isOpen_interior (fun _ hx _ ht ↦ smul_mem_interior_cone ht hx)
    ((concaveOn_inv_pseudoRadialFun hK.isPseudoCone).subset
      (interior_cone_subset_radialConeDomain hK) (C : ProperCone ℝ E).convex.interior)
    fun x _ t ht ↦ by rw [pseudoRadialFun_smul_pos ht, mul_inv, inv_inv, Real.rpow_one]

private lemma fderiv_inv_pseudoRadialFun_eq {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    (hd : DifferentiableAt ℝ (fun x ↦ (pseudoRadialFun K x)⁻¹) v.val) (w : E) :
    fderiv ℝ (fun x ↦ (pseudoRadialFun K x)⁻¹) v.val w =
      -((pseudoRadialFun K v.val)⁻¹ *
        ⟪w, (-⟪v.val, (radialGaussMapPC K v).val⟫)⁻¹ • (radialGaussMapPC K v).val⟫) := by
  let g : E → ℝ := fun x ↦ (pseudoRadialFun K x)⁻¹; set ρ : ℝ := pseudoRadialFun K v.val
  have hρ_pos : 0 < ρ := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK hv)).1
  set x₀ : E := pseudoRadialMap K v
  have hx₀_int : x₀ ∈ interior (C : Set E) := smul_mem_interior_cone hρ_pos hv
  have hg_hom : ∀ x ∈ interior (C : Set E), ∀ t : ℝ, 0 < t → g (t • x) = t * g x :=
    fun x _ t ht ↦ by dsimp [g]; rw [pseudoRadialFun_smul_pos ht, mul_inv, inv_inv]
  have hhas_x₀ : HasFDerivAt g (fderiv ℝ g v.val) x₀ := by
    let S : E →L[ℝ] E := ρ⁻¹ • ContinuousLinearMap.id ℝ E
    have hSx₀ : S x₀ = v.val := inv_smul_smul₀ hρ_pos.ne' v.val
    have hhd : HasFDerivAt g (fderiv ℝ g v.val) (S x₀) := by rw [hSx₀]; exact hd.hasFDerivAt
    refine (((hhd.comp x₀ S.hasFDerivAt).const_mul ρ).congr_fderiv <| by
        ext z; simp [S, smul_eq_mul, mul_inv_cancel_left₀ hρ_pos.ne']).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hx₀_int] with y hy
    have hmul := hg_hom (S y) (smul_mem_interior_cone (inv_pos.mpr hρ_pos) hy) ρ hρ_pos
    change g (ρ • (ρ⁻¹ • y)) = ρ * g (S y) at hmul
    rwa [smul_inv_smul₀ hρ_pos.ne'] at hmul
  have hdiff_x₀ : DifferentiableAt ℝ g x₀ := hhas_x₀.differentiableAt
  have hfderiv_eq : fderiv ℝ g x₀ = fderiv ℝ g v.val := hhas_x₀.fderiv
  set L : E →L[ℝ] ℝ := fderiv ℝ g x₀
  have gx₀_eq : g x₀ = 1 := by
    dsimp [g, x₀]
    rw [pseudoRadialMap_def, pseudoRadialFun_smul_pos hρ_pos, mul_inv, inv_inv,
      mul_inv_cancel₀ hρ_pos.ne']
  have hconst : HasDerivAt (g ∘ fun t : ℝ ↦ t • x₀) 1 1 :=
    (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      change g (t • x₀) = t; rw [hg_hom x₀ hx₀_int t ht, gx₀_eq, mul_one]
  have hLx₀ : L x₀ = 1 :=
    ((by simpa using hdiff_x₀.hasFDerivAt :
      HasFDerivAt g L ((fun t : ℝ ↦ t • x₀) 1)).comp_hasDerivAt 1
        (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x₀)).unique hconst
  set α : Metric.sphere (0 : E) 1 := radialGaussMapPC K v
  have hα := isPseudoOuterNormal_radialGaussMapPC hK hv
  have hx₀α : ⟪x₀, α.val⟫ < 0 := by
    rw [show x₀ = ρ • v.val from rfl, real_inner_smul_left]
    exact mul_neg_of_pos_of_neg hρ_pos (inner_radialGaussMapPC_neg hK hv)
  have hinner : ⟪w, (-⟪x₀, α.val⟫)⁻¹ • α.val⟫ = -L w := by
    refine inner_inv_smul_eq_neg_of_fderiv L hLx₀ hx₀α (fun z hz_pos ↦ ?_) w
    have hmap : HasFDerivAt (fun t : ℝ ↦ x₀ + t • z) ((1 : ℝ →L[ℝ] ℝ).smulRight z) 0 :=
      ((hasFDerivAt_id 0).smul_const z).const_add x₀
    obtain ⟨t, ht_pos, ht_slope, htU⟩ := (eventually_mem_nhdsWithin.and
      ((((by simpa using hdiff_x₀.hasFDerivAt : HasFDerivAt g L (x₀ + (0 : ℝ) • z)).comp 0
        hmap).hasDerivAt.tendsto_slope_zero_right.eventually
          (lt_mem_nhds (by simpa using hz_pos))).and
        (nhdsWithin_le_nhds (hmap.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds (by simpa using hx₀_int)))))).exists
    have hg_gt : 1 < g (x₀ + t • z) := by
      have hmul := mul_pos ht_pos ht_slope; dsimp only [Function.comp_apply] at hmul
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
      simp only [add_zero, zero_add, zero_smul, gx₀_eq] at hmul; linarith
    have hrad_pos := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK htU)).1
    have hle := hα.inner_sub_le <| by
      simpa using (smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone
        (interior_cone_subset_radialConeDomain hK htU) zero_lt_one).mpr
          ((inv_lt_inv₀ zero_lt_one hrad_pos).mp (by simpa [g] using hg_gt)).le
    rw [add_sub_cancel_left, real_inner_smul_left] at hle
    exact nonpos_of_mul_nonpos_right hle ht_pos
  have hneg_eq : (-⟪x₀, α.val⟫)⁻¹ = ρ⁻¹ * (-⟪v.val, α.val⟫)⁻¹ := by
    rw [show x₀ = ρ • v.val from rfl, real_inner_smul_left, ← mul_neg, mul_inv]
  rw [← hfderiv_eq, show L w = -⟪w, (-⟪x₀, α.val⟫)⁻¹ • α.val⟫ by linarith,
    hneg_eq, mul_smul, real_inner_smul_right]

private lemma norm_fderiv_inv_pseudoRadialFun_eq {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    (hd : DifferentiableAt ℝ (fun x ↦ (pseudoRadialFun K x)⁻¹) v.val) :
    ‖fderiv ℝ (fun x ↦ (pseudoRadialFun K x)⁻¹) v.val‖ =
      (pseudoRadialFun K v.val * |⟪v.val, (radialGaussMapPC K v).val⟫|)⁻¹ := by
  set ρ : ℝ := pseudoRadialFun K v.val
  have hρ_pos : 0 < ρ := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK hv)).1
  set α : Metric.sphere (0 : E) 1 := radialGaussMapPC K v
  have hvα : ⟪v.val, α.val⟫ < 0 := inner_radialGaussMapPC_neg hK hv
  let u : E := -(ρ⁻¹ • ((-⟪v.val, α.val⟫)⁻¹ • α.val))
  have hclm : fderiv ℝ (fun x ↦ (pseudoRadialFun K x)⁻¹) v.val = innerSL ℝ u := by
    ext w; rw [fderiv_inv_pseudoRadialFun_eq hK hv hd w, innerSL_apply_apply]
    dsimp [u]; rw [inner_neg_left, real_inner_smul_left, real_inner_comm]
  rw [hclm, innerSL_apply_norm]; dsimp [u]
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le),
    Real.norm_of_nonneg (inv_nonneg.mpr (neg_pos.mpr hvα).le), norm_eq_of_mem_sphere α, mul_one,
    abs_of_neg hvα, mul_inv]

private lemma aemeasurable_radialDensity [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    AEMeasurable
      (fun v : Metric.sphere (0 : E) 1 ↦
        ENNReal.ofReal (pseudoRadialFun K v.val ^ (finrank ℝ E - 1) /
          |⟪v.val, (radialGaussMapPC K v).val⟫|))
      ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  have hdim1 : 1 ≤ finrank ℝ E := Module.finrank_pos
  let g : E → ℝ := fun x ↦ (pseudoRadialFun K x)⁻¹
  refine (((((continuousOn_pseudoRadialFun_omegaCone hK).aemeasurable
      (isOpen_omegaCone C).measurableSet).pow_const (finrank ℝ E)).mul
      (((measurable_fderiv ℝ g).comp measurable_subtypeVal).norm).aemeasurable).ennreal_ofReal)
    |>.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
  filter_upwards [ae_toSphere_differentiableAt_inv_pseudoRadialFun hK] with v hdv hv_om
  have hρ_pos : 0 < pseudoRadialFun K v.val := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK hv_om)).1
  have habs_pos : 0 < |⟪v.val, (radialGaussMapPC K v).val⟫| :=
    abs_inner_radialGaussMapPC_pos hK hv_om
  have hpow : pseudoRadialFun K v.val ^ finrank ℝ E =
      pseudoRadialFun K v.val ^ (finrank ℝ E - 1) * pseudoRadialFun K v.val := by
    conv_lhs => rw [← Nat.sub_add_cancel hdim1, pow_succ]
  congr 1; change pseudoRadialFun K v.val ^ finrank ℝ E * ‖fderiv ℝ g v.val‖ = _
  rw [norm_fderiv_inv_pseudoRadialFun_eq hK hv_om (hdv hv_om), hpow]
  field_simp [hρ_pos.ne', habs_pos.ne']

private lemma differentiableAt_and_normDet_chart {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v₀ : E} (hv₀ : ‖v₀‖ = 1) (hdim2 : 2 ≤ finrank ℝ E)
    {w : (ℝ ∙ v₀)ᗮ}
    (hv_om : (⟨stereoInvFunAux v₀ (w : E), stereoInvFunAux_mem hv₀ w.property⟩ :
      Metric.sphere (0 : E) 1) ∈ omegaCone C)
    (hd : DifferentiableAt ℝ (fun x ↦ (pseudoRadialFun K x)⁻¹) (stereoInvFunAux v₀ (w : E))) :
    let ψ : (ℝ ∙ v₀)ᗮ → E := stereoInvFunAux v₀ ∘ ((↑) : (ℝ ∙ v₀)ᗮ → E)
    let ψS : (ℝ ∙ v₀)ᗮ → Metric.sphere (0 : E) 1 :=
      fun y ↦ ⟨ψ y, stereoInvFunAux_mem hv₀ y.property⟩
    let φ : (ℝ ∙ v₀)ᗮ → E := fun y ↦ pseudoRadialMap K (ψS y)
    DifferentiableAt ℝ φ w ∧
      (fderiv ℝ φ w).normDet =
        pseudoRadialFun K (ψ w) ^ (finrank ℝ E - 1) /
          |⟪ψ w, (radialGaussMapPC K (ψS w)).val⟫| * (fderiv ℝ ψ w).normDet ∧
      Injective (fderiv ℝ φ w) := by
  let W := (ℝ ∙ v₀)ᗮ; let ψ : W → E := stereoInvFunAux v₀ ∘ ((↑) : W → E)
  let ψS : W → Metric.sphere (0 : E) 1 := fun y ↦ ⟨ψ y, stereoInvFunAux_mem hv₀ y.property⟩
  let φ : W → E := fun y ↦ pseudoRadialMap K (ψS y)
  let g : E → ℝ := fun x ↦ (pseudoRadialFun K x)⁻¹
  have hW_dim : finrank ℝ W = finrank ℝ E - 1 := finrank_orthogonal_span_eq_sub_one hv₀
  have hψ_diff : Differentiable ℝ ψ :=
    (contDiff_stereoInvFunAux.comp (ℝ ∙ v₀)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
  have hψ_norm : ∀ y : W, ‖ψ y‖ = 1 := fun y ↦
    mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv₀ y.property)
  have hψ_orth : ∀ ξ : W, ⟪ψ w, fderiv ℝ ψ w ξ⟫ = 0 := fun ξ ↦
    IsLocalExtr.inner_fderiv_eq_zero
      (Or.inl (Eventually.of_forall fun y ↦ by dsimp only; rw [hψ_norm w, hψ_norm y])) ξ
  set v : Metric.sphere (0 : E) 1 := ψS w; set ρ : ℝ := pseudoRadialFun K v.val
  have hρ_pos : 0 < ρ := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK hv_om)).1
  set T : W →L[ℝ] E := fderiv ℝ ψ w
  have hφ_has : HasFDerivAt φ
      ((g v.val)⁻¹ • T + ((-(g v.val ^ 2)⁻¹) • ((fderiv ℝ g v.val).comp T)).smulRight v.val) w := by
    rw [show φ = fun y ↦ (g (ψ y))⁻¹ • ψ y from funext fun y ↦ by
      dsimp [φ, g, ψS]; rw [pseudoRadialMap_def, inv_inv]]
    exact ((hasDerivAt_inv (inv_ne_zero hρ_pos.ne')).comp_hasFDerivAt w
      (HasFDerivAt.comp w (f := ψ) (g := g) hd.hasFDerivAt (hψ_diff w).hasFDerivAt)).smul
      (hψ_diff w).hasFDerivAt
  set α : Metric.sphere (0 : E) 1 := radialGaussMapPC K v
  have hvα : ⟪v.val, α.val⟫ < 0 := inner_radialGaussMapPC_neg hK hv_om
  have habs_pos : 0 < |⟪v.val, α.val⟫| := abs_inner_radialGaussMapPC_pos hK hv_om
  let nvec : E := (-⟪v.val, α.val⟫)⁻¹ • α.val; let grad : E := ρ • (nvec + v.val)
  have hnvec_v : ⟪nvec, v.val⟫ = -1 := by
    dsimp [nvec]; rw [real_inner_smul_left, real_inner_comm]
    have hne : ⟪α.val, v.val⟫ ≠ 0 := by rw [real_inner_comm]; exact hvα.ne
    field_simp [hne]
  have hgrad_v : ⟪grad, v.val⟫ = 0 := by
    dsimp [grad]; rw [real_inner_smul_left, inner_add_left, hnvec_v, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere v]; ring
  have hφ_lin : (fderiv ℝ φ w : W →ₗ[ℝ] E) =
      LinearMap.smulRight ((innerSL ℝ grad).toLinearMap.comp (T : W →ₗ[ℝ] E)) v.val +
        ρ • (T : W →ₗ[ℝ] E) := by
    rw [hφ_has.fderiv]; apply LinearMap.ext; intro ξ
    change (g v.val)⁻¹ • T ξ + (-(g v.val ^ 2)⁻¹ * fderiv ℝ g v.val (T ξ)) • v.val =
      ⟪grad, T ξ⟫ • v.val + ρ • T ξ
    have hfd : fderiv ℝ g v.val (T ξ) = -(ρ⁻¹ * ⟪T ξ, nvec⟫) :=
      fderiv_inv_pseudoRadialFun_eq hK hv_om hd (T ξ)
    have hcoeff : -(g v.val ^ 2)⁻¹ * fderiv ℝ g v.val (T ξ) = ⟪grad, T ξ⟫ := by
      have hgv_sq : (g v.val ^ 2)⁻¹ = ρ ^ 2 := by dsimp [g]; rw [inv_pow, inv_inv]
      have hgrad_T : ⟪grad, T ξ⟫ = ρ * ⟪T ξ, nvec⟫ := by
        dsimp [grad]
        rw [real_inner_smul_left, inner_add_left, hψ_orth ξ, add_zero, real_inner_comm]
      rw [hfd, hgv_sq, hgrad_T]; field_simp [hρ_pos.ne']
    rw [hcoeff, show (g v.val)⁻¹ = ρ from inv_inv ρ, add_comm]
  have hsqrt_eq : Real.sqrt (ρ ^ 2 + ‖grad‖ ^ 2) = ρ / |⟪v.val, α.val⟫| := by
    have hnvec_norm : ‖nvec‖ = |⟪v.val, α.val⟫|⁻¹ := by
      dsimp [nvec]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (neg_pos.mpr hvα).le),
        norm_eq_of_mem_sphere α, mul_one, abs_of_neg hvα]
    have hgrad_sq : ‖grad‖ ^ 2 = ρ ^ 2 * (|⟪v.val, α.val⟫|⁻¹ ^ 2 - 1) := by
      dsimp [grad]; rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, mul_pow, @norm_add_sq_real,
        hnvec_norm, hnvec_v, norm_eq_of_mem_sphere v]; ring
    rw [hgrad_sq, show ρ ^ 2 + ρ ^ 2 * (|⟪v.val, α.val⟫|⁻¹ ^ 2 - 1) = (ρ / |⟪v.val, α.val⟫|) ^ 2 by
      field_simp [habs_pos.ne']; ring, Real.sqrt_sq (div_nonneg hρ_pos.le habs_pos.le)]
  have hnormDet :
      (fderiv ℝ φ w).normDet = ρ ^ (finrank ℝ E - 1) / |⟪v.val, α.val⟫| * T.normDet := by
    have h1 := normDet_radial_tangent (u := v.val) (g := grad) (hψ_norm w) hgrad_v hρ_pos
      (T : W →ₗ[ℝ] E) hψ_orth (by omega) (by omega)
    rw [show (fderiv ℝ φ w).normDet =
        ρ ^ (finrank ℝ W - 1) * Real.sqrt (ρ ^ 2 + ‖grad‖ ^ 2) * T.normDet by
          simpa only [← hφ_lin] using h1, hsqrt_eq, hW_dim,
      show ρ ^ (finrank ℝ E - 1) = ρ ^ (finrank ℝ E - 1 - 1) * ρ from by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ finrank ℝ E - 1), pow_succ],
      mul_div_assoc]
  have hT_pos : 0 < T.normDet := lt_of_le_of_ne T.normDet_nonneg <| Ne.symm fun h0 ↦
    (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0)
      (LinearMap.ker_eq_bot.mpr (TauCeti.injective_fderiv_stereoInvFunAux_comp_coe hv₀ w))
  exact ⟨hφ_has.differentiableAt, hnormDet, LinearMap.ker_eq_bot.mp <| not_not.mp <|
    mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr
      (by rw [hnormDet]; exact (mul_pos (div_pos (pow_pos hρ_pos _) habs_pos) hT_pos).ne')⟩

private lemma euclideanHausdorffMeasure_chart_image_null [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) {v₀ : E} (hv₀ : ‖v₀‖ = 1)
    {N : Set (ℝ ∙ v₀)ᗮ}
    (hN_sub : N ⊆ (fun w : (ℝ ∙ v₀)ᗮ ↦
      (⟨stereoInvFunAux v₀ (w : E), stereoInvFunAux_mem hv₀ w.property⟩ :
        Metric.sphere (0 : E) 1)) ⁻¹' omegaCone C)
    (hN_vol : volume N = 0) :
    μHE[finrank ℝ E - 1]
      ((fun w : (ℝ ∙ v₀)ᗮ ↦
        pseudoRadialMap K
          ⟨stereoInvFunAux v₀ (w : E), stereoInvFunAux_mem hv₀ w.property⟩) '' N) = 0 := by
  let W := (ℝ ∙ v₀)ᗮ; let ψ : W → E := stereoInvFunAux v₀ ∘ ((↑) : W → E)
  let ψS : W → Metric.sphere (0 : E) 1 := fun w ↦ ⟨ψ w, stereoInvFunAux_mem hv₀ w.property⟩
  let φ : W → E := fun w ↦ pseudoRadialMap K (ψS w)
  let g : E → ℝ := fun x ↦ (pseudoRadialFun K x)⁻¹
  have hW_dim : finrank ℝ W = finrank ℝ E - 1 := finrank_orthogonal_span_eq_sub_one hv₀
  have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_stereoInvFunAux_comp_coe hv₀
  have hg_loc : LocallyLipschitzOn (interior (C : Set E)) g :=
    ((concaveOn_inv_pseudoRadialFun hK.isPseudoCone).subset
      (interior_cone_subset_radialConeDomain hK)
      (C : ProperCone ℝ E).convex.interior).locallyLipschitzOn isOpen_interior
  have hloc : ∀ w ∈ ψS ⁻¹' omegaCone C, ∃ U : Set W, IsOpen U ∧ w ∈ U ∧
      ∃ L : ℝ≥0, LipschitzOnWith L φ U := fun w hw ↦ by
    have hψw : ψ w ∈ interior (C : Set E) := hw
    obtain ⟨Lg, t₁, ht₁_nhds, hLg⟩ := hg_loc hψw
    rw [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hψw)] at ht₁_nhds
    have hgw_pos : 0 < g (ψ w) := inv_pos.mpr (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hψw)).1
    have ht₂_nhds : {x : E | g (ψ w) / 2 < g x} ∈ 𝓝 (ψ w) :=
      ((continuousOn_inv_pseudoRadialFun_interior hK).continuousAt
        (isOpen_interior.mem_nhds hψw)).eventually (Ioi_mem_nhds (half_lt_self hgw_pos))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht₁_nhds ht₂_nhds)
    set c : ℝ := g (ψ w) / 2; have hc_pos : 0 < c := half_pos hgw_pos
    let Mnn : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc_pos.le⟩
    refine ⟨ψ ⁻¹' Metric.ball (ψ w) r, Metric.isOpen_ball.preimage hψ_lip.continuous,
      Metric.mem_ball_self hr_pos, Mnn ^ 2 * Lg + Mnn,
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    have hgu : c < g (ψ u) := (hr_sub hu).2; have hgv : c < g (ψ v) := (hr_sub hv).2
    have hgu_pos : 0 < g (ψ u) := hc_pos.trans hgu; have hgv_pos : 0 < g (ψ v) := hc_pos.trans hgv
    have hdist_g : |g (ψ v) - g (ψ u)| ≤ (Lg : ℝ) * ‖ψ u - ψ v‖ := by
      have hxy := hLg.dist_le_mul (ψ v) (hr_sub hv).1 (ψ u) (hr_sub hu).1
      rwa [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hxy
    have h2 : |g (ψ v) - g (ψ u)| / (g (ψ u) * g (ψ v)) ≤ c⁻¹ ^ 2 * ((Lg : ℝ) * ‖ψ u - ψ v‖) := by
      rw [div_eq_mul_inv, mul_comm (c⁻¹ ^ 2)]
      refine mul_le_mul hdist_g ?_ (inv_nonneg.mpr (mul_pos hgu_pos hgv_pos).le) (by positivity)
      exact (inv_anti₀ (sq_pos_of_pos hc_pos) (by
        rw [sq]; exact mul_le_mul hgu.le hgv.le hc_pos.le hgu_pos.le)).trans_eq (inv_pow c 2).symm
    have hφ_sub : φ u - φ v = ((g (ψ u))⁻¹ - (g (ψ v))⁻¹) • ψ u + (g (ψ v))⁻¹ • (ψ u - ψ v) := by
      have hφ_eq : ∀ y : W, φ y = (g (ψ y))⁻¹ • ψ y := fun y ↦ by
        dsimp [φ, g, ψS]; rw [pseudoRadialMap_def, inv_inv]
      rw [hφ_eq u, hφ_eq v]; module
    rw [dist_eq_norm, hφ_sub]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs,
      show ‖ψ u‖ = 1 from mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv₀ u.property), mul_one,
      inv_sub_inv hgu_pos.ne' hgv_pos.ne', abs_div, abs_of_pos (mul_pos hgu_pos hgv_pos),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgv_pos.le)]
    calc |g (ψ v) - g (ψ u)| / (g (ψ u) * g (ψ v)) + (g (ψ v))⁻¹ * ‖ψ u - ψ v‖
        ≤ c⁻¹ ^ 2 * ((Lg : ℝ) * ‖ψ u - ψ v‖) + c⁻¹ * ‖ψ u - ψ v‖ :=
          add_le_add h2 (mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hgv.le) (norm_nonneg _))
      _ = ((Mnn ^ 2 * Lg + Mnn : ℝ≥0) : ℝ) * ‖ψ u - ψ v‖ := by
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, show (Mnn : ℝ) = c⁻¹ from rfl]; ring
      _ ≤ ((Mnn ^ 2 * Lg + Mnn : ℝ≥0) : ℝ) * dist u v :=
          mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hψ_lip.dist_le_mul u v)
            (NNReal.coe_nonneg _)
  choose U hU_open hU_mem L hL using fun w : (ψS ⁻¹' omegaCone C) ↦ hloc w.val w.property
  obtain ⟨T, hT_cnt, hT_union⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have himg_sub : φ '' N ⊆ ⋃ w ∈ T, φ '' (N ∩ U w) := by
    rw [← image_iUnion₂]; refine image_mono fun x hx ↦ ?_
    have hx_mem : x ∈ ⋃ w : (ψS ⁻¹' omegaCone C), U w := mem_iUnion.mpr ⟨⟨x, hN_sub hx⟩, hU_mem _⟩
    obtain ⟨w, hwT, hxUw⟩ := mem_iUnion₂.mp (hT_union ▸ hx_mem)
    exact mem_iUnion₂.mpr ⟨w, hwT, hx, hxUw⟩
  refine measure_mono_null himg_sub ((measure_biUnion_null_iff hT_cnt).mpr fun w _ ↦ ?_)
  have hle := ((hL w).mono (inter_subset_right (s := N))).euclideanHausdorffMeasure_image_le
    (finrank ℝ W)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    measure_mono_null inter_subset_left hN_vol, mul_zero, hW_dim] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma euclideanHausdorffMeasure_pseudoRadialMap_image_chart
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (hdim2 : 2 ≤ finrank ℝ E) {v₀ : E} (hv₀ : ‖v₀‖ = 1)
    {s : Set (Metric.sphere (0 : E) 1)} (hs_sub : s ⊆ omegaCone C) (hs_meas : MeasurableSet s)
    (hvs : ∀ u ∈ s, u.val ≠ v₀) :
    μHE[finrank ℝ E - 1] (pseudoRadialMap K '' s) =
      ∫⁻ v in s, ENNReal.ofReal (pseudoRadialFun K v.val ^ (finrank ℝ E - 1) /
        |⟪v.val, (radialGaussMapPC K v).val⟫|) ∂(volume : Measure E).toSphere := by
  let W := (ℝ ∙ v₀)ᗮ; let ψ : W → E := stereoInvFunAux v₀ ∘ ((↑) : W → E)
  let ψS : W → Metric.sphere (0 : E) 1 := fun w ↦ ⟨ψ w, stereoInvFunAux_mem hv₀ w.property⟩
  let φ : W → E := fun w ↦ pseudoRadialMap K (ψS w)
  let g : E → ℝ := fun x ↦ (pseudoRadialFun K x)⁻¹
  have hW_dim : finrank ℝ W = finrank ℝ E - 1 := finrank_orthogonal_span_eq_sub_one hv₀
  have hψ_diff : Differentiable ℝ ψ :=
    (contDiff_stereoInvFunAux.comp (ℝ ∙ v₀)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
  have hψ_inj : Injective ψ := Function.LeftInverse.injective (stereo_right_inv hv₀)
  have hψS_inj : Injective ψS := fun _ _ h ↦ hψ_inj (congrArg Subtype.val h)
  have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_stereoInvFunAux_comp_coe hv₀
  set t : Set W := ψS ⁻¹' s
  have ht_meas : MeasurableSet t := hs_meas.preimage (hψ_diff.continuous.subtype_mk _).measurable
  have hψS_img : ψS '' t = s := image_preimage_eq_of_subset fun u hu ↦
    ⟨stereoToFun v₀ u.val, Subtype.ext (congrArg Subtype.val (stereo_left_inv hv₀ (hvs u hu)))⟩
  have hφ_img : φ '' t = pseudoRadialMap K '' s := by
    rw [show φ = pseudoRadialMap K ∘ ψS from rfl, image_comp, hψS_img]
  have hψ_img_coe : ψ '' t = ((↑) : Metric.sphere (0 : E) 1 → E) '' s := by
    rw [show ψ = ((↑) : Metric.sphere (0 : E) 1 → E) ∘ ψS from rfl, image_comp, hψS_img]
  have hφ_injOn : InjOn φ t := fun _ hw₁ _ hw₂ heq ↦
    hψS_inj (pseudoRadialMap_injOn hK.isPseudoCone
      (omegaCone_subset_omegaConeSet hK (hs_sub hw₁))
      (omegaCone_subset_omegaConeSet hK (hs_sub hw₂)) heq)
  set G : Set W := t ∩ {w : W | DifferentiableAt ℝ g (ψ w)}
  have hG_meas : MeasurableSet G :=
    ht_meas.inter ((measurableSet_of_differentiableAt ℝ g).preimage hψ_diff.continuous.measurable)
  have ht_sdiff_vol : volume (t \ G) = 0 := by
    set N : Set (Metric.sphere (0 : E) 1) :=
      {u | u.val ∈ interior (C : Set E) ∧ ¬ DifferentiableAt ℝ g u.val}
    have hN_haus : μHE[finrank ℝ E - 1] (((↑) : Metric.sphere (0 : E) 1 → E) '' N) = 0 := by
      rw [← (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).comap_apply,
        ← TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure]
      simpa [N, ae_iff, not_imp] using ae_toSphere_differentiableAt_inv_pseudoRadialFun hK
    have hB_int_zero : ∫⁻ w in t \ G, ENNReal.ofReal (fderiv ℝ ψ w).normDet = 0 := by
      rw [hψ_lip.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
        (ht_meas.diff hG_meas) hψ_inj.injOn, hW_dim]
      exact measure_mono_null (fun _ ⟨w, ⟨hwt, hwG⟩, hEq⟩ ↦
        hEq ▸ ⟨ψS w, ⟨hs_sub hwt, fun hd ↦ hwG ⟨hwt, hd⟩⟩, rfl⟩) hN_haus
    have hB_ae : ∀ᵐ w ∂(volume : Measure W), w ∉ t \ G := by
      filter_upwards [(setLIntegral_eq_zero_iff' (ht_meas.diff hG_meas)
        ((ContinuousLinearMap.continuous_normDet.measurable.comp
          (measurable_fderiv ℝ ψ)).ennreal_ofReal.aemeasurable)).mp hB_int_zero] with w hw hwB
      have hpos : 0 < (fderiv ℝ ψ w).normDet := lt_of_le_of_ne (fderiv ℝ ψ w).normDet_nonneg <|
        Ne.symm fun h0 ↦ (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0)
          (LinearMap.ker_eq_bot.mpr (TauCeti.injective_fderiv_stereoInvFunAux_comp_coe hv₀ w))
      exact (ENNReal.ofReal_pos.mpr hpos).ne' (hw hwB)
    rw [← show {w : W | ¬ w ∉ t \ G} = t \ G by ext w; simp]; exact ae_iff.mp hB_ae
  have hφ_null : μHE[finrank ℝ E - 1] (φ '' (t \ G)) = 0 :=
    euclideanHausdorffMeasure_chart_image_null hK hv₀ (fun _ hw ↦ hs_sub hw.1) ht_sdiff_vol
  have hLHS_eq : μHE[finrank ℝ E - 1] (pseudoRadialMap K '' s) =
      ∫⁻ w in G, ENNReal.ofReal (fderiv ℝ φ w).normDet := by
    have hmeas_eq : μHE[finrank ℝ E - 1] (φ '' t) = μHE[finrank ℝ E - 1] (φ '' G) :=
      le_antisymm (by
          rw [show φ '' t = φ '' G ∪ φ '' (t \ G) by
            rw [← image_union, union_sdiff_cancel inter_subset_left]]
          exact (measure_union_le _ _).trans (by rw [hφ_null, add_zero]))
        (measure_mono (image_mono inter_subset_left))
    rw [← hφ_img, hmeas_eq, ← hW_dim]
    exact (MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hG_meas
      (fun _ hw ↦ (differentiableAt_and_normDet_chart hK hv₀ hdim2 (hs_sub hw.1) hw.2).1)
      (fun _ hw ↦ (differentiableAt_and_normDet_chart hK hv₀ hdim2 (hs_sub hw.1) hw.2).2.2)
      (hφ_injOn.mono inter_subset_left)).symm
  classical
  let D : E → ℝ≥0∞ := fun x ↦
    if hx : x ∈ Metric.sphere (0 : E) 1 then
      ENNReal.ofReal (pseudoRadialFun K x ^ (finrank ℝ E - 1) /
        |⟪x, (radialGaussMapPC K ⟨x, hx⟩).val⟫|) else 0
  have harea_ψ := hψ_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul ht_meas hψ_inj.injOn D
  rw [hW_dim, hψ_img_coe] at harea_ψ
  have hRHS_eq :
      ∫⁻ y in ((↑) : Metric.sphere (0 : E) 1 → E) '' s, D y ∂μHE[finrank ℝ E - 1] =
        ∫⁻ v in s, ENNReal.ofReal (pseudoRadialFun K v.val ^ (finrank ℝ E - 1) /
          |⟪v.val, (radialGaussMapPC K v).val⟫|) ∂(volume : Measure E).toSphere := by
    have hemb : MeasurableEmbedding ((↑) : Metric.sphere (0 : E) 1 → E) :=
      MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
    have hmeas_rest :
        (μHE[finrank ℝ E - 1] : Measure E).restrict (((↑) : Metric.sphere (0 : E) 1 → E) '' s) =
          ((volume : Measure E).toSphere.restrict s).map ((↑) : Metric.sphere (0 : E) 1 → E) := by
      rw [← Measure.restrict_restrict_of_subset (by rintro _ ⟨u, _, rfl⟩; exact u.property),
        TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)]
      ext A hA
      rw [Measure.restrict_apply hA, Measure.map_apply hemb.measurable hA,
        Measure.map_apply hemb.measurable (hA.inter (hemb.measurableSet_image.mpr hs_meas)),
        Measure.restrict_apply (hA.preimage hemb.measurable)]
      congr 1; ext u; simp
    rw [hmeas_rest, hemb.lintegral_map]
    exact setLIntegral_congr_fun hs_meas fun u _ ↦ by simp only [D, u.property, ↓reduceDIte]
  have hGt_ae : (G : Set W) =ᵐ[volume] t :=
    (ae_eq_set.mpr ⟨ht_sdiff_vol, by rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]⟩).symm
  rw [hLHS_eq, ← hRHS_eq, harea_ψ, ← setLIntegral_congr hGt_ae]
  refine setLIntegral_congr_fun hG_meas fun w hw ↦ ?_
  have hJ := (differentiableAt_and_normDet_chart hK hv₀ hdim2 (hs_sub hw.1) hw.2).2.1
  have hmem : ψ w ∈ Metric.sphere (0 : E) 1 := stereoInvFunAux_mem hv₀ w.property
  have hD_val : D (ψ w) = ENNReal.ofReal (pseudoRadialFun K (ψ w) ^ (finrank ℝ E - 1) /
      |⟪ψ w, (radialGaussMapPC K (ψS w)).val⟫|) := by
    simp only [D, hmem, ↓reduceDIte]; rfl
  rw [hJ, hD_val, mul_comm (pseudoRadialFun K (ψ w) ^ (finrank ℝ E - 1) / _),
    ENNReal.ofReal_mul (fderiv ℝ ψ w).normDet_nonneg]

/-- **Hausdorff measure of radial images**: for any $C$-pseudo-cone `K` and any measurable subset
`s ⊆ omegaCone C`, the `(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure of
`pseudoRadialMap K '' s` equals the weighted spherical integral over `s`. -/
theorem euclideanHausdorffMeasure_pseudoRadialMap_image [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {s : Set (Metric.sphere (0 : E) 1)} (hs_sub : s ⊆ omegaCone C) (hs_meas : MeasurableSet s) :
    μHE[finrank ℝ E - 1] (pseudoRadialMap K '' s) =
      ∫⁻ v in s, ENNReal.ofReal (pseudoRadialFun K v.val ^ (finrank ℝ E - 1) /
        |⟪v.val, (radialGaussMapPC K v).val⟫|) ∂(volume : Measure E).toSphere := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  have hdim1 : 1 ≤ finrank ℝ E := Module.finrank_pos
  have he := measurableEmbedding_domRestrict_pseudoRadialMap hK
  have himg_meas : ∀ {t : Set (Metric.sphere (0 : E) 1)}, t ⊆ omegaCone C → MeasurableSet t →
      MeasurableSet (pseudoRadialMap K '' t) := fun {t} ht_sub ht_meas ↦ by
    have hpre : ((omegaCone C).domRestrict (pseudoRadialMap K)) ''
        (((↑) : ↥(omegaCone C) → Metric.sphere (0 : E) 1) ⁻¹' t) = pseudoRadialMap K '' t := by
      ext y; exact ⟨fun ⟨⟨u, _⟩, hu, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨⟨u, ht_sub hu⟩, hu, h⟩⟩
    rw [← hpre]; exact he.measurableSet_image.mpr (ht_meas.preimage measurable_subtypeVal)
  rcases eq_or_lt_of_le hdim1 with hdim_eq | hdim_gt
  · have hsub0 : finrank ℝ E - 1 = 0 := by omega
    rw [hsub0, Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count]
    have hone : ∀ v ∈ s,
        ENNReal.ofReal
          (pseudoRadialFun K v.val ^ 0 / |⟪v.val, (radialGaussMapPC K v).val⟫|) = 1 := by
      intro v _
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v.val
        (ne_zero_of_mem_unit_sphere v)).mp hdim_eq.symm (radialGaussMapPC K v).val
      have hc_abs : |c| = 1 := by
        have hnorm := congrArg norm hc
        rwa [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere v, mul_one,
          norm_eq_of_mem_sphere (radialGaussMapPC K v)] at hnorm
      have hinner : |⟪v.val, (radialGaussMapPC K v).val⟫| = 1 := by
        rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v,
          one_pow, mul_one, hc_abs]
      simp [hinner]
    have hs_emb : MeasurableEmbedding ((↑) : Metric.sphere (0 : E) 1 → E) :=
      MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
    rw [setLIntegral_congr_fun hs_meas hone, setLIntegral_one,
      TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, hsub0,
      Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
      hs_emb.comap_apply, Measure.count_apply (himg_meas hs_sub hs_meas),
      Measure.count_apply (hs_emb.measurableSet_image.mpr hs_meas),
      ((pseudoRadialMap_injOn hK.isPseudoCone).mono
        (hs_sub.trans (omegaCone_subset_omegaConeSet hK))).encard_image,
      Subtype.val_injective.injOn.encard_image]
  · obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
    have hv₀_neg : v₀ ≠ -v₀ := fun h ↦ by
      have h2 := congrArg (‖· + v₀‖) h
      simp only [neg_add_cancel, norm_zero, ← two_smul ℝ v₀, norm_smul, hv₀] at h2; norm_num at h2
    set p : Set (Metric.sphere (0 : E) 1) := {u | u.val = v₀}
    have hp_meas : MeasurableSet p := measurableSet_eq_fun measurable_subtypeVal measurable_const
    have hdisj_s : Disjoint (s ∩ p) (s \ p) :=
      disjoint_sdiff_self_right.mono_left inter_subset_right
    have hinj_om : InjOn (pseudoRadialMap K) (omegaCone C) :=
      (pseudoRadialMap_injOn hK.isPseudoCone).mono (omegaCone_subset_omegaConeSet hK)
    have hdisj_img : Disjoint (pseudoRadialMap K '' (s ∩ p)) (pseudoRadialMap K '' (s \ p)) := by
      rw [Set.disjoint_iff]; rintro y ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, h2⟩⟩
      exact hdisj_s.ne_of_mem hu₁ hu₂ (hinj_om (hs_sub hu₁.1) (hs_sub hu₂.1) h2.symm)
    rw [show s = (s ∩ p) ∪ (s \ p) from (inter_union_sdiff s p).symm, image_union,
      measure_union hdisj_img (himg_meas (sdiff_subset.trans hs_sub) (hs_meas.diff hp_meas)),
      lintegral_union (hs_meas.diff hp_meas) hdisj_s,
      euclideanHausdorffMeasure_pseudoRadialMap_image_chart hK hdim_gt (v₀ := -v₀)
        (by simpa using hv₀) (inter_subset_left.trans hs_sub) (hs_meas.inter hp_meas)
        (fun _ hu ↦ hu.2.symm ▸ hv₀_neg),
      euclideanHausdorffMeasure_pseudoRadialMap_image_chart hK hdim_gt hv₀
        (sdiff_subset.trans hs_sub) (hs_meas.diff hp_meas) (fun _ hu ↦ hu.2)]

/-- **Pushforward measure representation of `μHE[finrank ℝ E - 1]` on `innerFrontier C K`**:
the `(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure restricted to `innerFrontier C K`
is the pushforward by `pseudoRadialMap K` of `volume.toSphere` on `omegaCone C` weighted by
`pseudoRadialFun K v.1 ^ (finrank ℝ E - 1) / |⟪v.1, (radialGaussMapPC K v).1⟫|`. -/
theorem restrict_euclideanHausdorffMeasure_innerFrontier_eq_map
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    (μHE[finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K) =
      Measure.map ((omegaCone C).domRestrict (pseudoRadialMap K))
        (Measure.comap (↑)
          (((volume : Measure E).toSphere).withDensity fun v ↦
            ENNReal.ofReal (pseudoRadialFun K v.val ^ (finrank ℝ E - 1) /
              |⟪v.val, (radialGaussMapPC K v).val⟫|))) := by
  have he := measurableEmbedding_domRestrict_pseudoRadialMap hK
  have hc := MeasurableEmbedding.subtypeVal (isOpen_omegaCone C).measurableSet
  ext A hA
  set s : Set (Metric.sphere (0 : E) 1) :=
    ((↑) : ↥(omegaCone C) → Metric.sphere (0 : E) 1) ''
      ((omegaCone C).domRestrict (pseudoRadialMap K) ⁻¹' A)
  have hs_meas : MeasurableSet s := hc.measurableSet_image.mpr (he.measurable hA)
  have hs_sub : s ⊆ omegaCone C := by rintro _ ⟨u, _, rfl⟩; exact u.property
  have himg : pseudoRadialMap K '' s = A ∩ innerFrontier C K := by
    rw [← pseudoRadialMap_image_omegaCone_eq_innerFrontier hK]
    ext y; constructor
    · rintro ⟨_, ⟨⟨v, hv⟩, hAv, rfl⟩, rfl⟩; exact ⟨hAv, v, hv, rfl⟩
    · rintro ⟨hyA, v, hv, rfl⟩; exact ⟨v, ⟨⟨v, hv⟩, hyA, rfl⟩, rfl⟩
  rw [Measure.restrict_apply hA, Measure.map_apply he.measurable hA,
    hc.comap_apply, withDensity_apply _ hs_meas, ← himg]
  exact euclideanHausdorffMeasure_pseudoRadialMap_image hK hs_sub hs_meas

/-- **Radial integral transformation formula (`ENNReal` `lintegral` form)**: for any
$C$-pseudo-cone `K` and any `F : E → ℝ≥0∞`,
$$\int_{\partial_i K} F(y)\,d\mathcal{H}^{n-1}(y)
  = \int_{\Omega_C} F(r_K(v))\,\frac{\varrho_K(v)^{n-1}}{|\langle v, \alpha_K(v)\rangle|}\,
    d\sigma(v).$$ -/
theorem lintegral_innerFrontier_eq_lintegral_omegaCone [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) (F : E → ℝ≥0∞) :
    ∫⁻ y in innerFrontier C K, F y ∂μHE[finrank ℝ E - 1] =
      ∫⁻ v in omegaCone C,
        F (pseudoRadialMap K v) *
          ENNReal.ofReal (pseudoRadialFun K v.val ^ (finrank ℝ E - 1) /
            |⟪v.val, (radialGaussMapPC K v).val⟫|)
        ∂(volume : Measure E).toSphere := by
  have he := measurableEmbedding_domRestrict_pseudoRadialMap hK
  have hc := MeasurableEmbedding.subtypeVal (isOpen_omegaCone C).measurableSet
  rw [restrict_euclideanHausdorffMeasure_innerFrontier_eq_map hK, he.lintegral_map]
  simp only [domRestrict_apply, ← Function.comp_apply (f := F)]
  rw [← hc.lintegral_map, map_comap_subtypeVal (isOpen_omegaCone C).measurableSet,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _
      (aemeasurable_radialDensity hK) _ (isOpen_omegaCone C).measurableSet
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setLIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v _ ↦ by
    simp only [Pi.mul_apply, Function.comp_apply, mul_comm]

/-- **Radial integral transformation formula (`ENNReal` `lintegral`, support-function form)**:
$$\int_{\partial_i K} F(y)\,d\mathcal{H}^{n-1}(y)
  = \int_{\Omega_C} F(r_K(v))\,\frac{\varrho_K(v)^n}{\overline{h}_K(\alpha_K(v))}\,
    d\sigma(v).$$ -/
theorem lintegral_innerFrontier_eq_lintegral_omegaCone_absSupport [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) (F : E → ℝ≥0∞) :
    ∫⁻ y in innerFrontier C K, F y ∂μHE[finrank ℝ E - 1] =
      ∫⁻ v in omegaCone C,
        F (pseudoRadialMap K v) *
          ENNReal.ofReal (pseudoRadialFun K v.val ^ finrank ℝ E /
            absPseudoSupportFun K (radialGaussMapPC K v).val)
        ∂(volume : Measure E).toSphere := by
  rw [lintegral_innerFrontier_eq_lintegral_omegaCone hK F]
  exact setLIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v hv ↦ by
    rw [radialDensity_eq_absSupport hK hv]

/-- **Integrability equivalence on `innerFrontier C K`** (angle form). -/
theorem integrableOn_innerFrontier_iff_integrableOn_omegaCone [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) (F : E → ℝ) :
    IntegrableOn F (innerFrontier C K) μHE[finrank ℝ E - 1] ↔
      IntegrableOn
        (fun v : Metric.sphere (0 : E) 1 ↦
          F (pseudoRadialMap K v) *
            (pseudoRadialFun K v.val ^ (finrank ℝ E - 1) / |⟪v.val, (radialGaussMapPC K v).val⟫|))
        (omegaCone C) (volume : Measure E).toSphere := by
  have he := measurableEmbedding_domRestrict_pseudoRadialMap hK
  have hc := MeasurableEmbedding.subtypeVal (isOpen_omegaCone C).measurableSet
  rw [IntegrableOn, restrict_euclideanHausdorffMeasure_innerFrontier_eq_map hK,
    he.integrable_map_iff]
  simp only [domRestrict_eq, ← Function.comp_assoc]
  rw [← hc.integrable_map_iff, map_comap_subtypeVal (isOpen_omegaCone C).measurableSet,
    restrict_withDensity (isOpen_omegaCone C).measurableSet,
    integrable_withDensity_iff_integrable_smul₀' (aemeasurable_radialDensity hK)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr <| (ae_restrict_iff' (isOpen_omegaCone C).measurableSet).mpr <|
    Eventually.of_forall fun v _ ↦ by
      simp only [Function.comp_apply, smul_eq_mul, mul_comm, ENNReal.toReal_ofReal
        (div_nonneg (pow_nonneg (pseudoRadialFun_nonneg K v.val) _) (abs_nonneg _))]

/-- **Integrability equivalence on `innerFrontier C K`** (support-function form). -/
theorem integrableOn_innerFrontier_iff_integrableOn_omegaCone_absSupport
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (F : E → ℝ) :
    IntegrableOn F (innerFrontier C K) μHE[finrank ℝ E - 1] ↔
      IntegrableOn
        (fun v : Metric.sphere (0 : E) 1 ↦
          F (pseudoRadialMap K v) *
            (pseudoRadialFun K v.val ^ finrank ℝ E /
              absPseudoSupportFun K (radialGaussMapPC K v).val))
        (omegaCone C) (volume : Measure E).toSphere := by
  rw [integrableOn_innerFrontier_iff_integrableOn_omegaCone hK F]
  exact integrable_congr <| (ae_restrict_iff' (isOpen_omegaCone C).measurableSet).mpr <|
    Eventually.of_forall fun v hv ↦ by dsimp only; rw [radialDensity_eq_absSupport hK hv]

/-- **Radial integral transformation formula (Bochner `integral` form)**:
$$\int_{\partial_i K} F(y)\,d\mathcal{H}^{n-1}(y)
  = \int_{\Omega_C} F(r_K(v))\,\frac{\varrho_K(v)^{n-1}}{|\langle v, \alpha_K(v)\rangle|}\,
    d\sigma(v).$$ -/
theorem integral_innerFrontier_eq_integral_omegaCone [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) (F : E → ℝ) :
    ∫ y in innerFrontier C K, F y ∂μHE[finrank ℝ E - 1] =
      ∫ v in omegaCone C,
        F (pseudoRadialMap K v) *
          (pseudoRadialFun K v.val ^ (finrank ℝ E - 1) / |⟪v.val, (radialGaussMapPC K v).val⟫|)
        ∂(volume : Measure E).toSphere := by
  have he := measurableEmbedding_domRestrict_pseudoRadialMap hK
  have hc := MeasurableEmbedding.subtypeVal (isOpen_omegaCone C).measurableSet
  rw [restrict_euclideanHausdorffMeasure_innerFrontier_eq_map hK, he.integral_map]
  simp only [domRestrict_apply, ← Function.comp_apply (f := F)]
  rw [← hc.integral_map, map_comap_subtypeVal (isOpen_omegaCone C).measurableSet,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (aemeasurable_radialDensity hK)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ (isOpen_omegaCone C).measurableSet]
  exact setIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v _ ↦ by
    simp only [Function.comp_apply, smul_eq_mul, mul_comm, ENNReal.toReal_ofReal
      (div_nonneg (pow_nonneg (pseudoRadialFun_nonneg K v.val) _) (abs_nonneg _))]

/-- **Radial integral transformation formula (Bochner `integral`, support-function form)**:
$$\int_{\partial_i K} F(y)\,d\mathcal{H}^{n-1}(y)
  = \int_{\Omega_C} F(r_K(v))\,\frac{\varrho_K(v)^n}{\overline{h}_K(\alpha_K(v))}\,
    d\sigma(v).$$ -/
theorem integral_innerFrontier_eq_integral_omegaCone_absSupport [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) (F : E → ℝ) :
    ∫ y in innerFrontier C K, F y ∂μHE[finrank ℝ E - 1] =
      ∫ v in omegaCone C,
        F (pseudoRadialMap K v) *
          (pseudoRadialFun K v.val ^ finrank ℝ E /
            absPseudoSupportFun K (radialGaussMapPC K v).val)
        ∂(volume : Measure E).toSphere := by
  rw [integral_innerFrontier_eq_integral_omegaCone hK F]
  exact setIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v hv ↦ by
    rw [radialDensity_eq_absSupport hK hv]

end RadialIntegralFormula

/-! ### Section 4: Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

private noncomputable def vecFinTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma norm_vecFinTwo (a b : ℝ) : ‖vecFinTwo a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [vecFinTwo, Real.norm_eq_abs, sq_abs]

private lemma mem_interior_nonnegQuadrantFinTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 < x 0 ∧ 0 < x 1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    have hbv : ∀ a b : ℝ, Real.sqrt (a ^ 2 + b ^ 2) < r →
        x - vecFinTwo a b ∈ nonnegQuadrantFinTwo := fun a b hlt ↦ interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_vecFinTwo]; exact hlt
    have h0 := (hbv (r / 2) 0 (by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (half_pos hr).le]; exact half_lt_self hr)).1
    have h1 := (hbv 0 (r / 2) (by
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (half_pos hr).le]; exact half_lt_self hr)).2
    change 0 ≤ x 0 - r / 2 at h0; change 0 ≤ x 1 - r / 2 at h1; exact ⟨by linarith, by linarith⟩
  · refine mem_interior.mpr ⟨Metric.ball x (min (x 0) (x 1)), fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hx0 hx1)⟩
    have hc : ∀ i : Fin 2, |y i - x i| < min (x 0) (x 1) := fun i ↦ lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    exact ⟨by linarith [(abs_lt.mp (hc 0)).1, min_le_left (x 0) (x 1)],
      by linarith [(abs_lt.mp (hc 1)).1, min_le_right (x 0) (x 1)]⟩

private lemma innerFrontier_truncatedQuadrantFinTwo_eq :
    innerFrontier nonnegQuadrantFinTwo truncatedQuadrantFinTwo =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 = 1} := by
  ext x; simp only [mem_innerFrontier, mem_interior_nonnegQuadrantFinTwo_iff, mem_ofPred_eq]
  rw [isCPseudoCone_truncatedQuadrantFinTwo.isClosed.frontier_eq, Set.mem_sdiff,
    mem_truncatedQuadrantFinTwo]
  refine ⟨fun ⟨⟨⟨_, _, hsum⟩, hnot_int⟩, hx0, hx1⟩ ↦ ⟨hx0, hx1, le_antisymm ?_ hsum⟩,
    fun ⟨hx0, hx1, hsum⟩ ↦ ⟨⟨⟨hx0.le, hx1.le, hsum.ge⟩, fun hint ↦ ?_⟩, hx0, hx1⟩⟩
  · by_contra hgt; push Not at hgt; apply hnot_int
    set r : ℝ := min (min (x 0) (x 1)) ((x 0 + x 1 - 1) / 2)
    refine mem_interior.mpr ⟨Metric.ball x r, fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min (lt_min hx0 hx1) (by linarith))⟩
    have hc : ∀ i : Fin 2, |y i - x i| < r := fun i ↦ lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    have h0 := (abs_lt.mp (hc 0)).1; have h1 := (abs_lt.mp (hc 1)).1
    have hr := min_le_left (min (x 0) (x 1)) ((x 0 + x 1 - 1) / 2)
    exact ⟨by linarith [hr, min_le_left (x 0) (x 1)], by linarith [hr, min_le_right (x 0) (x 1)],
      by linarith [min_le_right (min (x 0) (x 1)) ((x 0 + x 1 - 1) / 2)]⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    have hy : x - vecFinTwo (r / 2) 0 ∈ truncatedQuadrantFinTwo := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_vecFinTwo,
        zero_pow two_ne_zero, add_zero, Real.sqrt_sq (half_pos hr).le]; exact half_lt_self hr
    have hsum' := hy.2.2; change 1 ≤ (x 0 - r / 2) + (x 1 - 0) at hsum'; linarith

/-- Non-vacuity witness: on `diagWulffFinTwo`, `pseudoRadialFun` at `((√2)⁻¹, (√2)⁻¹)` is `1`. -/
theorem pseudoRadialFun_diagWulffFinTwo_posDiag :
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹], by
        rw [mem_sphere_zero_iff_norm, show (EuclideanSpace.equiv (Fin 2) ℝ).symm
            ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] = vecFinTwo (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹
          from rfl, norm_vecFinTwo, inv_pow, Real.sq_sqrt zero_le_two]; norm_num⟩
    pseudoRadialFun diagWulffFinTwo v.val = 1 := by
  intro v
  have hv_om : v ∈ omegaCone nonnegQuadrantFinTwo := by
    rw [mem_omegaCone, mem_interior_nonnegQuadrantFinTwo_iff]
    exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two), inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)⟩
  have hinv := inv_pseudoRadialFun_coneWulffShape (C := nonnegQuadrantFinTwo)
    (Set.singleton_nonempty negDiagUnitFinTwo) isCompact_singleton
    (Set.singleton_subset_iff.mpr mem_omegaDualCone_negDiagUnitFinTwo)
    continuousOn_const (fun _ _ ↦ zero_lt_one) hv_om
  rw [← diagWulffFinTwo_def, image_singleton, csInf_singleton, div_one] at hinv
  have hinner : ⟪v.val, negDiagUnitFinTwo.val⟫ = -1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change (-(Real.sqrt 2)⁻¹) * (Real.sqrt 2)⁻¹ + (-(Real.sqrt 2)⁻¹) * (Real.sqrt 2)⁻¹ = -1
    rw [neg_mul, ← sq, inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [hinner, abs_neg, abs_one] at hinv; exact inv_eq_one.mp hinv

/-- Exact $1$-dimensional Hausdorff length `√2` of `innerFrontier nonnegQuadrantFinTwo
truncatedQuadrantFinTwo`. -/
theorem euclideanHausdorffMeasure_innerFrontier_truncatedQuadrantFinTwo :
    μHE[finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1]
      (innerFrontier nonnegQuadrantFinTwo truncatedQuadrantFinTwo) =
        ENNReal.ofReal (Real.sqrt 2) := by
  rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 from rfl,
    innerFrontier_truncatedQuadrantFinTwo_eq]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vecFinTwo (1 - s / Real.sqrt 2) (s / Real.sqrt 2)
  have hγ_iso : Isometry γ := Isometry.of_dist_eq fun s₁ s₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq,
      show γ s₁ - γ s₂ = vecFinTwo (-(s₁ - s₂) / Real.sqrt 2) ((s₁ - s₂) / Real.sqrt 2) by
        ext i; fin_cases i
        · change (1 - s₁ / Real.sqrt 2) - (1 - s₂ / Real.sqrt 2) = -(s₁ - s₂) / Real.sqrt 2; ring
        · change s₁ / Real.sqrt 2 - s₂ / Real.sqrt 2 = (s₁ - s₂) / Real.sqrt 2; ring,
      norm_vecFinTwo, neg_div, neg_sq, div_pow, Real.sq_sqrt zero_le_two,
      show (s₁ - s₂) ^ 2 / 2 + (s₁ - s₂) ^ 2 / 2 = (s₁ - s₂) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hγ_img : γ '' Ioo (0 : ℝ) (Real.sqrt 2) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 = 1} := by
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    ext x; simp only [mem_image, mem_ofPred_eq]; constructor
    · rintro ⟨s, ⟨hs0, hs2⟩, rfl⟩
      exact ⟨by change 0 < 1 - s / Real.sqrt 2; rw [sub_pos, div_lt_one hsq]; exact hs2,
        div_pos hs0 hsq, by change (1 - s / Real.sqrt 2) + s / Real.sqrt 2 = 1; ring⟩
    · rintro ⟨hx0, hx1, hsum⟩
      refine ⟨x 1 * Real.sqrt 2, ⟨mul_pos hx1 hsq, by nlinarith⟩, ?_⟩
      ext i; fin_cases i
      · change 1 - (x 1 * Real.sqrt 2) / Real.sqrt 2 = x 0
        rw [mul_div_cancel_right₀ _ hsq.ne']; linarith
      · change (x 1 * Real.sqrt 2) / Real.sqrt 2 = x 1; rw [mul_div_cancel_right₀ _ hsq.ne']
  rw [← hγ_img, hγ_iso.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
    hausdorffMeasure_real, Real.volume_Ioo, sub_zero]

/-- Non-vacuity `lintegral` witness on `truncatedQuadrantFinTwo`: the weighted spherical integral
of `1` over `omegaCone nonnegQuadrantFinTwo` equals `ENNReal.ofReal (Real.sqrt 2)`. -/
theorem lintegral_omegaCone_truncatedQuadrantFinTwo :
    ∫⁻ v in omegaCone nonnegQuadrantFinTwo,
      ENNReal.ofReal (pseudoRadialFun truncatedQuadrantFinTwo v.val ^
        (finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) /
        |⟪v.val, (radialGaussMapPC truncatedQuadrantFinTwo v).val⟫|)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = ENNReal.ofReal (Real.sqrt 2) := by
  have h := lintegral_innerFrontier_eq_lintegral_omegaCone isCPseudoCone_truncatedQuadrantFinTwo 1
  simp only [Pi.one_apply, one_mul, setLIntegral_one] at h
  rw [← h, euclideanHausdorffMeasure_innerFrontier_truncatedQuadrantFinTwo]

/-- Non-vacuity Bochner `integral` witness on `truncatedQuadrantFinTwo`: the weighted spherical
integral of `1` over `omegaCone nonnegQuadrantFinTwo` equals `Real.sqrt 2`. -/
theorem integral_omegaCone_truncatedQuadrantFinTwo :
    ∫ v in omegaCone nonnegQuadrantFinTwo,
      pseudoRadialFun truncatedQuadrantFinTwo v.val ^
        (finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) /
        |⟪v.val, (radialGaussMapPC truncatedQuadrantFinTwo v).val⟫|
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = Real.sqrt 2 := by
  have h := integral_innerFrontier_eq_integral_omegaCone isCPseudoCone_truncatedQuadrantFinTwo
    (fun _ ↦ (1 : ℝ))
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h
  rw [← h, euclideanHausdorffMeasure_innerFrontier_truncatedQuadrantFinTwo,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]

end EuclideanFinTwoWitnesses

end Convex

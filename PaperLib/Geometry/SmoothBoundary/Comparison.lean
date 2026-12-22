module

public import PaperLib.Geometry.SmoothBoundary.MeanCurvature

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Boundary Mean-Curvature Comparison Principle and Connected Exterior Complements

This module develops the geometric maximum-principle consequences for boundary mean curvature on
compact smooth-boundary domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) in `TauCeti.PDE`:

1. **Geometric tangency comparison (`inner_boundaryShapeOperator_le_of_subset`,
   `boundaryMeanCurvature_le_of_subset`)**: if `Ω₁ ⊆ Ω₂` are compact smooth-boundary domains
   sharing a boundary point `x₀ ∈ frontier Ω₁ ∩ frontier Ω₂`, then their inward and outward unit
   normals agree at `x₀`, the outward shape operators satisfy
   `⟪boundaryShapeOperator Ω₂ x₀ v, v⟫_ℝ ≤ ⟪boundaryShapeOperator Ω₁ x₀ v, v⟫_ℝ` for every
   `v ∈ ℝⁿ`, and `boundaryMeanCurvature Ω₂ x₀ ≤ boundaryMeanCurvature Ω₁ x₀`.
2. **Circumscribing-ball lower bound and strictly mean-convex boundary points
   (`div_le_boundaryMeanCurvature_of_subset_closedBall`,
   `exists_mem_frontier_div_le_boundaryMeanCurvature`,
   `exists_mem_frontier_boundaryMeanCurvature_pos`)**: every nonempty compact smooth-boundary
   domain `Ω ⊆ closedBall c R` satisfies `0 < R` and admits `x ∈ frontier Ω` with
   `((n : ℝ) - 1) / R ≤ boundaryMeanCurvature Ω x`, and in particular every nonempty compact
   smooth-boundary domain admits `x ∈ frontier Ω` with `0 < boundaryMeanCurvature Ω x`.
3. **Connectedness of the exterior complement
   (`IsCompactSmoothDomain.isPreconnected_compl_of_isMeanConvex`,
   `isConnected_compl_of_isMeanConvex`) and spherical-shell sharpness**: if `Ω` is a compact
   smooth-boundary domain with `IsMeanConvex Ω`, then `Ωᶜ` cannot trap any bounded connected
   cavity component, so `Ωᶜ` is connected; conversely, spherical shells
   `closedBall c r₂ \ ball c r₁` (`0 < r₁ < r₂`) fail `IsMeanConvex` and have disconnected
   exterior complements.

## Main declarations

* `TauCeti.PDE.boundaryInwardUnitNormal_eq_of_subset`
* `TauCeti.PDE.boundaryOutwardUnitNormal_eq_of_subset`
* `TauCeti.PDE.inner_boundaryShapeOperator_le_of_subset`
* `TauCeti.PDE.boundaryMeanCurvature_le_of_subset`
* `TauCeti.PDE.div_le_boundaryMeanCurvature_of_subset_closedBall`
* `TauCeti.PDE.exists_mem_frontier_div_le_boundaryMeanCurvature`
* `TauCeti.PDE.exists_mem_frontier_boundaryMeanCurvature_pos`
* `TauCeti.PDE.IsCompactSmoothDomain.isPreconnected_compl_of_isMeanConvex`
* `TauCeti.PDE.isConnected_compl_of_isMeanConvex`
* `TauCeti.PDE.annulus_nonempty`
* `TauCeti.PDE.not_isPreconnected_compl_annulus`
* `TauCeti.PDE.not_isConnected_compl_annulus`
* `TauCeti.PDE.exists_isCompactSmoothDomain_not_isConnected_compl`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter Metric Module Set TopologicalSpace Topology
open scoped ContDiff Gradient InnerProductSpace Real

namespace TauCeti.PDE

/-! ### Geometric Shape-Operator and Mean-Curvature Comparison Principle -/

section TangencyComparison

variable {n : ℕ}

private theorem contDiff_gradient {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (gradient φ) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
    (hφ.fderiv_right (by simp))

private theorem hasDerivAt_comp_smooth {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {γ : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ ρ (γ s)) ⟪gradient ρ (γ t), v⟫_ℝ t := by
  have hd : HasDerivAt (ρ ∘ γ) (fderiv ℝ ρ (γ t) v) t :=
    ((hρ.differentiable (by simp)) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  rwa [(hasGradientAt_iff_hasFDerivAt.mp
    ((hρ.differentiable (by simp)) (γ t)).hasGradientAt).fderiv,
    InnerProductSpace.toDual_apply_apply] at hd

private theorem gradient_neg_of_contDiff {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (-ρ) y = -gradient ρ y := by
  have hf := hasGradientAt_iff_hasFDerivAt.mp ((hρ.differentiable (by simp) y).hasGradientAt)
  have hneg : HasFDerivAt (-ρ) (InnerProductSpace.toDual ℝ _ (-gradient ρ y)) y := by
    simpa [map_neg] using hf.neg
  exact (hasGradientAt_iff_hasFDerivAt.mpr hneg).gradient

private theorem gradient_sub_of_contDiff {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : ContDiff ℝ ∞ ρ₁) (h₂ : ContDiff ℝ ∞ ρ₂) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (ρ₂ - ρ₁) y = gradient ρ₂ y - gradient ρ₁ y := by
  have hf₁ := hasGradientAt_iff_hasFDerivAt.mp ((h₁.differentiable (by simp) y).hasGradientAt)
  have hf₂ := hasGradientAt_iff_hasFDerivAt.mp ((h₂.differentiable (by simp) y).hasGradientAt)
  have hsub : HasFDerivAt (ρ₂ - ρ₁)
      (InnerProductSpace.toDual ℝ _ (gradient ρ₂ y - gradient ρ₁ y)) y := by
    simpa [map_sub] using hf₂.sub hf₁
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsub).gradient

/-- Second-derivative test at a local minimum `t = 0` of a real function `h : ℝ → ℝ`. -/
private theorem second_deriv_nonneg_of_local_min {h h' : ℝ → ℝ} {c : ℝ}
    (h0 : HasDerivAt h 0 0) (hc : HasDerivAt h' c 0)
    (hh' : ∀ᶠ t in 𝓝 0, HasDerivAt h (h' t) t)
    (hmin : ∀ᶠ t in 𝓝 0, h 0 ≤ h t) : 0 ≤ c := by
  by_contra hneg
  push Not at hneg
  have h0_eq : h' 0 = 0 := (hh'.self_of_nhds).unique h0
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, h' t < 0 := by
    filter_upwards [hc.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg),
      self_mem_nhdsWithin] with t ht ht_pos
    rw [mem_Ioi] at ht_pos
    simp only [zero_add, smul_eq_mul, h0_eq, sub_zero] at ht
    have hmul := mul_lt_mul_of_pos_left ht ht_pos
    rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_zero] at hmul
  obtain ⟨s₁, hs₁_mem, hs₁⟩ := (hh'.and hmin).exists_mem
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hs₁_mem
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
  set δ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have hδ_lt₂ : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  have hIcc_ball₁ : ∀ t ∈ Icc 0 δ, t ∈ ball (0 : ℝ) δ₁ := fun t ht ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hδ_lt₁
  have hcont_Icc : ContinuousOn h (Icc 0 δ) := fun t ht ↦
    ((hs₁ t (hball₁ (hIcc_ball₁ t ht))).1.continuousAt).continuousWithinAt
  have hderiv_Ioo : ∀ t ∈ Ioo 0 δ, HasDerivAt h (h' t) t := fun t ht ↦
    (hs₁ t (hball₁ (hIcc_ball₁ t ⟨ht.1.le, ht.2.le⟩))).1
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope h h' hδ_pos hcont_Icc hderiv_Ioo
  have hδ_ge : h 0 ≤ h δ :=
    (hs₁ δ (hball₁ (hIcc_ball₁ δ ⟨hδ_pos.le, le_rfl⟩))).2
  have hslope_nn : 0 ≤ (h δ - h 0) / (δ - 0) :=
    div_nonneg (sub_nonneg.mpr hδ_ge) (by linarith)
  have hξ_neg : h' ξ < 0 := by
    refine hball₂ ⟨?_, hξ.1⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact hξ.2.trans hδ_lt₂
  linarith

/-- If `Ω₁ ⊆ Ω₂` are compact smooth-boundary domains (`n ≥ 2`) sharing a boundary point
`x₀ ∈ frontier Ω₁ ∩ frontier Ω₂`, then their inward unit normals coincide at `x₀`. -/
theorem boundaryInwardUnitNormal_eq_of_subset (hn : 2 ≤ n)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₁ : IsCompactSmoothDomain Ω₁) (hΩ₂ : IsCompactSmoothDomain Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₀ ∈ frontier Ω₁) (hx₂ : x₀ ∈ frontier Ω₂) :
    boundaryInwardUnitNormal Ω₁ x₀ = boundaryInwardUnitNormal Ω₂ x₀ := by
  have hx₁' : x₀ ∈ frontier (interior Ω₁) := hΩ₁.frontier_interior.symm ▸ hx₁
  have hx₂' : x₀ ∈ frontier (interior Ω₂) := hΩ₂.frontier_interior.symm ▸ hx₂
  set ν₁ := boundaryInwardUnitNormal Ω₁ x₀
  set ν₂ := boundaryInwardUnitNormal Ω₂ x₀
  have hin₁ := hasInwardUnitNormalAt_boundaryInwardUnitNormal hn hΩ₁.isSmoothBoundedDomain_interior
    hx₁'
  obtain ⟨_, hν₁_norm, ⟨ε₁, hε₁, hray₁⟩, htan₁⟩ := hasInwardUnitNormalAt_iff.mp hin₁
  have hν₂_norm : ‖ν₂‖ = 1 :=
    norm_boundaryInwardUnitNormal hn hΩ₂.isSmoothBoundedDomain_interior hx₂'
  obtain ⟨ρ₂, hρ₂_cd, hρ₂_pos, hρ₂_zero, hρ₂_neg, hρ₂_grad⟩ :=
    exists_globalSmoothDefiningFunction hn hΩ₂.isSmoothBoundedDomain_interior
  have hgrad₂_eq : gradient ρ₂ x₀ = ν₂ :=
    (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn hΩ₂.isSmoothBoundedDomain_interior
      hx₂').mp (((hρ₂_grad x₀ hx₂').2 _).mpr rfl)
  have hinner_nn : 0 ≤ ⟪ν₂, ν₁⟫_ℝ := by
    have hd_ray : HasDerivAt (fun t : ℝ ↦ ρ₂ (x₀ + t • ν₁)) ⟪ν₂, ν₁⟫_ℝ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • ν₁) ν₁ 0 := by
        have hd := ((hasDerivAt_id (0 : ℝ)).smul_const ν₁).const_add x₀
        rwa [one_smul] at hd
      have hd := hasDerivAt_comp_smooth hρ₂_cd hline
      rwa [zero_smul, add_zero, hgrad₂_eq] at hd
    by_contra hneg
    push Not at hneg
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ρ₂ (x₀ + t • ν₁) < 0 := by
      filter_upwards [hd_ray.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg),
        Ioo_mem_nhdsGT hε₁] with t ht ht_Ioo
      have ht_pos : 0 < t := ht_Ioo.1
      simp only [zero_add, zero_smul, add_zero, hρ₂_zero x₀ hx₂', sub_zero, smul_eq_mul] at ht
      have hmul := mul_lt_mul_of_pos_left ht ht_pos
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_zero] at hmul
    obtain ⟨t, ht_neg, ht_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT hε₁)).exists
    have ht_in₂ : x₀ + t • ν₁ ∈ interior Ω₂ := interior_mono hsub (hray₁ t ht_Ioo)
    linarith [hρ₂_pos _ ht_in₂]
  have horth_imp : ∀ τ : EuclideanSpace ℝ (Fin n), ⟪τ, ν₁⟫_ℝ = 0 → ⟪ν₂, τ⟫_ℝ = 0 := by
    intro τ hτ
    obtain ⟨γ, hγ0, hγ_hd, hγ_fr⟩ := htan₁ τ hτ
    have hd_γ : HasDerivAt (fun r ↦ ρ₂ (γ r)) ⟪ν₂, τ⟫_ℝ 0 := by
      have hd := hasDerivAt_comp_smooth hρ₂_cd hγ_hd
      rwa [hγ0, hgrad₂_eq] at hd
    have hmin : IsLocalMin (fun r ↦ ρ₂ (γ r)) 0 := by
      filter_upwards [hγ_fr] with r hr
      simp only [hγ0, hρ₂_zero x₀ hx₂']
      have hmem₂ : γ r ∈ closure (interior Ω₂) := by
        rw [hΩ₂.closure_interior]
        exact hsub (hΩ₁.isClosed.closure_eq ▸ frontier_subset_closure
          (by rwa [← hΩ₁.frontier_interior]))
      rw [closure_eq_interior_union_frontier] at hmem₂
      rcases hmem₂ with hin | hfr
      · exact (hρ₂_pos (γ r) (by rwa [interior_interior] at hin)).le
      · exact (hρ₂_zero (γ r) hfr).symm.le
    exact IsLocalMin.hasDerivAt_eq_zero hmin hd_γ
  set τ := ν₂ - ⟪ν₂, ν₁⟫_ℝ • ν₁
  have hτ_orth : ⟪τ, ν₁⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ‖ν₁‖ = 1 from hν₁_norm, one_pow, mul_one, sub_self]
  have hν₂_τ : ⟪ν₂, τ⟫_ℝ = 0 := horth_imp τ hτ_orth
  have hτ_norm_sq : ‖τ‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪τ, τ⟫_ℝ = ⟪ν₂, τ⟫_ℝ - ⟪ν₂, ν₁⟫_ℝ * ⟪ν₁, τ⟫_ℝ := by
            rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by
            rw [hν₂_τ, show ⟪ν₁, τ⟫_ℝ = ⟪τ, ν₁⟫_ℝ from real_inner_comm _ _, hτ_orth,
              mul_zero, sub_zero]
  have hτ_zero : τ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hτ_norm_sq)
  have hν₂_smul : ν₂ = ⟪ν₂, ν₁⟫_ℝ • ν₁ := sub_eq_zero.mp hτ_zero
  have hc1 : ⟪ν₂, ν₁⟫_ℝ = 1 := by
    have hnorm_eq : ‖ν₂‖ = |⟪ν₂, ν₁⟫_ℝ| * ‖ν₁‖ := by
      conv_lhs => rw [hν₂_smul, norm_smul, Real.norm_eq_abs]
    rw [hν₂_norm, show ‖ν₁‖ = 1 from hν₁_norm, mul_one, abs_of_nonneg hinner_nn] at hnorm_eq
    exact hnorm_eq.symm
  rw [hν₂_smul, hc1, one_smul]

/-- If `Ω₁ ⊆ Ω₂` are compact smooth-boundary domains (`n ≥ 2`) sharing a boundary point
`x₀ ∈ frontier Ω₁ ∩ frontier Ω₂`, then their outward unit normals coincide at `x₀`. -/
theorem boundaryOutwardUnitNormal_eq_of_subset (hn : 2 ≤ n)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₁ : IsCompactSmoothDomain Ω₁) (hΩ₂ : IsCompactSmoothDomain Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₀ ∈ frontier Ω₁) (hx₂ : x₀ ∈ frontier Ω₂) :
    boundaryOutwardUnitNormal Ω₁ x₀ = boundaryOutwardUnitNormal Ω₂ x₀ := by
  rw [boundaryOutwardUnitNormal_def, boundaryOutwardUnitNormal_def,
    boundaryInwardUnitNormal_eq_of_subset hn hΩ₁ hΩ₂ hsub hx₁ hx₂]

/-- **Geometric shape-operator quadratic-form comparison**: if `Ω₁ ⊆ Ω₂` are compact
smooth-boundary domains in `ℝⁿ` (`n ≥ 2`) sharing a boundary point
`x₀ ∈ frontier Ω₁ ∩ frontier Ω₂`, then for every `v ∈ ℝⁿ`,
`⟪boundaryShapeOperator Ω₂ x₀ v, v⟫_ℝ ≤ ⟪boundaryShapeOperator Ω₁ x₀ v, v⟫_ℝ`. -/
theorem inner_boundaryShapeOperator_le_of_subset (hn : 2 ≤ n)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₁ : IsCompactSmoothDomain Ω₁) (hΩ₂ : IsCompactSmoothDomain Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₀ ∈ frontier Ω₁) (hx₂ : x₀ ∈ frontier Ω₂)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪boundaryShapeOperator Ω₂ x₀ v, v⟫_ℝ ≤ ⟪boundaryShapeOperator Ω₁ x₀ v, v⟫_ℝ := by
  have hx₁' : x₀ ∈ frontier (interior Ω₁) := hΩ₁.frontier_interior.symm ▸ hx₁
  have hx₂' : x₀ ∈ frontier (interior Ω₂) := hΩ₂.frontier_interior.symm ▸ hx₂
  have hν_eq : boundaryInwardUnitNormal Ω₁ x₀ = boundaryInwardUnitNormal Ω₂ x₀ :=
    boundaryInwardUnitNormal_eq_of_subset hn hΩ₁ hΩ₂ hsub hx₁ hx₂
  have hP_eq : boundaryTangentialProj Ω₂ x₀ = boundaryTangentialProj Ω₁ x₀ := by
    ext w i
    simp [boundaryOutwardUnitNormal_eq_of_subset hn hΩ₁ hΩ₂ hsub hx₁ hx₂]
  set ν := boundaryInwardUnitNormal Ω₁ x₀
  obtain ⟨ρ₁, hρ₁_cd, _, hρ₁_zero, _, hρ₁_grad⟩ :=
    exists_globalSmoothDefiningFunction hn hΩ₁.isSmoothBoundedDomain_interior
  obtain ⟨ρ₂, hρ₂_cd, hρ₂_pos, hρ₂_zero, _, hρ₂_grad⟩ :=
    exists_globalSmoothDefiningFunction hn hΩ₂.isSmoothBoundedDomain_interior
  have heq₁ : ∀ y ∈ frontier (interior Ω₁), gradient ρ₁ y = boundaryInwardUnitNormal Ω₁ y :=
    fun y hy ↦ (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn
      hΩ₁.isSmoothBoundedDomain_interior hy).mp (((hρ₁_grad y hy).2 _).mpr rfl)
  have heq₂ : ∀ y ∈ frontier (interior Ω₂), gradient ρ₂ y = boundaryInwardUnitNormal Ω₂ y :=
    fun y hy ↦ (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn
      hΩ₂.isSmoothBoundedDomain_interior hy).mp (((hρ₂_grad y hy).2 _).mpr rfl)
  rw [inner_boundaryShapeOperator_eq_of_inwardNormalGradient hn
      hΩ₁.isSmoothBoundedDomain_interior hx₁' hρ₁_cd (Filter.Eventually.of_forall heq₁) v v,
    inner_boundaryShapeOperator_eq_of_inwardNormalGradient hn
      hΩ₂.isSmoothBoundedDomain_interior hx₂' hρ₂_cd (Filter.Eventually.of_forall heq₂) v v,
    hP_eq, neg_le_neg_iff]
  set τ := boundaryTangentialProj Ω₁ x₀ v
  have hτ : ⟪τ, ν⟫_ℝ = 0 := by
    rw [real_inner_comm]
    have h := inner_boundaryOutwardUnitNormal_boundaryTangentialProj hn
      hΩ₁.isSmoothBoundedDomain_interior hx₁' v
    rw [boundaryOutwardUnitNormal_def, inner_neg_left, neg_eq_zero] at h
    exact h
  obtain ⟨V₁, φ₁, hV₁, hx₀V₁, hφ₁, hφ₁_0, hgrad₁, hchart₁⟩ :=
    (isSmoothBoundedDomain_iff.mp hΩ₁.isSmoothBoundedDomain_interior).2.2 x₀ hx₁'
  obtain ⟨e, g, a, b, hex₀, heν₀, ha, hb, hg_cd, _, hg0, hdg0, _, hg_lt, _, hmem_fr₁, _⟩ :=
    exists_smoothGraphChart_of_definingFunction hn isOpen_interior hV₁ hx₀V₁ hφ₁ hφ₁_0 hgrad₁
      hchart₁
  have hν_chart : -(‖gradient φ₁ x₀‖⁻¹ • gradient φ₁ x₀) = ν :=
    (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn hΩ₁.isSmoothBoundedDomain_interior
      hx₁').mp ((hasInwardUnitNormalAt_iff_of_definingFunction hn isOpen_interior hV₁ hx₀V₁ hx₁'
        hφ₁ hgrad₁ hchart₁ _).mpr rfl)
  rw [hν_chart] at heν₀
  have heν₀' : e.linearIsometryEquiv ν = WithLp.toLp 2 ((1 : ℝ), 0) := heν₀
  have he_symm_fst : e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), 0)) = ν := by
    rw [← heν₀']; exact e.linearIsometryEquiv.symm_apply_apply ν
  have hτ_fst : (WithLp.ofLp (e.linearIsometryEquiv τ)).1 = 0 := by
    have h1 : ⟪e.linearIsometryEquiv τ, WithLp.toLp 2 ((1 : ℝ), 0)⟫_ℝ = 0 := by
      rw [← heν₀', e.linearIsometryEquiv.inner_map_map (𝕜 := ℝ)]
      exact hτ
    simpa [WithLp.prod_inner_apply] using h1
  set w : EuclideanSpace ℝ (Fin (n - 1)) := (WithLp.ofLp (e.linearIsometryEquiv τ)).2
  have he_symm_snd : e.symm.linearIsometryEquiv (WithLp.toLp 2 ((0 : ℝ), w)) = τ := by
    have hsplit : WithLp.toLp 2 ((0 : ℝ), w) = e.linearIsometryEquiv τ :=
      WithLp.ofLp_injective 2 (Prod.ext hτ_fst.symm rfl)
    rw [hsplit]
    exact e.linearIsometryEquiv.symm_apply_apply τ
  let φ : ℝ → ℝ := fun t ↦ g (t • w)
  have hφ_cd : ContDiff ℝ ∞ φ := hg_cd.comp (contDiff_id.smul contDiff_const)
  have hφ0 : φ 0 = 0 := by simp [φ, hg0]
  have hdφ0 : HasDerivAt φ 0 0 := by
    have h1 : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) ((0 : ℝ) • w) := by
      rw [zero_smul, ← hdg0]
      exact (hg_cd.differentiable (by simp) 0).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
      have hd := (hasDerivAt_id (0 : ℝ)).smul_const w
      rwa [one_smul] at hd
    have hc := h1.comp_hasDerivAt 0 h2
    rwa [zero_apply] at hc
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • τ + φ t • ν
  have hγ0 : γ 0 = x₀ := by simp [γ, hφ0]
  have hγ_eq_chart : ∀ t : ℝ, γ t = e.symm (WithLp.toLp 2 (φ t, t • w)) := fun t ↦ by
    have hvadd := e.symm.map_vadd (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
      (WithLp.toLp 2 (φ t, t • w))
    have he0 : e.symm 0 = x₀ := by rw [← hex₀, e.symm_apply_apply]
    rw [vadd_eq_add, add_zero, vadd_eq_add, he0] at hvadd
    have hlin : e.symm.linearIsometryEquiv (WithLp.toLp 2 (φ t, t • w)) = φ t • ν + t • τ := by
      have hdecomp : WithLp.toLp 2 (φ t, t • w) =
          φ t • WithLp.toLp 2 ((1 : ℝ), 0) + t • WithLp.toLp 2 ((0 : ℝ), w) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      rw [hdecomp, map_add, map_smul, map_smul, he_symm_fst, he_symm_snd]
    change x₀ + t • τ + φ t • ν = _
    rw [hvadd, hlin]
    abel
  have hγ_fr : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ frontier (interior Ω₁) := by
    have hcont_tw : Continuous (fun t : ℝ ↦ t • w) := continuous_id.smul continuous_const
    have hev_ball : ∀ᶠ t : ℝ in 𝓝 0, ‖t • w‖ < b := by
      have : (0 : ℝ) ∈ (fun t : ℝ ↦ ‖t • w‖) ⁻¹' Iio b := by simp [hb]
      exact (isOpen_Iio.preimage hcont_tw.norm).mem_nhds this
    filter_upwards [hev_ball] with t ht
    rw [hγ_eq_chart t]
    have h0_cyl : WithLp.toLp 2 ((0 : ℝ), t • w) ∈ normalCylinder a b := by
      rw [mem_normalCylinder]
      exact ⟨by simp [ha], by simp [ha], ht⟩
    have hgb := abs_lt.mp (hg_lt _ h0_cyl)
    refine (hmem_fr₁ (WithLp.toLp 2 (φ t, t • w)) ?_).mpr rfl
    rw [mem_normalCylinder]
    exact ⟨by change -a < g (t • w); linarith, by change g (t • w) < a; linarith, ht⟩
  let q : EuclideanSpace ℝ (Fin n) → ℝ := ρ₂ - ρ₁
  have hq_cd : ContDiff ℝ ∞ q := hρ₂_cd.sub hρ₁_cd
  have hq_grad0 : gradient q x₀ = 0 := by
    rw [gradient_sub_of_contDiff hρ₁_cd hρ₂_cd x₀, heq₂ x₀ hx₂', heq₁ x₀ hx₁', ← hν_eq, sub_self]
  let h : ℝ → ℝ := fun t ↦ q (γ t)
  have hh0 : h 0 = 0 := by simp [h, q, hγ0, hρ₂_zero x₀ hx₂', hρ₁_zero x₀ hx₁']
  have hh_min : ∀ᶠ t : ℝ in 𝓝 0, h 0 ≤ h t := by
    filter_upwards [hγ_fr] with t ht
    rw [hh0]
    have h1 : ρ₁ (γ t) = 0 := hρ₁_zero (γ t) ht
    have hmem₂ : γ t ∈ closure (interior Ω₂) := by
      rw [hΩ₂.closure_interior]
      exact hsub (hΩ₁.isClosed.closure_eq ▸ frontier_subset_closure
        (by rwa [← hΩ₁.frontier_interior]))
    have h2 : 0 ≤ ρ₂ (γ t) := by
      rw [closure_eq_interior_union_frontier] at hmem₂
      rcases hmem₂ with hin | hfr
      · exact (hρ₂_pos (γ t) (by rwa [interior_interior] at hin)).le
      · exact (hρ₂_zero (γ t) hfr).symm.le
    simp [h, q, h1, h2]
  let γ' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ τ + deriv φ t • ν
  have hγ_deriv : ∀ t, HasDerivAt γ (γ' t) t := fun t ↦ by
    have hd_lin : HasDerivAt (fun s : ℝ ↦ x₀ + s • τ) τ t := by
      have hd := ((hasDerivAt_id t).smul_const τ).const_add x₀
      rwa [one_smul] at hd
    have hd_φ : HasDerivAt (fun s : ℝ ↦ φ s • ν) (deriv φ t • ν) t :=
      ((hφ_cd.differentiable (by simp) t).hasDerivAt).smul_const ν
    exact hd_lin.add hd_φ
  have hγ'0 : γ' 0 = τ := by simp [γ', hdφ0.deriv]
  let h' : ℝ → ℝ := fun t ↦ ⟪gradient q (γ t), γ' t⟫_ℝ
  have hh_deriv : ∀ t, HasDerivAt h (h' t) t := fun t ↦ hasDerivAt_comp_smooth hq_cd (hγ_deriv t)
  have hh0_deriv : HasDerivAt h 0 0 := by
    have hd := hh_deriv 0
    dsimp only [h'] at hd
    rwa [hγ0, hq_grad0, inner_zero_left] at hd
  have hγ'_deriv0 : HasDerivAt γ' (deriv (deriv φ) 0 • ν) 0 := by
    have hd_cd : ContDiff ℝ (1 : WithTop ℕ∞) (deriv φ) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp (hφ_cd.of_le (by simp))).2.2
    have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
      (hd_cd.differentiable (by simp) 0).hasDerivAt
    exact (hd2.smul_const ν).const_add τ
  have hGq_deriv0 : HasDerivAt (fun t ↦ gradient q (γ t)) (fderiv ℝ (gradient q) x₀ τ) 0 := by
    have hfd : HasFDerivAt (gradient q) (fderiv ℝ (gradient q) x₀) (γ 0) :=
      hγ0.symm ▸ ((contDiff_gradient hq_cd).differentiable (by simp) x₀).hasFDerivAt
    have hc := hfd.comp_hasDerivAt 0 (hγ_deriv 0)
    rwa [hγ'0] at hc
  have hh'_deriv0 : HasDerivAt h' ⟪fderiv ℝ (gradient q) x₀ τ, τ⟫_ℝ 0 := by
    have hp := HasDerivAt.inner ℝ hGq_deriv0 hγ'_deriv0
    rwa [hγ0, hγ'0, hq_grad0, inner_zero_left, zero_add] at hp
  have hge0 : 0 ≤ ⟪fderiv ℝ (gradient q) x₀ τ, τ⟫_ℝ :=
    second_deriv_nonneg_of_local_min hh0_deriv hh'_deriv0
      (Filter.Eventually.of_forall hh_deriv) hh_min
  have hgrad_q_eq : gradient q = gradient ρ₂ - gradient ρ₁ :=
    funext fun y ↦ gradient_sub_of_contDiff hρ₁_cd hρ₂_cd y
  rw [hgrad_q_eq, fderiv_sub ((contDiff_gradient hρ₂_cd).differentiable (by simp) x₀)
    ((contDiff_gradient hρ₁_cd).differentiable (by simp) x₀), sub_apply,
    inner_sub_left] at hge0
  linarith

/-- **Geometric mean-curvature comparison principle**: if `Ω₁ ⊆ Ω₂` are compact smooth-boundary
domains in `ℝⁿ` (`n ≥ 2`) sharing a boundary point `x₀ ∈ frontier Ω₁ ∩ frontier Ω₂`, then
`boundaryMeanCurvature Ω₂ x₀ ≤ boundaryMeanCurvature Ω₁ x₀`. -/
theorem boundaryMeanCurvature_le_of_subset (hn : 2 ≤ n)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₁ : IsCompactSmoothDomain Ω₁) (hΩ₂ : IsCompactSmoothDomain Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₀ ∈ frontier Ω₁) (hx₂ : x₀ ∈ frontier Ω₂) :
    boundaryMeanCurvature Ω₂ x₀ ≤ boundaryMeanCurvature Ω₁ x₀ := by
  rw [boundaryMeanCurvature_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
    boundaryMeanCurvature_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)]
  exact Finset.sum_le_sum fun i _ ↦
    inner_boundaryShapeOperator_le_of_subset hn hΩ₁ hΩ₂ hsub hx₁ hx₂ _

end TangencyComparison

/-! ### Circumscribing-Ball Lower Bound and Strictly Mean-Convex Boundary Points -/

section CircumscribingBallBound

variable {n : ℕ}

/-- **Pointwise circumscribing-ball mean-curvature bound**: if `Ω` is a compact smooth-boundary
domain enclosed in `closedBall c R` (`R > 0`) and touching the sphere at
`x₀ ∈ frontier Ω ∩ sphere c R`, then `((n : ℝ) - 1) / R ≤ boundaryMeanCurvature Ω x₀`. -/
theorem div_le_boundaryMeanCurvature_of_subset_closedBall (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) (hsub : Ω ⊆ closedBall c R)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) (hsph : x₀ ∈ sphere c R) :
    ((n : ℝ) - 1) / R ≤ boundaryMeanCurvature Ω x₀ := by
  have hx_ball : x₀ ∈ frontier (closedBall c R) := by
    rw [frontier_closedBall_eq_sphere (by omega) c hR]
    exact hsph
  calc ((n : ℝ) - 1) / R = boundaryMeanCurvature (closedBall c R) x₀ :=
          (boundaryMeanCurvature_closedBall hn c hR hsph).symm
    _ ≤ boundaryMeanCurvature Ω x₀ :=
          boundaryMeanCurvature_le_of_subset hn hΩ (isCompactSmoothDomain_closedBall c hR) hsub
            hx₀ hx_ball

/-- **Circumscribing-ball mean-curvature lower bound**: every nonempty compact smooth-boundary
domain `Ω ⊆ closedBall c R` (`n ≥ 2`) has strictly positive circumscribing radius `0 < R` and
admits a boundary point `x ∈ frontier Ω` with `((n : ℝ) - 1) / R ≤ boundaryMeanCurvature Ω x`. -/
theorem exists_mem_frontier_div_le_boundaryMeanCurvature (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hsub : Ω ⊆ closedBall c R) :
    0 < R ∧ ∃ x ∈ frontier Ω, ((n : ℝ) - 1) / R ≤ boundaryMeanCurvature Ω x := by
  obtain ⟨x₀, hx₀Ω, hx₀_max⟩ := hΩ.isCompact.exists_isMaxOn hne
    ((continuous_id.sub continuous_const).norm.continuousOn)
  set R₀ := ‖x₀ - c‖
  have hR₀_le : R₀ ≤ R := by simpa [R₀, dist_eq_norm] using mem_closedBall.mp (hsub hx₀Ω)
  have hR₀_pos : 0 < R₀ := by
    obtain ⟨z, hz⟩ := hΩ.nonempty_interior_iff.mpr hne
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    by_cases hzc : z = c
    · subst hzc
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      let w : EuclideanSpace ℝ (Fin n) := z + (r₀ / 2) • e₀
      have hw_ball : w ∈ ball z r₀ := by
        rw [mem_ball, dist_eq_norm]
        simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hr₀), he₀, mul_one]
        linarith
      have hwΩ : w ∈ Ω := interior_subset (hball hw_ball)
      have hw_le : ‖w - z‖ ≤ R₀ := hx₀_max hwΩ
      have hw_norm : ‖w - z‖ = r₀ / 2 := by
        rw [show w - z = (r₀ / 2) • e₀ by simp [w], norm_smul,
          Real.norm_of_nonneg (by positivity), he₀, mul_one]
      linarith
    · exact (norm_pos_iff.mpr (sub_ne_zero.mpr hzc)).trans_le (hx₀_max (interior_subset hz))
  have hsub₀ : Ω ⊆ closedBall c R₀ := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact hx₀_max hy
  have hx₀_not_int : x₀ ∉ interior Ω := by
    intro hx₀_int
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    set u := R₀⁻¹ • (x₀ - c)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀_pos.le),
        show ‖x₀ - c‖ = R₀ from rfl, inv_mul_cancel₀ hR₀_pos.ne']
    let y := x₀ + (δ / 2) • u
    have hy_ball : y ∈ ball x₀ δ := by
      rw [mem_ball, dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ),
        hu_norm, mul_one]
      linarith
    have hyΩ : y ∈ Ω := interior_subset (hball_sub hy_ball)
    have hy_le : ‖y - c‖ ≤ R₀ := hx₀_max hyΩ
    have hy_eq : y - c = (R₀ + δ / 2) • u := by
      have h1 : x₀ - c = R₀ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hR₀_pos.ne']
      calc y - c = (x₀ - c) + (δ / 2) • u := by simp only [y]; abel
        _ = R₀ • u + (δ / 2) • u := by rw [h1]
        _ = (R₀ + δ / 2) • u := (add_smul R₀ (δ / 2) u).symm
    have hy_norm : ‖y - c‖ = R₀ + δ / 2 := by
      rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu_norm, mul_one]
    linarith
  have hx₀_fr : x₀ ∈ frontier Ω := ⟨subset_closure hx₀Ω, hx₀_not_int⟩
  have hx₀_sph : x₀ ∈ sphere c R₀ := mem_sphere_iff_norm.mpr rfl
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  refine ⟨hR₀_pos.trans_le hR₀_le, x₀, hx₀_fr, ?_⟩
  exact (div_le_div_of_nonneg_left hn1_nn hR₀_pos hR₀_le).trans
    (div_le_boundaryMeanCurvature_of_subset_closedBall hn hΩ c hR₀_pos hsub₀ hx₀_fr hx₀_sph)

/-- Every nonempty compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) admits at least one boundary
point `x ∈ frontier Ω` where `0 < boundaryMeanCurvature Ω x`. -/
theorem exists_mem_frontier_boundaryMeanCurvature_pos (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty) :
    ∃ x ∈ frontier Ω, 0 < boundaryMeanCurvature Ω x := by
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall 0
  obtain ⟨hR_pos, x, hx, hle⟩ := exists_mem_frontier_div_le_boundaryMeanCurvature hn hΩ hne hR₀
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  exact ⟨x, hx, (div_pos hn1 hR_pos).trans_le hle⟩

end CircumscribingBallBound

/-! ### Connectedness of the Exterior Complement of a Mean-Convex Smooth Domain -/

section ConnectedComplement

variable {n : ℕ}

/-- In `ℝⁿ` (`n ≥ 2`), the exterior `(closedBall c R)ᶜ` (`R > 0`) is connected. -/
private theorem isConnected_compl_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) : IsConnected (closedBall c R)ᶜ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]; omega
  have hpunct : IsConnected ({c}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    isConnected_compl_singleton_of_one_lt_rank hrank c
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ c + (1 + R / ‖x - c‖) • (x - c)
  have hf_cont : ContinuousOn f {c}ᶜ := fun x hx ↦
    ContinuousAt.continuousWithinAt <|
      continuousAt_const.add <|
        (continuousAt_const.add
          (continuousAt_const.div (continuous_id.sub continuous_const).norm.continuousAt
            (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))).smul
          (continuous_id.sub continuous_const).continuousAt
  have himg : f '' {c}ᶜ = (closedBall c R)ᶜ := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_closedBall, dist_eq_norm, not_le]
    constructor
    · rintro ⟨x, hxc, rfl⟩
      have hnx : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
      have hpos : 0 < 1 + R / ‖x - c‖ := by positivity
      simp only [f, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      calc R = (R / ‖x - c‖) * ‖x - c‖ := (div_mul_cancel₀ R hnx.ne').symm
        _ < (1 + R / ‖x - c‖) * ‖x - c‖ := by nlinarith
    · intro hy
      have hny : 0 < ‖y - c‖ := hR.trans hy
      refine ⟨c + (‖y - c‖ - R) • (‖y - c‖⁻¹ • (y - c)), ?_, ?_⟩
      · intro heq
        have h0 : (‖y - c‖ - R) • (‖y - c‖⁻¹ • (y - c)) = 0 := by
          have := congrArg (fun z ↦ z - c) heq
          simpa using this
        rcases smul_eq_zero.mp h0 with h1 | h2
        · linarith
        · rcases smul_eq_zero.mp h2 with h3 | h4
          · exact inv_ne_zero hny.ne' h3
          · exact sub_ne_zero.mpr (fun h ↦ by simp [h] at hny) h4
      · set x := c + (‖y - c‖ - R) • (‖y - c‖⁻¹ • (y - c))
        have hx_sub : x - c = ((‖y - c‖ - R) * ‖y - c‖⁻¹) • (y - c) := by
          simp [x, smul_smul]
        have hpos_diff : 0 < ‖y - c‖ - R := sub_pos.mpr hy
        have hx_norm : ‖x - c‖ = ‖y - c‖ - R := by
          rw [hx_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          field_simp [hny.ne']
        have hcoef : (1 + R / (‖y - c‖ - R)) * ((‖y - c‖ - R) * ‖y - c‖⁻¹) = 1 := by
          field_simp [hpos_diff.ne', hny.ne']
          ring
        dsimp only [f]
        rw [hx_norm, hx_sub, smul_smul, hcoef, one_smul, add_sub_cancel]
  rw [← himg]
  exact hpunct.image f hf_cont

/-- For every compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) with `IsMeanConvex Ω`, the
exterior complement `Ωᶜ` is preconnected. -/
theorem IsCompactSmoothDomain.isPreconnected_compl_of_isMeanConvex
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) (hn : 2 ≤ n)
    (hmc : IsMeanConvex Ω) :
    IsPreconnected Ωᶜ := by
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall 0
  set R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΩ_ball : Ω ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let E_inf : Set (EuclideanSpace ℝ (Fin n)) := (closedBall 0 R)ᶜ
  have hE_sub : E_inf ⊆ Ωᶜ := compl_subset_compl.mpr hΩ_ball
  have hE_conn : IsConnected E_inf := isConnected_compl_closedBall hn 0 hR_pos
  obtain ⟨x_inf, hx_inf⟩ := hE_conn.nonempty
  set C_inf := connectedComponentIn Ωᶜ x_inf
  have hE_C : E_inf ⊆ C_inf :=
    hE_conn.isPreconnected.subset_connectedComponentIn hx_inf hE_sub
  by_contra hnot_pre
  have hnot_eq : C_inf ≠ Ωᶜ := by
    intro heq
    rw [← heq] at hnot_pre
    exact hnot_pre isPreconnected_connectedComponentIn
  obtain ⟨y₀, hy₀_compl, hy₀_notC⟩ : ∃ y₀ ∈ Ωᶜ, y₀ ∉ C_inf := by
    by_contra h_all
    push Not at h_all
    exact hnot_eq (Subset.antisymm (connectedComponentIn_subset Ωᶜ x_inf) h_all)
  set V := connectedComponentIn Ωᶜ y₀
  have hy₀V : y₀ ∈ V := mem_connectedComponentIn hy₀_compl
  have hV_sub_compl : V ⊆ Ωᶜ := connectedComponentIn_subset Ωᶜ y₀
  have hV_open : IsOpen V := hΩ.isClosed.isOpen_compl.connectedComponentIn
  have hV_disj_E : Disjoint V E_inf := by
    rw [Set.disjoint_left]
    intro z hzV hzE
    have h1 : connectedComponentIn Ωᶜ z = V := (connectedComponentIn_eq hzV).symm
    have h2 : connectedComponentIn Ωᶜ z = C_inf := (connectedComponentIn_eq (hE_C hzE)).symm
    exact hy₀_notC (h1.symm.trans h2 ▸ hy₀V)
  have hV_bdd : IsBounded V :=
    isBounded_closedBall.subset fun z hzV ↦ by
      by_contra hz_not
      exact Set.disjoint_left.mp hV_disj_E hzV hz_not
  have hfrV_sub : frontier V ⊆ frontier (interior Ω) := by
    rw [hΩ.frontier_interior]
    intro z ⟨hz_clV, hz_notV⟩
    have hz_not_intV : z ∉ V := by rwa [hV_open.interior_eq] at hz_notV
    have hzΩ : z ∈ Ω := by
      by_contra hz_compl
      have hW_open : IsOpen (connectedComponentIn Ωᶜ z) :=
        hΩ.isClosed.isOpen_compl.connectedComponentIn
      have hzW : z ∈ connectedComponentIn Ωᶜ z := mem_connectedComponentIn hz_compl
      obtain ⟨w, hwW, hwV⟩ := mem_closure_iff.mp hz_clV _ hW_open hzW
      have heqW : connectedComponentIn Ωᶜ w = connectedComponentIn Ωᶜ z :=
        (connectedComponentIn_eq hwW).symm
      have heqV : connectedComponentIn Ωᶜ w = V := (connectedComponentIn_eq hwV).symm
      exact hz_not_intV (heqW.symm.trans heqV ▸ hzW)
    refine ⟨subset_closure hzΩ, fun hz_intΩ ↦ ?_⟩
    obtain ⟨w, hw_int, hwV⟩ := mem_closure_iff.mp hz_clV _ isOpen_interior hz_intΩ
    exact hV_sub_compl hwV (interior_subset hw_int)
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_neg, hρ_grad⟩ :=
    exists_globalSmoothDefiningFunction hn hΩ.isSmoothBoundedDomain_interior
  have hcompl_iff_neg : ∀ x, x ∈ Ωᶜ ↔ ρ x < 0 := fun x ↦ by
    rw [mem_compl_iff, ← hΩ.closure_interior]
    refine ⟨fun hx ↦ hρ_neg x hx, fun hx hx_cl ↦ ?_⟩
    rw [closure_eq_interior_union_frontier] at hx_cl
    rcases hx_cl with hx_in | hx_fr
    · linarith [hρ_pos x (by rwa [interior_interior] at hx_in)]
    · linarith [hρ_zero x hx_fr]
  have hchart_neg : univ ∩ interior Ω = univ ∩ {y | (-ρ) y < 0} := by
    ext y
    simp only [univ_inter, Pi.neg_apply, Left.neg_neg_iff, mem_ofPred]
    refine ⟨fun hy ↦ hρ_pos y hy, fun hy ↦ ?_⟩
    by_contra hy_not
    by_cases hy_cl : y ∈ closure (interior Ω)
    · linarith [hρ_zero y ⟨hy_cl, by rwa [interior_interior]⟩]
    · linarith [hρ_neg y hy_cl]
  have hV_chart : ∀ z ∈ frontier V, ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ z ∈ W ∧ W ∩ V = W ∩ {x | ρ x < 0} := by
    intro z hz
    have hz_frΩ : z ∈ frontier (interior Ω) := hfrV_sub hz
    have hgrad_z : gradient (-ρ) z ≠ 0 := by
      rw [gradient_neg_of_contDiff hρ_cd z, neg_ne_zero, ← norm_ne_zero_iff,
        (hρ_grad z hz_frΩ).1]
      exact one_ne_zero
    obtain ⟨e, g, a, b, hexz, -, ha, hb, -, -, -, -, -, hg_lt, -, -, hmem_cl⟩ :=
      exists_smoothGraphChart_of_definingFunction hn isOpen_interior
        isOpen_univ (mem_univ z) hρ_cd.neg (by simp [hρ_zero z hz_frΩ]) hgrad_z hchart_neg
    let W : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' normalCylinder a b
    have hW_open : IsOpen W := e.symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder a b)
    have hzW : z ∈ W := ⟨0, zero_mem_normalCylinder ha hb, by rw [← hexz, e.symm_apply_apply]⟩
    let Sub := {w ∈ normalCylinder a b | (WithLp.ofLp w).1 < g (WithLp.ofLp w).2}
    have hW_compl : W ∩ Ωᶜ = e.symm '' Sub := by
      ext x
      simp only [W, Sub, mem_inter_iff, mem_compl_iff, mem_image, mem_ofPred]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hx_out⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        rw [← not_le, ← hmem_cl w hw, hΩ.closure_interior]
        exact hx_out
      · rintro ⟨w, ⟨hw, hlt⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, ?_⟩
        rw [← hΩ.closure_interior, hmem_cl w hw, not_le]
        exact hlt
    set s₀ : ℝ := -(3 * a / 4)
    have hw₀_mem : WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) ∈ Sub := by
      have hcyl : WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) ∈
          normalCylinder a b := by
        rw [mem_normalCylinder]
        exact ⟨by simp [s₀]; linarith, by simp [s₀]; linarith, by simpa using hb⟩
      have hg_b := abs_lt.mp (hg_lt _ hcyl)
      exact ⟨hcyl, by simp [s₀]; linarith⟩
    have hjoin_vert : ∀ w ∈ Sub, JoinedIn Sub w (WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)) := by
      intro w hw
      have hy'_b : ‖(WithLp.ofLp w).2‖ < b := (mem_normalCylinder.mp hw.1).2.2
      have hw_a : -a < (WithLp.ofLp w).1 := (mem_normalCylinder.mp hw.1).1
      have hw_a2 : (WithLp.ofLp w).1 < a := (mem_normalCylinder.mp hw.1).2.1
      have hg_b := abs_lt.mp (hg_lt w hw.1)
      refine JoinedIn.of_segment_subset ?_
      rintro u ⟨θ₁, θ₂, hθ₁, hθ₂, hθ_sum, rfl⟩
      have hu2 : (θ₁ • w + θ₂ • WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)).snd =
          (WithLp.ofLp w).2 := by
        change θ₁ • (WithLp.ofLp w).2 + θ₂ • (WithLp.ofLp w).2 = (WithLp.ofLp w).2
        rw [← add_smul, hθ_sum, one_smul]
      have hu1 : (θ₁ • w + θ₂ • WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)).fst =
          θ₁ * (WithLp.ofLp w).1 + θ₂ * s₀ := rfl
      refine ⟨?_, ?_⟩
      · rw [mem_normalCylinder, hu1, hu2]
        exact ⟨by dsimp only [s₀]; nlinarith, by dsimp only [s₀]; nlinarith, hy'_b⟩
      · change (θ₁ • w + θ₂ • WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)).fst <
          g (θ₁ • w + θ₂ • WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)).snd
        rw [hu1, hu2]
        have hs₀_lt : s₀ < g (WithLp.ofLp w).2 := by simp only [s₀]; linarith
        rcases hθ₁.eq_or_lt with rfl | hθ₁_pos
        · simp only [zero_add] at hθ_sum
          subst hθ_sum
          simpa using hs₀_lt
        · calc θ₁ * (WithLp.ofLp w).1 + θ₂ * s₀
              < θ₁ * g (WithLp.ofLp w).2 + θ₂ * g (WithLp.ofLp w).2 := by
                have h1 : θ₁ * (WithLp.ofLp w).1 < θ₁ * g (WithLp.ofLp w).2 :=
                  mul_lt_mul_of_pos_left hw.2 hθ₁_pos
                have h2 : θ₂ * s₀ ≤ θ₂ * g (WithLp.ofLp w).2 :=
                  mul_le_mul_of_nonneg_left hs₀_lt.le hθ₂
                linarith
            _ = g (WithLp.ofLp w).2 := by rw [← add_mul, hθ_sum, one_mul]
    have hjoin_horiz : ∀ y' : EuclideanSpace ℝ (Fin (n - 1)), ‖y'‖ < b →
        JoinedIn Sub (WithLp.toLp 2 (s₀, 0)) (WithLp.toLp 2 (s₀, y')) := by
      intro y' hy'
      refine JoinedIn.of_segment_subset ?_
      rintro u ⟨θ₁, θ₂, hθ₁, hθ₂, hθ_sum, rfl⟩
      have hu1 : (θ₁ • WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) +
          θ₂ • WithLp.toLp 2 (s₀, y')).fst = s₀ := by
        change θ₁ * s₀ + θ₂ * s₀ = s₀
        rw [← add_mul, hθ_sum, one_mul]
      have hu2 : (θ₁ • WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) +
          θ₂ • WithLp.toLp 2 (s₀, y')).snd = θ₂ • y' := by
        change θ₁ • (0 : EuclideanSpace ℝ (Fin (n - 1))) + θ₂ • y' = θ₂ • y'
        simp
      have hcyl : θ₁ • WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) +
          θ₂ • WithLp.toLp 2 (s₀, y') ∈ normalCylinder a b := by
        rw [mem_normalCylinder, hu1, hu2, norm_smul, Real.norm_of_nonneg hθ₂]
        have hθ₂_le : θ₂ ≤ 1 := by linarith
        exact ⟨by simp [s₀]; linarith, by simp [s₀]; linarith,
          (mul_le_of_le_one_left (norm_nonneg y') hθ₂_le).trans_lt hy'⟩
      have hg_b := abs_lt.mp (hg_lt _ hcyl)
      refine ⟨hcyl, ?_⟩
      change (θ₁ • WithLp.toLp 2 (s₀, 0) + θ₂ • WithLp.toLp 2 (s₀, y')).fst < _
      rw [hu1]; simp only [s₀]; linarith
    have hSub_path : IsPathConnected Sub :=
      ⟨WithLp.toLp 2 (s₀, 0), hw₀_mem, fun w hw ↦
        (hjoin_horiz (WithLp.ofLp w).2 (mem_normalCylinder.mp hw.1).2.2).trans
          (hjoin_vert w hw).symm⟩
    have hW_preconn : IsPreconnected (W ∩ Ωᶜ) := by
      rw [hW_compl]
      exact (hSub_path.isConnected.image _ e.symm.continuous.continuousOn).isPreconnected
    obtain ⟨p, hpW, hpV⟩ := mem_closure_iff.mp hz.1 W hW_open hzW
    have hp_compl : p ∈ W ∩ Ωᶜ := ⟨hpW, hV_sub_compl hpV⟩
    have hW_sub_V : W ∩ Ωᶜ ⊆ V := by
      have hp_eq : connectedComponentIn Ωᶜ p = V := (connectedComponentIn_eq hpV).symm
      rw [← hp_eq]
      exact hW_preconn.subset_connectedComponentIn hp_compl inter_subset_right
    refine ⟨W, hW_open, hzW, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_ofPred, ← hcompl_iff_neg]
    exact ⟨fun ⟨hxW, hxV⟩ ↦ ⟨hxW, hV_sub_compl hxV⟩, fun hx ↦ ⟨hx.1, hW_sub_V hx⟩⟩
  have hV_smooth : IsSmoothBoundedDomain V := by
    rw [isSmoothBoundedDomain_iff]
    refine ⟨hV_open, hV_bdd, fun z hz ↦ ?_⟩
    obtain ⟨W, hW_open, hzW, hW_eq⟩ := hV_chart z hz
    have hz_frΩ : z ∈ frontier (interior Ω) := hfrV_sub hz
    have hgrad_ne : gradient ρ z ≠ 0 := by
      rw [← norm_ne_zero_iff, (hρ_grad z hz_frΩ).1]
      exact one_ne_zero
    exact ⟨W, ρ, hW_open, hzW, hρ_cd, hρ_zero z hz_frΩ, hgrad_ne, hW_eq⟩
  have hint_clV : interior (closure V) = V := by
    refine Subset.antisymm (fun z hz_int ↦ ?_) (interior_maximal subset_closure hV_open)
    by_contra hz_notV
    have hz_frΩ : z ∈ frontier (interior Ω) :=
      hfrV_sub ⟨interior_subset hz_int, fun h ↦ hz_notV (interior_subset h)⟩
    obtain ⟨w, hw_clV_nhds, hw_intΩ⟩ :=
      mem_closure_iff.mp hz_frΩ.1 (interior (closure V)) isOpen_interior hz_int
    obtain ⟨u, hu_intΩ, huV⟩ :=
      mem_closure_iff.mp (interior_subset hw_clV_nhds) (interior Ω) isOpen_interior hw_intΩ
    exact hV_sub_compl huV (interior_subset hu_intΩ)
  have hclV_smooth : IsCompactSmoothDomain (closure V) :=
    IsCompactSmoothDomain.of_isSmoothBoundedDomain hV_smooth
  obtain ⟨z₀, hz₀_fr_clV, hz₀_pos⟩ :=
    exists_mem_frontier_boundaryMeanCurvature_pos hn hclV_smooth ⟨y₀, subset_closure hy₀V⟩
  have hz₀_frV : z₀ ∈ frontier V := by
    rwa [← hclV_smooth.frontier_interior, hint_clV] at hz₀_fr_clV
  have hz₀_frΩ : z₀ ∈ frontier (interior Ω) := hfrV_sub hz₀_frV
  obtain ⟨W, hW_open, hz₀W, hW_eq⟩ := hV_chart z₀ hz₀_frV
  let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient ρ
  have hN_diff : DifferentiableAt ℝ N z₀ :=
    ((contDiff_gradient hρ_cd).differentiable (by simp)) z₀
  have hN_ext_V : IsOutwardNormalExtensionAt (closure V) N z₀ := by
    rw [isOutwardNormalExtensionAt_iff]
    refine ⟨hN_diff, ?_⟩
    filter_upwards [hW_open.mem_nhds hz₀W] with y hyW hy_fr_clV
    have hy_frV : y ∈ frontier V := by rwa [hint_clV] at hy_fr_clV
    have hy_frΩ : y ∈ frontier (interior Ω) := hfrV_sub hy_frV
    have hgrad_norm : ‖gradient ρ y‖ = 1 := (hρ_grad y hy_frΩ).1
    have hgrad_ne : gradient ρ y ≠ 0 := by
      rw [← norm_ne_zero_iff, hgrad_norm]
      exact one_ne_zero
    have hV_int : IsSmoothBoundedDomain (interior (closure V)) := by rwa [hint_clV]
    have hW_int : W ∩ interior (closure V) = W ∩ {x | ρ x < 0} := by rwa [hint_clV]
    rw [boundaryOutwardUnitNormal_eq_of_definingFunction hn hV_int hy_fr_clV hW_open hyW hρ_cd
      hgrad_ne hW_int, hgrad_norm, inv_one, one_smul]
  have hN_ext_Ω : IsOutwardNormalExtensionAt Ω (-N) z₀ := by
    rw [isOutwardNormalExtensionAt_iff]
    refine ⟨hN_diff.neg, Filter.Eventually.of_forall fun y hy_frΩ ↦ ?_⟩
    have hy_in : gradient ρ y = boundaryInwardUnitNormal Ω y :=
      (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn
        hΩ.isSmoothBoundedDomain_interior hy_frΩ).mp (((hρ_grad y hy_frΩ).2 _).mpr rfl)
    simp [N, hy_in]
  have hν_opp : boundaryOutwardUnitNormal (closure V) z₀ = -boundaryOutwardUnitNormal Ω z₀ := by
    have h1 := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN_ext_V).2.self_of_nhds
      (by rwa [hint_clV])
    have h2 := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN_ext_Ω).2.self_of_nhds hz₀_frΩ
    rw [← h1, ← h2]
    simp
  have hHV : boundaryMeanCurvature (closure V) z₀ = boundaryTangentialDiv (closure V) N z₀ :=
    TauCeti.PDE.boundaryMeanCurvature_eq_of_extension hn hclV_smooth.isSmoothBoundedDomain_interior
      (by rwa [hint_clV]) hN_ext_V
  have hHΩ : boundaryMeanCurvature Ω z₀ = -boundaryMeanCurvature (closure V) z₀ := by
    rw [TauCeti.PDE.boundaryMeanCurvature_eq_of_extension hn hΩ.isSmoothBoundedDomain_interior
        hz₀_frΩ hN_ext_Ω,
      boundaryTangentialDiv_neg, hHV, boundaryTangentialDiv_def, boundaryTangentialDiv_def,
      hν_opp, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hΩ_nonneg : 0 ≤ boundaryMeanCurvature Ω z₀ :=
    isMeanConvex_iff.mp hmc z₀ (hΩ.frontier_interior ▸ hz₀_frΩ)
  linarith

/-- **Connectedness of the exterior complement of a mean-convex smooth domain**: for every compact
smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) satisfying `IsMeanConvex Ω`, the complement `Ωᶜ` is
connected. -/
theorem isConnected_compl_of_isMeanConvex (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) (hmc : IsMeanConvex Ω) :
    IsConnected Ωᶜ := by
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall 0
  set R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : (closedBall 0 R)ᶜ ⊆ Ωᶜ :=
    compl_subset_compl.mpr (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨x, hx⟩ := (isConnected_compl_closedBall hn 0 hR_pos).nonempty
  exact ⟨⟨x, hsub hx⟩, hΩ.isPreconnected_compl_of_isMeanConvex hn hmc⟩

/-- Every spherical shell `closedBall c r₂ \ ball c r₁` (`n ≥ 1`, `0 < r₁ < r₂`) is nonempty. -/
theorem annulus_nonempty (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (closedBall c r₂ \ ball c r₁).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨c + r₂ • e₀, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₁.trans hr), he₀]
  · rw [mem_ball, dist_eq_norm, not_lt]
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₁.trans hr), he₀, hr.le]

/-- Sharpness of `IsMeanConvex` for exterior-complement connectedness: the exterior complement
`(closedBall c r₂ \ ball c r₁)ᶜ` of a spherical shell (`n ≥ 1`, `0 < r₁ < r₂`) is not
preconnected, since it splits into the disjoint open cavity `ball c r₁` and unbounded exterior
`(closedBall c r₂)ᶜ`. -/
theorem not_isPreconnected_compl_annulus (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ¬ IsPreconnected (closedBall c r₂ \ ball c r₁)ᶜ := by
  intro hpre
  set S := (closedBall c r₂ \ ball c r₁)ᶜ
  let U₁ : Set (EuclideanSpace ℝ (Fin n)) := ball c r₁
  let U₂ : Set (EuclideanSpace ℝ (Fin n)) := (closedBall c r₂)ᶜ
  have hsub : S ⊆ U₁ ∪ U₂ := by
    intro x hx
    by_cases hx₂ : x ∈ closedBall c r₂
    · left
      by_contra hx₁
      exact hx ⟨hx₂, hx₁⟩
    · exact Or.inr hx₂
  have hne₁ : (S ∩ U₁).Nonempty :=
    ⟨c, fun h ↦ h.2 (mem_ball_self hr₁), mem_ball_self hr₁⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hx₂_out : c + (r₂ + 1) • e₀ ∈ U₂ := by
    simp only [U₂, mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r₂ + 1), he₀, mul_one, not_le]
    linarith
  have hne₂ : (S ∩ U₂).Nonempty := ⟨c + (r₂ + 1) • e₀, fun h ↦ hx₂_out h.1, hx₂_out⟩
  obtain ⟨z, -, hz₁, hz₂⟩ :=
    hpre U₁ U₂ isOpen_ball isClosed_closedBall.isOpen_compl hsub hne₁ hne₂
  exact hz₂ (ball_subset_closedBall (ball_subset_ball hr.le hz₁))

/-- The exterior complement `(closedBall c r₂ \ ball c r₁)ᶜ` of a spherical shell
(`n ≥ 1`, `0 < r₁ < r₂`) is disconnected. -/
theorem not_isConnected_compl_annulus (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ¬ IsConnected (closedBall c r₂ \ ball c r₁)ᶜ :=
  fun h ↦ not_isPreconnected_compl_annulus hn c hr₁ hr h.isPreconnected

/-- Hypothesis-sharpness witness for `isConnected_compl_of_isMeanConvex`: in every dimension
`n ≥ 2`, `closedBall 0 2 \ ball 0 1` is a nonempty compact smooth-boundary domain that fails
`IsMeanConvex` and has a disconnected complement. -/
theorem exists_isCompactSmoothDomain_not_isConnected_compl (hn : 2 ≤ n) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin n)),
      IsCompactSmoothDomain Ω ∧ Ω.Nonempty ∧ ¬ IsMeanConvex Ω ∧ ¬ IsConnected Ωᶜ :=
  ⟨closedBall 0 2 \ ball 0 1,
    isCompactSmoothDomain_annulus 0 zero_lt_one one_lt_two,
    annulus_nonempty (by omega) 0 zero_lt_one one_lt_two,
    not_isMeanConvex_annulus hn 0 zero_lt_one one_lt_two,
    not_isConnected_compl_annulus (by omega) 0 zero_lt_one one_lt_two⟩

end ConnectedComplement

end TauCeti.PDE

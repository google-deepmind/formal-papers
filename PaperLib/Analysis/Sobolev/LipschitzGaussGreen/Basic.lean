module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Perimeter
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Calculus.GraphFlattening.Mollification
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Regular Openness, Ball Regularity, and Finite Perimeter for Lipschitz Domains

This module establishes regular openness, almost-everywhere set rigidity, general-dimension ball
regularity, the sharp epigraph divergence inequality, and finite De Giorgi perimeter for Lipschitz
domains in both the `TauCeti` product-model predicate `Set.IsLipschitzDomainWith` on
`WithLp 2 (ℝ × E)` and the Euclidean predicate `MeasureTheory.IsBoundedLipschitzDomain` on
`EuclideanSpace ℝ (Fin d)`:

1. **Regular openness, a.e. rigidity, and ball witnesses**: every Lipschitz domain satisfies
   `interior (closure Ω) = Ω`, whence two a.e.-equal Lipschitz domains coincide everywhere
   (`Set.IsLipschitzDomainWith.interior_closure_eq`, `Set.IsLipschitzDomainWith.eq_of_ae_eq`,
   `MeasureTheory.IsBoundedLipschitzDomain.interior_closure_eq`,
   `MeasureTheory.IsBoundedLipschitzDomain.eq_of_ae_eq`,
   `MeasureTheory.IsBoundedLipschitzDomain.eq_ball_of_ae_eq_ball`), and every open Euclidean ball
   `ball c R` (`0 < d`, `0 < R`) is a bounded Lipschitz domain
   (`MeasureTheory.isBoundedLipschitzDomain_ball`).
2. **Epigraph divergence bound and finite De Giorgi perimeter**: mollifying a globally
   `L`-Lipschitz graph `φ` and applying the half-space divergence theorem on flattened smooth
   epigraphs yields the sharp epigraph divergence bound
   `|∫_{normalEpigraph φ} tr(Dψ)| ≤ √(1 + L²) ∫_E ‖ψ(φ y, y)‖`
   (`TauCeti.setIntegral_normalEpigraph_trace_fderiv_le`). Together with `TauCeti`'s general
   `Set.IsLipschitzDomain` perimeter and surface-measure theorems, this yields
   `TauCeti.perimeter volume ⊤ Ω < ⊤`,
   `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume ⊤ Ω`, and
   finite `(dim - 1)`-dimensional Euclidean Hausdorff frontier measure for
   `Set.IsLipschitzDomainWith` and `MeasureTheory.IsBoundedLipschitzDomain`.
3. **Concrete positive and negative witnesses**: the planar unit ball `ball 0 1 ⊂ ℝ²` is a bounded
   Lipschitz domain, whereas the punctured unit ball `ball 0 1 \ {0}` in `ℝ²` and `WithLp 2 (ℝ × ℝ)`
   is open, bounded, and `volume`-a.e. equal to `ball 0 1`, yet fails regular openness and
   therefore fails Lipschitz boundary regularity.

## Main declarations

* `Set.IsLipschitzDomainWith.interior_closure_eq`, `Set.IsLipschitzDomainWith.eq_of_ae_eq`,
  `MeasureTheory.IsBoundedLipschitzDomain.dim_pos`,
  `MeasureTheory.IsBoundedLipschitzDomain.interior_closure_eq`,
  `MeasureTheory.IsBoundedLipschitzDomain.eq_of_ae_eq`,
  `MeasureTheory.IsBoundedLipschitzDomain.eq_ball_of_ae_eq_ball`,
  `MeasureTheory.isBoundedLipschitzDomain_ball`.
* `TauCeti.setIntegral_normalEpigraph_trace_fderiv_le`,
  `Set.IsLipschitzDomainWith.perimeter_lt_top`,
  `Set.IsLipschitzDomainWith.hasLocallyFinitePerimeterOn`,
  `Set.IsLipschitzDomainWith.euclideanHausdorffMeasure_frontier_lt_top`,
  `MeasureTheory.IsBoundedLipschitzDomain.perimeter_lt_top`,
  `MeasureTheory.IsBoundedLipschitzDomain.hasLocallyFinitePerimeterOn`.
* `MeasureTheory.isBoundedLipschitzDomain_ball_fin_two`,
  `MeasureTheory.not_isBoundedLipschitzDomain_punctured_ball_fin_two`,
  `TauCeti.not_isLipschitzDomainWith_punctured_ball_fin_two`.

## References

* Naomichi Hatano, *What is the resonant state in open quantum systems?*, arXiv:2106.15068
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Geometry.MeasureTheory
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Regular Openness and Almost-Everywhere Rigidity -/

section RegularOpen

/-- Every Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` is regular open: `interior (closure Ω) = Ω`.
-/
theorem _root_.Set.IsLipschitzDomainWith.interior_closure_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} (hΩ : Ω.IsLipschitzDomainWith L) :
    interior (closure Ω) = Ω :=
  hΩ.isLipschitzDomain.interior_closure

/-- Two Lipschitz domains in finite-dimensional `WithLp 2 (ℝ × E)` that agree `volume`-almost
everywhere coincide everywhere. -/
theorem _root_.Set.IsLipschitzDomainWith.eq_of_ae_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω₁ Ω₂ : Set (WithLp 2 (ℝ × E))} {L₁ L₂ : ℝ≥0}
    (h₁ : Ω₁.IsLipschitzDomainWith L₁) (h₂ : Ω₂.IsLipschitzDomainWith L₂)
    (hae : Ω₁ =ᵐ[volume] Ω₂) : Ω₁ = Ω₂ :=
  eq_of_ae_eq_of_interior_closure_eq h₁.interior_closure_eq h₂.interior_closure_eq hae

end RegularOpen

end TauCeti

namespace MeasureTheory

section EuclideanRegularOpenAndBalls

open TauCeti.PDE

/-- Every bounded Lipschitz domain in `EuclideanSpace ℝ (Fin d)` lies in positive ambient
dimension `0 < d`. -/
theorem IsBoundedLipschitzDomain.dim_pos {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) : 0 < d := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
  exact (hasLipschitzBoundary_iff.mp hL).1

/-- Every bounded Lipschitz domain `Ω ⊆ ℝ^d` is regular open: `interior (closure Ω) = Ω`. -/
theorem IsBoundedLipschitzDomain.interior_closure_eq {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    interior (closure Ω) = Ω := by
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨L, hLD, -⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e := (euclideanSplitEquiv hd).toHomeomorph
  have h_img := hLD.interior_closure_eq
  change interior (closure (e '' Ω)) = e '' Ω at h_img
  rw [← e.image_closure, ← e.image_interior] at h_img
  exact e.injective.image_injective h_img

/-- Two bounded Lipschitz domains in `ℝ^d` that agree `volume`-almost everywhere coincide
everywhere. -/
theorem IsBoundedLipschitzDomain.eq_of_ae_eq {d : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsBoundedLipschitzDomain Ω₁) (h₂ : IsBoundedLipschitzDomain Ω₂)
    (hae : Ω₁ =ᵐ[volume] Ω₂) : Ω₁ = Ω₂ :=
  TauCeti.eq_of_ae_eq_of_interior_closure_eq h₁.interior_closure_eq h₂.interior_closure_eq hae

/-- A bounded Lipschitz domain in `ℝ^d` that agrees `volume`-almost everywhere with an open ball
`ball c R` (`0 < R`) coincides with `ball c R` everywhere. -/
theorem IsBoundedLipschitzDomain.eq_ball_of_ae_eq_ball {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hae : Ω =ᵐ[volume] Metric.ball c R) : Ω = Metric.ball c R := by
  have hball : interior (closure (Metric.ball c R)) = Metric.ball c R := by
    rw [closure_ball c hR.ne', interior_closedBall c hR.ne']
  exact TauCeti.eq_of_ae_eq_of_interior_closure_eq hΩ.interior_closure_eq hball hae

private lemma norm_euclidean_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0)), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_one, Real.norm_eq_abs]

private lemma matchesCylinder_of_dist_fromCoord_fin_one
    {c : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hR : 0 < R)
    (C : BoundaryGraphChart 1) (hp : C.profile = 0)
    (hdist : ∀ y : EuclideanSpace ℝ (Fin 1), dist (C.fromCoord y) c = |R - y 0|) :
    C.MatchesCylinder (R / 4) 1 (Metric.ball c R) := by
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin 1)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact one_pos
  have hcyl_iff : ∀ y ∈ boundaryCylinder 1 (R / 4) 1,
      (dist (C.fromCoord y) c < R ↔ C.profile (tangentialCoord y) < verticalCoord y) ∧
        (dist (C.fromCoord y) c = R ↔ verticalCoord y = C.profile (tangentialCoord y)) := by
    intro y hy
    rcases mem_boundaryCylinder.mp hy with ⟨_, hvy⟩
    rw [verticalCoord_apply_of_pos one_pos] at hvy ⊢
    change |y 0| < (2 * 1 + 2) * (R / 4) at hvy
    change (dist (C.fromCoord y) c < R ↔ C.profile (tangentialCoord y) < y 0) ∧
      (dist (C.fromCoord y) c = R ↔ y 0 = C.profile (tangentialCoord y))
    rw [hp, Pi.zero_apply]
    have hvy_lt : y 0 < R := by rw [abs_lt] at hvy; linarith
    rw [hdist y, abs_of_pos (by linarith)]
    exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  rw [BoundaryGraphChart.matchesCylinder_iff, frontier_ball c hR.ne']
  exact ⟨Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).1.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp'⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).1.mpr hp'), hy⟩⟩,
    Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).2.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp'⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).2.mpr hp'), hy⟩⟩⟩

/-- Every open Euclidean ball `ball c R` in `ℝ^d` (`0 < d`, `0 < R`) is a bounded Lipschitz
domain. -/
theorem isBoundedLipschitzDomain_ball {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    IsBoundedLipschitzDomain (Metric.ball c R) := by
  rcases lt_or_eq_of_le (Nat.one_le_iff_ne_zero.2 hd.ne') with hd2 | hd1
  · exact (TauCeti.PDE.isBoundedCkHolderDomain_ball (k := 1) (γ := 0) hd2 le_rfl le_rfl
      zero_le_one hR c).isBoundedLipschitzDomain
  · subst hd1
    have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin 1)) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact one_pos
    refine isBoundedLipschitzDomain_iff.mpr ⟨isBounded_ball, R / 4, 1,
      hasLipschitzBoundary_iff.mpr ⟨one_pos, by positivity, one_pos, isOpen_ball, fun z hz ↦ ?_⟩⟩
    rw [frontier_ball c hR.ne', mem_sphere, dist_eq_norm, norm_euclidean_fin_one,
      PiLp.sub_apply] at hz
    rcases (abs_eq hR.le).mp hz with hz_right | hz_left
    · let C : BoundaryGraphChart 1 :=
        { center := z, rotation := LinearIsometryEquiv.neg ℝ, profile := 0 }
      refine ⟨C, rfl, rfl, fun a b ↦ by simp [C],
        matchesCylinder_of_dist_fromCoord_fin_one hR C rfl fun y ↦ ?_⟩
      rw [dist_eq_norm, norm_euclidean_fin_one, BoundaryGraphChart.fromCoord_apply]
      have hsub : (z + C.rotation.symm y - c) 0 = R - y 0 := by
        change z 0 + (-y) 0 - c 0 = R - y 0
        rw [PiLp.neg_apply]; linarith
      rw [hsub]
    · let C : BoundaryGraphChart 1 :=
        { center := z, rotation := LinearIsometryEquiv.refl ℝ _, profile := 0 }
      refine ⟨C, rfl, rfl, fun a b ↦ by simp [C],
        matchesCylinder_of_dist_fromCoord_fin_one hR C rfl fun y ↦ ?_⟩
      rw [dist_eq_norm, norm_euclidean_fin_one, BoundaryGraphChart.fromCoord_apply]
      have hsub : (z + C.rotation.symm y - c) 0 = -(R - y 0) := by
        change z 0 + y 0 - c 0 = -(R - y 0)
        linarith
      rw [hsub, abs_neg]

end EuclideanRegularOpenAndBalls

end MeasureTheory

namespace TauCeti

/-! ### 2. Epigraph Divergence Bound and Finite De Giorgi Perimeter -/

section EpigraphAndPerimeter

private lemma trace_eq_prod_sum_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (T : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) :
    LinearMap.trace ℝ (WithLp 2 (ℝ × E)) T =
      ⟪WithLp.toLp 2 ((1 : ℝ), (0 : E)), T (WithLp.toLp 2 ((1 : ℝ), (0 : E)))⟫_ℝ +
        ∑ i : Fin (finrank ℝ E), ⟪WithLp.toLp 2 ((0 : ℝ), b i),
          T (WithLp.toLp 2 ((0 : ℝ), b i))⟫_ℝ := by
  let B : OrthonormalBasis (Unit ⊕ Fin (finrank ℝ E)) ℝ (WithLp 2 (ℝ × E)) :=
    (OrthonormalBasis.singleton Unit ℝ).prod b
  rw [LinearMap.trace_eq_sum_inner T B, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  simp [B, OrthonormalBasis.prod_apply]

private lemma continuous_trace_fderiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ψ : F → F} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (fun x ↦ LinearMap.trace ℝ F (fderiv ℝ ψ x : F →ₗ[ℝ] F)) := by
  let b := stdOrthonormalBasis ℝ F
  simp_rw [fun x ↦ LinearMap.trace_eq_sum_inner (fderiv ℝ ψ x : F →ₗ[ℝ] F) b]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.inner ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_trace_fderiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {ψ : F → F} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x ↦ LinearMap.trace ℝ F (fderiv ℝ ψ x : F →ₗ[ℝ] F)) volume := by
  have hcpt : HasCompactSupport (fun x ↦ LinearMap.trace ℝ F (fderiv ℝ ψ x : F →ₗ[ℝ] F)) :=
    HasCompactSupport.of_support_subset_isCompact hψc.isCompact fun x hx ↦ by
      by_contra hnx
      exact hx (by simp [(notMem_tsupport_iff_eventuallyEq.1 hnx).fderiv_eq])
  exact (continuous_trace_fderiv hψ).integrable_of_hasCompactSupport hcpt

private lemma setIntegral_normalEpigraph_trace_fderiv_smooth {γ : E → ℝ}
    (hγ : ContDiff ℝ ∞ γ) {ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x in (normalEpigraph ⟨γ, hγ.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ψ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ y : E, ⟪ψ (WithLp.toLp 2 (γ y, y)),
        WithLp.toLp 2 ((-1 : ℝ), (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ γ y))⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  let Φ : WithLp 2 (ℝ × E) ≃ₜ WithLp 2 (ℝ × E) := (graphFlattening γ hγ.continuous).symm
  have hΦ_pre : Φ ⁻¹' (normalEpigraph ⟨γ, hγ.continuous⟩ : Set (WithLp 2 (ℝ × E))) =
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    ext z; simp [Φ, mem_normalEpigraph, mem_normalHalfSpace]
  have hΦ_cd1 : ContDiff ℝ 1 Φ := (contDiff_graphFlattening_symm hγ).of_le (by simp)
  have hΦ_cpt : HasCompactSupport (ψ ∘ Φ) := hψc.comp_homeomorph Φ
  let fstL : WithLp 2 (ℝ × E) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
  let sndL : WithLp 2 (ℝ × E) →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
  let v₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let v : Fin (finrank ℝ E) → WithLp 2 (ℝ × E) := fun i ↦ WithLp.toLp 2 ((0 : ℝ), b i)
  let g₀ : WithLp 2 (ℝ × E) → ℝ := fun z ↦
    fstL (ψ (Φ z)) - fderiv ℝ γ (sndL z) (sndL (ψ (Φ z)))
  let g : Fin (finrank ℝ E) → WithLp 2 (ℝ × E) → ℝ := fun i z ↦
    innerSL ℝ (b i) (sndL (ψ (Φ z)))
  have hfγ : ContDiff ℝ ∞ (fderiv ℝ γ) := hγ.fderiv_right (m := ∞) (by simp)
  have hg₀_cd : ContDiff ℝ 1 g₀ := (fstL.contDiff.comp (hψ.comp hΦ_cd1)).sub
    (((hfγ.comp sndL.contDiff).of_le (by simp)).clm_apply (sndL.contDiff.comp (hψ.comp hΦ_cd1)))
  have hg_cd : ∀ i, ContDiff ℝ 1 (g i) := fun i ↦
    (innerSL ℝ (b i)).contDiff.comp (sndL.contDiff.comp (hψ.comp hΦ_cd1))
  have hcpt_of {f : WithLp 2 (ℝ × E) → ℝ} (h0 : ∀ z, ψ (Φ z) = 0 → f z = 0) :
      HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hΦ_cpt.isCompact fun z hz ↦ by
      by_contra hnz; exact hz (h0 z (notMem_tsupport_iff_eventuallyEq.1 hnz).eq_of_nhds)
  have hg₀_cpt : HasCompactSupport g₀ := hcpt_of fun z h0 ↦ by simp [g₀, h0]
  have hg_cpt : ∀ i, HasCompactSupport (g i) := fun i ↦ hcpt_of fun z h0 ↦ by simp [g, h0]
  have htrace_pt : ∀ z : WithLp 2 (ℝ × E),
      LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ψ (Φ z) : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
        fderiv ℝ g₀ z v₀ + ∑ i : Fin (finrank ℝ E), fderiv ℝ (g i) z (v i) := fun z ↦ by
    have hΦd : HasFDerivAt Φ (graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap z := by
      simpa [Φ, graphFlattening_symm] using hasFDerivAt_graphFlattening (γ := -γ)
        hγ.continuous.neg (hγ.differentiable (by simp) z.snd).hasFDerivAt.neg
    have hψΦ : HasFDerivAt (ψ ∘ Φ)
        ((fderiv ℝ ψ (Φ z)).comp (graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap) z :=
      (hψ.differentiable one_ne_zero (Φ z)).hasFDerivAt.comp z hΦd
    have hg₀_fd : HasFDerivAt g₀ _ z := (fstL.hasFDerivAt.comp z hψΦ).sub
      (((hfγ.differentiable (by simp) z.snd).hasFDerivAt.comp z sndL.hasFDerivAt).clm_apply
        (sndL.hasFDerivAt.comp z hψΦ))
    have hgv₀ : (graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap v₀ = v₀ := by
      apply WithLp.ofLp_injective 2; ext1 <;> simp [v₀]
    have hg₀_apply : fderiv ℝ g₀ z v₀ =
        fstL (fderiv ℝ ψ (Φ z) v₀) - fderiv ℝ γ z.snd (sndL (fderiv ℝ ψ (Φ z) v₀)) := by
      rw [hg₀_fd.fderiv]; simp [v₀, sndL, fstL, hgv₀]
    have hg_apply : ∀ i, fderiv ℝ (g i) z (v i) =
        fderiv ℝ γ z.snd (b i) * ⟪sndL (fderiv ℝ ψ (Φ z) v₀), b i⟫_ℝ +
          ⟪sndL (fderiv ℝ ψ (Φ z) (v i)), b i⟫_ℝ := fun i ↦ by
      have hg_fd : HasFDerivAt (g i) _ z :=
        (innerSL ℝ (b i)).hasFDerivAt.comp z (sndL.hasFDerivAt.comp z hψΦ)
      have hgv : (graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap (v i) =
          fderiv ℝ γ z.snd (b i) • v₀ + v i := by
        apply WithLp.ofLp_injective 2; ext1 <;> simp [v, v₀]
      rw [hg_fd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, hgv, map_add, map_smul, innerSL_apply_apply,
        real_inner_comm, smul_eq_mul]
    have hsum : ∑ i : Fin (finrank ℝ E),
        fderiv ℝ γ z.snd (b i) * ⟪sndL (fderiv ℝ ψ (Φ z) v₀), b i⟫_ℝ =
        fderiv ℝ γ z.snd (sndL (fderiv ℝ ψ (Φ z) v₀)) := by
      conv_rhs => rw [← b.sum_repr' (sndL (fderiv ℝ ψ (Φ z) v₀)), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm, real_inner_comm]
    rw [hg₀_apply, trace_eq_prod_sum_inner b]
    simp_rw [hg_apply, Finset.sum_add_distrib, hsum, ContinuousLinearMap.coe_coe]
    have h0' : ⟪v₀, fderiv ℝ ψ (Φ z) v₀⟫_ℝ = fstL (fderiv ℝ ψ (Φ z) v₀) := by
      simp [v₀, fstL, WithLp.prod_inner_apply]
    have hi' : ∀ i, ⟪v i, fderiv ℝ ψ (Φ z) (v i)⟫_ℝ = ⟪sndL (fderiv ℝ ψ (Φ z) (v i)), b i⟫_ℝ :=
      fun i ↦ by simp [v, sndL, WithLp.prod_inner_apply, real_inner_comm]
    change ⟪v₀, fderiv ℝ ψ (Φ z) v₀⟫_ℝ + ∑ i, ⟪v i, fderiv ℝ ψ (Φ z) (v i)⟫_ℝ = _
    rw [h0']; simp_rw [hi']; ring
  have hint_dir {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
      (w : WithLp 2 (ℝ × E)) :
      IntegrableOn (fun z ↦ fderiv ℝ f z w)
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hfc.fderiv_apply (𝕜 := ℝ) w)).integrableOn
  rw [← (measurePreserving_graphFlattening_symm γ hγ.continuous).setIntegral_preimage_emb
      Φ.toMeasurableEquiv.measurableEmbedding, hΦ_pre,
    setIntegral_congr_fun (normalHalfSpace (E := E) 0).isOpen.measurableSet (fun z _ ↦ htrace_pt z),
    integral_add (hint_dir hg₀_cd hg₀_cpt v₀)
      (integrable_finsetSum _ fun i _ ↦ hint_dir (hg_cd i) (hg_cpt i) (v i)),
    integral_finsetSum _ fun i _ ↦ hint_dir (hg_cd i) (hg_cpt i) (v i)]
  have h0_eq : ∫ z in normalHalfSpace (E := E) 0, fderiv ℝ g₀ z v₀ =
      ∫ y : E, ⟪ψ (WithLp.toLp 2 (γ y, y)),
        WithLp.toLp 2 ((-1 : ℝ), (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ γ y))⟫_ℝ := by
    rw [setIntegral_normalHalfSpace_fderiv_apply hg₀_cd hg₀_cpt 0 v₀]
    simp only [v₀, WithLp.toLp_fst, one_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hfst (w : WithLp 2 (ℝ × E)) : fstL w = w.fst := rfl
    have hsnd (w : WithLp 2 (ℝ × E)) : sndL w = w.snd := rfl
    simp only [g₀, Φ, graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_add,
      hfst, hsnd, WithLp.prod_inner_apply]
    change -((ψ (WithLp.toLp 2 (γ y, y))).fst - fderiv ℝ γ y (ψ (WithLp.toLp 2 (γ y, y))).snd) =
      ⟪(ψ (WithLp.toLp 2 (γ y, y))).fst, -1⟫_ℝ +
        ⟪(ψ (WithLp.toLp 2 (γ y, y))).snd, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ γ y)⟫_ℝ
    rw [real_inner_comm ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ γ y)),
      InnerProductSpace.toDual_symm_apply, real_inner_comm (-1), RCLike.inner_apply, conj_trivial]
    ring
  have hi_eq : ∀ i, ∫ z in normalHalfSpace (E := E) 0, fderiv ℝ (g i) z (v i) = 0 := fun i ↦ by
    rw [setIntegral_normalHalfSpace_fderiv_apply (hg_cd i) (hg_cpt i) 0 (v i)]; simp [v]
  simp_rw [h0_eq, hi_eq, Finset.sum_const_zero, add_zero]

/-- **Epigraph divergence inequality.** For any `L`-Lipschitz function `φ : E → ℝ` and any
compactly supported `C¹` vector field `ψ` on `WithLp 2 (ℝ × E)`,
`|∫_{normalEpigraph φ} tr(Dψ)| ≤ √(1 + L²) * ∫_E ‖ψ(φ y, y)‖`. -/
theorem setIntegral_normalEpigraph_trace_fderiv_le
    {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    |∫ x in (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ψ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))| ≤
      √(1 + (L : ℝ) ^ 2) * ∫ y : E, ‖ψ (WithLp.toLp 2 (φ y, y))‖ := by
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity,
      inv_strictAnti₀ (by positivity) (by linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity])⟩
  let γ : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hγ_unif : TendstoUniformly γ φ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := volume)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      hφ.uniformContinuous
  have hγ_cd : ∀ n, ContDiff ℝ ∞ (γ n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hφ.continuous.locallyIntegrable
  have hγ_bound : ∀ n (y : E), ‖fderiv ℝ (γ n) y‖ ≤ L := fun n y ↦
    ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg fun v ↦ by
      simpa [γ] using hφ.norm_fderiv_normed_convolution_apply_le (ρ n) y v
  let divψ : WithLp 2 (ℝ × E) → ℝ := fun x ↦
    LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (fderiv ℝ ψ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))
  have hdivψ_int : Integrable divψ volume := integrable_trace_fderiv hψ hψc
  have hnull_graph : volume {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} = 0 := by
    let fstL : WithLp 2 (ℝ × E) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
    have h0 : volume {z : WithLp 2 (ℝ × E) | z.fst = 0} = 0 := by
      have hker : {z : WithLp 2 (ℝ × E) | z.fst = 0} = (fstL : WithLp 2 (ℝ × E) →ₗ[ℝ] ℝ).ker := by
        ext z; simp [fstL]
      rw [hker]
      refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
      have hmem : WithLp.toLp 2 ((1 : ℝ), (0 : E)) ∈ (fstL : WithLp 2 (ℝ × E) →ₗ[ℝ] ℝ).ker :=
        htop.symm ▸ Submodule.mem_top
      simp [fstL] at hmem
    have hpre : (graphFlattening φ hφ.continuous).symm ⁻¹'
        {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} = {z : WithLp 2 (ℝ × E) | z.fst = 0} := by
      ext z; simp [graphFlattening_symm_apply]
    have hmeas : MeasurableSet {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} :=
      measurableSet_eq_fun (WithLp.prod_continuous_ofLp 2 ℝ E).fst.measurable
        (hφ.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd).measurable
    rwa [← hpre, (measurePreserving_graphFlattening_symm φ hφ.continuous).measure_preimage
      hmeas.nullMeasurableSet] at h0
  have hLHS : Tendsto (fun n ↦
      ∫ x in (normalEpigraph ⟨γ n, (hγ_cd n).continuous⟩ : Set (WithLp 2 (ℝ × E))), divψ x) atTop
      (𝓝 (∫ x in (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))), divψ x)) := by
    simp_rw [← integral_indicator (normalEpigraph _).isOpen.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖divψ x‖)
      (fun n ↦ hdivψ_int.aestronglyMeasurable.indicator (normalEpigraph _).isOpen.measurableSet)
      hdivψ_int.norm (fun n ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _) ?_
    have hae_ne : ∀ᵐ (x : WithLp 2 (ℝ × E)), x.fst ≠ φ x.snd := by
      rw [ae_iff]
      simpa [Classical.not_not] using hnull_graph
    filter_upwards [hae_ne] with x hx
    have hlim : Tendsto (fun n ↦ γ n x.snd) atTop (𝓝 (φ x.snd)) := hγ_unif.tendsto_at x.snd
    rcases lt_trichotomy (φ x.snd) x.fst with hlt | heq | hgt
    · exact tendsto_const_nhds.congr' ((hlim.eventually (Iio_mem_nhds hlt)).mono fun n hn ↦ by
        simp [mem_normalEpigraph, hn, hlt])
    · exact absurd heq.symm hx
    · exact tendsto_const_nhds.congr' ((hlim.eventually (Ioi_mem_nhds hgt)).mono fun n hn ↦ by
        simp [mem_normalEpigraph, not_lt.2 hn.le, not_lt.2 hgt.le])
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : WithLp 2 (ℝ × E))
  obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have hsupp_ball : ∀ (f : E → ℝ) (y : E), y ∉ closedBall (0 : E) R →
      ψ (WithLp.toLp 2 (f y, y)) = 0 := fun f y hy ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hy <| by
      rw [mem_closedBall_zero_iff]
      have hle : ‖y‖ ≤ ‖WithLp.toLp 2 (f y, y)‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]; nlinarith [sq_nonneg ‖f y‖]
      exact hle.trans (mem_closedBall_zero_iff.1 (hR hmem))
  have hcont_slice : ∀ n, Continuous (fun y : E ↦ ‖ψ (WithLp.toLp 2 (γ n y, y))‖) := fun n ↦
    (hψ.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      ((hγ_cd n).continuous.prodMk continuous_id))).norm
  have hRHS : Tendsto (fun n ↦ ∫ y : E, ‖ψ (WithLp.toLp 2 (γ n y, y))‖) atTop
      (𝓝 (∫ y : E, ‖ψ (WithLp.toLp 2 (φ y, y))‖)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ (closedBall (0 : E) R).indicator (fun _ ↦ max M 0) y)
      (fun n ↦ (hcont_slice n).aestronglyMeasurable)
      ((integrableOn_const (hs := (isCompact_closedBall (0 : E) R).measure_lt_top.ne))
        |>.integrable_indicator isClosed_closedBall.measurableSet)
      (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hy : y ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hy]; exact (hM _).trans (le_max_left _ _)
      · rw [indicator_of_notMem hy, hsupp_ball (γ n) y hy, norm_zero]
    · filter_upwards with y
      exact hψ.continuous.norm.continuousAt.tendsto.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.continuousAt.tendsto.comp
          ((hγ_unif.tendsto_at y).prodMk_nhds tendsto_const_nhds))
  have hbound : ∀ n, |∫ x in (normalEpigraph ⟨γ n, (hγ_cd n).continuous⟩ : Set (WithLp 2 (ℝ × E))),
        divψ x| ≤ √(1 + (L : ℝ) ^ 2) * ∫ y : E, ‖ψ (WithLp.toLp 2 (γ n y, y))‖ := fun n ↦ by
    rw [setIntegral_normalEpigraph_trace_fderiv_smooth (hγ_cd n) hψ hψc]
    have hint_norm : Integrable (fun y : E ↦ ‖ψ (WithLp.toLp 2 (γ n y, y))‖) :=
      (hcont_slice n).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
          fun y hy ↦ by by_contra h; exact hy (by simp [hsupp_ball (γ n) y h]))
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun y ↦ norm_nonneg (⟪ψ (WithLp.toLp 2 (γ n y, y)),
        WithLp.toLp 2 ((-1 : ℝ), (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (γ n) y))⟫_ℝ))
      (hint_norm.const_mul _) (Eventually.of_forall fun y ↦ ?_))
    have hnu : ‖WithLp.toLp 2 ((-1 : ℝ), (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (γ n) y))‖ ≤
        √(1 + (L : ℝ) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, norm_one, one_pow,
        LinearIsometryEquiv.norm_map]
      nlinarith [hγ_bound n y, norm_nonneg (fderiv ℝ (γ n) y), L.coe_nonneg]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hnu (norm_nonneg _)).trans_eq (mul_comm _ _))
  exact le_of_tendsto_of_tendsto hLHS.abs (hRHS.const_mul _) (Eventually.of_forall hbound)

private lemma perimeter_normalCylinder_normalEpigraph_le
    {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) (a b : ℝ) :
    perimeter volume ⟨normalCylinder a b, isOpen_normalCylinder a b⟩
      (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))) ≤
      ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) * (volume (ball (0 : E) b)).toReal) := by
  rw [perimeter_eq_iSup (normalEpigraph ⟨φ, hφ.continuous⟩).isOpen.measurableSet.nullMeasurableSet]
  refine iSup₂_le fun ψ hψ ↦ ENNReal.ofReal_le_ofReal ?_
  have hdiv : ∫ x in (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))),
      TestFunction.divergenceCLM ψ x =
      ∫ x in (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ (ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) x :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) :=
    setIntegral_congr_fun (normalEpigraph ⟨φ, hφ.continuous⟩).isOpen.measurableSet
      fun x _ ↦ TestFunction.divergenceCLM_apply ψ x
  rw [hdiv]
  refine (le_abs_self _).trans ((setIntegral_normalEpigraph_trace_fderiv_le hφ
    (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hint_ind : Integrable ((ball (0 : E) b).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hmono : ∫ y : E, ‖ψ (WithLp.toLp 2 (φ y, y))‖ ≤
      ∫ y : E, (ball (0 : E) b).indicator (fun _ ↦ (1 : ℝ)) y := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_ind
      (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : E) b
    · rw [indicator_of_mem hy]; exact hψ _
    · rw [indicator_of_notMem hy]
      have h0 : ψ (WithLp.toLp 2 (φ y, y)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hy <| by
          have hc : WithLp.toLp 2 (φ y, y) ∈ normalCylinder a b := ψ.tsupport_subset hmem
          rw [mem_normalCylinder] at hc
          simpa [mem_ball_zero_iff] using hc.2.2
      simp [h0]
  refine hmono.trans_eq ?_
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-- Every bounded Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` has finite De Giorgi perimeter:
`TauCeti.perimeter volume ⊤ Ω < ⊤`. -/
theorem _root_.Set.IsLipschitzDomainWith.perimeter_lt_top
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω) :
    perimeter volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω < ⊤ := by
  have hΩ_open : IsOpen Ω := ((Set.isLipschitzDomainWith_iff ..).1 hΩ).1
  obtain ⟨t, e, φ, a, b, hchart, hcover⟩ := hΩ.exists_finset_isLipschitzChartWith_cover hb
  let U : t → Opens (WithLp 2 (ℝ × E)) := fun x ↦
    ⟨e x ⁻¹' normalCylinder (a x) (b x),
      (isOpen_normalCylinder (a x) (b x)).preimage (e x).continuous⟩
  have htop : perimeter volume (⨆ x : t, U x) Ω =
      perimeter volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω := by
    refine perimeter_eq_of_frontier_inter_subset hΩ_open.measurableSet.nullMeasurableSet le_top ?_
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcover hz.1)
    exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, hzx⟩
  rw [← htop, perimeter_def]
  have hint : Integrable (Ω.indicator (1 : WithLp 2 (ℝ × E) → ℝ)) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hb.measure_lt_top.ne)).integrable_indicator
      hΩ_open.measurableSet
  have hloc : LocallyIntegrableOn (Ω.indicator (1 : WithLp 2 (ℝ × E) → ℝ))
      (⨆ x : t, U x : Opens (WithLp 2 (ℝ × E))) volume :=
    hint.locallyIntegrable.locallyIntegrableOn _
  refine (totalVariationOn_iSup_le_tsum hloc).trans_lt ?_
  rw [tsum_fintype]
  refine ENNReal.sum_lt_top.2 fun x _ ↦ ?_
  rw [← perimeter_def]
  have hc := (hchart x x.property).2.2
  let C : Opens (WithLp 2 (ℝ × E)) := ⟨normalCylinder (a x) (b x), isOpen_normalCylinder _ _⟩
  have hper : perimeter volume (U x) Ω = perimeter volume C ((e x) '' Ω) :=
    ((e x).perimeter_image (e x).measurePreserving (e x).symm.continuous.measurable
      (fun _ hz ↦ hz) (fun z hz ↦ by simpa [U, C] using hz)).symm
  have hinter : ((e x) '' Ω) ∩ (C : Set (WithLp 2 (ℝ × E))) =
      (normalEpigraph ⟨φ x, hc.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))) ∩
        (C : Set (WithLp 2 (ℝ × E))) := by
    ext z
    simp only [mem_inter_iff, SetLike.mem_coe, mem_normalEpigraph, ContinuousMap.coe_mk]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      refine ⟨?_, hz⟩
      have := ((isLipschitzChartWith_iff ..).1 hc).2.2.2.2 (e x w) hz
      simpa using this.1 (by simpa using hw)
    · rintro ⟨hgt, hz⟩
      refine ⟨⟨(e x).symm z, ?_, (e x).apply_symm_apply z⟩, hz⟩
      exact (((isLipschitzChartWith_iff ..).1 hc).2.2.2.2 z hz).2 hgt
  rw [hper, perimeter_congr_of_inter_eq hinter]
  exact (perimeter_normalCylinder_normalEpigraph_le hc.lipschitzWith (a x) (b x)).trans_lt
    ENNReal.ofReal_lt_top

/-- Every bounded Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` has locally finite perimeter on
`WithLp 2 (ℝ × E)`. -/
theorem _root_.Set.IsLipschitzDomainWith.hasLocallyFinitePerimeterOn
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top
    ((Set.isLipschitzDomainWith_iff ..).1 hΩ).1.measurableSet.nullMeasurableSet
    (hΩ.perimeter_lt_top hb).ne

/-- Every bounded Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` has finite `(dim - 1)`-dimensional
Euclidean Hausdorff frontier measure `μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1] (frontier Ω) < ⊤`. -/
theorem _root_.Set.IsLipschitzDomainWith.euclideanHausdorffMeasure_frontier_lt_top
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω) :
    μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1] (frontier Ω) < ⊤ :=
  hΩ.isLipschitzDomain.euclideanHausdorffMeasure_frontier_lt_top hb

end EpigraphAndPerimeter

end TauCeti

namespace MeasureTheory

section EuclideanPerimeter

open TauCeti TauCeti.PDE

/-- Every bounded Lipschitz domain `Ω ⊆ ℝ^d` has finite De Giorgi perimeter. -/
theorem IsBoundedLipschitzDomain.perimeter_lt_top {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω < ⊤ := by
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e := euclideanSplitEquiv hd
  have hper : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω =
      perimeter volume (⊤ : Opens _) (e '' Ω) :=
    (e.perimeter_image (measurePreserving_euclideanSplitEquiv hd) e.symm.continuous.measurable
      (mapsTo_univ _ _) (mapsTo_univ _ _)).symm
  rw [hper]
  exact hLD.perimeter_lt_top hbdd

/-- Every bounded Lipschitz domain `Ω ⊆ ℝ^d` has locally finite perimeter on `ℝ^d`. -/
theorem IsBoundedLipschitzDomain.hasLocallyFinitePerimeterOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top hΩ.isOpen.measurableSet.nullMeasurableSet
    hΩ.perimeter_lt_top.ne

end EuclideanPerimeter

end MeasureTheory

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma punctured_ball_witness_aux
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F] :
    let Ω : Set F := Metric.ball 0 1 \ {0}
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω =ᵐ[volume] Metric.ball 0 1 ∧
      interior (closure Ω) ≠ Ω := by
  intro Ω
  have hopen : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  have hbdd : Bornology.IsBounded Ω := isBounded_ball.subset sdiff_subset
  have hae : Ω =ᵐ[volume] Metric.ball (0 : F) 1 := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ ?_) measure_empty,
      measure_mono_null (fun x hx ↦ by by_contra hne; exact hx.2 ⟨hx.1, hne⟩) (measure_singleton 0)⟩
    exact absurd hx.1.1 hx.2
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hcl : closure Ω = Metric.closedBall (0 : F) 1 := by
    refine Subset.antisymm (closure_minimal (sdiff_subset.trans ball_subset_closedBall)
      isClosed_closedBall) ?_
    rw [← closure_ball (0 : F) one_ne_zero]
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    by_cases hx0 : x = 0
    · subst hx0
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
      let p : F := (δ / ‖u‖) • u
      have hp_norm : ‖p‖ = δ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hnu.le), div_mul_cancel₀ _ hnu.ne']
      refine ⟨p, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball, dist_zero_right, hp_norm]; linarith [min_le_right (ε / 2) (1 / 2)]
      · intro h0; have : ‖p‖ = 0 := h0 ▸ norm_zero
        linarith [hp_norm, hδ]
      · rw [dist_zero_left, hp_norm]; linarith [min_le_left (ε / 2) (1 / 2)]
    · exact subset_closure ⟨hx, hx0⟩
  have hint : interior (closure Ω) ≠ Ω := by
    rw [hcl, interior_closedBall _ one_ne_zero]
    intro heq
    have h0 : (0 : F) ∈ Ω := heq ▸ mem_ball_self one_pos
    exact h0.2 rfl
  exact ⟨hopen, hbdd, hae, hint⟩

/-- Positive witness: the open unit ball `ball (0 : EuclideanSpace ℝ (Fin 2)) 1` is a bounded
Lipschitz domain (hence regular open and of finite perimeter). -/
theorem MeasureTheory.isBoundedLipschitzDomain_ball_fin_two :
    MeasureTheory.IsBoundedLipschitzDomain
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  MeasureTheory.isBoundedLipschitzDomain_ball (by decide) 0 one_pos

/-- Negative witness in `EuclideanSpace ℝ (Fin 2)`: the punctured unit ball `ball 0 1 \ {0}` is
open, bounded, and `volume`-a.e. equal to `ball 0 1`, yet fails regular openness and therefore is
not a bounded Lipschitz domain. -/
theorem MeasureTheory.not_isBoundedLipschitzDomain_punctured_ball_fin_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1 \ {0}
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω =ᵐ[volume] Metric.ball 0 1 ∧
      interior (closure Ω) ≠ Ω ∧ ¬ MeasureTheory.IsBoundedLipschitzDomain Ω := by
  intro Ω
  rcases punctured_ball_witness_aux (F := EuclideanSpace ℝ (Fin 2)) with
    ⟨hopen, hbdd, hae, hint⟩
  exact ⟨hopen, hbdd, hae, hint, fun hLD ↦ hint hLD.interior_closure_eq⟩

/-- Negative witness in `WithLp 2 (ℝ × ℝ)`: the punctured unit ball `ball 0 1 \ {0}` is open,
bounded, and `volume`-a.e. equal to `ball 0 1`, yet fails regular openness and therefore is not
a `Set.IsLipschitzDomainWith` for any Lipschitz constant `L`. -/
theorem TauCeti.not_isLipschitzDomainWith_punctured_ball_fin_two :
    let Ω : Set (WithLp 2 (ℝ × ℝ)) := Metric.ball 0 1 \ {0}
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω =ᵐ[volume] Metric.ball 0 1 ∧
      interior (closure Ω) ≠ Ω ∧ ¬ ∃ L : ℝ≥0, Ω.IsLipschitzDomainWith L := by
  intro Ω
  rcases punctured_ball_witness_aux (F := WithLp 2 (ℝ × ℝ)) with
    ⟨hopen, hbdd, hae, hint⟩
  exact ⟨hopen, hbdd, hae, hint, fun ⟨_, hLD⟩ ↦ hint hLD.interior_closure_eq⟩

end Witnesses

end

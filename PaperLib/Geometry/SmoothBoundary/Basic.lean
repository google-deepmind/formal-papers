module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# Compact Smooth-Boundary Domains, Unit Normals, Gauss–Green, and De Giorgi Perimeter

This module develops the foundational differential and geometric-measure-theoretic API for compact
subsets `Ω ⊆ ℝⁿ` with smooth `(n - 1)`-dimensional boundary (`IsCompactSmoothDomain`), building on
the open-domain smooth boundary theory (`IsSmoothBoundedDomain`, `HasInwardUnitNormalAt`,
`surfaceMeasure`, `divVec`, and `gaussGreen_smoothDomain`) in `TauCeti.PDE`:

1. **Compact smooth-boundary domains**: `IsCompactSmoothDomain Ω` characterizes regular-closed sets
   `Ω = closure (interior Ω)` whose interior is a smooth bounded domain (`IsSmoothBoundedDomain`),
   establishing compactness, frontier alignment `frontier (interior Ω) = frontier Ω`,
   invariance under affine isometries, closure under disjoint unions, and explicit round-ball and
   spherical-shell instances (`isCompactSmoothDomain_closedBall`, `isCompactSmoothDomain_annulus`,
   `interior_annulus`, `frontier_annulus`) alongside sharpness witnesses
   (`isCompactSmoothDomain_empty`, `not_isCompactSmoothDomain_singleton`,
   `not_isCompactSmoothDomain_closedHalfSpace`).
2. **Inward/outward unit normals, outward Gauss–Green, and De Giorgi perimeter**:
   `boundaryInwardUnitNormal` and `boundaryOutwardUnitNormal` assign total canonical unit normal
   vector fields supported on `frontier (interior Ω)`, prove existence of global `C^∞` vector-field
   extensions (`exists_smoothOutwardNormalExtension`) and continuity along `frontier Ω`, derive the
   outward-normal Gauss–Green divergence formula `gaussGreen_outward`, identify De Giorgi's
   distributional `TauCeti.perimeter volume ⊤ Ω` with `(surfaceMeasure (interior Ω)) univ`
   (`perimeter_eq_surfaceMeasure`), and evaluate normals and surface measures on round balls and
   spherical shells (`boundaryOutwardUnitNormal_closedBall`,
   `boundaryOutwardUnitNormal_annulus_outer`, `boundaryOutwardUnitNormal_annulus_inner`,
   `surfaceMeasure_closedBall`, `surfaceMeasure_annulus`).

## Main declarations

* `TauCeti.PDE.IsCompactSmoothDomain`
* `TauCeti.PDE.interior_closedBall_eq_ball`
* `TauCeti.PDE.frontier_closedBall_eq_sphere`
* `TauCeti.PDE.isCompactSmoothDomain_closedBall`
* `TauCeti.PDE.isCompactSmoothDomain_annulus`
* `TauCeti.PDE.interior_annulus`
* `TauCeti.PDE.frontier_annulus`
* `TauCeti.PDE.boundaryInwardUnitNormal`
* `TauCeti.PDE.boundaryOutwardUnitNormal`
* `TauCeti.PDE.gaussGreen_outward`
* `TauCeti.PDE.perimeter_eq_surfaceMeasure`
* `TauCeti.PDE.boundaryOutwardUnitNormal_closedBall`
* `TauCeti.PDE.boundaryOutwardUnitNormal_annulus_outer`
* `TauCeti.PDE.boundaryOutwardUnitNormal_annulus_inner`
* `TauCeti.PDE.surfaceMeasure_closedBall`
* `TauCeti.PDE.surfaceMeasure_annulus`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TestFunction TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal Real

namespace TauCeti.PDE

/-! ### Compact Smooth-Boundary Domains -/

section CompactSmoothDomain

variable {n : ℕ} {Ω Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}

/-- A subset `Ω ⊆ ℝⁿ` is a **compact smooth-boundary domain** if its interior is a smooth bounded
open domain (`IsSmoothBoundedDomain (interior Ω)`) and `Ω` is the closure of its interior
(`closure (interior Ω) = Ω`). Note that `∅` satisfies this predicate vacuously; nonempty domains
additionally carry `Ω.Nonempty` (equivalently `(interior Ω).Nonempty`). -/
def IsCompactSmoothDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsSmoothBoundedDomain (interior Ω) ∧ closure (interior Ω) = Ω

theorem isCompactSmoothDomain_def :
    IsCompactSmoothDomain Ω ↔
      IsSmoothBoundedDomain (interior Ω) ∧ closure (interior Ω) = Ω := by
  rw [IsCompactSmoothDomain]

@[grind =]
theorem isCompactSmoothDomain_iff :
    IsCompactSmoothDomain Ω ↔
      IsSmoothBoundedDomain (interior Ω) ∧ closure (interior Ω) = Ω :=
  isCompactSmoothDomain_def

theorem IsCompactSmoothDomain.isSmoothBoundedDomain_interior (hΩ : IsCompactSmoothDomain Ω) :
    IsSmoothBoundedDomain (interior Ω) :=
  (isCompactSmoothDomain_iff.mp hΩ).1

theorem IsCompactSmoothDomain.closure_interior (hΩ : IsCompactSmoothDomain Ω) :
    closure (interior Ω) = Ω :=
  (isCompactSmoothDomain_iff.mp hΩ).2

theorem IsCompactSmoothDomain.isClosed (hΩ : IsCompactSmoothDomain Ω) : IsClosed Ω :=
  hΩ.closure_interior ▸ isClosed_closure

theorem IsCompactSmoothDomain.isBounded (hΩ : IsCompactSmoothDomain Ω) : IsBounded Ω :=
  hΩ.closure_interior ▸ hΩ.isSmoothBoundedDomain_interior.isBounded.closure

theorem IsCompactSmoothDomain.isCompact (hΩ : IsCompactSmoothDomain Ω) : IsCompact Ω :=
  Metric.isCompact_of_isClosed_isBounded hΩ.isClosed hΩ.isBounded

theorem IsCompactSmoothDomain.frontier_interior (hΩ : IsCompactSmoothDomain Ω) :
    frontier (interior Ω) = frontier Ω := by
  change closure (interior Ω) \ interior (interior Ω) = closure Ω \ interior Ω
  rw [interior_interior, hΩ.closure_interior, hΩ.isClosed.closure_eq]

theorem IsCompactSmoothDomain.frontier_subset (hΩ : IsCompactSmoothDomain Ω) :
    frontier Ω ⊆ Ω :=
  hΩ.isClosed.frontier_subset

theorem IsCompactSmoothDomain.frontier_eq_diff (hΩ : IsCompactSmoothDomain Ω) :
    frontier Ω = Ω \ interior Ω := by
  change closure Ω \ interior Ω = Ω \ interior Ω
  rw [hΩ.isClosed.closure_eq]

theorem IsCompactSmoothDomain.surfaceMeasure_interior (hΩ : IsCompactSmoothDomain Ω) :
    surfaceMeasure (interior Ω) = surfaceMeasure Ω := by
  rw [surfaceMeasure_def, surfaceMeasure_def, hΩ.frontier_interior]

theorem IsCompactSmoothDomain.nonempty_interior_iff (hΩ : IsCompactSmoothDomain Ω) :
    (interior Ω).Nonempty ↔ Ω.Nonempty := by
  rw [← closure_nonempty_iff, hΩ.closure_interior]

/-- Local smooth defining functions force every frontier point of `U` to be accumulated by `Uᶜ`,
so `interior (closure U) = U`. -/
private theorem interior_closure_of_isSmoothBoundedDomain
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsSmoothBoundedDomain U) :
    interior (closure U) = U := by
  rcases isSmoothBoundedDomain_iff.mp hU with ⟨hUopen, _, hcharts⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hUopen)
  by_contra hxU
  have hxfr : x ∈ frontier U := ⟨interior_subset hx, by rwa [hUopen.interior_eq]⟩
  obtain ⟨V, φ, hV, hxV, hφ, hφx, hgrad, hchart⟩ := hcharts x hxfr
  have hgrad_at : HasGradientAt φ (gradient φ x) x :=
    (hφ.differentiable (by simp) x).hasGradientAt
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • gradient φ x)) (‖gradient φ x‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • gradient φ x) (gradient φ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient φ x)).const_add x
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
        (x + (0 : ℝ) • gradient φ x) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp hgrad_at
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x + t • gradient φ x))
        (InnerProductSpace.toDual ℝ _ (gradient φ x) (gradient φ x)) 0 :=
      hφ_at.comp_hasDerivAt 0 hline
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] using hcomp
  have hpos : 0 < ‖gradient φ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hev_open : ∀ᶠ t : ℝ in 𝓝 0, x + t • gradient φ x ∈ V ∩ interior (closure U) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • gradient φ x) := by fun_prop
    have hxmem : (fun t : ℝ ↦ x + t • gradient φ x) 0 ∈ V ∩ interior (closure U) := by
      simpa using ⟨hxV, hx⟩
    exact hcont.continuousAt.preimage_mem_nhds ((hV.inter isOpen_interior).mem_nhds hxmem)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ x < φ (x + t • gradient φ x) := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht_pos
    rw [mem_Ioi] at ht_pos
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have hdiff_pos : 0 < φ (x + t • gradient φ x) - φ x := by
      have hmul := mul_pos ht_pos ht
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  have hev_both : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (x + t • gradient φ x ∈ V ∩ interior (closure U)) ∧
      φ x < φ (x + t • gradient φ x) :=
    (hev_open.filter_mono nhdsWithin_le_nhds).and hev_pos
  obtain ⟨t, ⟨⟨htV, ht_int⟩, ht_φ⟩, _⟩ := (hev_both.and self_mem_nhdsWithin).exists
  rw [hφx] at ht_φ
  have hW : IsOpen (V ∩ {y | 0 < φ y}) :=
    hV.inter (isOpen_lt continuous_const hφ.continuous)
  obtain ⟨z, ⟨hzV, hzφ⟩, hzU⟩ := mem_closure_iff.mp (interior_subset ht_int) _ hW ⟨htV, ht_φ⟩
  have hzφ' : φ z < 0 := (Set.ext_iff.mp hchart z |>.mp ⟨hzV, hzU⟩).2
  change 0 < φ z at hzφ
  linarith

/-- For any smooth bounded open domain `U`, `closure U` is a compact smooth-boundary domain. -/
theorem IsCompactSmoothDomain.of_isSmoothBoundedDomain
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsSmoothBoundedDomain U) :
    IsCompactSmoothDomain (closure U) := by
  have hint : interior (closure U) = U := interior_closure_of_isSmoothBoundedDomain hU
  exact isCompactSmoothDomain_iff.mpr ⟨hint.symm ▸ hU, by rw [hint]⟩

/-- Positive witness (degenerate case): the empty set is a compact smooth-boundary domain. -/
@[simp]
theorem isCompactSmoothDomain_empty :
    IsCompactSmoothDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [isCompactSmoothDomain_iff, interior_empty, closure_empty]
  exact ⟨isSmoothBoundedDomain_iff.mpr ⟨isOpen_empty, isBounded_empty, by simp⟩, rfl⟩

private theorem nontrivial_euclideanSpace_of_pos (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun heq ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) heq
  simp at this

/-- Negative witness: a singleton `{x₀}` in `ℝⁿ` (`n ≥ 1`) has empty interior and nonempty
closure, so it is not a compact smooth-boundary domain. -/
theorem not_isCompactSmoothDomain_singleton (hn : 1 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ¬ IsCompactSmoothDomain ({x₀} : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  have := nontrivial_euclideanSpace_of_pos hn
  have hint : interior ({x₀} : Set (EuclideanSpace ℝ (Fin n))) = ∅ := interior_singleton x₀
  have hcl := h.closure_interior
  rw [hint, closure_empty] at hcl
  exact (singleton_nonempty x₀).ne_empty hcl.symm

/-- Negative witness: the closed upper half-space `{x : ℝⁿ | 0 ≤ x 0}` (`n ≥ 1`) has smooth
boundary `{x | x 0 = 0}` and equals the closure of its interior, yet fails `IsCompactSmoothDomain`
because it is unbounded. -/
theorem not_isCompactSmoothDomain_closedHalfSpace (hn : 1 ≤ n) :
    ¬ IsCompactSmoothDomain {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x ⟨0, by omega⟩} := by
  intro h
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp h.isBounded
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, by omega⟩
  have he₀_coord : e₀ ⟨0, by omega⟩ = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
  let v : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • e₀
  have hv_mem : v ∈ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x ⟨0, by omega⟩} := by
    change 0 ≤ ((max R 0 + 1) • e₀) ⟨0, by omega⟩
    rw [PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one]
    linarith [le_max_right R 0]
  have hv_ball : ‖v‖ ≤ R := by simpa [mem_closedBall] using hR hv_mem
  have hv_norm : ‖v‖ = max R 0 + 1 := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg]
    linarith [le_max_right R 0]
  linarith [le_max_left R 0]

/-- Affine isometries preserve `IsCompactSmoothDomain`. -/
theorem IsCompactSmoothDomain.affineIsometryEquiv_image (hΩ : IsCompactSmoothDomain Ω)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsCompactSmoothDomain (e '' Ω) := by
  have hint : interior (e '' Ω) = e '' interior Ω := (e.toHomeomorph.image_interior Ω).symm
  have hcl : closure (e '' interior Ω) = e '' closure (interior Ω) :=
    (e.toHomeomorph.image_closure (interior Ω)).symm
  refine isCompactSmoothDomain_iff.mpr ⟨hint ▸ ?_, ?_⟩
  · rcases isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior with
      ⟨hopen, hbdd, hcharts⟩
    refine isSmoothBoundedDomain_iff.mpr
      ⟨e.toHomeomorph.isOpenMap _ hopen, e.lipschitzWith.isBounded_image hbdd, ?_⟩
    rintro y hy
    have hy' : e.symm y ∈ frontier (interior Ω) := by
      have hfr : frontier (e '' interior Ω) = e '' frontier (interior Ω) :=
        (e.toHomeomorph.image_frontier (interior Ω)).symm
      rw [hfr] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa using hx
    obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := hcharts (e.symm y) hy'
    have he_symm_eq : (e.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        fun z ↦ e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap z +
          e.symm 0 := by
      ext z i
      have hv := e.symm.map_vadd (0 : EuclideanSpace ℝ (Fin n)) z
      rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
      exact congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) hv
    have he_symm_cd : ContDiff ℝ ∞ e.symm := by
      rw [he_symm_eq]
      exact e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
        contDiff_const
    refine ⟨e '' V, fun z ↦ φ (e.symm z), e.toHomeomorph.isOpenMap _ hV,
      ⟨e.symm y, hxV, e.apply_symm_apply y⟩, hφ.comp he_symm_cd, hφ0, ?_, ?_⟩
    · intro hgrad0
      let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (e.symm z)
      have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp he_symm_cd
      have hfderiv0 : fderiv ℝ ψ y = 0 := by
        have hfd :=
          hasGradientAt_iff_hasFDerivAt.mp (hψ_cd.differentiable (by simp) y).hasGradientAt
        change gradient ψ y = 0 at hgrad0
        rw [hgrad0, map_zero] at hfd
        exact hfd.fderiv
      have he_fderiv : HasFDerivAt e.symm
          e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y := by
        rw [he_symm_eq]
        exact (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
          |>.hasFDerivAt).add_const (e.symm 0)
      have hφ_fd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ (e.symm y)))
          (e.symm y) :=
        hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable (by simp) (e.symm y)).hasGradientAt
      have hcomp : HasFDerivAt ψ
          ((InnerProductSpace.toDual ℝ _ (gradient φ (e.symm y))).comp
            e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) y :=
        hφ_fd.comp y he_fderiv
      have hzero : (InnerProductSpace.toDual ℝ _ (gradient φ (e.symm y))).comp
          e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap = 0 := by
        rw [← hcomp.fderiv, hfderiv0]
      have happ := DFunLike.congr_fun hzero
        (e.symm.linearIsometryEquiv.symm (gradient φ (e.symm y)))
      simp only [ContinuousLinearMap.comp_apply, zero_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
        inner_self_eq_zero] at happ
      exact hgrad happ
    · ext z
      constructor
      · rintro ⟨⟨w, hwV, rfl⟩, ⟨u, huΩ, huw⟩⟩
        have huw' : u = w := e.injective huw
        subst huw'
        have hφw : φ u < 0 := (Set.ext_iff.mp hchart u |>.mp ⟨hwV, huΩ⟩).2
        exact ⟨⟨u, hwV, rfl⟩, by simpa using hφw⟩
      · rintro ⟨⟨w, hwV, rfl⟩, hφw⟩
        have hw : w ∈ interior Ω :=
          (Set.ext_iff.mp hchart w |>.mpr ⟨hwV, by simpa using hφw⟩).2
        exact ⟨⟨w, hwV, rfl⟩, ⟨w, hw, rfl⟩⟩
  · rw [hint, hcl, hΩ.closure_interior]

@[simp, grind =]
theorem isCompactSmoothDomain_affineIsometryEquiv_image_iff
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsCompactSmoothDomain (e '' Ω) ↔ IsCompactSmoothDomain Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.affineIsometryEquiv_image e⟩
  have h' := h.affineIsometryEquiv_image e.symm
  convert h' using 1
  ext x
  simp

/-- Disjoint compact smooth-boundary domains have compact smooth-boundary union. -/
theorem IsCompactSmoothDomain.union_of_disjoint (h₁ : IsCompactSmoothDomain Ω₁)
    (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    IsCompactSmoothDomain (Ω₁ ∪ Ω₂) := by
  have hint : interior (Ω₁ ∪ Ω₂) = interior Ω₁ ∪ interior Ω₂ := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (union_subset (interior_mono subset_union_left) (interior_mono subset_union_right))
    rcases (interior_subset hx : x ∈ Ω₁ ∪ Ω₂) with hx₁ | hx₂
    · left
      have hsub : interior (Ω₁ ∪ Ω₂) \ Ω₂ ⊆ Ω₁ := fun y ⟨hy, hy₂⟩ ↦
        (interior_subset hy).resolve_right hy₂
      exact interior_maximal hsub (isOpen_interior.sdiff h₂.isClosed)
        ⟨hx, Disjoint.notMem_of_mem_left hdisj hx₁⟩
    · right
      have hsub : interior (Ω₁ ∪ Ω₂) \ Ω₁ ⊆ Ω₂ := fun y ⟨hy, hy₁⟩ ↦
        (interior_subset hy).resolve_left hy₁
      exact interior_maximal hsub (isOpen_interior.sdiff h₁.isClosed)
        ⟨hx, Disjoint.notMem_of_mem_right hdisj hx₂⟩
  refine isCompactSmoothDomain_iff.mpr ⟨hint ▸ ?_, ?_⟩
  · rcases isSmoothBoundedDomain_iff.mp h₁.isSmoothBoundedDomain_interior with ⟨ho₁, hb₁, hc₁⟩
    rcases isSmoothBoundedDomain_iff.mp h₂.isSmoothBoundedDomain_interior with ⟨ho₂, hb₂, hc₂⟩
    refine isSmoothBoundedDomain_iff.mpr ⟨ho₁.union ho₂, hb₁.union hb₂, fun x hx ↦ ?_⟩
    have hfr_sub : frontier (interior Ω₁ ∪ interior Ω₂) ⊆
        frontier (interior Ω₁) ∪ frontier (interior Ω₂) :=
      (frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)
    rcases hfr_sub hx with hx₁ | hx₂
    · have hx_not₂ : x ∉ Ω₂ :=
        Disjoint.notMem_of_mem_left hdisj (h₁.frontier_subset (h₁.frontier_interior ▸ hx₁))
      obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := hc₁ x hx₁
      refine ⟨V \ Ω₂, φ, hV.sdiff h₂.isClosed, ⟨hxV, hx_not₂⟩, hφ, hφ0, hgrad, ?_⟩
      ext y
      simp only [mem_inter_iff, Set.mem_sdiff, mem_union]
      constructor
      · rintro ⟨⟨hyV, hy₂⟩, hy₁ | hy₂'⟩
        · exact ⟨⟨hyV, hy₂⟩, (Set.ext_iff.mp hchart y |>.mp ⟨hyV, hy₁⟩).2⟩
        · exact False.elim (hy₂ (interior_subset hy₂'))
      · rintro ⟨⟨hyV, hy₂⟩, hyφ⟩
        exact ⟨⟨hyV, hy₂⟩, Or.inl (Set.ext_iff.mp hchart y |>.mpr ⟨hyV, hyφ⟩).2⟩
    · have hx_not₁ : x ∉ Ω₁ :=
        Disjoint.notMem_of_mem_right hdisj (h₂.frontier_subset (h₂.frontier_interior ▸ hx₂))
      obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := hc₂ x hx₂
      refine ⟨V \ Ω₁, φ, hV.sdiff h₁.isClosed, ⟨hxV, hx_not₁⟩, hφ, hφ0, hgrad, ?_⟩
      ext y
      simp only [mem_inter_iff, Set.mem_sdiff, mem_union]
      constructor
      · rintro ⟨⟨hyV, hy₁⟩, hy₁' | hy₂⟩
        · exact False.elim (hy₁ (interior_subset hy₁'))
        · exact ⟨⟨hyV, hy₁⟩, (Set.ext_iff.mp hchart y |>.mp ⟨hyV, hy₂⟩).2⟩
      · rintro ⟨⟨hyV, hy₁⟩, hyφ⟩
        exact ⟨⟨hyV, hy₁⟩, Or.inr (Set.ext_iff.mp hchart y |>.mpr ⟨hyV, hyφ⟩).2⟩
  · rw [hint, closure_union, h₁.closure_interior, h₂.closure_interior]

/-- In `ℝⁿ` (`n ≥ 1`), the interior of `closedBall c r` (`r > 0`) is `ball c r`. -/
theorem interior_closedBall_eq_ball (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    interior (closedBall c r) = ball c r := by
  have := nontrivial_euclideanSpace_of_pos hn
  exact interior_closedBall c hr.ne'

/-- In `ℝⁿ` (`n ≥ 1`), the frontier of `closedBall c r` (`r > 0`) is `sphere c r`. -/
theorem frontier_closedBall_eq_sphere (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    frontier (closedBall c r) = sphere c r := by
  have := nontrivial_euclideanSpace_of_pos hn
  exact frontier_closedBall c hr.ne'

/-- Positive witness: every closed Euclidean ball `closedBall c r` of positive radius `r > 0` in
`ℝⁿ` is a compact smooth-boundary domain. -/
theorem isCompactSmoothDomain_closedBall (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsCompactSmoothDomain (closedBall c r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcb : closedBall c r = univ := by
      ext x
      simp [Subsingleton.elim x c, hr.le]
    have hb : ball c r = univ := by
      ext x
      simp [Subsingleton.elim x c, hr]
    rw [hcb, ← hb]
    refine isCompactSmoothDomain_iff.mpr ⟨?_, by simp [hb]⟩
    simpa [hb] using isSmoothBoundedDomain_ball c hr
  · have := nontrivial_euclideanSpace_of_pos hn
    rw [← closure_ball c hr.ne']
    exact IsCompactSmoothDomain.of_isSmoothBoundedDomain (isSmoothBoundedDomain_ball c hr)

private theorem hasGradientAt_norm_sub_sq (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • (x - c)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const c
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - c)) (x - c) := by
    have := hasFDerivAt_id (x - c) |>.norm_sq
    refine this.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have hcomp := h2.comp x h1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private theorem gradient_norm_sub_sq_sub_const (c x : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2 - a) x = (2 : ℝ) • (x - c) := by
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2 - a)
      ((2 : ℝ) • (x - c)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa using (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_norm_sub_sq c x)).sub_const a
  exact hg.gradient

private theorem gradient_const_sub_norm_sub_sq (c x : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ a - ‖y - c‖ ^ 2) x = -((2 : ℝ) • (x - c)) := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ a - ‖y - c‖ ^ 2)
      (0 - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • (x - c))) x :=
    (hasFDerivAt_const (𝕜 := ℝ) a x).sub
      (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_norm_sub_sq c x))
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ a - ‖y - c‖ ^ 2)
      (-((2 : ℝ) • (x - c))) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact hsub.congr_fderiv (zero_sub _)
  exact hg.gradient

private theorem contDiff_norm_sub_sq (c : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2) :=
  contDiff_norm_sq ℝ |>.comp (contDiff_id.sub contDiff_const)

/-- The open spherical shell `ball c r₂ \ closedBall c r₁` (`0 < r₁ < r₂`) is a smooth bounded
domain in `ℝⁿ`. -/
theorem isSmoothBoundedDomain_ball_diff_closedBall (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsSmoothBoundedDomain (ball c r₂ \ closedBall c r₁) := by
  refine isSmoothBoundedDomain_iff.mpr
    ⟨isOpen_ball.sdiff isClosed_closedBall,
      (isBounded_ball (x := c) (r := r₂)).subset Set.sdiff_subset, fun x hx ↦ ?_⟩
  have hcl_sub : closure (ball c r₂ \ closedBall c r₁) ⊆ closedBall c r₂ \ ball c r₁ := by
    refine closure_minimal ?_ (isClosed_closedBall.sdiff isOpen_ball)
    intro y ⟨hy₂, hy₁⟩
    exact ⟨ball_subset_closedBall hy₂, fun h ↦ hy₁ (ball_subset_closedBall h)⟩
  have hx_ann := hcl_sub hx.1
  have hx_not : x ∉ ball c r₂ \ closedBall c r₁ := fun h ↦
    hx.2 (interior_maximal Subset.rfl (isOpen_ball.sdiff isClosed_closedBall) h)
  have hx_cases : ‖x - c‖ = r₂ ∨ ‖x - c‖ = r₁ := by
    rcases hx_ann with ⟨h2, h1⟩
    rw [mem_closedBall, dist_eq_norm] at h2
    rw [mem_ball, dist_eq_norm, not_lt] at h1
    by_cases hlt2 : ‖x - c‖ < r₂
    · right
      have hle1 : ‖x - c‖ ≤ r₁ := by
        by_contra hgt1
        exact hx_not ⟨by rwa [mem_ball, dist_eq_norm],
          by rw [mem_closedBall, dist_eq_norm]; linarith⟩
      linarith
    · left; linarith
  let rm : ℝ := (r₁ + r₂) / 2
  rcases hx_cases with hnorm2 | hnorm1
  · let V : Set (EuclideanSpace ℝ (Fin n)) := {y | rm < ‖y - c‖}
    have hV : IsOpen V := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hxV : x ∈ V := by simp only [V, mem_ofPred, hnorm2, rm]; linarith
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y - c‖ ^ 2 - r₂ ^ 2
    have hφ : ContDiff ℝ ∞ φ := (contDiff_norm_sub_sq c).sub contDiff_const
    have hφx : φ x = 0 := by simp [φ, hnorm2]
    have hgrad_x : gradient φ x = (2 : ℝ) • (x - c) :=
      gradient_norm_sub_sq_sub_const c x (r₂ ^ 2)
    have hgrad_ne : gradient φ x ≠ 0 := by
      rw [hgrad_x]
      intro h0
      have hnorm0 : ‖(2 : ℝ) • (x - c)‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm2] at hnorm0
      linarith
    refine ⟨V, φ, hV, hxV, hφ, hφx, hgrad_ne, ?_⟩
    ext y
    simp only [V, φ, mem_inter_iff, mem_ofPred, Set.mem_sdiff, mem_ball, mem_closedBall,
      dist_eq_norm]
    constructor
    · rintro ⟨hyrm, hy2, _⟩
      exact ⟨hyrm, by nlinarith [norm_nonneg (y - c)]⟩
    · rintro ⟨hyrm, hyφ⟩
      refine ⟨hyrm, ?_, ?_⟩
      · nlinarith [norm_nonneg (y - c)]
      · simp only [rm] at hyrm; linarith
  · let V : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y - c‖ < rm}
    have hV : IsOpen V := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hxV : x ∈ V := by simp only [V, mem_ofPred, hnorm1, rm]; linarith
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ r₁ ^ 2 - ‖y - c‖ ^ 2
    have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub (contDiff_norm_sub_sq c)
    have hφx : φ x = 0 := by simp [φ, hnorm1]
    have hgrad_x : gradient φ x = -((2 : ℝ) • (x - c)) :=
      gradient_const_sub_norm_sub_sq c x (r₁ ^ 2)
    have hgrad_ne : gradient φ x ≠ 0 := by
      rw [hgrad_x, neg_ne_zero]
      intro h0
      have hnorm0 : ‖(2 : ℝ) • (x - c)‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm1] at hnorm0
      linarith
    refine ⟨V, φ, hV, hxV, hφ, hφx, hgrad_ne, ?_⟩
    ext y
    simp only [V, φ, mem_inter_iff, mem_ofPred, Set.mem_sdiff, mem_ball, mem_closedBall,
      dist_eq_norm]
    constructor
    · rintro ⟨hyrm, _, hy1⟩
      rw [not_le] at hy1
      exact ⟨hyrm, by nlinarith [norm_nonneg (y - c)]⟩
    · rintro ⟨hyrm, hyφ⟩
      refine ⟨hyrm, ?_, ?_⟩
      · simp only [rm] at hyrm; linarith
      · rw [not_le]; nlinarith [norm_nonneg (y - c)]

/-- The closure of the open spherical shell `ball c r₂ \ closedBall c r₁` (`0 < r₁ < r₂`) is the
closed spherical shell `closedBall c r₂ \ ball c r₁`. -/
theorem closure_ball_diff_closedBall (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    closure (ball c r₂ \ closedBall c r₁) = closedBall c r₂ \ ball c r₁ := by
  refine Subset.antisymm
    (closure_minimal
      (fun y ⟨hy₂, hy₁⟩ ↦ ⟨ball_subset_closedBall hy₂, fun h ↦ hy₁ (ball_subset_closedBall h)⟩)
      (isClosed_closedBall.sdiff isOpen_ball))
    (fun x ⟨hx2, hx1⟩ ↦ ?_)
  rw [mem_closedBall, dist_eq_norm] at hx2
  rw [mem_ball, dist_eq_norm, not_lt] at hx1
  have hne : x - c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx1
    linarith
  have hnorm_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr hne
  let u : EuclideanSpace ℝ (Fin n) := ‖x - c‖⁻¹ • (x - c)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hlt2 : ‖x - c‖ < r₂
  · let δ : ℝ := min (ε / 2) ((r₂ - ‖x - c‖) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (by linarith))
    have hadd : x + δ • u - c = (‖x - c‖ + δ) • u := by
      simp only [u]
      rw [add_smul, smul_inv_smul₀ hnorm_pos.ne']
      abel
    refine ⟨x + δ • u, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, hadd, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith [min_le_right (ε / 2) ((r₂ - ‖x - c‖) / 2)]
    · rw [mem_closedBall, dist_eq_norm, not_le, hadd, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg hδ.le]
      linarith [min_le_left (ε / 2) ((r₂ - ‖x - c‖) / 2)]
  · have heq2 : ‖x - c‖ = r₂ := le_antisymm hx2 (not_lt.mp hlt2)
    let δ : ℝ := min (ε / 2) ((r₂ - r₁) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (by linarith))
    have hpos_r : 0 < r₂ - δ := by linarith [min_le_right (ε / 2) ((r₂ - r₁) / 2)]
    have hsub : x - δ • u - c = (r₂ - δ) • u := by
      simp only [u]
      rw [sub_smul, ← heq2, smul_inv_smul₀ hnorm_pos.ne']
      abel
    refine ⟨x - δ • u, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, hsub, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg hpos_r.le]
      linarith
    · rw [mem_closedBall, dist_eq_norm, not_le, hsub, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg hpos_r.le]
      linarith [min_le_right (ε / 2) ((r₂ - r₁) / 2)]
    · have hd : x - (x - δ • u) = δ • u := by abel
      rw [dist_eq_norm, hd, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hδ.le]
      linarith [min_le_left (ε / 2) ((r₂ - r₁) / 2)]

/-- Positive witness (multiply-connected boundary): the closed spherical shell
`closedBall c r₂ \ ball c r₁` (`0 < r₁ < r₂`) is a compact smooth-boundary domain. -/
theorem isCompactSmoothDomain_annulus (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsCompactSmoothDomain (closedBall c r₂ \ ball c r₁) := by
  rw [← closure_ball_diff_closedBall c hr₁ hr]
  exact IsCompactSmoothDomain.of_isSmoothBoundedDomain
    (isSmoothBoundedDomain_ball_diff_closedBall c hr₁ hr)

/-- The interior of the closed spherical shell `closedBall c r₂ \ ball c r₁` (`0 < r₁ < r₂`) is
the open spherical shell `ball c r₂ \ closedBall c r₁`. -/
theorem interior_annulus (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    interior (closedBall c r₂ \ ball c r₁) = ball c r₂ \ closedBall c r₁ := by
  rw [← closure_ball_diff_closedBall c hr₁ hr]
  exact interior_closure_of_isSmoothBoundedDomain
    (isSmoothBoundedDomain_ball_diff_closedBall c hr₁ hr)

/-- The frontier of the closed spherical shell `closedBall c r₂ \ ball c r₁` (`0 < r₁ < r₂`) is
the disjoint union of its outer and inner spheres `sphere c r₂ ∪ sphere c r₁`. -/
theorem frontier_annulus (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    frontier (closedBall c r₂ \ ball c r₁) = sphere c r₂ ∪ sphere c r₁ := by
  rw [(isCompactSmoothDomain_annulus c hr₁ hr).frontier_eq_diff, interior_annulus c hr₁ hr]
  ext x
  simp only [Set.mem_sdiff, mem_closedBall, mem_ball, mem_union, mem_sphere, not_and, not_lt,
    not_le]
  constructor
  · rintro ⟨⟨h2, h1⟩, hnot⟩
    by_cases hlt2 : dist x c < r₂
    · exact Or.inr (le_antisymm (hnot hlt2) h1)
    · exact Or.inl (le_antisymm h2 (le_of_not_gt hlt2))
  · rintro (h2 | h1)
    · exact ⟨⟨h2.le, by linarith⟩, fun hlt ↦ absurd h2 hlt.ne⟩
    · exact ⟨⟨by linarith, h1.ge⟩, fun _ ↦ h1.le⟩

end CompactSmoothDomain

/-! ### Canonical Inward/Outward Unit Normals, Gauss–Green, and De Giorgi Perimeter -/

section BoundaryNormals

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- The **inward unit normal** to a domain `Ω ⊆ ℝⁿ` at `x`, defined on `frontier (interior Ω)`
as the unique vector `ν` satisfying `HasInwardUnitNormalAt (interior Ω) ν x` when one exists, and
`0` elsewhere. Using `interior Ω` ensures exact agreement between an open domain `U` and its
compact closure `closure U`. -/
def boundaryInwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃ ν, HasInwardUnitNormalAt (interior Ω) ν x then Classical.choose h else 0

theorem boundaryInwardUnitNormal_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryInwardUnitNormal Ω x =
      by classical
         exact if h : ∃ ν, HasInwardUnitNormalAt (interior Ω) ν x then
           Classical.choose h else 0 := by
  rw [boundaryInwardUnitNormal]

/-- The **outward unit normal** to a domain `Ω ⊆ ℝⁿ` at `x`, equal to
`-boundaryInwardUnitNormal Ω x`. -/
def boundaryOutwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -boundaryInwardUnitNormal Ω x

theorem boundaryOutwardUnitNormal_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryOutwardUnitNormal Ω x = -boundaryInwardUnitNormal Ω x := by
  rw [boundaryOutwardUnitNormal]

@[simp, grind =]
theorem boundaryInwardUnitNormal_interior (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    boundaryInwardUnitNormal (interior Ω) = boundaryInwardUnitNormal Ω := by
  ext x i
  rw [boundaryInwardUnitNormal_def, boundaryInwardUnitNormal_def, interior_interior]

@[simp, grind =]
theorem boundaryOutwardUnitNormal_interior (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    boundaryOutwardUnitNormal (interior Ω) = boundaryOutwardUnitNormal Ω := by
  ext x i
  simp [boundaryOutwardUnitNormal_def]

@[simp, grind =]
theorem neg_boundaryInwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    -boundaryInwardUnitNormal Ω x = boundaryOutwardUnitNormal Ω x :=
  (boundaryOutwardUnitNormal_def Ω x).symm

@[simp, grind =]
theorem neg_boundaryOutwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    -boundaryOutwardUnitNormal Ω x = boundaryInwardUnitNormal Ω x :=
  neg_neg (boundaryInwardUnitNormal Ω x)

@[simp]
theorem boundaryInwardUnitNormal_of_notMem_frontier {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ frontier (interior Ω)) :
    boundaryInwardUnitNormal Ω x = 0 := by
  classical
  rw [boundaryInwardUnitNormal_def]
  split_ifs with h
  · rcases h with ⟨ν, hν⟩
    exact False.elim (hx (hasInwardUnitNormalAt_iff.mp hν).1)
  · rfl

@[simp]
theorem boundaryOutwardUnitNormal_of_notMem_frontier {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ frontier (interior Ω)) :
    boundaryOutwardUnitNormal Ω x = 0 := by
  rw [boundaryOutwardUnitNormal_def, boundaryInwardUnitNormal_of_notMem_frontier hx, neg_zero]

/-- On a smooth bounded open domain `U ⊆ ℝⁿ` (`n ≥ 2`), at every boundary point `x ∈ frontier U`
the inward unit normal is unique and agrees with the normalized negative gradient of any local
defining function. -/
theorem hasInwardUnitNormalAt_unique (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsSmoothBoundedDomain U)
    {x ν₁ ν₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : HasInwardUnitNormalAt U ν₁ x) (h₂ : HasInwardUnitNormalAt U ν₂ x) :
    ν₁ = ν₂ := by
  have hx : x ∈ frontier U := (hasInwardUnitNormalAt_iff.mp h₁).1
  rcases isSmoothBoundedDomain_iff.mp hU with ⟨hUopen, _, hcharts⟩
  obtain ⟨V, φ, hV, hxV, hφ, _, hgrad, hchart⟩ := hcharts x hx
  have hiff := hasInwardUnitNormalAt_iff_of_definingFunction hn hUopen hV hxV hx hφ hgrad hchart
  rw [(hiff ν₁).mp h₁, (hiff ν₂).mp h₂]

/-- On any domain `Ω` whose interior is a smooth bounded domain (`n ≥ 2`),
`boundaryInwardUnitNormal Ω x` satisfies `HasInwardUnitNormalAt (interior Ω) · x` at every
`x ∈ frontier (interior Ω)`. -/
theorem hasInwardUnitNormalAt_boundaryInwardUnitNormal (hn : 2 ≤ n)
    (hU : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) :
    HasInwardUnitNormalAt (interior Ω) (boundaryInwardUnitNormal Ω x) x := by
  classical
  obtain ⟨ρ, _, _, _, _, hgrad⟩ := exists_globalSmoothDefiningFunction hn hU
  have hex : ∃ ν, HasInwardUnitNormalAt (interior Ω) ν x :=
    ⟨gradient ρ x, ((hgrad x hx).2 (gradient ρ x)).mpr rfl⟩
  rw [boundaryInwardUnitNormal_def]
  split_ifs
  exact Classical.choose_spec hex

@[grind =]
theorem hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal (hn : 2 ≤ n)
    (hU : IsSmoothBoundedDomain (interior Ω)) {x ν : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) :
    HasInwardUnitNormalAt (interior Ω) ν x ↔ ν = boundaryInwardUnitNormal Ω x :=
  ⟨fun h ↦ hasInwardUnitNormalAt_unique hn hU h
      (hasInwardUnitNormalAt_boundaryInwardUnitNormal hn hU hx),
   fun h ↦ h ▸ hasInwardUnitNormalAt_boundaryInwardUnitNormal hn hU hx⟩

@[simp]
theorem norm_boundaryInwardUnitNormal (hn : 2 ≤ n)
    (hU : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) :
    ‖boundaryInwardUnitNormal Ω x‖ = 1 :=
  (hasInwardUnitNormalAt_iff.mp (hasInwardUnitNormalAt_boundaryInwardUnitNormal hn hU hx)).2.1

@[simp]
theorem norm_boundaryOutwardUnitNormal (hn : 2 ≤ n)
    (hU : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) :
    ‖boundaryOutwardUnitNormal Ω x‖ = 1 := by
  rw [boundaryOutwardUnitNormal_def, norm_neg, norm_boundaryInwardUnitNormal hn hU hx]

/-- Characterization of `boundaryOutwardUnitNormal` via any local smooth defining function `φ`
(`V ∩ interior Ω = V ∩ {φ < 0}`): on `frontier (interior Ω)`, the outward unit normal is the
normalized positive gradient `‖gradient φ x‖⁻¹ • gradient φ x`. -/
theorem boundaryOutwardUnitNormal_eq_of_definingFunction (hn : 2 ≤ n)
    (hU : IsSmoothBoundedDomain (interior Ω))
    {V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (interior Ω))
    (hV : IsOpen V) (hxV : x ∈ V) (hφ : ContDiff ℝ ∞ φ)
    (hgrad : gradient φ x ≠ 0) (hchart : V ∩ interior Ω = V ∩ {y | φ y < 0}) :
    boundaryOutwardUnitNormal Ω x = ‖gradient φ x‖⁻¹ • gradient φ x := by
  have hin := (hasInwardUnitNormalAt_iff_of_definingFunction hn isOpen_interior hV hxV hx hφ
    hgrad hchart (boundaryInwardUnitNormal Ω x)).mp
    (hasInwardUnitNormalAt_boundaryInwardUnitNormal hn hU hx)
  rw [boundaryOutwardUnitNormal_def, hin, neg_neg]

/-- Smooth compactly supported cutoff equal to `1` on a neighborhood of a compact set `K ⊆ W`. -/
private theorem exists_smooth_cutoff_of_isCompact_subset_isOpen
    {K W : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hK.isBounded
  let W₀ : Set (EuclideanSpace ℝ (Fin n)) := W ∩ ball 0 R
  have hW₀_open : IsOpen W₀ := hW.inter isOpen_ball
  have hKW₀ : K ⊆ W₀ := subset_inter hKW hR
  obtain ⟨U, hU_open, hKU, hclU⟩ := normal_exists_closure_subset hK.isClosed hW₀_open hKW₀
  have hclU_cpt : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((isBounded_ball.subset inter_subset_right).subset hclU)
  obtain ⟨f, hf0, hf1, hfIcc⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hU_open.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.mpr hKU) (n := (⊤ : ℕ∞))
  have htsupp : tsupport (f : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ closure U := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    by_contra hnotcl
    have hnotU : x ∈ Uᶜ := fun hxU ↦ hnotcl (subset_closure hxU)
    exact hx (hf0.self_of_nhdsSet _ hnotU)
  exact ⟨f, f.contMDiff.contDiff,
    HasCompactSupport.of_support_subset_isCompact hclU_cpt
      ((subset_tsupport _).trans htsupp),
    htsupp.trans (hclU.trans inter_subset_left), hf1, hfIcc⟩

/-- Every domain `Ω` with smooth bounded interior (`n ≥ 2`) admits a globally smooth compactly
supported vector field `N : ℝⁿ → ℝⁿ` with `‖N x‖ ≤ 1` everywhere and
`N x = boundaryOutwardUnitNormal Ω x` on `frontier (interior Ω)`. -/
theorem exists_smoothOutwardNormalExtension (hn : 2 ≤ n)
    (hU : IsSmoothBoundedDomain (interior Ω)) :
    ∃ N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ N ∧ HasCompactSupport N ∧ (∀ x, ‖N x‖ ≤ 1) ∧
      ∀ x ∈ frontier (interior Ω), N x = boundaryOutwardUnitNormal Ω x := by
  obtain ⟨ρ, hρ_cd, _, _, _, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hU
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient ρ
  have hG_cd : ContDiff ℝ ∞ G :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hρ_cd.fderiv_right (by simp))
  let W : Set (EuclideanSpace ℝ (Fin n)) := {x | (1 / 2 : ℝ) < ‖G x‖}
  have hW_open : IsOpen W := isOpen_lt continuous_const hG_cd.continuous.norm
  have hK_sub : frontier (interior Ω) ⊆ W := fun x hx ↦ by
    simp only [W, mem_ofPred, G, (hρ_grad x hx).1]
    norm_num
  have hK_compact : IsCompact (frontier (interior Ω)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hU.isBounded.closure.subset frontier_subset_closure)
  obtain ⟨χ, hχ_cd, hχ_supp, hχ_W, hχ_eq1, hχ_Icc⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hK_compact hW_open hK_sub
  let s : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (‖G x‖ ^ 2 + (1 - χ x) ^ 2)
  have hs_pos : ∀ x, 0 < s x := fun x ↦ by
    apply Real.sqrt_pos.mpr
    by_cases hxW : (1 / 2 : ℝ) < ‖G x‖
    · positivity
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxW (hχ_W h)
      rw [hχ0, sub_zero]
      positivity
  have hs_cd : ContDiff ℝ ∞ s := by
    have hrad : ContDiff ℝ ∞ (fun x ↦ ‖G x‖ ^ 2 + (1 - χ x) ^ 2) :=
      (contDiff_norm_sq ℝ |>.comp hG_cd).add ((contDiff_const.sub hχ_cd).pow 2)
    exact hrad.sqrt fun x ↦ (Real.sqrt_pos.mp (hs_pos x)).ne'
  let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ -(χ x / s x) • G x
  have hN_cd : ContDiff ℝ ∞ N :=
    ((hχ_cd.div hs_cd fun x ↦ (hs_pos x).ne').neg).smul hG_cd
  have hN_supp : HasCompactSupport N := by
    refine HasCompactSupport.of_support_subset_isCompact hχ_supp fun x hx ↦ ?_
    refine subset_tsupport χ ?_
    intro hχ0
    exact hx (by simp [N, hχ0])
  refine ⟨N, hN_cd, hN_supp, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hχ_Icc x with ⟨hχ0, hχ1⟩
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg hχ0,
      abs_of_pos (hs_pos x), div_mul_eq_mul_div, div_le_one (hs_pos x)]
    calc χ x * ‖G x‖ ≤ 1 * ‖G x‖ := mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
      _ = Real.sqrt (‖G x‖ ^ 2) := by rw [one_mul, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ s x := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · have hχx : χ x = 1 := hχ_eq1.self_of_nhdsSet _ hx
    have hGx_norm : ‖G x‖ = 1 := (hρ_grad x hx).1
    have hGx_eq : G x = boundaryInwardUnitNormal Ω x := by
      have hin := ((hρ_grad x hx).2 (G x)).mpr rfl
      exact (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn hU hx).mp hin
    have hsx : s x = 1 := by simp [s, hχx, hGx_norm]
    simp [N, hχx, hsx, hGx_eq]

/-- On a compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), the outward unit normal is continuous
along `frontier Ω`. -/
theorem IsCompactSmoothDomain.continuousOn_boundaryOutwardUnitNormal (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) :
    ContinuousOn (boundaryOutwardUnitNormal Ω) (frontier Ω) := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  rw [← hΩ.frontier_interior]
  exact hN_cd.continuous.continuousOn.congr fun x hx ↦ (hN_eq x hx).symm

private theorem volume_frontier_eq_zero (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsSmoothBoundedDomain U) :
    volume (frontier U) = 0 := by
  have hlt : μHE[n - 1] (frontier U) < ⊤ := by
    simpa [surfaceMeasure_def] using surfaceMeasure_lt_top hn hU
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
  exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : n - 1 < n) (frontier U))
    |>.resolve_right hlt.ne

private theorem divVec_congr_eventuallyEq
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h : F =ᶠ[𝓝 x] G) :
    divVec F x = divVec G x := by
  rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
    divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ), h.fderiv_eq]

/-- **Outward Gauss–Green Divergence Theorem on Compact Smooth-Boundary Domains**: for `n ≥ 2`,
any compact smooth-boundary domain `Ω ⊆ ℝⁿ`, and any vector field `F : ℝⁿ → ℝⁿ` that is `C¹` on an
open neighborhood `W` of `Ω`,
`∫ x in Ω, divVec F x = ∫ x, ⟪F x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω`. -/
theorem gaussGreen_outward (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : IsOpen W) (hsub : Ω ⊆ W) (hF : ContDiffOn ℝ 1 F W) :
    ∫ x in Ω, divVec F x =
      ∫ x, ⟪F x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω := by
  obtain ⟨χ, hχ_cd, _, hχ_W, hχ_eq1, _⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hΩ.isCompact hW hsub
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ χ x • F x
  have hF'_cd : ContDiff ℝ 1 F' := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hxW : x ∈ W
    · exact ((hχ_cd.of_le (by simp)).contDiffAt).smul (hF.contDiffAt (hW.mem_nhds hxW))
    · have hev : F' =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
          fun h ↦ hxW (hχ_W h)] with y hy
        simp [F', image_eq_zero_of_notMem_tsupport hy]
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr_of_eventuallyEq hev
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, _, hρ_grad⟩ :=
    exists_globalSmoothDefiningFunction hn hΩ.isSmoothBoundedDomain_interior
  have hgg := gaussGreen_smoothDomain hn hΩ.isSmoothBoundedDomain_interior
    hρ_cd hρ_pos hρ_zero (fun x hx ↦ (hρ_grad x hx).1) hF'_cd
  have hae : (interior Ω : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] Ω := by
    have hnull : volume (Ω \ interior Ω) = 0 := by
      rw [← hΩ.frontier_eq_diff, ← hΩ.frontier_interior]
      exact volume_frontier_eq_zero hn hΩ.isSmoothBoundedDomain_interior
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    exact ⟨fun h ↦ interior_subset h, fun h ↦ by_contra fun hni ↦ hx ⟨h, hni⟩⟩
  have hdiv_eq : ∀ x ∈ interior Ω, divVec F x = divVec F' x := fun x hx ↦ by
    have hev1 : ∀ᶠ y in 𝓝 x, χ y = 1 :=
      mem_nhdsSet_iff_forall.mp hχ_eq1 x (interior_subset hx)
    refine divVec_congr_eventuallyEq ?_
    filter_upwards [hev1] with y hy
    simp [F', hy]
  rw [← Measure.restrict_congr_set hae, setIntegral_congr_fun isOpen_interior.measurableSet hdiv_eq,
    hgg, ← hΩ.surfaceMeasure_interior, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
  have hxΩ : x ∈ Ω := hΩ.frontier_subset (hΩ.frontier_interior ▸ hx)
  have hχx : χ x = 1 := hχ_eq1.self_of_nhdsSet _ hxΩ
  have hρx : gradient ρ x = boundaryInwardUnitNormal Ω x :=
    (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn
      hΩ.isSmoothBoundedDomain_interior hx).mp (((hρ_grad x hx).2 _).mpr rfl)
  simp only [F', hχx, one_smul, hρx, ← inner_neg_right, neg_boundaryInwardUnitNormal]

private theorem divVec_eq_trace {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) :
    divVec F x = LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [divVec_eq_sum_orthonormalBasis b, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm]

/-- **De Giorgi Perimeter Equals Boundary Hausdorff Measure**: for any compact smooth-boundary
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), De Giorgi's distributional `TauCeti.perimeter volume ⊤ Ω` coincides
with the total `(n - 1)`-dimensional Hausdorff measure `(surfaceMeasure (interior Ω)) univ`
(equivalently `μHE[n - 1] (frontier Ω)`). -/
theorem perimeter_eq_surfaceMeasure (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω) :
    TauCeti.perimeter volume ⊤ Ω = (surfaceMeasure (interior Ω)) univ := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  rw [TauCeti.perimeter_eq_iSup hΩ.isClosed.measurableSet.nullMeasurableSet]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun φ hφ ↦ ?_
    have hcd : ContDiffOn ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) univ :=
      (φ.contDiff.of_le (by simp)).contDiffOn
    have hdiv_eq : ∀ x, divergenceCLM φ x = divVec φ x := fun x ↦ by
      rw [divergenceCLM_apply, divVec_eq_trace]
    have hgg := gaussGreen_outward hn hΩ isOpen_univ (subset_univ _) hcd
    simp_rw [← hdiv_eq] at hgg
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), hgg, ← hΩ.surfaceMeasure_interior]
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
      exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
    have hae : (fun x ↦ ⟪(φ x : EuclideanSpace ℝ (Fin n)),
        boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[surfaceMeasure (interior Ω)]
        fun x ↦ ⟪(φ x : EuclideanSpace ℝ (Fin n)), N x⟫_ℝ := by
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
      rw [hN_eq x hx]
    have hcont_int : Integrable (fun x ↦ ⟪(φ x : EuclideanSpace ℝ (Fin n)),
        boundaryOutwardUnitNormal Ω x⟫_ℝ) (surfaceMeasure (interior Ω)) := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (((φ.contDiff.continuous.inner hN_cd.continuous).aestronglyMeasurable).congr hae.symm) ?_
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
      calc ‖⟪(φ x : EuclideanSpace ℝ (Fin n)), boundaryOutwardUnitNormal Ω x⟫_ℝ‖
          ≤ ‖(φ x : EuclideanSpace ℝ (Fin n))‖ * ‖boundaryOutwardUnitNormal Ω x‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (hφ x)
            (norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx).le
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ∫ x, ⟪(φ x : EuclideanSpace ℝ (Fin n)), boundaryOutwardUnitNormal Ω x⟫_ℝ
          ∂surfaceMeasure (interior Ω)
        ≤ ∫ _, (1 : ℝ) ∂surfaceMeasure (interior Ω) := by
          refine integral_mono_ae hcont_int (integrable_const 1) ?_
          filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
          calc ⟪(φ x : EuclideanSpace ℝ (Fin n)), boundaryOutwardUnitNormal Ω x⟫_ℝ
              ≤ ‖⟪(φ x : EuclideanSpace ℝ (Fin n)), boundaryOutwardUnitNormal Ω x⟫_ℝ‖ :=
                Real.le_norm_self _
            _ ≤ ‖(φ x : EuclideanSpace ℝ (Fin n))‖ * ‖boundaryOutwardUnitNormal Ω x‖ :=
                norm_inner_le_norm _ _
            _ ≤ 1 := by
                rw [norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx, mul_one]
                exact hφ x
      _ = ((surfaceMeasure (interior Ω)) univ).toReal := by simp [Measure.real_def]
  · obtain ⟨N, hN_cd, hN_supp, hN_norm, hN_eq⟩ :=
      exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
    let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), EuclideanSpace ℝ (Fin n)) :=
      ⟨N, hN_cd, hN_supp, by simp⟩
    have hdiv_eq : ∀ x, divergenceCLM φ x = divVec N x := fun x ↦ by
      rw [divergenceCLM_apply, divVec_eq_trace]
      rfl
    have hgg := gaussGreen_outward hn hΩ isOpen_univ (subset_univ _)
      ((hN_cd.of_le (by simp)).contDiffOn)
    have hint_eq : ∫ x, ⟪N x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω =
        ((surfaceMeasure (interior Ω)) univ).toReal := by
      rw [← hΩ.surfaceMeasure_interior]
      have hae : (fun x ↦ ⟪N x, boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[surfaceMeasure (interior Ω)]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
        rw [hN_eq x hx, real_inner_self_eq_norm_sq,
          norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx, one_pow]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real_def]
    calc (surfaceMeasure (interior Ω)) univ
        = ENNReal.ofReal (((surfaceMeasure (interior Ω)) univ).toReal) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal (∫ x in Ω, divergenceCLM φ x) := by
          simp_rw [hdiv_eq]
          rw [hgg, hint_eq]
      _ ≤ ⨆ (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), EuclideanSpace ℝ (Fin n)))
            (_ : ∀ x, ‖ψ x‖ ≤ 1), ENNReal.ofReal (∫ x in Ω, divergenceCLM ψ x) :=
          le_iSup₂_of_le (f := fun (ψ : 𝓓(⊤, EuclideanSpace ℝ (Fin n))) (_ : ∀ x, ‖ψ x‖ ≤ 1) ↦
            ENNReal.ofReal (∫ x in Ω, divergenceCLM ψ x)) φ hN_norm le_rfl

/-- Explicit outward unit normal on the boundary sphere `sphere c r` of `closedBall c r`
(`n ≥ 2`, `r > 0`): `boundaryOutwardUnitNormal (closedBall c r) x = r⁻¹ • (x - c)`. -/
theorem boundaryOutwardUnitNormal_closedBall (hn : 2 ≤ n)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere c r) :
    boundaryOutwardUnitNormal (closedBall c r) x = r⁻¹ • (x - c) := by
  have hΩ := isCompactSmoothDomain_closedBall c hr
  have hxfr : x ∈ frontier (interior (closedBall c r)) := by
    rw [hΩ.frontier_interior, frontier_closedBall_eq_sphere (by omega) c hr]
    exact hx
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y - c‖ ^ 2 - r ^ 2
  have hφ : ContDiff ℝ ∞ φ := (contDiff_norm_sub_sq c).sub contDiff_const
  have hxnorm : ‖x - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx
  have hgrad_x : gradient φ x = (2 : ℝ) • (x - c) :=
    gradient_norm_sub_sq_sub_const c x (r ^ 2)
  have hgrad_ne : gradient φ x ≠ 0 := by
    rw [hgrad_x]
    intro h0
    have hnorm0 : ‖(2 : ℝ) • (x - c)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hxnorm] at hnorm0
    linarith
  have hchart : (univ : Set _) ∩ interior (closedBall c r) = univ ∩ {y | φ y < 0} := by
    rw [interior_closedBall_eq_ball (by omega) c hr]
    ext y
    simp only [univ_inter, mem_ball, dist_eq_norm, mem_ofPred, φ]
    constructor
    · intro hy; nlinarith [norm_nonneg (y - c)]
    · intro hy; nlinarith [norm_nonneg (y - c)]
  rw [boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ.isSmoothBoundedDomain_interior
    hxfr isOpen_univ (mem_univ x) hφ hgrad_ne hchart, hgrad_x, norm_smul,
    Real.norm_of_nonneg (by positivity), hxnorm, mul_inv_rev, smul_smul]
  congr 1
  field_simp

/-- Explicit outward unit normal on the outer sphere `sphere c r₂` of the spherical shell
`closedBall c r₂ \ ball c r₁` (`n ≥ 2`, `0 < r₁ < r₂`):
`boundaryOutwardUnitNormal (closedBall c r₂ \ ball c r₁) x = r₂⁻¹ • (x - c)`. -/
theorem boundaryOutwardUnitNormal_annulus_outer (hn : 2 ≤ n)
    {c : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere c r₂) :
    boundaryOutwardUnitNormal (closedBall c r₂ \ ball c r₁) x = r₂⁻¹ • (x - c) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hΩ := isCompactSmoothDomain_annulus c hr₁ hr
  have hxfr : x ∈ frontier (interior (closedBall c r₂ \ ball c r₁)) := by
    rw [hΩ.frontier_interior, frontier_annulus c hr₁ hr]
    exact Or.inl hx
  have hxnorm : ‖x - c‖ = r₂ := by simpa [mem_sphere, dist_eq_norm] using hx
  let rm : ℝ := (r₁ + r₂) / 2
  let V : Set (EuclideanSpace ℝ (Fin n)) := {y | rm < ‖y - c‖}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hxV : x ∈ V := by simp only [V, mem_ofPred, hxnorm, rm]; linarith
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y - c‖ ^ 2 - r₂ ^ 2
  have hφ : ContDiff ℝ ∞ φ := (contDiff_norm_sub_sq c).sub contDiff_const
  have hgrad_x : gradient φ x = (2 : ℝ) • (x - c) :=
    gradient_norm_sub_sq_sub_const c x (r₂ ^ 2)
  have hgrad_ne : gradient φ x ≠ 0 := by
    rw [hgrad_x]
    intro h0
    have hnorm0 : ‖(2 : ℝ) • (x - c)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hxnorm] at hnorm0
    linarith
  have hchart : V ∩ interior (closedBall c r₂ \ ball c r₁) = V ∩ {y | φ y < 0} := by
    rw [interior_annulus c hr₁ hr]
    ext y
    simp only [V, φ, mem_inter_iff, mem_ofPred, Set.mem_sdiff, mem_ball, mem_closedBall,
      dist_eq_norm]
    constructor
    · rintro ⟨hyrm, hy2, _⟩
      exact ⟨hyrm, by nlinarith [norm_nonneg (y - c)]⟩
    · rintro ⟨hyrm, hyφ⟩
      exact ⟨hyrm, by nlinarith [norm_nonneg (y - c)], by simp only [rm] at hyrm; linarith⟩
  rw [boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ.isSmoothBoundedDomain_interior
    hxfr hV hxV hφ hgrad_ne hchart, hgrad_x, norm_smul, Real.norm_of_nonneg (by positivity),
    hxnorm, mul_inv_rev, smul_smul]
  congr 1
  field_simp

/-- Explicit outward unit normal on the inner sphere `sphere c r₁` of the spherical shell
`closedBall c r₂ \ ball c r₁` (`n ≥ 2`, `0 < r₁ < r₂`):
`boundaryOutwardUnitNormal (closedBall c r₂ \ ball c r₁) x = -(r₁⁻¹ • (x - c))`. -/
theorem boundaryOutwardUnitNormal_annulus_inner (hn : 2 ≤ n)
    {c : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere c r₁) :
    boundaryOutwardUnitNormal (closedBall c r₂ \ ball c r₁) x = -(r₁⁻¹ • (x - c)) := by
  have hΩ := isCompactSmoothDomain_annulus c hr₁ hr
  have hxfr : x ∈ frontier (interior (closedBall c r₂ \ ball c r₁)) := by
    rw [hΩ.frontier_interior, frontier_annulus c hr₁ hr]
    exact Or.inr hx
  have hxnorm : ‖x - c‖ = r₁ := by simpa [mem_sphere, dist_eq_norm] using hx
  let rm : ℝ := (r₁ + r₂) / 2
  let V : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y - c‖ < rm}
  have hV : IsOpen V := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hxV : x ∈ V := by simp only [V, mem_ofPred, hxnorm, rm]; linarith
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ r₁ ^ 2 - ‖y - c‖ ^ 2
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub (contDiff_norm_sub_sq c)
  have hgrad_x : gradient φ x = -((2 : ℝ) • (x - c)) :=
    gradient_const_sub_norm_sub_sq c x (r₁ ^ 2)
  have hgrad_ne : gradient φ x ≠ 0 := by
    rw [hgrad_x, neg_ne_zero]
    intro h0
    have hnorm0 : ‖(2 : ℝ) • (x - c)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hxnorm] at hnorm0
    linarith
  have hchart : V ∩ interior (closedBall c r₂ \ ball c r₁) = V ∩ {y | φ y < 0} := by
    rw [interior_annulus c hr₁ hr]
    ext y
    simp only [V, φ, mem_inter_iff, mem_ofPred, Set.mem_sdiff, mem_ball, mem_closedBall,
      dist_eq_norm]
    constructor
    · rintro ⟨hyrm, _, hy1⟩
      rw [not_le] at hy1
      exact ⟨hyrm, by nlinarith [norm_nonneg (y - c)]⟩
    · rintro ⟨hyrm, hyφ⟩
      refine ⟨hyrm, by simp only [rm] at hyrm; linarith, ?_⟩
      rw [not_le]; nlinarith [norm_nonneg (y - c)]
  rw [boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ.isSmoothBoundedDomain_interior
    hxfr hV hxV hφ hgrad_ne hchart, hgrad_x, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity), hxnorm, smul_neg, mul_inv_rev, smul_smul]
  congr 2
  field_simp

/-- Surface area of `closedBall c r` (`n ≥ 2`, `r > 0`) in `ℝⁿ`:
`(surfaceMeasure (closedBall c r)) univ = n * ENNReal.ofReal r ^ (n - 1) * volume (ball 0 1)`. -/
theorem surfaceMeasure_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    (surfaceMeasure (closedBall c r)) univ =
      (n : ℝ≥0∞) * ENNReal.ofReal r ^ (n - 1) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hΩ := isCompactSmoothDomain_closedBall c hr
  rw [← hΩ.surfaceMeasure_interior, ← perimeter_eq_surfaceMeasure hn hΩ,
    TauCeti.perimeter_closedBall hr, finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le]

/-- Strict positivity of the real-valued boundary area of a positive-radius ball in `ℝⁿ`
(`n ≥ 2`). -/
theorem surfaceMeasure_closedBall_toReal_pos (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    0 < ((surfaceMeasure (closedBall c r)) univ).toReal := by
  have hΩ := isCompactSmoothDomain_closedBall c hr
  have hlt : (surfaceMeasure (closedBall c r)) univ < ⊤ := by
    rw [← hΩ.surfaceMeasure_interior]
    exact surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain_interior
  refine ENNReal.toReal_pos ?_ hlt.ne
  rw [surfaceMeasure_closedBall hn c hr]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : ENNReal.ofReal r ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
  have hvol0 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
  exact mul_ne_zero (mul_ne_zero hn0 hr0) hvol0

private theorem frontier_ball_eq_sphere_of_pos (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    frontier (ball c r) = sphere c r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb : ball c r = univ := by ext x; simp [Subsingleton.elim x c, hr]
    have hs : sphere c r = ∅ := by ext x; simp [Subsingleton.elim x c, hr.ne]
    rw [hb, hs, frontier_univ]
  · have := nontrivial_euclideanSpace_of_pos hn
    exact frontier_ball c hr.ne'

/-- Additivity of the boundary surface measure across the outer and inner boundary spheres of the
spherical shell `closedBall c r₂ \ ball c r₁` (`0 < r₁ < r₂`). -/
theorem surfaceMeasure_annulus (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    surfaceMeasure (interior (closedBall c r₂ \ ball c r₁)) =
      surfaceMeasure (ball c r₂) + surfaceMeasure (ball c r₁) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hdisj : Disjoint (sphere c r₂) (sphere c r₁) :=
    Set.disjoint_left.mpr fun x hx2 hx1 ↦
      hr.ne' ((mem_sphere.mp hx2).symm.trans (mem_sphere.mp hx1))
  rw [(isCompactSmoothDomain_annulus c hr₁ hr).surfaceMeasure_interior,
    surfaceMeasure_def, surfaceMeasure_def, surfaceMeasure_def,
    frontier_annulus c hr₁ hr, frontier_ball_eq_sphere_of_pos c hr₂,
    frontier_ball_eq_sphere_of_pos c hr₁]
  exact Measure.restrict_union hdisj isClosed_sphere.measurableSet

end BoundaryNormals

end TauCeti.PDE

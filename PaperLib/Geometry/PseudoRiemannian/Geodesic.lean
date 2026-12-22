/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Topology.FiberBundle.Separation

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Change
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Geodesics, Geodesic Spray, and Completeness on Pseudo-Riemannian Manifolds

This file develops the intrinsic geodesic spray, initial-value existence/uniqueness, maximal
geodesic domains, and (lightlike) geodesic completeness for a smooth nondegenerate symmetric metric
`g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary signature, built directly on
upstream `CovariantDerivative.IsGeodesicOn g.leviCivitaConnection` without `[RiemannianBundle]`.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsPseudoGeodesicCurveOnFrom`,
  `IsPseudoGeodesicCurveFrom`:
  pseudo-Riemannian geodesics with initial data `(p, v)` on a parameter set or all of `ℝ`.
- `IsPseudoGeodesicCurveOnFrom.mono`, `IsPseudoGeodesicCurveOnFrom.comp_mul_left`,
  `isPseudoGeodesicCurveOnFrom_comp_add_const`:
  restriction, rescaling, and translation of initial-value geodesics.
- `IsMetricCompatible.hasDerivWithinAt_apply_curveVelocityWithin_eq_zero`,
  `IsPseudoGeodesicCurveOnFrom.apply_curveVelocityWithin_eq_initial`,
  `IsPseudoGeodesicCurveOnFrom.apply_curveVelocityWithin_eq_zero_of_isNull`,
  `IsPseudoGeodesicCurveFrom.apply_curveVelocity_eq_initial`:
  constancy of `g (γ t) (γ' t) (γ' t)` and preservation of causal character along geodesics.
- `geodesicSpray`, `geodesicSpray_apply`, `geodesicSpray_zero`,
  `tangentCoordChange_geodesicSpray`, `contMDiff_geodesicSpray`,
  `isMIntegralCurveOn_curveVelocityLiftWithin_iff`,
  `eq_curveVelocityLiftWithin_of_isMIntegralCurveOn`,
  `isGeodesicOn_proj_of_isMIntegralCurveOn`:
  the smooth geodesic spray on `TangentBundle I M` and equivalence with velocity lifts.
- `exists_pseudoGeodesicCurveOnFrom_Ioo`, `IsPseudoGeodesicCurveOnFrom.eqOn_of_inter`,
  `pseudoGeodesicInterval`, `maximalPseudoGeodesic`,
  `isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic`,
  `IsPseudoGeodesicComplete`, `IsLightlikeGeodesicComplete`,
  `isPseudoGeodesicComplete_iff_exists_curveFrom`,
  `isLightlikeGeodesicComplete_iff_exists_curveFrom`:
  local existence, uniqueness, maximal geodesic domains, and (lightlike) geodesic completeness.
- `constNondegenerateMetric`, `constNondegenerateMetric_isPseudoGeodesicCurveFrom_affine`,
  and `constNondegenerateMetric_isPseudoGeodesicComplete`: flat pseudo-Euclidean witnesses.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-! ### 1. Initial-value pseudo-Riemannian geodesics and reparametrization -/

/-- A pseudo-Riemannian geodesic of `g` on `s` starting at `p` with initial velocity `v` at `0`. -/
structure IsPseudoGeodesicCurveOnFrom (γ : ℝ → M) (s : Set ℝ) (p : M)
    (v : TangentSpace I p) : Prop where
  /-- `γ` is a geodesic of `g.leviCivitaConnection` on `s`. -/
  isGeodesicOn : g.leviCivitaConnection.IsGeodesicOn γ s
  /-- The initial parameter `0` belongs to `s`. -/
  zero_mem : (0 : ℝ) ∈ s
  /-- The curve passes through `p` with velocity `v` at `t = 0`. -/
  initial_eq : TotalSpace.mk' E (γ 0) (curveVelocityWithin I γ s 0) = TotalSpace.mk' E p v

/-- An all-time pseudo-Riemannian geodesic of `g` starting at `(p, v)` at `t = 0`. -/
def IsPseudoGeodesicCurveFrom (γ : ℝ → M) (p : M) (v : TangentSpace I p) : Prop :=
  g.IsPseudoGeodesicCurveOnFrom γ Set.univ p v

variable {g} {γ : ℝ → M} {s : Set ℝ} {p : M} {v : TangentSpace I p}

theorem isPseudoGeodesicCurveFrom_def :
    g.IsPseudoGeodesicCurveFrom γ p v ↔ g.IsPseudoGeodesicCurveOnFrom γ Set.univ p v := Iff.rfl

@[simp] theorem isPseudoGeodesicCurveOnFrom_univ :
    g.IsPseudoGeodesicCurveOnFrom γ Set.univ p v ↔ g.IsPseudoGeodesicCurveFrom γ p v := Iff.rfl

theorem IsPseudoGeodesicCurveOnFrom.base_eq (h : g.IsPseudoGeodesicCurveOnFrom γ s p v) :
    γ 0 = p :=
  congrArg TotalSpace.proj h.initial_eq

/-- Restricting an initial-value geodesic to a subset with unique derivatives containing `0`. -/
theorem IsPseudoGeodesicCurveOnFrom.mono (h : g.IsPseudoGeodesicCurveOnFrom γ s p v) {u : Set ℝ}
    (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) (h0 : (0 : ℝ) ∈ u) :
    g.IsPseudoGeodesicCurveOnFrom γ u p v where
  isGeodesicOn := h.isGeodesicOn.mono hu hus
  zero_mem := h0
  initial_eq := by
    rw [curveVelocityWithin_subset hus (hu 0 h0) (h.isGeodesicOn.mdifferentiableOn 0 (hus h0))]
    exact h.initial_eq

/-- Linearly rescaling the parameter multiplies the initial velocity by `a`. -/
theorem IsPseudoGeodesicCurveOnFrom.comp_mul_left (h : g.IsPseudoGeodesicCurveOnFrom γ s p v)
    (a : ℝ) {u : Set ℝ} (hu : UniqueDiffOn ℝ u) (hmaps : MapsTo (fun r : ℝ ↦ a * r) u s)
    (h0 : (0 : ℝ) ∈ u) :
    g.IsPseudoGeodesicCurveOnFrom (γ ∘ fun r : ℝ ↦ a * r) u p (a • v) where
  isGeodesicOn := by
    simpa using h.isGeodesicOn.comp_affine a 0 hu (fun t ht ↦ by simpa using hmaps ht)
  zero_mem := h0
  initial_eq := by
    rw [curveVelocityWithin_comp (hasDerivAt_const_mul a).hasDerivWithinAt hmaps
      (h.isGeodesicOn.mdifferentiableOn _ (hmaps h0)) (hu 0 h0),
      Function.comp_apply, mul_zero]
    exact congrArg (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.proj (a • z.snd)) h.initial_eq

/-- Shifting a pseudo-Riemannian geodesic on `(a, b)` by an interior parameter `τ ∈ (a, b)` yields
a geodesic on `(a - τ, b - τ)` starting at `(γ τ, γ'(τ))`. -/
theorem isPseudoGeodesicCurveOnFrom_comp_add_const
    {a b τ : ℝ} (hγ : g.leviCivitaConnection.IsGeodesicOn γ (Ioo a b)) (hτ : τ ∈ Ioo a b) :
    g.IsPseudoGeodesicCurveOnFrom (γ ∘ fun r : ℝ ↦ r + τ) (Ioo (a - τ) (b - τ))
      (γ τ) (curveVelocity I γ τ) := by
  have h0 : (0 : ℝ) ∈ Ioo (a - τ) (b - τ) := ⟨sub_neg.mpr hτ.1, sub_pos.mpr hτ.2⟩
  refine ⟨?_, h0, ?_⟩
  · simpa only [one_mul] using hγ.comp_affine 1 τ (uniqueDiffOn_Ioo _ _)
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · have hd : HasDerivAt (fun u : ℝ ↦ u + τ) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const τ
    have hγτ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (0 + τ) := by
      simpa only [zero_add] using
        (hγ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hτ)).mdifferentiableAt two_ne_zero
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0), curveVelocity_comp hd hγτ,
      one_smul, Function.comp_apply]
    exact congrArg (fun u : ℝ ↦ TotalSpace.mk' E (γ u) (curveVelocity I γ u)) (zero_add τ)

/-! ### 2. Constant causal character along a pseudo-Riemannian geodesic -/

/-- Along a geodesic of a metric-compatible covariant derivative, the squared metric speed
`t ↦ g (γ t) (γ' t) (γ' t)` has zero within-set derivative at every parameter in `s`. -/
theorem IsMetricCompatible.hasDerivWithinAt_apply_curveVelocityWithin_eq_zero
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov) (h : cov.IsGeodesicOn γ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt
      (fun r ↦ g (γ r) (curveVelocityWithin I γ s r) (curveVelocityWithin I γ s r)) 0 s t := by
  have hcoord : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn h.contMDiffOn ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hprod :=
    hcov.hasDerivWithinAt_apply_alongCurveWithin (h.mdifferentiableOn t ht) hcoord hcoord
  simpa only [← accelerationWithin_def, h.accelerationWithin_eq_zero t ht, map_zero, zero_apply,
    add_zero] using hprod

/-- On a preconnected parameter set `s`, a geodesic starting at `(p, v)` satisfies
`g (γ t) (γ' t) (γ' t) = g p v v` for every `t ∈ s`. -/
theorem IsPseudoGeodesicCurveOnFrom.apply_curveVelocityWithin_eq_initial
    (h : g.IsPseudoGeodesicCurveOnFrom γ s p v) (hconn : IsPreconnected s) {t : ℝ} (ht : t ∈ s) :
    g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = g p v v := by
  rw [h.isGeodesicOn.apply_curveVelocityWithin_self_eq
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible hconn ht h.zero_mem]
  cases h.initial_eq
  rfl

/-- **Preservation of lightlike (null) character.** A geodesic with null initial velocity
`g p v v = 0` remains null everywhere on any preconnected parameter set `s`. -/
theorem IsPseudoGeodesicCurveOnFrom.apply_curveVelocityWithin_eq_zero_of_isNull
    (h : g.IsPseudoGeodesicCurveOnFrom γ s p v) (hconn : IsPreconnected s)
    (hnull : g p v v = 0) {t : ℝ} (ht : t ∈ s) :
    g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 0 := by
  rw [h.apply_curveVelocityWithin_eq_initial hconn ht, hnull]

/-- An all-time geodesic starting at `(p, v)` has constant `g (γ t) (γ' t) (γ' t) = g p v v`. -/
theorem IsPseudoGeodesicCurveFrom.apply_curveVelocity_eq_initial
    (h : g.IsPseudoGeodesicCurveFrom γ p v) (t : ℝ) :
    g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = g p v v := by
  simpa only [curveVelocityWithin_univ] using
    h.apply_curveVelocityWithin_eq_initial isPreconnected_univ (mem_univ t)

/-! ### 3. Geodesic spray on the tangent bundle -/

variable (g) in
/-- The **geodesic spray** of a smooth nondegenerate metric `g`: the vector field on
`TangentBundle I M` whose value at `(x, v)` is `(v, -Γₓ(v, v))` in the chart trivialization at `x`,
where `Γ` is the Christoffel map of `g.leviCivitaConnection`. -/
def geodesicSpray (z : TangentBundle I M) : TangentSpace I.tangent z :=
  (z.snd, -christoffelMap (finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) z.proj).baseSet))
    z.proj z.snd z.snd)

theorem geodesicSpray_apply (z : TangentBundle I M) :
    g.geodesicSpray z =
      (z.snd, -christoffelMap (finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) z.proj).baseSet))
        z.proj z.snd z.snd) := rfl

/-- The geodesic spray vanishes along the zero section. -/
@[simp] theorem geodesicSpray_zero (x : M) :
    g.geodesicSpray (TotalSpace.mk' E x (0 : TangentSpace I x)) = 0 := by
  rw [geodesicSpray_apply]
  change (0, -christoffelMap (finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x).baseSet)) x 0 0) = (0, 0)
  rw [map_zero, neg_zero]
  rfl

/-- **Coordinate invariance of the geodesic spray.** Under the chart transition from `x` to `x₀`,
the geodesic spray transforms to the Christoffel-coordinate formula at `x₀`. -/
theorem tangentCoordChange_geodesicSpray {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : TangentSpace I x) :
    tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ 0)
        (TotalSpace.mk' E x u) (g.geodesicSpray (TotalSpace.mk' E x u)) =
      let v := tangentCoordChange I x x₀ x u
      (v, -christoffelMap (finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x v v) := by
  rw [geodesicSpray_apply]
  have hT := tangentCoordChange_tangent_apply (I := I) (M := M) hx₀ u
    (-christoffelMap (finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x u u)
  simp only [continuousLinearMapAt_trivializationAt_self] at hT
  change tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ 0)
      (TotalSpace.mk' E x u)
        (u, -christoffelMap (finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x).baseSet)) x u u) = _
  rw [hT, map_neg, ← sub_eq_add_neg]
  have h := christoffelMap_coordChange (finBasis ℝ E) hx₀ u u
    (g.leviCivitaConnection.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
    (g.leviCivitaConnection.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x).baseSet))
  dsimp only
  rw [h, neg_sub]

private theorem trivializationAt_geodesicSpray_coord
    (z₀ z : TangentBundle I M) (hz : z.proj ∈ (chartAt H z₀.proj).source) :
    let e := trivializationAt E (TangentSpace I) z₀.proj
    let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
    (eT (TotalSpace.mk' (E × E) z (g.geodesicSpray z))).2 =
      ((e z).2, -christoffelMap (finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) z.proj
        (e z).2 (e z).2) := by
  dsimp only
  have hbase : z.proj ∈ (extChartAt I z₀.proj).source := by
    rw [extChartAt_source I z₀.proj]; exact hz
  have hze : z.proj ∈ (trivializationAt E (TangentSpace I) z₀.proj).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hz
  have hzT : z ∈ (trivializationAt (E × E) (TangentSpace I.tangent) z₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact (TangentBundle.mem_chart_source_iff z z₀).2 hz
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hzT,
    ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hze,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hzT]
  exact g.tangentCoordChange_geodesicSpray hbase z.snd

/-- **Smoothness of the geodesic spray.** For any smooth nondegenerate metric `g` on a smooth
manifold `M`, `g.geodesicSpray` is a smooth (`C^∞`) vector field on `TangentBundle I M`. -/
theorem contMDiff_geodesicSpray :
    ContMDiff I.tangent I.tangent.tangent ∞
      (fun z : TangentBundle I M ↦ TotalSpace.mk' (E × E) z (g.geodesicSpray z)) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : ContMDiffVectorBundle ((∞ : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro z₀
  let e := trivializationAt E (TangentSpace I) z₀.proj
  let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
  let _ : ContMDiffCovariantDerivativeOn E ∞ (↑g.leviCivitaConnection) e.baseSet :=
    ⟨fun hσ ↦ g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl e.open_baseSet hσ⟩
  have hz₀ : z₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  rw [eT.contMDiffAt_section_iff hz₀]
  have hz₀e : z₀ ∈ e.source := by
    simpa only [e, TangentBundle.trivializationAt_source, mem_preimage] using
      mem_chart_source H z₀.proj
  have hv : ContMDiffOn I.tangent 𝓘(ℝ, E) ∞ (fun z ↦ (e z).2) e.source :=
    fun z hz ↦ (e.contMDiffOn z hz).snd
  have hproj : ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M ↦ z.proj) e.source :=
    Bundle.contMDiffOn_proj (E := fun x : M ↦ TangentSpace I x)
  have hmaps : MapsTo (fun z : TangentBundle I M ↦ z.proj) e.source e.baseSet := fun z hz ↦ by
    simpa only [e, TangentBundle.trivializationAt_source, mem_preimage,
      TangentBundle.trivializationAt_baseSet] using hz
  have hΓ : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞
      (christoffelMap (finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet))) e.baseSet :=
    contMDiffOn_christoffelMap (finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet))
  have hcoord : ContMDiffOn I.tangent 𝓘(ℝ, E × E) ∞
      (fun z : TangentBundle I M ↦
        ((e z).2, -christoffelMap (finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) z.proj
          (e z).2 (e z).2)) e.source :=
    (contMDiffOn_prod_module_iff _).2 ⟨hv, (((hΓ.comp hproj hmaps).clm_apply hv).clm_apply hv).neg⟩
  refine ((hcoord z₀ hz₀e).contMDiffAt (e.open_source.mem_nhds hz₀e)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hz₀e] with z hz
  have hzbase : z.proj ∈ (chartAt H z₀.proj).source := by
    simpa only [e, TangentBundle.trivializationAt_source, mem_preimage] using hz
  exact g.trivializationAt_geodesicSpray_coord z₀ z hzbase

/-- `g.geodesicSpray` is `C¹` on `TangentBundle I M` (the regularity consumed by integral-curve
existence and uniqueness). -/
theorem contMDiff_one_geodesicSpray :
    ContMDiff I.tangent I.tangent.tangent 1
      (fun z : TangentBundle I M ↦ TotalSpace.mk' (E × E) z (g.geodesicSpray z)) :=
  g.contMDiff_geodesicSpray.of_le (by simp)

/-! ### 4. Equivalence between geodesics and integral curves of the geodesic spray -/

private theorem hasMFDerivWithinAt_curveVelocityLiftWithin_iff
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) {t : ℝ} (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I.tangent (curveVelocityLiftWithin I γ s) s t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (g.geodesicSpray (curveVelocityLiftWithin I γ s t))) ↔
      accelerationWithin g.leviCivitaConnection γ s t = 0 := by
  have hxbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableOn (by norm_num)
  rw [geodesicSpray_apply, curveVelocityLiftWithin_snd, curveVelocityLiftWithin_proj,
    accelerationWithin_eq_zero_iff g.leviCivitaConnection γ hγd ht,
    derivWithin_extChartAt_comp_curve (hγd t ht).continuousWithinAt]
  have hsec :
      (fun r ↦ (trivializationAt E (TangentSpace I) (γ t)
          (curveVelocityLiftWithin I γ s r)).2) =ᶠ[𝓝[s] t]
        derivWithin (extChartAt I (γ t) ∘ γ) s := by
    filter_upwards [(hγd t ht).continuousWithinAt.preimage_mem_nhdsWithin
        ((trivializationAt E (TangentSpace I) (γ t)).open_baseSet.mem_nhds hxbase),
      sectionCoord_curveVelocityWithin_eventuallyEq γ hγd ht hxbase] with r hr hr'
    rw [← hr', curveVelocityLiftWithin_apply, sectionCoord_apply]
    exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hr _).symm
  have hcont := ContMDiffOn.continuousOn_curveVelocityLiftWithin (hγ.of_le one_le_two)
    hs.uniqueMDiffOn t ht
  refine (hasMFDerivWithinAt_totalSpace_curve_iff
    (F := E) (V := fun x : M ↦ TangentSpace I x)).trans ?_
  simp only [curveVelocityLiftWithin_proj]
  refine (and_iff_right hcont).trans <|
    (and_iff_right (hasDerivWithinAt_extChartAt_comp_curve
      (hasMFDerivWithinAt_curveVelocityWithin (hγd t ht)))).trans <|
    (hsec.hasDerivWithinAt_iff_of_mem ht).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h.derivWithin (hs t ht), neg_add_cancel]
  · rw [← eq_neg_of_add_eq_zero_left h]
    exact hasDerivWithinAt_derivWithin_extChartAt_comp_curve (hγ t ht) hs ht

/-- **Geodesics are the base curves of the spray.** The velocity lift of a `C²` curve is an
integral curve of `g.geodesicSpray` on `s` iff the curve is a geodesic of `g.leviCivitaConnection`
on `s`. -/
theorem isMIntegralCurveOn_curveVelocityLiftWithin_iff
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    IsMIntegralCurveOn (curveVelocityLiftWithin I γ s) g.geodesicSpray s ↔
      g.leviCivitaConnection.IsGeodesicOn γ s :=
  ⟨fun h ↦ ⟨hs, hγ, fun r hr ↦
      (g.hasMFDerivWithinAt_curveVelocityLiftWithin_iff hs hγ hr).1 (h r hr)⟩,
   fun h r hr ↦ (g.hasMFDerivWithinAt_curveVelocityLiftWithin_iff hs hγ hr).2
      (h.accelerationWithin_eq_zero r hr)⟩

/-- Every integral curve of `g.geodesicSpray` on a set with unique derivatives equals the velocity
lift of its base projection. -/
theorem eq_curveVelocityLiftWithin_of_isMIntegralCurveOn {z : ℝ → TangentBundle I M} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (h : IsMIntegralCurveOn z g.geodesicSpray s) (ht : t ∈ s) :
    z t = curveVelocityLiftWithin I (fun r ↦ (z r).proj) s t := by
  have hproj : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun r ↦ (z r).proj) s t :=
    (Bundle.mdifferentiableAt_proj (fun x : M ↦ TangentSpace I x)).comp_mdifferentiableWithinAt t
      (h t ht).mdifferentiableWithinAt
  have hd := (hasMFDerivWithinAt_totalSpace_curve_iff
    (F := E) (V := fun x : M ↦ TangentSpace I x) (IB := I) (z := z) (a := (z t).snd)
    (b := -christoffelMap (finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) (z t).proj).baseSet)) (z t).proj
      (z t).snd (z t).snd)).1 (h t ht)
  have hvel : curveVelocityWithin I (fun r ↦ (z r).proj) s t = (z t).snd :=
    (derivWithin_extChartAt_comp_curve (I := I) hproj.continuousWithinAt).symm.trans
      (hd.2.1.derivWithin hs)
  rw [curveVelocityLiftWithin_apply, hvel]

/-- **The base curve of an integral curve of `g.geodesicSpray` is a geodesic of
`g.leviCivitaConnection`.** -/
theorem isGeodesicOn_proj_of_isMIntegralCurveOn [I.Boundaryless]
    {z : ℝ → TangentBundle I M} (hs : UniqueDiffOn ℝ s)
    (hz : IsMIntegralCurveOn z g.geodesicSpray s) :
    g.leviCivitaConnection.IsGeodesicOn (fun t ↦ (z t).proj) s := by
  have hz2 := contMDiffOn_two_of_isMIntegralCurveOn hz
    (fun _ _ ↦ g.contMDiff_one_geodesicSpray.contMDiffAt)
  have hbase : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun t ↦ (z t).proj) s :=
    (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x)
      (IB := I) (n := (2 : ℕ∞ω))).comp_contMDiffOn hz2
  exact (g.isMIntegralCurveOn_curveVelocityLiftWithin_iff hs hbase).1
    (hz.congr fun t ht ↦ (g.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn (hs t ht) hz ht).symm)

/-! ### 5. Local existence, uniqueness, maximal geodesic, and completeness -/

/-- **Local existence of pseudo-Riemannian geodesics.** On a boundaryless smooth manifold, every
initial point `p` and tangent vector `v ∈ T_p M` admit a geodesic of `g` on an open interval
`(a, b)` containing `0`. -/
theorem exists_pseudoGeodesicCurveOnFrom_Ioo [I.Boundaryless] (g : ContMDiffNondegenerateMetric
    (I := I) (M := M)) (p : M) (v : TangentSpace I p) :
    ∃ a b : ℝ, a < b ∧ (0 : ℝ) ∈ Ioo a b ∧
      ∃ γ : ℝ → M, g.IsPseudoGeodesicCurveOnFrom γ (Ioo a b) p v := by
  obtain ⟨z, hz0, hz⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (I := I.tangent)
      (x₀ := TotalSpace.mk' E p v) (t₀ := (0 : ℝ)) g.contMDiff_one_geodesicSpray.contMDiffAt
  obtain ⟨s, hs, hzs⟩ := isMIntegralCurveAt_iff.mp hz
  obtain ⟨u, hu, huopen, hu0⟩ := mem_nhds_iff.mp hs
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp huopen 0 hu0
  rw [Real.ball_eq_Ioo] at hεball
  have hsub : Ioo (-ε) ε ⊆ s :=
    (show Ioo (-ε) ε ⊆ u by simpa only [zero_sub, zero_add] using hεball).trans hu
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hzu : IsMIntegralCurveOn z g.geodesicSpray (Ioo (-ε) ε) := hzs.mono hsub
  have hgeo := g.isGeodesicOn_proj_of_isMIntegralCurveOn (uniqueDiffOn_Ioo _ _) hzu
  have hlift := g.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
    ((uniqueDiffOn_Ioo (-ε) ε) 0 h0) hzu h0
  have hinit : TotalSpace.mk' E (z 0).proj
      (curveVelocityWithin I (fun r ↦ (z r).proj) (Ioo (-ε) ε) 0) = TotalSpace.mk' E p v := by
    simpa only [curveVelocityLiftWithin_apply] using hlift.symm.trans hz0
  exact ⟨-ε, ε, by linarith, h0, fun r ↦ (z r).proj, ⟨hgeo, h0, hinit⟩⟩

/-- **Uniqueness of pseudo-Riemannian geodesics.** Two geodesics of `g` with the same initial data
`(p, v)` on open intervals containing `0` agree on the overlap. -/
theorem IsPseudoGeodesicCurveOnFrom.eqOn_of_inter [I.Boundaryless] [T2Space M]
    {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : g.IsPseudoGeodesicCurveOnFrom γ₁ (Ioo a₁ b₁) p v)
    (h₂ : g.IsPseudoGeodesicCurveOnFrom γ₂ (Ioo a₂ b₂) p v) :
    EqOn γ₁ γ₂ (Ioo (max a₁ a₂) (min b₁ b₂)) := by
  let u := Ioo (max a₁ a₂) (min b₁ b₂)
  have h0 : (0 : ℝ) ∈ u := ⟨max_lt h₁.zero_mem.1 h₂.zero_mem.1,
    lt_min h₁.zero_mem.2 h₂.zero_mem.2⟩
  have hu₁ : u ⊆ Ioo a₁ b₁ := fun _ ht ↦ ⟨(le_max_left _ _).trans_lt ht.1, (lt_min_iff.mp ht.2).1⟩
  have hu₂ : u ⊆ Ioo a₂ b₂ := fun _ ht ↦ ⟨(le_max_right _ _).trans_lt ht.1, (lt_min_iff.mp ht.2).2⟩
  have h₁u := h₁.mono (uniqueDiffOn_Ioo _ _) hu₁ h0
  have h₂u := h₂.mono (uniqueDiffOn_Ioo _ _) hu₂ h0
  have hl₁ : IsMIntegralCurveOn (curveVelocityLiftWithin I γ₁ u) g.geodesicSpray u :=
    (g.isMIntegralCurveOn_curveVelocityLiftWithin_iff (uniqueDiffOn_Ioo _ _)
      h₁u.isGeodesicOn.contMDiffOn).2 h₁u.isGeodesicOn
  have hl₂ : IsMIntegralCurveOn (curveVelocityLiftWithin I γ₂ u) g.geodesicSpray u :=
    (g.isMIntegralCurveOn_curveVelocityLiftWithin_iff (uniqueDiffOn_Ioo _ _)
      h₂u.isGeodesicOn.contMDiffOn).2 h₂u.isGeodesicOn
  have heq : EqOn (curveVelocityLiftWithin I γ₁ u) (curveVelocityLiftWithin I γ₂ u) u :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff h0 (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      g.contMDiff_one_geodesicSpray hl₁ hl₂
      (by simpa only [curveVelocityLiftWithin_apply] using h₁u.initial_eq.trans h₂u.initial_eq.symm)
  intro t ht
  simpa only [curveVelocityLiftWithin_proj] using congrArg TotalSpace.proj (heq ht)

variable (g) in
/-- The **maximal geodesic interval** of `g` for initial data `(p, v)`: the union of all open
intervals around `0` carrying a pseudo-Riemannian geodesic starting at `(p, v)`. -/
def pseudoGeodesicInterval (p : M) (v : TangentSpace I p) : Set ℝ :=
  {t : ℝ | ∃ γ : ℝ → M, ∃ a b : ℝ, g.IsPseudoGeodesicCurveOnFrom γ (Ioo a b) p v ∧ t ∈ Ioo a b}

theorem mem_pseudoGeodesicInterval_iff {t : ℝ} :
    t ∈ g.pseudoGeodesicInterval p v ↔
      ∃ γ : ℝ → M, ∃ a b : ℝ, g.IsPseudoGeodesicCurveOnFrom γ (Ioo a b) p v ∧ t ∈ Ioo a b :=
  Iff.rfl

theorem IsPseudoGeodesicCurveOnFrom.subset_pseudoGeodesicInterval {a b : ℝ}
    (hγ : g.IsPseudoGeodesicCurveOnFrom γ (Ioo a b) p v) :
    Ioo a b ⊆ g.pseudoGeodesicInterval p v :=
  fun _ ht ↦ ⟨γ, a, b, hγ, ht⟩

/-- The maximal geodesic interval is open. -/
theorem isOpen_pseudoGeodesicInterval (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (p : M) (v : TangentSpace I p) : IsOpen (g.pseudoGeodesicInterval p v) := by
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨γ, a, b, hγ, ht⟩
  exact ⟨Ioo a b, hγ.subset_pseudoGeodesicInterval, isOpen_Ioo, ht⟩

/-- The maximal geodesic interval is an interval (`OrdConnected`). -/
theorem ordConnected_pseudoGeodesicInterval (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (p : M) (v : TangentSpace I p) : (g.pseudoGeodesicInterval p v).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rcases le_or_gt 0 z with h | h
  · obtain ⟨γ, a, b, hγ, hy'⟩ := hy
    exact hγ.subset_pseudoGeodesicInterval ⟨hγ.zero_mem.1.trans_le h, hz.2.trans_lt hy'.2⟩
  · obtain ⟨γ, a, b, hγ, hx'⟩ := hx
    exact hγ.subset_pseudoGeodesicInterval ⟨hx'.1.trans_le hz.1, h.trans hγ.zero_mem.2⟩

/-- On a boundaryless manifold, `0` lies in every maximal geodesic interval. -/
@[simp] theorem zero_mem_pseudoGeodesicInterval [I.Boundaryless] :
    (0 : ℝ) ∈ g.pseudoGeodesicInterval p v := by
  obtain ⟨a, b, _, h0, γ, hγ⟩ := g.exists_pseudoGeodesicCurveOnFrom_Ioo p v
  exact ⟨γ, a, b, hγ, h0⟩

/-- If `γ` is a geodesic on `(a, b)` and `τ, t ∈ (a, b)`, then `t - τ` lies in the maximal
geodesic interval from `(γ τ, γ'(τ))`. -/
theorem sub_mem_pseudoGeodesicInterval {a b τ t : ℝ}
    (hγ : g.leviCivitaConnection.IsGeodesicOn γ (Ioo a b)) (hτ : τ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    t - τ ∈ g.pseudoGeodesicInterval (γ τ) (curveVelocity I γ τ) :=
  (isPseudoGeodesicCurveOnFrom_comp_add_const hγ hτ).subset_pseudoGeodesicInterval
    ⟨sub_lt_sub_right ht.1 τ, sub_lt_sub_right ht.2 τ⟩

/-- On a boundaryless manifold, the maximal integral-curve interval of `g.geodesicSpray` coincides
with `g.pseudoGeodesicInterval`. -/
theorem maximalIntegralCurveInterval_geodesicSpray [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (p : M) (v : TangentSpace I p) :
    maximalIntegralCurveInterval g.geodesicSpray (TotalSpace.mk' E p v) =
      g.pseudoGeodesicInterval p v := by
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨z, a, b, hz, hz0, h0, ht, -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    have hgeo := g.isGeodesicOn_proj_of_isMIntegralCurveOn (uniqueDiffOn_Ioo a b) hz
    have hlift := g.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
      ((uniqueDiffOn_Ioo a b) 0 h0) hz h0
    have hinit : TotalSpace.mk' E (z 0).proj
        (curveVelocityWithin I (fun r ↦ (z r).proj) (Ioo a b) 0) = TotalSpace.mk' E p v := by
      simpa only [curveVelocityLiftWithin_apply] using hlift.symm.trans hz0
    exact ⟨fun r ↦ (z r).proj, a, b, ⟨hgeo, h0, hinit⟩, ht⟩
  · intro t ht
    obtain ⟨γ, a, b, hγ, ht⟩ := ht
    have hlift : IsMIntegralCurveOn (curveVelocityLiftWithin I γ (Ioo a b)) g.geodesicSpray
        (Ioo a b) :=
      (g.isMIntegralCurveOn_curveVelocityLiftWithin_iff (uniqueDiffOn_Ioo a b)
        hγ.isGeodesicOn.contMDiffOn).2 hγ.isGeodesicOn
    have hinit : curveVelocityLiftWithin I γ (Ioo a b) 0 = TotalSpace.mk' E p v := by
      simpa only [curveVelocityLiftWithin_apply] using hγ.initial_eq
    exact hlift.subset_maximalIntegralCurveInterval hγ.zero_mem hinit ht

variable (g) in
/-- The **maximal pseudo-Riemannian geodesic** of `g` through `p` with initial velocity `v`,
defined as the base projection of the maximal integral curve of `g.geodesicSpray` (taking the
value `p` outside `g.pseudoGeodesicInterval p v`). -/
def maximalPseudoGeodesic (p : M) (v : TangentSpace I p) (t : ℝ) : M :=
  (maximalIntegralCurve g.geodesicSpray (TotalSpace.mk' E p v) t).proj

theorem maximalPseudoGeodesic_def (p : M) (v : TangentSpace I p) (t : ℝ) :
    g.maximalPseudoGeodesic p v t =
      (maximalIntegralCurve g.geodesicSpray (TotalSpace.mk' E p v) t).proj := rfl

@[simp] theorem maximalPseudoGeodesic_zero (p : M) (v : TangentSpace I p) :
    g.maximalPseudoGeodesic p v 0 = p := by
  rw [maximalPseudoGeodesic, maximalIntegralCurve_zero]

/-- On a boundaryless Hausdorff manifold, `g.maximalPseudoGeodesic p v` is a pseudo-Riemannian
geodesic with initial data `(p, v)` on the whole maximal interval `g.pseudoGeodesicInterval p v`. -/
theorem isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic [I.Boundaryless] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (p : M) (v : TangentSpace I p) :
    g.IsPseudoGeodesicCurveOnFrom (g.maximalPseudoGeodesic p v) (g.pseudoGeodesicInterval p v)
      p v := by
  have hdom := g.maximalIntegralCurveInterval_geodesicSpray p v
  have hz : IsMIntegralCurveOn
      (maximalIntegralCurve g.geodesicSpray (TotalSpace.mk' E p v)) g.geodesicSpray
      (g.pseudoGeodesicInterval p v) := by
    rw [← hdom]
    exact isMIntegralCurveOn_maximalIntegralCurve g.contMDiff_one_geodesicSpray
  have hgeo : g.leviCivitaConnection.IsGeodesicOn (g.maximalPseudoGeodesic p v)
      (g.pseudoGeodesicInterval p v) :=
    g.isGeodesicOn_proj_of_isMIntegralCurveOn
      (g.isOpen_pseudoGeodesicInterval p v).uniqueDiffOn hz
  have h0 : (0 : ℝ) ∈ g.pseudoGeodesicInterval p v := g.zero_mem_pseudoGeodesicInterval
  have hlift := g.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
    ((g.isOpen_pseudoGeodesicInterval p v).uniqueDiffOn 0 h0) hz h0
  refine ⟨hgeo, h0, ?_⟩
  unfold maximalPseudoGeodesic
  simpa only [curveVelocityLiftWithin_apply] using hlift.symm.trans maximalIntegralCurve_zero

/-- The maximal geodesic interval equals `Set.univ` iff there exists an all-time geodesic with
initial data `(p, v)`. -/
theorem pseudoGeodesicInterval_eq_univ_iff [I.Boundaryless] [T2Space M] :
    g.pseudoGeodesicInterval p v = Set.univ ↔ ∃ γ : ℝ → M, g.IsPseudoGeodesicCurveFrom γ p v := by
  constructor
  · intro h
    refine ⟨g.maximalPseudoGeodesic p v, ?_⟩
    rw [← isPseudoGeodesicCurveOnFrom_univ, ← h]
    exact g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic p v
  · rintro ⟨γ, hγ⟩
    apply eq_univ_of_forall
    intro t
    have hc : (0 : ℝ) < |t| + 1 := by positivity
    exact ⟨γ, -(|t| + 1), |t| + 1,
      hγ.mono (uniqueDiffOn_Ioo _ _) (subset_univ _) ⟨neg_lt_zero.2 hc, hc⟩,
      abs_lt.1 (lt_add_one |t|)⟩

variable (g) in
/-- A smooth pseudo-Riemannian metric `g` is **geodesically complete** if every maximal geodesic
interval is all of `ℝ`. -/
def IsPseudoGeodesicComplete : Prop :=
  ∀ (p : M) (v : TangentSpace I p), g.pseudoGeodesicInterval p v = Set.univ

variable (g) in
/-- A smooth pseudo-Riemannian metric `g` is **lightlike (null) geodesically complete** if every
maximal geodesic with null initial velocity `g p v v = 0` is defined on all of `ℝ`. -/
def IsLightlikeGeodesicComplete : Prop :=
  ∀ (p : M) (v : TangentSpace I p), g p v v = 0 → g.pseudoGeodesicInterval p v = Set.univ

theorem isPseudoGeodesicComplete_def :
    g.IsPseudoGeodesicComplete ↔
      ∀ (p : M) (v : TangentSpace I p), g.pseudoGeodesicInterval p v = Set.univ := Iff.rfl

theorem isLightlikeGeodesicComplete_def :
    g.IsLightlikeGeodesicComplete ↔
      ∀ (p : M) (v : TangentSpace I p), g p v v = 0 → g.pseudoGeodesicInterval p v = Set.univ :=
  Iff.rfl

theorem IsPseudoGeodesicComplete.isLightlikeGeodesicComplete (h : g.IsPseudoGeodesicComplete) :
    g.IsLightlikeGeodesicComplete :=
  fun p v _ ↦ h p v

/-- Geodesic completeness is equivalent to global existence of an all-time geodesic for every
initial condition `(p, v)`. -/
theorem isPseudoGeodesicComplete_iff_exists_curveFrom [I.Boundaryless] [T2Space M] :
    g.IsPseudoGeodesicComplete ↔
      ∀ (p : M) (v : TangentSpace I p), ∃ γ : ℝ → M, g.IsPseudoGeodesicCurveFrom γ p v :=
  forall₂_congr fun _ _ ↦ pseudoGeodesicInterval_eq_univ_iff

/-- Lightlike geodesic completeness is equivalent to global existence of an all-time geodesic for
every null initial condition `(p, v)`. -/
theorem isLightlikeGeodesicComplete_iff_exists_curveFrom [I.Boundaryless] [T2Space M] :
    g.IsLightlikeGeodesicComplete ↔
      ∀ (p : M) (v : TangentSpace I p), g p v v = 0 →
        ∃ γ : ℝ → M, g.IsPseudoGeodesicCurveFrom γ p v :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ pseudoGeodesicInterval_eq_univ_iff

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 6. Flat pseudo-Euclidean non-vacuity and completeness witnesses -/

namespace TauCeti.Manifold

section FlatWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A constant nondegenerate symmetric continuous bilinear form `B` on a finite-dimensional real
inner-product space `E`, packaged as a smooth nondegenerate metric on the model manifold `E`. -/
def constNondegenerateMetric (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) where
  toContMDiffSection :=
    ⟨fun _ ↦ B, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := E) (V := TangentSpace 𝓘(ℝ, E))
        (F₂ := E →L[ℝ] ℝ) (W := fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
        (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := B u
      change ((trivializationAt (E →L[ℝ] ℝ)
          (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := hsymm
  nondegenerate _ := hnd

omit [FiniteDimensional ℝ E] in
@[simp] theorem constNondegenerateMetric_apply (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) (x u v : E) :
    constNondegenerateMetric B hsymm hnd x u v = B u v := rfl

/-- The Levi-Civita connection of a constant nondegenerate metric on `E` agrees with the flat
Fréchet derivative connection on every differentiable vector field. -/
theorem leviCivitaConnection_constNondegenerateMetric_apply (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    {Y : Π x : E, TangentSpace 𝓘(ℝ, E) x} {x : E} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (constNondegenerateMetric B hsymm hnd).leviCivitaConnection Y x v =
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E Y x v := by
  let g := constNondegenerateMetric B hsymm hnd
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E
  have hlc0 : g.IsLeviCivitaConnection cov0 := by
    refine ⟨?_, ?_⟩
    · rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
      intro y Y₁ Z₁ hY₁ hZ₁ w
      have hfY : DifferentiableAt ℝ Y₁ y := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₁
      have hfZ : DifferentiableAt ℝ Z₁ y := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ₁
      have hd := (B.isBoundedBilinearMap.hasFDerivAt (p := (Y₁ y, Z₁ y))).comp y
        (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
      have hY' := leviCivitaConnection_eq_fderiv_model_space (x := y) hfY w
      have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := y) hfZ w
      have hfun : (fun z ↦ g z (Y₁ z) (Z₁ z)) =
          (fun q : E × E ↦ B q.1 q.2) ∘ fun z ↦ (Y₁ z, Z₁ z) := rfl
      rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        IsBoundedBilinearMap.deriv_apply]
      change B (Y₁ y) (fderiv ℝ Z₁ y w) + B (fderiv ℝ Y₁ y w) (Z₁ y) =
        B (cov0 Y₁ y w) (Z₁ y) + B (Y₁ y) (cov0 Z₁ y w)
      change cov0 Y₁ y w = fderiv ℝ Y₁ y w at hY'
      change cov0 Z₁ y w = fderiv ℝ Z₁ y w at hZ'
      rw [hY', hZ', add_comm]
    · exact CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E)
  exact g.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc0 hY v

/-- In flat pseudo-Euclidean space `(E, B)`, every straight line `t ↦ p + t • v` is an all-time
pseudo-Riemannian geodesic starting at `(p, v)`. -/
theorem constNondegenerateMetric_isPseudoGeodesicCurveFrom_affine (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) (p v : E) :
    (constNondegenerateMetric B hsymm hnd).IsPseudoGeodesicCurveFrom
      (fun t : ℝ ↦ p + t • v) p v := by
  let g := constNondegenerateMetric B hsymm hnd
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ p + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have hderiv : deriv (fun t : ℝ ↦ p + t • v) = fun _ : ℝ ↦ v :=
    funext fun t ↦ (hline t).deriv
  have hΓ (x : E) : christoffelMap (finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x = 0 := by
    ext w u
    let W : Π y : E, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ w
    have hconst : MDiffAt (T% W) x :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
    have hsym := covariantDerivative_symm_apply_symm (I := 𝓘(ℝ, E)) (finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) w u
    have hsym_eq (y : E) (z : E) :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y z = z := by
      have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
        simp [TangentBundle.trivializationAt_baseSet]
      rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply (R := ℝ) hy,
        TangentBundle.symmL_model_space]
      rfl
    have hsym' : christoffelMap (finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x w u =
        g.leviCivitaConnection W x u := by
      have h1 := hsym.symm
      simp only [hsym_eq] at h1
      exact h1
    rw [hsym', leviCivitaConnection_constNondegenerateMetric_apply B hsymm hnd hconst u,
      leviCivitaConnection_const_model_space]
    rfl
  refine ⟨?_, mem_univ 0, ?_⟩
  · rw [CovariantDerivative.isGeodesicOn_iff_chart uniqueDiffOn_univ]
    refine ⟨?_, fun r _ ↦ ?_⟩
    · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      fun_prop
    · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp, derivWithin_univ,
        hderiv, deriv_const', hΓ, zero_apply, add_zero]
  · apply TotalSpace.ext
    · simp
    · refine heq_of_eq ?_
      rw [curveVelocityWithin_univ, curveVelocity_apply, mfderiv_eq_fderiv]
      exact (hline 0).deriv

/-- Every flat pseudo-Euclidean space `(E, B)` is geodesically complete (and in particular
lightlike geodesically complete). -/
theorem constNondegenerateMetric_isPseudoGeodesicComplete (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) :
    (constNondegenerateMetric B hsymm hnd).IsPseudoGeodesicComplete :=
  ContMDiffNondegenerateMetric.isPseudoGeodesicComplete_iff_exists_curveFrom.2 fun p v ↦
    let v' : E := v
    ⟨fun t ↦ p + t • v',
      constNondegenerateMetric_isPseudoGeodesicCurveFrom_affine B hsymm hnd p v'⟩

end FlatWitness

end TauCeti.Manifold

end

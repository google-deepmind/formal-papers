/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Geodesic Parallel Transport Algebra, Minimizing Logarithms, and Riemannian PL Inequalities

Reusable foundations for first-order Riemannian optimization on canonical smooth Riemannian
manifolds:

1. **Parallel transport algebra along geodesics**: interval splitting
   `TauCeti.Manifold.geodesicParallelTransport_trans`, affine reparametrization
   `TauCeti.Manifold.geodesicParallelTransport_comp_affine`, congruence on curves
   `TauCeti.Manifold.geodesicParallelTransport_congr`, and radial geodesic subsegment
   identities `TauCeti.Manifold.riemannianExp_add_mul_smul`.
2. **Minimizing-geodesic logarithms**: the relation `Optimization.IsMinimizingLog` and canonical
   minimizing preimage `Optimization.riemannianMinLog` on complete Riemannian manifolds.
3. **Riemannian Polyak–Łojasiewicz inequality**: `Optimization.HasRiemannianPL` with full
   `@[simp]`/projection API.

## Main declarations

* `TauCeti.Manifold.geodesicParallelTransport_congr`,
  `TauCeti.Manifold.geodesicParallelTransport_trans`,
  `TauCeti.Manifold.geodesicParallelTransport_comp_affine`,
  `TauCeti.Manifold.riemannianExp_add_mul_smul`,
  `TauCeti.Manifold.norm_curveVelocity_riemannianExp_smul`.
* `Optimization.IsMinimizingLog`, `Optimization.isMinimizingLog_def`,
  `Optimization.isMinimizingLog_iff`, `Optimization.riemannianMinLog`,
  `Optimization.riemannianMinLog_def`, `Optimization.riemannianMinLog_self`,
  `Optimization.riemannianExp_riemannianMinLog`, `Optimization.norm_riemannianMinLog`,
  `Optimization.isMinimizingLog_riemannianMinLog`.
* `Optimization.HasRiemannianPL`, `Optimization.hasRiemannianPL_def`,
  `Optimization.hasRiemannianPL_iff`, `Optimization.HasRiemannianPL.m_pos`,
  `Optimization.HasRiemannianPL.le_norm_sq`,
  `Optimization.HasRiemannianPL.le_of_mgradient_eq_zero`.

## References

* Lateef O. Jolaoso, Professer V. Ndlovu, Maggie Aphane, *A Riemannian Inertial Adaptive
  Gradient Method with Momentum Restart*, arXiv:2609.32997 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Metric Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Parallel transport splitting, reparametrization, and radial geodesic subsegments -/

namespace TauCeti.Manifold

section ParallelTransportAlgebra

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma differentiableWithinAt_sectionCoord_of_contMDiffOn
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {t : ℝ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s)
    (ht : t ∈ s) :
    DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t :=
  differentiableWithinAt_sectionCoord γ V ((hV t ht).mdifferentiableWithinAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

omit [I.Boundaryless] [T2Space M] in
private lemma alongCurveWithin_tangentSpaceCast_eq_zero_local
    {γ₁ γ₂ : ℝ → M} {V₁ : ∀ t, TangentSpace I (γ₁ t)} {s : Set ℝ} {t : ℝ}
    (heq : EqOn γ₁ γ₂ s) (ht : t ∈ s)
    (hzero : alongCurveWithin (leviCivitaConnection I M) γ₁ V₁ s t = 0) :
    alongCurveWithin (leviCivitaConnection I M) γ₂
        (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s t = 0 := by
  have hpt : γ₁ t = γ₂ t := heq ht
  have hev_sec : EqOn (sectionCoord ℝ (F := E) γ₁ V₁ (γ₂ t))
      (sectionCoord ℝ (F := E) γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) (γ₂ t))
      s := fun u hu ↦ by
    have htot : TotalSpace.mk' E (γ₁ u) (V₁ u) =
        TotalSpace.mk' E (γ₂ u) (tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) :=
      TotalSpace.ext (heq hu) (TauCeti.heq_tangentSpaceCast (heq hu) (V₁ u)).symm
    rw [sectionCoord_apply, sectionCoord_apply]
    exact congrArg (fun z : TangentBundle I M ↦
      (trivializationAt E (TangentSpace I) (γ₂ t)).continuousLinearMapAt ℝ z.proj z.snd) htot
  have hinchart : alongCurveInChartWithin (leviCivitaConnection I M) γ₁ V₁ s (γ₂ t) t =
      alongCurveInChartWithin (leviCivitaConnection I M) γ₂
        (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s (γ₂ t) t := by
    have hchart : EqOn (extChartAt I (γ₂ t) ∘ γ₁) (extChartAt I (γ₂ t) ∘ γ₂) s :=
      fun u hu ↦ congrArg (extChartAt I (γ₂ t)) (heq hu)
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      derivWithin_congr hev_sec (hev_sec ht), hev_sec ht,
      derivWithin_congr hchart (hchart ht), hpt]
  rw [alongCurveWithin_apply, ← hinchart]
  rw [alongCurveWithin_apply] at hzero
  have h1 : alongCurveInChartWithin (leviCivitaConnection I M) γ₁ V₁ s (γ₁ t) t =
      alongCurveInChartWithin (leviCivitaConnection I M) γ₁ V₁ s (γ₂ t) t := by rw [hpt]
  rw [h1] at hzero
  have hsymm : ∀ (q : M), q = γ₂ t → ∀ x : E,
      HEq ((trivializationAt E (TangentSpace I) q).symmL ℝ q x)
        ((trivializationAt E (TangentSpace I) (γ₂ t)).symmL ℝ (γ₂ t) x) := by
    intro q hq x; subst hq; rfl
  exact eq_of_heq ((hsymm (γ₁ t) hpt _).symm.trans (heq_of_eq hzero))

/-- **Congruence of geodesic parallel transport** along curves that agree on `[a, b]`. -/
theorem geodesicParallelTransport_congr
    {γ₁ γ₂ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ₁ : IsGeodesicCurveOn I γ₁ (Icc a b)) (hγ₂ : IsGeodesicCurveOn I γ₂ (Icc a b))
    (heq : EqOn γ₁ γ₂ (Icc a b)) (v : TangentSpace I (γ₁ a)) :
    tangentSpaceCast I (γ₁ b) (γ₂ b) (geodesicParallelTransport hγ₁ hab v) =
      geodesicParallelTransport hγ₂ hab (tangentSpaceCast I (γ₁ a) (γ₂ a) v) := by
  let W : ∀ t, TangentSpace I (γ₂ t) :=
    fun t ↦ tangentSpaceCast I (γ₁ t) (γ₂ t) (geodesicParallelSection hγ₁ hab v t)
  have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ₂ t) (W t)) (Icc a b) :=
    (contMDiffOn_geodesicParallelSection hγ₁ hab v).congr fun t ht ↦
      TotalSpace.ext (heq ht).symm (TauCeti.heq_tangentSpaceCast (I := I) (heq ht) _)
  have hW_par : ∀ t ∈ Icc a b,
      alongCurveWithin (leviCivitaConnection I M) γ₂ W (Icc a b) t = 0 := fun t ht ↦
    alongCurveWithin_tangentSpaceCast_eq_zero_local heq ht
      (alongCurveWithin_geodesicParallelSection hγ₁ hab v ht)
  have hW_a : W a = tangentSpaceCast I (γ₁ a) (γ₂ a) v := by
    simp only [W, geodesicParallelSection_apply_left]
  have hW_b := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ₂ hab
    (fun t ht ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn hW_smooth ht)
    hW_par hW_a ⟨hab, le_rfl⟩
  simpa only [W, geodesicParallelTransport_apply] using hW_b

/-- **Interval-splitting law for geodesic parallel transport.** Parallel transport along `γ` over
`[a, b]` factors through any intermediate point `c ∈ (a, b)`. -/
theorem geodesicParallelTransport_trans
    {γ : ℝ → M} {a c b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hac : a < c) (hcb : c < b)
    (v : TangentSpace I (γ a)) :
    geodesicParallelTransport hγ (hac.le.trans hcb.le) v =
      geodesicParallelTransport
        (hγ.mono (uniqueDiffOn_Icc hcb) (Icc_subset_Icc_left hac.le)) hcb.le
        (geodesicParallelTransport
          (hγ.mono (uniqueDiffOn_Icc hac) (Icc_subset_Icc_right hcb.le)) hac.le v) := by
  have hab : a ≤ b := hac.le.trans hcb.le
  let hγ₁ : IsGeodesicCurveOn I γ (Icc a c) :=
    hγ.mono (uniqueDiffOn_Icc hac) (Icc_subset_Icc_right hcb.le)
  let hγ₂ : IsGeodesicCurveOn I γ (Icc c b) :=
    hγ.mono (uniqueDiffOn_Icc hcb) (Icc_subset_Icc_left hac.le)
  let W : ∀ t, TangentSpace I (γ t) := geodesicParallelSection hγ hab v
  have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b) :=
    contMDiffOn_geodesicParallelSection hγ hab v
  have hγ_chart : ∀ s ∈ Icc a b, DifferentiableWithinAt ℝ (extChartAt I (γ s) ∘ γ) (Icc a b) s :=
    fun s hs ↦ ((mdifferentiableAt_extChartAt
      (mem_chart_source H (γ s))).comp_mdifferentiableWithinAt s
        (hγ.mdifferentiableOn s hs)).differentiableWithinAt
  have hWc : W c = geodesicParallelTransport hγ₁ hac.le v := by
    have hpar₁ : ∀ t ∈ Icc a c,
        alongCurveWithin (leviCivitaConnection I M) γ W (Icc a c) t = 0 := by
      intro t ht
      have htb : t ∈ Icc a b := Icc_subset_Icc_right hcb.le ht
      rw [alongCurveWithin_subset _ γ W (Icc_subset_Icc_right hcb.le)
        (uniqueDiffOn_Icc hac t ht)
        (differentiableWithinAt_sectionCoord_of_contMDiffOn hW_smooth htb) (hγ_chart t htb)]
      exact alongCurveWithin_geodesicParallelSection hγ hab v htb
    have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ₁ hac.le
      (fun t ht ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn
        (hW_smooth.mono (Icc_subset_Icc_right hcb.le)) ht)
      hpar₁ (geodesicParallelSection_apply_left hγ hab v) ⟨hac.le, le_rfl⟩
    simpa only [geodesicParallelTransport_apply] using heq
  have hWb : W b = geodesicParallelTransport hγ₂ hcb.le (W c) := by
    have hpar₂ : ∀ t ∈ Icc c b,
        alongCurveWithin (leviCivitaConnection I M) γ W (Icc c b) t = 0 := by
      intro t ht
      have htb : t ∈ Icc a b := Icc_subset_Icc_left hac.le ht
      rw [alongCurveWithin_subset _ γ W (Icc_subset_Icc_left hac.le)
        (uniqueDiffOn_Icc hcb t ht)
        (differentiableWithinAt_sectionCoord_of_contMDiffOn hW_smooth htb) (hγ_chart t htb)]
      exact alongCurveWithin_geodesicParallelSection hγ hab v htb
    have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ₂ hcb.le
      (fun t ht ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn
        (hW_smooth.mono (Icc_subset_Icc_left hac.le)) ht)
      hpar₂ rfl ⟨hcb.le, le_rfl⟩
    simpa only [geodesicParallelTransport_apply] using heq
  rw [geodesicParallelTransport_apply, ← hWc]
  exact hWb

/-- **Affine reparametrization of geodesic parallel transport.** Parallel transport along
`γ ∘ (fun u ↦ a * u + b)` on `[0, 1]` (`0 < a`) agrees with parallel transport along `γ` on
`[b, b + a]`. -/
theorem geodesicParallelTransport_comp_affine
    {γ : ℝ → M} {a b : ℝ} (ha : 0 < a)
    (hγ : IsGeodesicCurveOn I γ (Icc b (b + a))) (v : TangentSpace I (γ b)) :
    geodesicParallelTransport
      (hγ.comp_affine a b (uniqueDiffOn_Icc zero_lt_one)
        (fun u hu ↦ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩))
      zero_le_one (tangentSpaceCast I (γ b) ((γ ∘ fun u : ℝ ↦ a * u + b) 0) v) =
      tangentSpaceCast I (γ (b + a)) ((γ ∘ fun u : ℝ ↦ a * u + b) 1)
        (geodesicParallelTransport hγ (by linarith) v) := by
  let φ : ℝ → ℝ := fun u ↦ a * u + b
  have hmaps : MapsTo φ (Icc 0 1) (Icc b (b + a)) :=
    fun u hu ↦ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  let hγ' := hγ.comp_affine a b (uniqueDiffOn_Icc zero_lt_one) hmaps
  have hba : b ≤ b + a := by linarith
  let W₀ : ∀ t, TangentSpace I (γ t) := geodesicParallelSection hγ hba v
  let W : ∀ u, TangentSpace I ((γ ∘ φ) u) := fun u ↦ W₀ (φ u)
  have hφ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun u ↦ TotalSpace.mk' E ((γ ∘ φ) u) (W u)) (Icc 0 1) :=
    (contMDiffOn_geodesicParallelSection hγ hba v).comp hφ_smooth.contMDiffOn hmaps
  have hW_par : ∀ u ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection I M) (γ ∘ φ) W (Icc 0 1) u = 0 := by
    intro u hu
    have hφd : HasDerivWithinAt φ a (Icc 0 1) u :=
      ((hasDerivAt_const_mul a).add_const b).hasDerivWithinAt
    have hγd : DifferentiableWithinAt ℝ (extChartAt I (γ (φ u)) ∘ γ) (Icc b (b + a)) (φ u) :=
      ((mdifferentiableAt_extChartAt
        (mem_chart_source H (γ (φ u)))).comp_mdifferentiableWithinAt (φ u)
          (hγ.mdifferentiableOn (φ u) (hmaps hu))).differentiableWithinAt
    have hW₀d := differentiableWithinAt_sectionCoord_of_contMDiffOn
      (contMDiffOn_geodesicParallelSection hγ hba v) (hmaps hu)
    rw [alongCurveWithin_comp (leviCivitaConnection I M) γ W₀ φ hφd.differentiableWithinAt
      hmaps hγd hW₀d,
      alongCurveWithin_geodesicParallelSection hγ hba v (hmaps hu), smul_zero]
  have h0_eq : φ 0 = b := by simp [φ]
  have h1_eq : φ 1 = b + a := by simp [φ, add_comm]
  have hW0 : W 0 = tangentSpaceCast I (γ b) ((γ ∘ φ) 0) v := by
    have heq₀ : HEq (W 0) v := by
      dsimp only [W, W₀]
      have : HEq (geodesicParallelSection hγ hba v (φ 0))
          (geodesicParallelSection hγ hba v b) := by
        rw [h0_eq]
      exact this.trans (heq_of_eq (geodesicParallelSection_apply_left hγ hba v))
    exact eq_of_heq (heq₀.trans (TauCeti.heq_tangentSpaceCast (congrArg γ h0_eq.symm) v).symm)
  have hW1 := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ' zero_le_one
    (fun u hu ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn hW_smooth hu)
    hW_par hW0 ⟨zero_le_one, le_rfl⟩
  rw [geodesicParallelTransport_apply, ← hW1]
  have heq₁ : HEq (W 1) (geodesicParallelTransport hγ hba v) := by
    dsimp only [W, W₀]
    rw [geodesicParallelTransport_apply]
    exact heq_of_eq (by rw [h1_eq])
  exact eq_of_heq (heq₁.trans (TauCeti.heq_tangentSpaceCast (congrArg γ h1_eq.symm) _).symm)

end ParallelTransportAlgebra

section Complete

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Along the radial geodesic `γ t = exp_x (t • v)` on a complete Riemannian manifold, the
speed at every time `b` equals `‖v‖`. -/
@[simp] theorem norm_curveVelocity_riemannianExp_smul (x : M) (v : TangentSpace I x) (b : ℝ) :
    ‖curveVelocity I (fun t : ℝ ↦ riemannianExp I M x (t • v)) b‖ = ‖v‖ := by
  have hfun : (fun t : ℝ ↦ riemannianExp I M x (t • v)) = maximalGeodesic I M x v :=
    funext fun t ↦ riemannianExp_smul x v t
  have hceq : ∀ γ₁ γ₂ : ℝ → M, γ₁ = γ₂ →
      ‖curveVelocity I γ₁ b‖ = ‖curveVelocity I γ₂ b‖ := by
    rintro _ _ rfl; rfl
  have hdom : expDomain I M x = univ := expDomain_eq_univ_of_completeSpace x
  have hJ : geodesicInterval I M x v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hdom, preimage_univ]
  have hbJ : b ∈ geodesicInterval I M x v := hJ ▸ mem_univ b
  have hv : curveVelocity I (maximalGeodesic I M x v) b =
      curveVelocityWithin I (maximalGeodesic I M x v) (geodesicInterval I M x v) b := by
    rw [hJ, curveVelocityWithin_univ]
  rw [hceq _ _ hfun, hv]
  exact norm_curveVelocityWithin_maximalGeodesic hbJ

/-- On a complete Riemannian manifold, restarting the radial geodesic `t ↦ exp_x (t • v)` at
parameter `b` with scale `a` yields `t ↦ exp_{γ b} (t • (a • γ'(b)))`. -/
theorem riemannianExp_add_mul_smul (x : M) (v : TangentSpace I x) (b a u : ℝ) :
    riemannianExp I M x ((b + a * u) • v) =
      riemannianExp I M (riemannianExp I M x (b • v))
        (u • (a • curveVelocity I (fun t : ℝ ↦ riemannianExp I M x (t • v)) b)) := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • v)
  have hfun : maximalGeodesic I M x v = γ := funext fun t ↦ (riemannianExp_smul x v t).symm
  have hdom : expDomain I M x = univ := expDomain_eq_univ_of_completeSpace x
  have hJ : geodesicInterval I M x v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hdom, preimage_univ]
  have hbJ : b ∈ geodesicInterval I M x v := hJ ▸ mem_univ b
  have hbaJ : b + a * u ∈ geodesicInterval I M x v := hJ ▸ mem_univ _
  have hceq : ∀ γ₁ γ₂ : ℝ → M, γ₁ = γ₂ →
      maximalGeodesic I M (γ₁ b) (curveVelocity I γ₁ b) (a * u) =
        maximalGeodesic I M (γ₂ b) (curveVelocity I γ₂ b) (a * u) := by
    rintro _ _ rfl; rfl
  have hlhs : riemannianExp I M x ((b + a * u) • v) =
      maximalGeodesic I M (maximalGeodesic I M x v b)
        (curveVelocity I (maximalGeodesic I M x v) b) (a * u) := by
    rw [riemannianExp_smul, maximalGeodesic_add hbJ hbaJ]
    have hv : curveVelocityWithin I (maximalGeodesic I M x v) (geodesicInterval I M x v) b =
        curveVelocity I (maximalGeodesic I M x v) b := by
      rw [hJ, curveVelocityWithin_univ]
    rw [hv]
  have hrhs : riemannianExp I M (riemannianExp I M x (b • v))
        (u • (a • curveVelocity I γ b)) =
      maximalGeodesic I M (γ b) (curveVelocity I γ b) (a * u) := by
    rw [smul_smul, mul_comm u a]
    exact riemannianExp_smul (γ b) (curveVelocity I γ b) (a * u)
  rw [hlhs, hrhs]
  exact hceq _ _ hfun

end Complete

end TauCeti.Manifold

/-! ### 2. Minimizing-geodesic logarithms and Riemannian Polyak–Łojasiewicz inequality -/

namespace Optimization

open TauCeti.Manifold

section MinimizingLog

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A tangent vector `v ∈ T_x M` is a **minimizing logarithm** of `y` at `x` if `exp_x v = y`
and `‖v‖ = dist x y`. -/
def IsMinimizingLog (x y : M) (v : TangentSpace I x) : Prop :=
  riemannianExp I M x v = y ∧ ‖v‖ = dist x y

/-- Definitional unfolding of `Optimization.IsMinimizingLog`. -/
theorem isMinimizingLog_def (x y : M) (v : TangentSpace I x) :
    IsMinimizingLog I M x y v = (riemannianExp I M x v = y ∧ ‖v‖ = dist x y) := rfl

/-- Characterization of `Optimization.IsMinimizingLog`. -/
@[simp, grind =]
theorem isMinimizingLog_iff {x y : M} {v : TangentSpace I x} :
    IsMinimizingLog I M x y v ↔ riemannianExp I M x v = y ∧ ‖v‖ = dist x y := Iff.rfl

variable {I M}

/-- Exponential-image identity for a minimizing logarithm. -/
theorem IsMinimizingLog.riemannianExp_eq {x y : M} {v : TangentSpace I x}
    (h : IsMinimizingLog I M x y v) : riemannianExp I M x v = y := h.1

/-- Norm-distance identity for a minimizing logarithm. -/
theorem IsMinimizingLog.norm_eq_dist {x y : M} {v : TangentSpace I x}
    (h : IsMinimizingLog I M x y v) : ‖v‖ = dist x y := h.2

/-- The zero vector is a minimizing logarithm from `x` to `y` iff `x = y`. -/
theorem isMinimizingLog_zero_iff [I.Boundaryless] {x y : M} :
    IsMinimizingLog I M x y 0 ↔ x = y := by
  simp [IsMinimizingLog, riemannianExp_zero, eq_comm]

section Complete

variable (I M) [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]

/-- Canonical minimizing-geodesic logarithm `log_x y ∈ T_x M` on a complete Riemannian manifold,
satisfying `exp_x (log_x y) = y` and `‖log_x y‖ = dist x y` (hence `log_x x = 0`). -/
def riemannianMinLog (x y : M) : TangentSpace I x :=
  (exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace x) y).choose

/-- Definitional unfolding of `Optimization.riemannianMinLog`. -/
theorem riemannianMinLog_def (x y : M) :
    riemannianMinLog I M x y =
      (exists_riemannianExp_eq_and_norm_eq_dist
        (expDomain_eq_univ_of_completeSpace x) y).choose := rfl

variable {I M}

/-- `riemannianExp` inverts `riemannianMinLog` on a complete Riemannian manifold. -/
@[simp]
theorem riemannianExp_riemannianMinLog (x y : M) :
    riemannianExp I M x (riemannianMinLog I M x y) = y :=
  (exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_eq_univ_of_completeSpace x) y).choose_spec.1

/-- The norm of `riemannianMinLog I M x y` equals `dist x y`. -/
@[simp]
theorem norm_riemannianMinLog (x y : M) :
    ‖riemannianMinLog I M x y‖ = dist x y :=
  (exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_eq_univ_of_completeSpace x) y).choose_spec.2

/-- At the base point, `riemannianMinLog` vanishes. -/
@[simp, grind =]
theorem riemannianMinLog_self (x : M) : riemannianMinLog I M x x = 0 := by
  rw [← norm_eq_zero, norm_riemannianMinLog, dist_self]

/-- `riemannianMinLog` satisfies `IsMinimizingLog`. -/
theorem isMinimizingLog_riemannianMinLog (x y : M) :
    IsMinimizingLog I M x y (riemannianMinLog I M x y) :=
  ⟨riemannianExp_riemannianMinLog x y, norm_riemannianMinLog x y⟩

/-- `riemannianMinLog I M x y = 0` iff `x = y`. -/
@[simp]
theorem riemannianMinLog_eq_zero_iff (x y : M) :
    riemannianMinLog I M x y = 0 ↔ x = y := by
  rw [← isMinimizingLog_zero_iff (I := I) (x := x) (y := y)]
  refine ⟨fun h ↦ h ▸ isMinimizingLog_riemannianMinLog x y, fun h ↦ ?_⟩
  have hxy : x = y := (isMinimizingLog_zero_iff (I := I)).mp h
  subst hxy
  exact riemannianMinLog_self x

end Complete

end MinimizingLog

section PolyakLojasiewicz

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]

/-- The **Riemannian Polyak–Łojasiewicz (PL) inequality** with constant `m > 0` relative to
reference value `fStar`: `2 * m * (f x - fStar) ≤ ‖grad f x‖ ^ 2` for every `x : M`. -/
def HasRiemannianPL (f : M → ℝ) (fStar m : ℝ) : Prop :=
  0 < m ∧ ∀ x : M, 2 * m * (f x - fStar) ≤ ‖mgradient I f x‖ ^ 2

/-- Definitional unfolding of `Optimization.HasRiemannianPL`. -/
theorem hasRiemannianPL_def (f : M → ℝ) (fStar m : ℝ) :
    HasRiemannianPL I f fStar m =
      (0 < m ∧ ∀ x : M, 2 * m * (f x - fStar) ≤ ‖mgradient I f x‖ ^ 2) := rfl

/-- Characterization of `Optimization.HasRiemannianPL`. -/
@[simp, grind =]
theorem hasRiemannianPL_iff {f : M → ℝ} {fStar m : ℝ} :
    HasRiemannianPL I f fStar m ↔
      0 < m ∧ ∀ x : M, 2 * m * (f x - fStar) ≤ ‖mgradient I f x‖ ^ 2 := Iff.rfl

variable {I}

/-- Strict positivity of the Polyak–Łojasiewicz parameter `m`. -/
theorem HasRiemannianPL.m_pos {f : M → ℝ} {fStar m : ℝ}
    (h : HasRiemannianPL I f fStar m) : 0 < m := h.1

/-- Pointwise gradient-norm lower bound from `HasRiemannianPL`. -/
theorem HasRiemannianPL.le_norm_sq {f : M → ℝ} {fStar m : ℝ}
    (h : HasRiemannianPL I f fStar m) (x : M) :
    2 * m * (f x - fStar) ≤ ‖mgradient I f x‖ ^ 2 := h.2 x

/-- Every critical point under `HasRiemannianPL` satisfies `f x ≤ fStar`. -/
theorem HasRiemannianPL.le_of_mgradient_eq_zero {f : M → ℝ} {fStar m : ℝ}
    (h : HasRiemannianPL I f fStar m) {x : M} (hx : mgradient I f x = 0) :
    f x ≤ fStar := by
  have hpl := h.le_norm_sq x
  rw [hx, norm_zero, sq, mul_zero] at hpl
  nlinarith [h.m_pos]

end PolyakLojasiewicz

end Optimization

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Geometry.Riemannian.SphereSobolev.Space
public import Mathlib.Geometry.Manifold.Riemannian.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldSobolevSpace
import PaperLib.Geometry.Riemannian.SphereSobolev.Compactness
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.MeasureTheory.Function.LocallyAEConst
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Manifold Sobolev Inner-Model Reduction, Poincaré Inequality, and Chart-Pullback Estimates

This module develops global `W^{1,p}` foundations on compact connected boundaryless Riemannian
manifolds `(M, g)` modeled on an arbitrary finite-dimensional real normed space `E` with
`[I.Boundaryless]`, built on `TauCeti.Manifold.HasWeakMGradientLp`:

1. **Euclidean inner-model isometry reduction**: every compact connected boundaryless `C¹`
   Riemannian manifold modeled on a finite-dimensional real normed space `E` admits a `C¹`
   (and `C^k` when `M` is `C^k`) Riemannian isometry onto a manifold modeled on the Euclidean
   inner product space `EuclideanSpace ℝ (Fin (finrank ℝ E))`, preserving Riemannian volume,
   Riemannian distance, and `HasWeakMGradientLp` via `pushTangent`.
2. **Zero-gradient constancy and connected Poincaré inequality (`1 < p`)**: functions in
   `W^{1,p}(M)` with vanishing weak gradient (or zero `p`-Dirichlet energy) are almost everywhere
   constant on connected manifolds, and every `(u, g)` satisfying `HasWeakMGradientLp I p u g`
   obeys `∫ |u - ⨍ u|^p dV ≤ C * ∫ ‖g‖^p dV`.
3. **General-model `W^{1,p}` algebra, chart-pullback gradient bounds, and local-to-global
   Lipschitz estimates**: transport identities for `pushTangent`, linearity and a.e. invariance of
   `HasWeakMGradientLp` for arbitrary normed models, path-integral chart Lipschitz estimates,
   uniform local chart-pullback `W^{1,p}` gradient bounds, and local-to-global Lipschitz lifting
   for `riemannianEDist`.

## Main declarations

* `RiemannianManifold.exists_euclideanModel_isometry`: isometric re-anchoring of a compact
  connected boundaryless Riemannian manifold onto `EuclideanSpace ℝ (Fin (finrank ℝ E))`.
* `RiemannianManifold.pushTangent`, `RiemannianManifold.inner_pushTangent`,
  `RiemannianManifold.norm_pushTangent`, `RiemannianManifold.pushTangent_mgradient`,
  `RiemannianManifold.hasWeakMGradientLp_pushTangent`,
  `RiemannianManifold.pushTangent_symm_pushTangent`,
  `RiemannianManifold.integral_norm_pushTangent_rpow`,
  `RiemannianManifold.hasWeakMGradientLp_pullTangent`: tangent-vector-field pushforward along a
  `C¹` Riemannian isometry and transport of `HasWeakMGradientLp`.
* `RiemannianManifold.exists_ae_eq_const_of_hasWeakMGradientLp_zero`,
  `RiemannianManifold.exists_ae_eq_const_of_hasWeakMGradientLp_integral_eq_zero`,
  `RiemannianManifold.exists_poincare_const_hasWeakMGradientLp`: zero-gradient constancy and
  the connected Poincaré inequality on compact boundaryless Riemannian manifolds (`1 < p`).
* `RiemannianManifold.hasWeakMGradientLp_sub_general`,
  `RiemannianManifold.hasWeakMGradientLp_congr_ae_general`,
  `RiemannianManifold.norm_clm_extChartAt_sub_le`,
  `RiemannianManifold.exists_map_restrict_chartInv_le`,
  `RiemannianManifold.exists_chartPullback_grad_le`,
  `RiemannianManifold.lipschitz_of_local_riemannianEDist_bound`: general-model `W^{1,p}`
  algebra, chart-pullback estimates, and local-to-global Lipschitz lifting.

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Real

namespace RiemannianManifold

/-! ### 1. Euclidean inner-model isometry reduction -/

section InnerModelReduction

private structure InnerModelWrap (M : Type*) where
  val : M

private lemma riemannianEDist_le_of_isometry
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {A B : Type*} [TopologicalSpace A] [ChartedSpace H₁ A]
    [RiemannianBundle (fun z : A ↦ TangentSpace I₁ z)]
    [TopologicalSpace B] [ChartedSpace H₂ B]
    [RiemannianBundle (fun z : B ↦ TangentSpace I₂ z)]
    (f : A → B) (hf : ContMDiff I₁ I₂ 1 f)
    (hiso : ∀ (z : A) (v : TangentSpace I₁ z), ‖mfderiv I₁ I₂ f z v‖ = ‖v‖) (a b : A) :
    riemannianEDist I₂ (f a) (f b) ≤ riemannianEDist I₁ a b := by
  have huniq : UniqueMDiffOn 𝓘(ℝ) (Icc (0 : ℝ) 1) := fun t ht ↦
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht)
  refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  refine (riemannianEDist_le_pathELength (hf.comp_contMDiffOn hγ)
    (by simp [h0]) (by simp [h1]) zero_le_one).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hv := DFunLike.congr_fun (mfderiv_comp_mfderivWithin t
    ((hf (γ t)).mdifferentiableAt one_ne_zero)
    (hγ.mdifferentiableOn one_ne_zero t ht) (huniq t ht)) 1
  simp [← ofReal_norm, hv, hiso]

/-- **Euclidean inner-model isometry reduction**: every compact connected boundaryless `C¹`
Riemannian manifold `(M, I)` modeled on a finite-dimensional real normed space `E` admits a `C¹`
Riemannian isometry `Φ : M ≃ₜ N` onto a manifold modeled on
`EuclideanSpace ℝ (Fin (finrank ℝ E))`, preserving Riemannian volume, Riemannian extended distance,
higher regularity `IsManifold I k M`, and the Hausdorff property. -/
theorem exists_euclideanModel_isometry.{u₁, u₂, u₃}
    {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u₃} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
    ∃ (N : Type u₃) (_ : TopologicalSpace N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace F N) (_ : IsManifold 𝓘(ℝ, F) 1 N)
      (_ : MeasurableSpace N) (_ : BorelSpace N)
      (_ : RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x))
      (_ : IsContinuousRiemannianBundle F (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x))
      (Φ : M ≃ₜ N),
      ContMDiff I 𝓘(ℝ, F) 1 Φ ∧ ContMDiff 𝓘(ℝ, F) I 1 Φ.symm ∧
      (∀ (x : M) (v w : TangentSpace I x),
        inner ℝ (mfderiv I 𝓘(ℝ, F) Φ x v) (mfderiv I 𝓘(ℝ, F) Φ x w) = inner ℝ v w) ∧
      (∀ (y : N) (v w : TangentSpace 𝓘(ℝ, F) y),
        inner ℝ (mfderiv 𝓘(ℝ, F) I Φ.symm y v) (mfderiv 𝓘(ℝ, F) I Φ.symm y w) = inner ℝ v w) ∧
      MeasurePreserving Φ (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume 𝓘(ℝ, F) N) ∧
      MeasurePreserving Φ.symm (TauCeti.riemannianVolume 𝓘(ℝ, F) N)
        (TauCeti.riemannianVolume I M) ∧
      (∀ x y : M, riemannianEDist 𝓘(ℝ, F) (Φ x) (Φ y) = riemannianEDist I x y) ∧
      (∀ {k : ℕ∞ω}, IsManifold I k M →
        IsManifold 𝓘(ℝ, F) k N ∧ ContMDiff I 𝓘(ℝ, F) k Φ ∧ ContMDiff 𝓘(ℝ, F) I k Φ.symm) ∧
      (T2Space M → T2Space N) := by
  intro F
  let L : E ≃L[ℝ] F := ((Module.finBasis ℝ E).equivFun.trans
    (EuclideanSpace.equiv (Fin (finrank ℝ E)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let eH : H ≃ₜ F :=
    { toFun := fun h ↦ L (I h), invFun := fun v ↦ I.symm (L.symm v)
      left_inv := fun h ↦ by simp
      right_inv := fun v ↦ by simp [I.right_inv (I.range_eq_univ ▸ mem_univ _)]
      continuous_toFun := L.continuous.comp I.continuous
      continuous_invFun := I.continuous_symm.comp L.symm.continuous }
  let _ : TopologicalSpace (InnerModelWrap M) := TopologicalSpace.induced InnerModelWrap.val ‹_›
  let eM : InnerModelWrap M ≃ₜ M :=
    { toFun := InnerModelWrap.val, invFun := InnerModelWrap.mk
      left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  let _ : MeasurableSpace (InnerModelWrap M) := borel (InnerModelWrap M)
  have _ : BorelSpace (InnerModelWrap M) := ⟨rfl⟩
  have _ : CompactSpace (InnerModelWrap M) := eM.symm.compactSpace
  have _ : ConnectedSpace (InnerModelWrap M) := eM.symm.surjective.connectedSpace eM.symm.continuous
  let toFChart (c : OpenPartialHomeomorph M H) : OpenPartialHomeomorph (InnerModelWrap M) F :=
    (eM.transOpenPartialHomeomorph c).trans eH.toOpenPartialHomeomorph
  let _ : ChartedSpace F (InnerModelWrap M) :=
    { atlas := toFChart '' atlas H M, chartAt := fun x ↦ toFChart (chartAt H x.val)
      mem_chart_source := fun x ↦
        ⟨show x.val ∈ (chartAt H x.val).source from mem_chart_source H x.val, mem_univ _⟩
      chart_mem_atlas := fun x ↦ ⟨chartAt H x.val, chart_mem_atlas H x.val, rfl⟩ }
  have hmanif_of : ∀ {k : ℕ∞ω}, IsManifold I k M → IsManifold 𝓘(ℝ, F) k (InnerModelWrap M) := by
    intro k hkM
    have _ : HasGroupoid (InnerModelWrap M) (contDiffGroupoid k 𝓘(ℝ, F)) := by
      refine ⟨fun {c₁' c₂'} hc₁' hc₂' ↦ ?_⟩
      rcases hc₁' with ⟨c₁, hc₁, rfl⟩; rcases hc₂' with ⟨c₂, hc₂, rfl⟩
      have hfun : ∀ {a b : OpenPartialHomeomorph M H}, a ∈ atlas H M → b ∈ atlas H M →
          ContDiffOn ℝ k ((toFChart a).symm ≫ₕ toFChart b)
            ((toFChart a).symm ≫ₕ toFChart b).source := fun {a b} ha hb ↦ by
        have hcomp := (HasGroupoid.compatible (G := contDiffGroupoid k I) ha hb).1
        have hsrc : ((toFChart a).symm ≫ₕ toFChart b).source =
            L.symm ⁻¹' (I.symm ⁻¹' (a.symm ≫ₕ b).source ∩ range I) := by
          ext v; simp [toFChart, eH, eM, Homeomorph.transOpenPartialHomeomorph, I.range_eq_univ]
        refine (L.contDiff.contDiffOn.comp (hcomp.comp L.symm.contDiff.contDiffOn
          (fun v hv ↦ by rw [hsrc] at hv; exact hv)) (mapsTo_univ _ _)).congr (fun _ _ ↦ rfl)
      have hmem : ∀ {a b : OpenPartialHomeomorph M H}, a ∈ atlas H M → b ∈ atlas H M →
          (toFChart a).symm ≫ₕ toFChart b ∈ contDiffGroupoid k 𝓘(ℝ, F) := fun {a b} ha hb ↦ by
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
        exact ⟨by simpa using hfun ha hb, by
          simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
            OpenPartialHomeomorph.symm_symm] using hfun hb ha⟩
      exact ⟨(hmem hc₁ hc₂).1, (hmem hc₂ hc₁).1⟩
    exact {}
  have _ : IsManifold 𝓘(ℝ, F) 1 (InnerModelWrap M) := hmanif_of inferInstance
  have hofWrap_k : ∀ {k : ℕ∞ω}, ContMDiff 𝓘(ℝ, F) I k (eM : InnerModelWrap M → M) := fun {k} x ↦ by
    rw [contMDiffAt_iff]; refine ⟨eM.continuous.continuousAt, ?_⟩
    have heq : (extChartAt I (eM x) ∘ eM ∘ (extChartAt 𝓘(ℝ, F) x).symm)
        =ᶠ[𝓝 (extChartAt 𝓘(ℝ, F) x x)] (L.symm : F → E) := by
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with v hv
      have hvt : I.symm (L.symm v) ∈ (chartAt H x.val).target := by
        rw [extChartAt_target] at hv
        have hv1 : v ∈ (toFChart (chartAt H x.val)).target := hv.1
        simpa [toFChart, eH, eM] using hv1
      change I (chartAt H x.val ((chartAt H x.val).symm (I.symm (L.symm v)))) = L.symm v
      rw [(chartAt H x.val).right_inv hvt, I.right_inv (I.range_eq_univ ▸ mem_univ _)]
    exact L.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) (by simpa using heq.self_of_nhds)
  have htoWrap_k : ∀ {k : ℕ∞ω}, ContMDiff I 𝓘(ℝ, F) k (eM.symm : M → InnerModelWrap M) :=
      fun {k} x ↦ by
    rw [contMDiffAt_iff]; refine ⟨eM.symm.continuous.continuousAt, ?_⟩
    have heq : (extChartAt 𝓘(ℝ, F) (eM.symm x) ∘ eM.symm ∘ (extChartAt I x).symm)
        =ᶠ[𝓝 (extChartAt I x x)] (L : E → F) := by
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with v hv
      have hvt : I.symm v ∈ (chartAt H x).target := (by simpa [extChartAt] using hv : _ ∧ _).2
      change L (I (chartAt H x ((chartAt H x).symm (I.symm v)))) = L v
      rw [(chartAt H x).right_inv hvt, I.right_inv (I.range_eq_univ ▸ mem_univ _)]
    exact L.contDiff.contDiffWithinAt.congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) (by simpa using heq.self_of_nhds)
  have hofWrap_c1 : ContMDiff 𝓘(ℝ, F) I ((0 : ℕ∞ω) + 1) (eM : InnerModelWrap M → M) := by
    simpa using (hofWrap_k (k := 1))
  have htoWrap_c1 : ContMDiff I 𝓘(ℝ, F) 1 (eM.symm : M → InnerModelWrap M) := htoWrap_k (k := 1)
  have hofWrap_inj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) I (eM : InnerModelWrap M → M) x) := by
    intro x
    have hcomp := mfderiv_comp x ((htoWrap_c1 (eM x)).mdifferentiableAt one_ne_zero)
      ((hofWrap_k (k := 1) x).mdifferentiableAt one_ne_zero)
    rw [show (eM.symm ∘ eM : InnerModelWrap M → InnerModelWrap M) = id from funext eM.left_inv,
      mfderiv_id] at hcomp
    exact Function.LeftInverse.injective (g := mfderiv I 𝓘(ℝ, F) eM.symm (eM x)) fun v ↦
      (DFunLike.congr_fun hcomp v).symm
  have _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let gM : Bundle.ContMDiffRiemannianMetric I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let gF : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) 0 F
      (fun x : InnerModelWrap M ↦ TangentSpace 𝓘(ℝ, F) x) :=
    gM.pullback (eM : InnerModelWrap M → M) hofWrap_c1 hofWrap_inj
  let N := TauCeti.WithMetric gF
  let Φ : M ≃ₜ N :=
    { toFun := fun x ↦ TauCeti.WithMetric.toWithMetric gF (eM.symm x)
      invFun := fun y ↦ eM y.ofWithMetric
      left_inv := fun x ↦ by simp, right_inv := fun y ↦ by simp
      continuous_toFun := TauCeti.WithMetric.continuous_toWithMetric.comp eM.symm.continuous
      continuous_invFun := eM.continuous.comp TauCeti.WithMetric.continuous_ofWithMetric }
  have _ : ConnectedSpace N := Φ.surjective.connectedSpace Φ.continuous
  have hΦ_cmd : ∀ {k : ℕ∞ω}, ContMDiff I 𝓘(ℝ, F) k Φ := fun {k} ↦
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := gF) (k := k)).comp (htoWrap_k (k := k))
  have hΦs_cmd : ∀ {k : ℕ∞ω}, ContMDiff 𝓘(ℝ, F) I k Φ.symm := fun {k} ↦
    (hofWrap_k (k := k)).comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := gF) (k := k))
  have hΦs_inner : ∀ (y : N) (v w : TangentSpace 𝓘(ℝ, F) y),
      inner ℝ (mfderiv 𝓘(ℝ, F) I Φ.symm y v) (mfderiv 𝓘(ℝ, F) I Φ.symm y w) = inner ℝ v w := by
    intro y v w
    have hmd := mfderiv_comp y
      ((hofWrap_k (k := 1) y.ofWithMetric).mdifferentiableAt one_ne_zero)
      ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := gF) (k := 1) y).mdifferentiableAt
        one_ne_zero)
    change inner ℝ ((mfderiv 𝓘(ℝ, F) I (eM ∘ TauCeti.WithMetric.ofWithMetric) y) v)
        ((mfderiv 𝓘(ℝ, F) I (eM ∘ TauCeti.WithMetric.ofWithMetric) y) w) = inner ℝ v w
    rw [DFunLike.congr_fun hmd v, DFunLike.congr_fun hmd w, TauCeti.WithMetric.inner_def,
      Bundle.ContMDiffRiemannianMetric.pullback_inner]
    exact (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
      (eM y.ofWithMetric) _ _).symm
  have hΦ_inner : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I 𝓘(ℝ, F) Φ x v) (mfderiv I 𝓘(ℝ, F) Φ x w) = inner ℝ v w := by
    intro x v w
    have hmd := mfderiv_comp x ((hΦs_cmd (k := 1) (Φ x)).mdifferentiableAt one_ne_zero)
      ((hΦ_cmd (k := 1) x).mdifferentiableAt one_ne_zero)
    rw [show (Φ.symm ∘ Φ : M → M) = id from funext Φ.left_inv, mfderiv_id] at hmd
    have hback (u : TangentSpace I x) :
        mfderiv 𝓘(ℝ, F) I Φ.symm (Φ x) (mfderiv I 𝓘(ℝ, F) Φ x u) = u := by
      have h1 := DFunLike.congr_fun hmd.symm u
      change (mfderiv 𝓘(ℝ, F) I Φ.symm (Φ x)) (mfderiv I 𝓘(ℝ, F) Φ x u) = u at h1; exact h1
    have h1 := (hΦs_inner (Φ x) (mfderiv I 𝓘(ℝ, F) Φ x v) (mfderiv I 𝓘(ℝ, F) Φ x w)).symm
    change inner ℝ (mfderiv I 𝓘(ℝ, F) Φ x v) (mfderiv I 𝓘(ℝ, F) Φ x w) =
      inner ℝ (mfderiv 𝓘(ℝ, F) I Φ.symm (Φ x) (mfderiv I 𝓘(ℝ, F) Φ x v))
        (mfderiv 𝓘(ℝ, F) I Φ.symm (Φ x) (mfderiv I 𝓘(ℝ, F) Φ x w)) at h1
    rwa [hback v, hback w] at h1
  have hmp : MeasurePreserving Φ (TauCeti.riemannianVolume I M)
      (TauCeti.riemannianVolume 𝓘(ℝ, F) N) := by
    let _ : MeasurableSpace F := TauCeti.extChartAtMeasurableSpaceE
    have _ : BorelSpace F := TauCeti.extChartAtBorelSpaceE
    refine ⟨Φ.continuous.measurable, ?_⟩
    rw [TauCeti.eq_riemannianVolume_iff]
    intro β
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, Measure.map_apply Φ.continuous.measurable
      (hs.inter (chartAt F β).open_source.measurableSet)]
    let s₀ : Set N := s ∩ (chartAt F β).source
    have hs₀_meas : MeasurableSet s₀ := hs.inter (chartAt F β).open_source.measurableSet
    have hs₀_sub : s₀ ⊆ (chartAt F β).source := inter_subset_right
    have hs₀_ext : s₀ ⊆ (extChartAt 𝓘(ℝ, F) β).source := by
      simpa only [extChartAt_source] using hs₀_sub
    let eβ := extChartAt 𝓘(ℝ, F) β
    let u : Set F := eβ '' s₀
    have hu_meas : MeasurableSet u := hs₀_meas.image_extChartAt (I := 𝓘(ℝ, F)) β hs₀_ext
    have hpre_eq : Φ ⁻¹' s₀ = (fun y ↦ Φ.symm (eβ.symm y)) '' u := by
      ext x; constructor
      · intro hx; refine ⟨eβ (Φ x), ⟨Φ x, hx, rfl⟩, ?_⟩
        dsimp only; rw [eβ.left_inv (hs₀_ext hx), Φ.symm_apply_apply]
      · rintro ⟨y, ⟨z, hz, hyz⟩, hyx⟩
        have hx : x = Φ.symm z := by
          dsimp only at hyx; rw [← hyx, ← hyz, eβ.left_inv (hs₀_ext hz)]
        change Φ x ∈ s₀; rw [hx, Φ.apply_symm_apply]; exact hz
    have hu_t : u ⊆ eβ.target := eβ.image_source_eq_target ▸ image_mono hs₀_ext
    have hcov := (Module.finBasis ℝ F).setLIntegral_riemannianVolume_image_of_injOn (I := I)
      finrank_euclideanSpace_fin hu_meas
      (fun _ ha _ hb hab ↦ eβ.symm.injOn (hu_t ha) (hu_t hb) (Φ.symm.injective hab))
      (fun y hy ↦ ((hΦs_cmd (k := 1) _).mdifferentiableAt one_ne_zero).comp y
        (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, F)) β).contMDiffAt
          ((isOpen_extChartAt_target β).mem_nhds (hu_t hy))).mdifferentiableAt one_ne_zero))
      (fun _ ↦ 1)
    rw [← hpre_eq, setLIntegral_one] at hcov
    have hR_chart := TauCeti.setLIntegral_chartRiemannianVolume (I := 𝓘(ℝ, F)) β hs₀_meas
      (fun _ ↦ 1)
    rw [setLIntegral_one, inter_eq_left.mpr hs₀_ext] at hR_chart
    have hR_s : TauCeti.chartRiemannianVolume (I := 𝓘(ℝ, F)) β s =
        TauCeti.chartRiemannianVolume (I := 𝓘(ℝ, F)) β s₀ := by
      conv_lhs => rw [← TauCeti.chartRiemannianVolume_restrict_source (I := 𝓘(ℝ, F)) β,
        Measure.restrict_apply hs]
    rw [hcov, hR_s, hR_chart]
    refine setLIntegral_congr_fun hu_meas fun y hy ↦ ?_
    simp only [mul_one]
    let x : N := eβ.symm y
    have hxt : y ∈ eβ.target := hu_t hy
    have hxs : x ∈ (chartAt F β).source := by
      simpa only [eβ, extChartAt_source] using eβ.map_target hxt
    have hjac_eq : TauCeti.riemannianJacobian (I := I) (Module.finBasis ℝ F)
          (fun w ↦ Φ.symm (eβ.symm w)) y =
        TauCeti.riemannianJacobian (I := 𝓘(ℝ, F)) (Module.finBasis ℝ F) eβ.symm y := by
      rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram,
        TauCeti.riemannianJacobian_eq_sqrt_det_gram]
      congr 2; ext i j
      have hmd := mfderiv_comp y ((hΦs_cmd (k := 1) x).mdifferentiableAt one_ne_zero)
        (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, F)) β).contMDiffAt
          ((isOpen_extChartAt_target β).mem_nhds hxt)).mdifferentiableAt one_ne_zero)
      have hv (k : Fin (finrank ℝ F)) :
          mfderiv 𝓘(ℝ, F) I (fun w ↦ Φ.symm (eβ.symm w)) y
              ((Module.finBasis ℝ F) k : TangentSpace 𝓘(ℝ, F) y) =
            mfderiv 𝓘(ℝ, F) I Φ.symm x
              (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) eβ.symm y
                ((Module.finBasis ℝ F) k : TangentSpace 𝓘(ℝ, F) y)) :=
        DFunLike.congr_fun hmd ((Module.finBasis ℝ F) k : TangentSpace 𝓘(ℝ, F) y)
      rw [Matrix.gram_apply, Matrix.gram_apply, hv i, hv j]
      exact hΦs_inner x _ _
    have hjac_N := TauCeti.riemannianJacobian_finBasis_eq_abs_det_mul_chartVolumeDensity
      (I := 𝓘(ℝ, F)) (f := eβ.symm) (x := y) (α := β) hxs
    have hcomp_det : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) β) (eβ.symm y) ∘L
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) eβ.symm y : F →L[ℝ] F) = ContinuousLinearMap.id ℝ F := by
      have hcmp := mfderiv_comp y
        (((contMDiffOn_extChartAt (I := 𝓘(ℝ, F)) (x := β)).contMDiffAt
          ((chartAt F β).open_source.mem_nhds hxs)).mdifferentiableAt one_ne_zero)
        (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, F)) β).contMDiffAt
          ((isOpen_extChartAt_target β).mem_nhds hxt)).mdifferentiableAt one_ne_zero)
      have hev : (extChartAt 𝓘(ℝ, F) β ∘ eβ.symm : F → F) =ᶠ[𝓝 y] id :=
        Filter.mem_of_superset ((isOpen_extChartAt_target β).mem_nhds hxt)
          fun _ hw ↦ eβ.right_inv hw
      have hder : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) β ∘ eβ.symm) y =
          ContinuousLinearMap.id ℝ F := by rw [hev.mfderiv_eq, mfderiv_id]; rfl
      exact ContinuousLinearMap.ext fun v ↦
        (DFunLike.congr_fun hcmp v).symm.trans (DFunLike.congr_fun hder v)
    rw [hjac_eq, hjac_N, hcomp_det, ContinuousLinearMap.det,
      ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one, one_mul]
  have hmps : MeasurePreserving Φ.symm (TauCeti.riemannianVolume 𝓘(ℝ, F) N)
      (TauCeti.riemannianVolume I M) := hmp.symm Φ.toMeasurableEquiv
  have hedist : ∀ x y : M, riemannianEDist 𝓘(ℝ, F) (Φ x) (Φ y) = riemannianEDist I x y := fun x y ↦
    le_antisymm
      (riemannianEDist_le_of_isometry Φ (hΦ_cmd (k := 1)) (fun z v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, hΦ_inner]) x y)
      (by simpa only [Homeomorph.symm_apply_apply] using
        riemannianEDist_le_of_isometry Φ.symm (hΦs_cmd (k := 1)) (fun z v ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
            ← real_inner_self_eq_norm_sq, hΦs_inner]) (Φ x) (Φ y))
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Φ,
    hΦ_cmd (k := 1), hΦs_cmd (k := 1), hΦ_inner, hΦs_inner, hmp, hmps, hedist,
    fun {k} hkM ↦ ⟨have _ := hmanif_of hkM; inferInstance, hΦ_cmd (k := k), hΦs_cmd (k := k)⟩,
    fun _ ↦ Φ.t2Space⟩

/-- Riesz-dual pushforward of a tangent vector field `g` along a homeomorphism `Φ : M₁ ≃ₜ M₂`:
at `y : M₂`, `pushTangent Φ g y` is the unique tangent vector satisfying
`⟨pushTangent Φ g y, w⟩ = ⟨g (Φ.symm y), d(Φ.symm)_y w⟩`. -/
def pushTangent
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    (Φ : M₁ ≃ₜ M₂) (g : (x : M₁) → TangentSpace I₁ x) (y : M₂) : TangentSpace I₂ y :=
  let _ : FiniteDimensional ℝ (TangentSpace I₂ y) :=
    VectorBundle.finiteDimensional ℝ E₂ (TangentSpace I₂) y
  (InnerProductSpace.toDual ℝ (TangentSpace I₂ y)).symm
    ((innerSL ℝ (g (Φ.symm y))).comp (mfderiv I₂ I₁ Φ.symm y))

/-- Defining inner-product characterization of `pushTangent`. -/
@[simp]
theorem inner_pushTangent
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    (Φ : M₁ ≃ₜ M₂) (g : (x : M₁) → TangentSpace I₁ x) (y : M₂) (w : TangentSpace I₂ y) :
    inner ℝ (pushTangent (I₁ := I₁) (I₂ := I₂) Φ g y) w =
      inner ℝ (g (Φ.symm y)) (mfderiv I₂ I₁ Φ.symm y w) := by
  let _ : FiniteDimensional ℝ (TangentSpace I₂ y) :=
    VectorBundle.finiteDimensional ℝ E₂ (TangentSpace I₂) y
  simp [pushTangent]

/-- Along a `C¹` Riemannian isometry `Φ`, `pushTangent Φ g` preserves pointwise tangent norms. -/
theorem norm_pushTangent
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    (Φ : M₁ ≃ₜ M₂) (hΦ_c1 : ContMDiff I₁ I₂ 1 Φ) (hΦs_c1 : ContMDiff I₂ I₁ 1 Φ.symm)
    (hΦs_inner : ∀ (y : M₂) (v w : TangentSpace I₂ y),
      inner ℝ (mfderiv I₂ I₁ Φ.symm y v) (mfderiv I₂ I₁ Φ.symm y w) = inner ℝ v w)
    (g : (x : M₁) → TangentSpace I₁ x) (y : M₂) :
    ‖pushTangent (I₁ := I₁) (I₂ := I₂) Φ g y‖ = ‖g (Φ.symm y)‖ := by
  have hnorm_s (w : TangentSpace I₂ y) : ‖mfderiv I₂ I₁ Φ.symm y w‖ = ‖w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hΦs_inner]
  have hsurj : Function.Surjective (mfderiv I₂ I₁ Φ.symm y) := by
    obtain ⟨x, rfl⟩ := Φ.surjective y; intro v
    have hcomp := mfderiv_comp x ((hΦs_c1 (Φ x)).mdifferentiableAt one_ne_zero)
      ((hΦ_c1 x).mdifferentiableAt one_ne_zero)
    rw [show (Φ.symm ∘ Φ : M₁ → M₁) = id from funext Φ.left_inv, mfderiv_id] at hcomp
    exact ⟨mfderiv I₁ I₂ Φ x v, (DFunLike.congr_fun hcomp v).symm⟩
  obtain ⟨w₀, hw₀⟩ := hsurj (g (Φ.symm y))
  have hpeq : pushTangent (I₁ := I₁) (I₂ := I₂) Φ g y = w₀ := by
    apply ext_inner_right ℝ; intro w; rw [inner_pushTangent, ← hw₀, hΦs_inner]
  rw [hpeq, ← hw₀, hnorm_s]

/-- For a `C¹` function `u` and `C¹` inverse `Φ.symm`, `pushTangent Φ (mgradient I₁ u)` equals
`mgradient I₂ (u ∘ Φ.symm)`. -/
theorem pushTangent_mgradient
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    (Φ : M₁ ≃ₜ M₂) (hΦs_c1 : ContMDiff I₂ I₁ 1 Φ.symm)
    {u : M₁ → ℝ} (hu : ContMDiff I₁ 𝓘(ℝ) 1 u) (y : M₂) :
    pushTangent (I₁ := I₁) (I₂ := I₂) Φ (mgradient I₁ u) y = mgradient I₂ (u ∘ Φ.symm) y := by
  apply ext_inner_right ℝ; intro w
  rw [inner_pushTangent,
    inner_mgradient_comp ((hu _).mdifferentiableAt one_ne_zero)
      ((hΦs_c1 _).mdifferentiableAt one_ne_zero)]

/-- A `C¹` volume-preserving Riemannian isometry transports `HasWeakMGradientLp` via
`pushTangent`. -/
theorem hasWeakMGradientLp_pushTangent
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ 1 M₁] [MeasurableSpace M₁] [BorelSpace M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [CompactSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [MeasurableSpace M₂] [BorelSpace M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    [IsContinuousRiemannianBundle E₂ (fun x : M₂ ↦ TangentSpace I₂ x)]
    (Φ : M₁ ≃ₜ M₂) (hΦ_c1 : ContMDiff I₁ I₂ 1 Φ) (hΦs_c1 : ContMDiff I₂ I₁ 1 Φ.symm)
    (hΦs_inner : ∀ (y : M₂) (v w : TangentSpace I₂ y),
      inner ℝ (mfderiv I₂ I₁ Φ.symm y v) (mfderiv I₂ I₁ Φ.symm y w) = inner ℝ v w)
    (hmps : MeasurePreserving Φ.symm (TauCeti.riemannianVolume I₂ M₂)
      (TauCeti.riemannianVolume I₁ M₁))
    {p : ℝ} {u : M₁ → ℝ} {g : (x : M₁) → TangentSpace I₁ x}
    (hW : HasWeakMGradientLp I₁ p u g) :
    HasWeakMGradientLp I₂ p (u ∘ Φ.symm) (pushTangent (I₁ := I₁) (I₂ := I₂) Φ g) := by
  obtain ⟨hu_lp, hg_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff ..).mp hW
  have hnorm_g_eq : (fun y ↦ ‖pushTangent (I₁ := I₁) (I₂ := I₂) Φ g y‖) =
      (fun x ↦ ‖g x‖) ∘ Φ.symm := funext fun y ↦ norm_pushTangent Φ hΦ_c1 hΦs_c1 hΦs_inner g y
  have hsub (k : ℕ) (y : M₂) :
      mgradient I₂ (uSeq k ∘ Φ.symm) y - pushTangent (I₁ := I₁) (I₂ := I₂) Φ g y =
        pushTangent (I₁ := I₁) (I₂ := I₂) Φ (fun x ↦ mgradient I₁ (uSeq k) x - g x) y := by
    apply ext_inner_right ℝ; intro w
    rw [inner_sub_left, ← pushTangent_mgradient Φ hΦs_c1 (huSeq k) y, inner_pushTangent,
      inner_pushTangent, inner_pushTangent, inner_sub_left]
  have hdiff_g_eq : ∀ k, (fun y ↦ ‖mgradient I₂ (uSeq k ∘ Φ.symm) y -
      pushTangent (I₁ := I₁) (I₂ := I₂) Φ g y‖ ^ p) =
      (fun x ↦ ‖mgradient I₁ (uSeq k) x - g x‖ ^ p) ∘ Φ.symm := fun k ↦ funext fun y ↦ by
    rw [hsub k y, norm_pushTangent Φ hΦ_c1 hΦs_c1 hΦs_inner]; rfl
  have hemb := Φ.symm.measurableEmbedding
  refine (hasWeakMGradientLp_iff ..).mpr ⟨hu_lp.comp_measurePreserving hmps,
    hnorm_g_eq ▸ hg_lp.comp_measurePreserving hmps,
    fun k ↦ uSeq k ∘ Φ.symm, fun k ↦ (huSeq k).comp hΦs_c1,
    fun k ↦ (hmps.integrable_comp_emb hemb).mpr (hint_u k),
    fun k ↦ hdiff_g_eq k ▸ (hmps.integrable_comp_emb hemb).mpr (hint_g k),
    hconv_u.congr fun k ↦ (hmps.integral_comp hemb (fun x ↦ |uSeq k x - u x| ^ p)).symm,
    hconv_g.congr fun k ↦ by
      rw [hdiff_g_eq k]
      exact (hmps.integral_comp hemb (fun x ↦ ‖mgradient I₁ (uSeq k) x - g x‖ ^ p)).symm⟩

end InnerModelReduction

/-! ### 2. Weakly constant functions and connected Poincaré inequality -/

section PoincareInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma exists_ae_eq_const_of_hasWeakMGradientLp_zero_inner {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (hW : HasWeakMGradientLp I p u g)
    (hg0 : ∀ᵐ x ∂(TauCeti.riemannianVolume I M), g x = 0) :
    ∃ c : ℝ, u =ᵐ[TauCeti.riemannianVolume I M] fun _ ↦ c := by
  let _ := fact_one_le_ofReal hp
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  have _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  let μ := (Module.finBasis ℝ E).addHaar
  let dV := TauCeti.riemannianVolume I M
  let pE := ENNReal.ofReal p
  obtain ⟨w, hwv, hwg⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp hW
  have hloc : ∀ x₀ : M, ∃ c : ℝ, ∃ U ∈ 𝓝 x₀, ∀ᵐ y ∂dV.restrict U, u y = c := fun x₀ ↦ by
    let φ := extChartAt I x₀
    obtain ⟨_, _, r, hr, hrt, hball⟩ :=
      exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) x₀
    let Ω : Opens E := ⟨ball (φ x₀) (r / 2), isOpen_ball⟩
    have hΩ_sub : closure (Ω : Set E) ⊆ φ.target :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
        ((closedBall_subset_ball (half_lt_self hr)).trans hrt)
    have hΩ_cpt : IsCompact (closure (Ω : Set E)) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall)
    have hΩ_t : (Ω : Set E) ⊆ φ.target := subset_closure.trans hΩ_sub
    obtain ⟨T, _, hTw⟩ := exists_chartPullback_clm (I := I) (M := M) (μ := μ) hp x₀ Ω hΩ_cpt hΩ_sub
    obtain ⟨hUv, hUg⟩ := hTw u g w hwv hwg
    obtain ⟨chartFwd, hV_open, hx₀V, hfwd, hmeas, hmap⟩ := exists_chartFwd_map_le (I := I) x₀
      (half_pos hr) hΩ_t fun y hy ↦ (hball y (ball_subset_ball (by linarith) hy)).2.2.le
    have hUgrad0 : TauCeti.W1p.gradient (T w) = 0 := by
      have h0 : HasWeakMGradientLp I p u (0 : (x : M) → TangentSpace I x) :=
        hasWeakMGradientLp_congr_ae hp hW EventuallyEq.rfl hg0
      obtain ⟨w₀, hw₀v, hw₀g⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp h0
      obtain ⟨hU0v, hU0g⟩ := hTw u 0 w₀ hw₀v hw₀g
      rw [TauCeti.W1p.ext_value (Lp.ext (hUv.trans hU0v.symm))]
      refine Lp.ext (hU0g.trans ?_)
      filter_upwards [Lp.coeFn_zero E pE (μ.restrict (Ω : Set E))] with y hy
      change chartGradientRep x₀ y 0 = _
      rw [chartGradientRep_zero, hy]; rfl
    obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
      (convex_ball (φ x₀) (r / 2)).isPreconnected hUgrad0
    refine ⟨c, _, hV_open.mem_nhds hx₀V, ?_⟩
    have hqmp := QuasiMeasurePreserving.of_map_le_smul hmeas.aemeasurable hmap
    filter_upwards [hqmp.ae (hUv.symm.trans hc), ae_restrict_mem hV_open.measurableSet]
      with x hx hmem
    rwa [hfwd x hmem, φ.left_inv hmem.1] at hx
  obtain ⟨c, hc⟩ := isPreconnected_univ.exists_ae_eq_const_of_forall_nhds
    isCompact_univ.isLindelof (fun x _ ↦ hloc x)
  rw [Measure.restrict_univ] at hc
  exact ⟨c, hc⟩

private lemma exists_poincare_const_hasWeakMGradientLp_inner
    (hconst : ∀ {p : ℝ}, 1 < p → ∀ {u : M → ℝ} {g : (x : M) → TangentSpace I x},
      HasWeakMGradientLp I p u g → (∀ᵐ x ∂(TauCeti.riemannianVolume I M), g x = 0) →
      ∃ c : ℝ, u =ᵐ[TauCeti.riemannianVolume I M] fun _ ↦ c)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ} {g : (x : M) → TangentSpace I x},
      HasWeakMGradientLp I p u g →
      ∫ x, |u x - ⨍ y, u y ∂(TauCeti.riemannianVolume I M)| ^ p
          ∂(TauCeti.riemannianVolume I M) ≤
        C * ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M) := by
  let dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have _ : Nonempty M := inferInstanceAs (Nonempty M)
  have hvol_pos : 0 < dV.real Set.univ := ENNReal.toReal_pos
    (Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty)
    (measure_ne_top dV Set.univ)
  by_contra hnot
  push Not at hnot
  choose u₀ g₀ hW₀ hlt₀ using fun k : ℕ ↦ hnot ((k : ℝ) + 1) (by positivity)
  let mean (k : ℕ) : ℝ := ⨍ y, u₀ k y ∂dV
  let Iu (k : ℕ) : ℝ := ∫ x, |u₀ k x - mean k| ^ p ∂dV
  have hIu_pos (k : ℕ) : 0 < Iu k := lt_of_le_of_lt
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
    (hlt₀ k)
  let c (k : ℕ) : ℝ := (Iu k) ^ (-(1 / p))
  have hc_pos (k : ℕ) : 0 < c k := Real.rpow_pos_of_pos (hIu_pos k) _
  let vSeq (k : ℕ) (x : M) : ℝ := c k * (u₀ k x - mean k)
  let hSeq (k : ℕ) (x : M) : TangentSpace I x := c k • g₀ k x
  have hWv (k : ℕ) : HasWeakMGradientLp I p (vSeq k) (hSeq k) := by
    have hsub : HasWeakMGradientLp I p (fun x ↦ u₀ k x - mean k) (g₀ k) := by
      convert hasWeakMGradientLp_sub hp (hW₀ k)
        (hasWeakMGradientLp_const (I := I) (M := M) hp0 (mean k)) using 1
      ext x; simp
    convert hsub.smul (c k) using 1
  have hcp (k : ℕ) : c k ^ p * Iu k = 1 := by
    rw [show c k ^ p = (Iu k) ^ (-(1 : ℝ)) from by
      rw [← Real.rpow_mul (hIu_pos k).le]; congr 1; field_simp [hp0.ne']]
    rw [Real.rpow_neg_one, inv_mul_cancel₀ (hIu_pos k).ne']
  have hv_int_pow (k : ℕ) : ∫ x, |vSeq k x| ^ p ∂dV = 1 := by
    have heq : (fun x ↦ |vSeq k x| ^ p) = fun x ↦ c k ^ p * |u₀ k x - mean k| ^ p :=
      funext fun x ↦ by
        simp only [vSeq, abs_mul, abs_of_pos (hc_pos k),
          Real.mul_rpow (hc_pos k).le (abs_nonneg _)]
    rw [heq, integral_const_mul, hcp k]
  have hh_int_pow (k : ℕ) : ∫ x, ‖hSeq k x‖ ^ p ∂dV ≤ 1 / ((k : ℝ) + 1) := by
    have heq : (fun x ↦ ‖hSeq k x‖ ^ p) = fun x ↦ c k ^ p * ‖g₀ k x‖ ^ p :=
      funext fun x ↦ by
        simp only [hSeq, norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos k),
          Real.mul_rpow (hc_pos k).le (norm_nonneg _)]
    rw [heq, integral_const_mul, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_comm,
      ← mul_assoc, mul_comm ((k : ℝ) + 1)]
    have h1 := mul_le_mul_of_nonneg_left (hlt₀ k).le (Real.rpow_nonneg (hc_pos k).le p)
    rwa [hcp k, ← mul_assoc] at h1
  have hv_mean (k : ℕ) : ∫ x, vSeq k x ∂dV = 0 := by
    have hu_int : Integrable (u₀ k) dV :=
      (((hasWeakMGradientLp_iff ..).mp (hW₀ k)).1).integrable
        (by simpa using ENNReal.ofReal_le_ofReal hp.le)
    simp only [vSeq, integral_const_mul, integral_sub hu_int (integrable_const _),
      integral_const, smul_eq_mul, mean, average_eq]
    field_simp [hvol_pos.ne']; ring
  obtain ⟨φ, v, h, hφ, hWlim, hconv_v, hlsc⟩ :=
    exists_subseq_strongLp_and_liminf_energy_of_hasWeakMGradientLp hp hWv (C := 1)
      (fun k ↦ (hv_int_pow k).le)
      (fun k ↦ (hh_int_pow k).trans (div_le_one_of_le₀ (by linarith) (by positivity)))
  have hh_tend : Tendsto (fun j ↦ ENNReal.ofReal (∫ x, ‖hSeq (φ j) x‖ ^ p ∂dV)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ ∫ x, ‖hSeq (φ j) x‖ ^ p ∂dV) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (fun j ↦ hh_int_pow (φ j))
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  rw [hh_tend.liminf_eq, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlsc
  have hh_int0 : ∫ x, ‖h x‖ ^ p ∂dV = 0 :=
    le_antisymm hlsc (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  have hh0 : ∀ᵐ x ∂dV, h x = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (hWlim.integrable_norm_rpow hp0)).mp hh_int0
    exact hae.mono fun x hx ↦ norm_eq_zero.mp <| by_contra fun hne ↦
      (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hx
  obtain ⟨c₀, hc₀⟩ := hconst hp hWlim hh0
  have hv_int_tend : Tendsto (fun j ↦ ∫ x, |vSeq (φ j) x - v x| ∂dV) atTop (𝓝 0) := by
    let _ := fact_one_le_ofReal hp
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (g := fun j ↦ (∫ x, |vSeq (φ j) x - v x| ^ p ∂dV) ^ (1 / p) *
        (dV.real Set.univ) ^ (1 - 1 / p)) (fun j ↦ ?_) ?_
    · have hmem : MemLp (fun x ↦ vSeq (φ j) x - v x) (ENNReal.ofReal p) dV :=
        (((hasWeakMGradientLp_iff ..).mp (hWv (φ j))).1).sub
          (((hasWeakMGradientLp_iff ..).mp hWlim).1)
      let Lpdiff : Lp ℝ (ENNReal.ofReal p) dV := hmem.toLp _
      have hbd := Lp.integral_norm_le_mul_norm Lpdiff
      have heq1 : ∫ x, ‖Lpdiff x‖ ∂dV = ∫ x, |vSeq (φ j) x - v x| ∂dV :=
        integral_congr_ae (hmem.coeFn_toLp.mono fun _ hx ↦ by
          dsimp only [Lpdiff]; rw [hx, Real.norm_eq_abs])
      have hpeq : ‖Lpdiff‖ = (∫ x, |vSeq (φ j) x - v x| ^ p ∂dV) ^ (1 / p) := by
        have h1 := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top Lpdiff
        have h2 : ∫ x, ‖Lpdiff x‖ ^ p ∂dV = ∫ x, |vSeq (φ j) x - v x| ^ p ∂dV :=
          integral_congr_ae (hmem.coeFn_toLp.mono fun _ hx ↦ by
            dsimp only [Lpdiff]; rw [hx, Real.norm_eq_abs])
        rw [ENNReal.toReal_ofReal hp0.le, h2] at h1
        rw [← Real.rpow_rpow_inv (norm_nonneg Lpdiff) hp0.ne', h1, one_div]
      rw [ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow, ← measureReal_def, heq1, hpeq,
        mul_comm] at hbd
      exact hbd
    · have ht := (hconv_v.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / p))).mul_const
        ((dV.real Set.univ) ^ (1 - 1 / p))
      simpa only [one_div, Real.zero_rpow (inv_ne_zero hp0.ne'), zero_mul] using ht
  have hv_mean0 : ∫ x, v x ∂dV = 0 := by
    have hdiff : Tendsto (fun j ↦ ∫ x, vSeq (φ j) x ∂dV - ∫ x, v x ∂dV) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) hv_int_tend)
      have hv1 : Integrable (vSeq (φ j)) dV :=
        (((hasWeakMGradientLp_iff ..).mp (hWv (φ j))).1).integrable
          (by simpa using ENNReal.ofReal_le_ofReal hp.le)
      have hv2 : Integrable v dV :=
        (((hasWeakMGradientLp_iff ..).mp hWlim).1).integrable
          (by simpa using ENNReal.ofReal_le_ofReal hp.le)
      rw [← integral_sub hv1 hv2]
      exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
        fun _ ↦ Real.norm_eq_abs _))
    simp_rw [hv_mean, zero_sub] at hdiff
    exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdiff)
  have hc₀_zero : c₀ = 0 := by
    have h1 : ∫ x, v x ∂dV = dV.real Set.univ * c₀ := by
      rw [integral_congr_ae hc₀, integral_const, smul_eq_mul]
    rw [h1] at hv_mean0
    exact (mul_eq_zero.mp hv_mean0).resolve_left hvol_pos.ne'
  have hv0 : v =ᵐ[dV] 0 := hc₀.trans (Eventually.of_forall fun _ ↦ hc₀_zero)
  have h10 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hconv_v.congr fun j ↦ by
    rw [← hv_int_pow (φ j)]
    exact integral_congr_ae (hv0.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, Pi.zero_apply, sub_zero])
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h10)

end PoincareInner

section Poincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Zero-gradient constancy on compact connected boundaryless manifolds**: if `(u, g)` satisfies
`HasWeakMGradientLp I p u g` (`1 < p`) and `g = 0` almost everywhere, then `u` is almost everywhere
constant. -/
theorem exists_ae_eq_const_of_hasWeakMGradientLp_zero {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (hW : HasWeakMGradientLp I p u g)
    (hg0 : ∀ᵐ x ∂(TauCeti.riemannianVolume I M), g x = 0) :
    ∃ c : ℝ, u =ᵐ[TauCeti.riemannianVolume I M] fun _ ↦ c := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hΦ_c1, hΦs_c1, _, hΦs_inner, hmp, hmps, -, -, -⟩ :=
    exists_euclideanModel_isometry (I := I) (M := M)
  have hW' := hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦs_inner
    hmps hW
  have hg0' : ∀ᵐ y ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N),
      pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ g y = 0 := by
    filter_upwards [hmps.quasiMeasurePreserving.ae hg0] with y hy
    apply ext_inner_right ℝ; intro w
    rw [inner_pushTangent, hy, inner_zero_left, inner_zero_left]
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_hasWeakMGradientLp_zero_inner hp hW' hg0'
  refine ⟨c, ?_⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hc] with x hx
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using hx

/-- **Zero-energy constancy on compact connected boundaryless manifolds**: if `(u, g)` satisfies
`HasWeakMGradientLp I p u g` (`1 < p`) and `∫ ‖g‖^p dV = 0`, then `u` is almost everywhere
constant. -/
theorem exists_ae_eq_const_of_hasWeakMGradientLp_integral_eq_zero {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (hW : HasWeakMGradientLp I p u g)
    (hg0 : ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M) = 0) :
    ∃ c : ℝ, u =ᵐ[TauCeti.riemannianVolume I M] fun _ ↦ c := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) p)
    (hW.integrable_norm_rpow hp0)).mp hg0
  refine exists_ae_eq_const_of_hasWeakMGradientLp_zero hp hW <| hae.mono fun x hx ↦ ?_
  change ‖g x‖ ^ p = 0 at hx
  exact norm_eq_zero.mp <| by_contra fun hne ↦
    (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hx

/-- **Connected Poincaré inequality on compact boundaryless Riemannian manifolds (`1 < p`)**: there
exists `C > 0` depending only on `(M, g, p)` such that every `(u, g)` with
`HasWeakMGradientLp I p u g` satisfies `∫ |u - ⨍ u|^p dV ≤ C * ∫ ‖g‖^p dV`. -/
theorem exists_poincare_const_hasWeakMGradientLp {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ} {g : (x : M) → TangentSpace I x},
      HasWeakMGradientLp I p u g →
      ∫ x, |u x - ⨍ y, u y ∂(TauCeti.riemannianVolume I M)| ^ p
          ∂(TauCeti.riemannianVolume I M) ≤
        C * ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M) := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hΦ_c1, hΦs_c1, _, hΦs_inner, _, hmps, -, -, -⟩ :=
    exists_euclideanModel_isometry (I := I) (M := M)
  obtain ⟨C, hC, hP⟩ := exists_poincare_const_hasWeakMGradientLp_inner (I := 𝓘(ℝ, F)) (M := N)
    (@fun q hq u g hWq hq0 ↦ exists_ae_eq_const_of_hasWeakMGradientLp_zero_inner hq hWq hq0) hp
  refine ⟨C, hC, fun {u} {g} hW ↦ ?_⟩
  have h1 := hP (hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦs_inner
    hmps hW)
  have hemb := Φ.symm.measurableEmbedding
  have havg : ⨍ y, (u ∘ Φ.symm) y ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N) =
      ⨍ x, u x ∂(TauCeti.riemannianVolume I M) := by
    rw [average_eq, average_eq]
    simp only [Function.comp_apply, measureReal_def]
    rw [hmps.integral_comp hemb u, ← hmps.measure_preimage_emb hemb, preimage_univ]
  rw [havg] at h1
  have hlhs : ∫ y, |(u ∘ Φ.symm) y - ⨍ x, u x ∂(TauCeti.riemannianVolume I M)| ^ p
      ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N) =
      ∫ x, |u x - ⨍ y, u y ∂(TauCeti.riemannianVolume I M)| ^ p
        ∂(TauCeti.riemannianVolume I M) :=
    hmps.integral_comp hemb (fun x ↦ |u x - ⨍ y, u y ∂(TauCeti.riemannianVolume I M)| ^ p)
  have hg_eq : ∫ y, ‖pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ g y‖ ^ p
      ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N) =
      ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M) := by
    have heq : (fun y ↦ ‖pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ g y‖ ^ p) =
        fun y ↦ ‖g (Φ.symm y)‖ ^ p := funext fun y ↦ by
      rw [norm_pushTangent Φ hΦ_c1 hΦs_c1 hΦs_inner]
    rw [heq]
    exact hmps.integral_comp hemb (fun x ↦ ‖g x‖ ^ p)
  rwa [hlhs, hg_eq] at h1

end Poincare

/-! ### 3. Transport identities, chart-pullback bounds, and local-to-global Lipschitz lifting -/

section TransportUtilities

/-- Pushing a tangent vector field forward along a `C¹` homeomorphism `Φ` and back along `Φ.symm`
recovers the original tangent vector field. -/
theorem pushTangent_symm_pushTangent
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    (Φ : M₁ ≃ₜ M₂) (hΦ_c1 : ContMDiff I₁ I₂ 1 Φ) (hΦs_c1 : ContMDiff I₂ I₁ 1 Φ.symm)
    (g : (x : M₁) → TangentSpace I₁ x) :
    pushTangent (I₁ := I₂) (I₂ := I₁) Φ.symm (pushTangent (I₁ := I₁) (I₂ := I₂) Φ g) = g := by
  funext x; apply ext_inner_right ℝ; intro w
  rw [inner_pushTangent, inner_pushTangent]
  have hcomp := mfderiv_comp x ((hΦs_c1 (Φ x)).mdifferentiableAt one_ne_zero)
    ((hΦ_c1 x).mdifferentiableAt one_ne_zero)
  rw [show (Φ.symm ∘ Φ : M₁ → M₁) = id from funext Φ.left_inv, mfderiv_id] at hcomp
  have hact : mfderiv I₂ I₁ Φ.symm (Φ x) (mfderiv I₁ I₂ Φ x w) = w :=
    (DFunLike.congr_fun hcomp w).symm
  change inner ℝ (g (Φ.symm (Φ x))) (mfderiv I₂ I₁ Φ.symm (Φ x) (mfderiv I₁ I₂ Φ x w)) =
    inner ℝ (g x) w
  have hinv : Φ.symm (Φ x) = x := Φ.left_inv x
  generalize harg : mfderiv I₂ I₁ Φ.symm (Φ x) (mfderiv I₁ I₂ Φ x w) = v
  rw [harg] at hact
  revert v hact; rw [hinv]; intro v hact _; rw [hact]

/-- Pushing a tangent vector field forward along a volume-preserving `C¹` Riemannian isometry
preserves the `L^p` energy integral `∫ ‖g‖^p dV`. -/
theorem integral_norm_pushTangent_rpow
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ 1 M₁] [MeasurableSpace M₁] [BorelSpace M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [CompactSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 1 M₂] [MeasurableSpace M₂] [BorelSpace M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    [IsContinuousRiemannianBundle E₂ (fun x : M₂ ↦ TangentSpace I₂ x)]
    (Φ : M₁ ≃ₜ M₂) (hΦ_c1 : ContMDiff I₁ I₂ 1 Φ) (hΦs_c1 : ContMDiff I₂ I₁ 1 Φ.symm)
    (hΦs_inner : ∀ (y : M₂) (v w : TangentSpace I₂ y),
      inner ℝ (mfderiv I₂ I₁ Φ.symm y v) (mfderiv I₂ I₁ Φ.symm y w) = inner ℝ v w)
    (hmps : MeasurePreserving Φ.symm (TauCeti.riemannianVolume I₂ M₂)
      (TauCeti.riemannianVolume I₁ M₁))
    (g : (x : M₁) → TangentSpace I₁ x) (p : ℝ) :
    ∫ y, ‖pushTangent (I₁ := I₁) (I₂ := I₂) Φ g y‖ ^ p ∂(TauCeti.riemannianVolume I₂ M₂) =
      ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I₁ M₁) := by
  have heq : (fun y ↦ ‖pushTangent (I₁ := I₁) (I₂ := I₂) Φ g y‖ ^ p) =
      (fun x ↦ ‖g x‖ ^ p) ∘ Φ.symm := funext fun y ↦ by
    simp only [Function.comp_apply, norm_pushTangent Φ hΦ_c1 hΦs_c1 hΦs_inner]
  rw [heq]; exact hmps.integral_comp Φ.symm.measurableEmbedding (fun x ↦ ‖g x‖ ^ p)

/-- Pulling a `W^{1,p}` pair `(u, g)` back along a volume-preserving `C¹` Riemannian isometry `Φ`
preserves `HasWeakMGradientLp`. -/
theorem hasWeakMGradientLp_pullTangent
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ 1 M₁] [MeasurableSpace M₁] [BorelSpace M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [CompactSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 1 M₂] [MeasurableSpace M₂] [BorelSpace M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    [IsContinuousRiemannianBundle E₂ (fun x : M₂ ↦ TangentSpace I₂ x)]
    (Φ : M₁ ≃ₜ M₂) (hΦ_c1 : ContMDiff I₁ I₂ 1 Φ) (hΦs_c1 : ContMDiff I₂ I₁ 1 Φ.symm)
    (hΦ_inner : ∀ (x : M₁) (v w : TangentSpace I₁ x),
      inner ℝ (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = inner ℝ v w)
    (hmp : MeasurePreserving Φ (TauCeti.riemannianVolume I₁ M₁) (TauCeti.riemannianVolume I₂ M₂))
    {p : ℝ} {u : M₂ → ℝ} {g : (y : M₂) → TangentSpace I₂ y}
    (hW : HasWeakMGradientLp I₂ p u g) :
    HasWeakMGradientLp I₁ p (u ∘ Φ) (pushTangent (I₁ := I₂) (I₂ := I₁) Φ.symm g) :=
  hasWeakMGradientLp_pushTangent (I₁ := I₂) (I₂ := I₁) Φ.symm hΦs_c1 hΦ_c1 hΦ_inner hmp hW

/-- Subtraction of `W^{1,p}` pairs on a compact connected boundaryless `C¹` Riemannian manifold
modeled on an arbitrary finite-dimensional real normed space (`1 < p`). -/
theorem hasWeakMGradientLp_sub_general
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ} (hp : 1 < p)
    {u₁ u₂ : M → ℝ} {g₁ g₂ : (x : M) → TangentSpace I x}
    (h1 : HasWeakMGradientLp I p u₁ g₁) (h2 : HasWeakMGradientLp I p u₂ g₂) :
    HasWeakMGradientLp I p (fun x ↦ u₁ x - u₂ x) (fun x ↦ g₁ x - g₂ x) := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hΦ_c1, hΦs_c1,
      hΦ_inner, hΦs_inner, hmp, hmps, -, -, -⟩ :=
    exists_euclideanModel_isometry (I := I) (M := M)
  have hsub' := hasWeakMGradientLp_sub hp
    (hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦs_inner hmps h1)
    (hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦs_inner hmps h2)
  have hback := hasWeakMGradientLp_pullTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦ_inner
    hmp hsub'
  convert hback using 1
  · funext x; simp
  · funext x; apply ext_inner_right ℝ; intro w
    have hcomp := mfderiv_comp x ((hΦs_c1 (Φ x)).mdifferentiableAt one_ne_zero)
      ((hΦ_c1 x).mdifferentiableAt one_ne_zero)
    rw [show (Φ.symm ∘ Φ : M → M) = id from funext Φ.left_inv, mfderiv_id] at hcomp
    have hact : mfderiv 𝓘(ℝ, F) I Φ.symm (Φ x) (mfderiv I 𝓘(ℝ, F) Φ x w) = w :=
      (DFunLike.congr_fun hcomp w).symm
    rw [inner_pushTangent]
    change inner ℝ (g₁ x - g₂ x) w =
      inner ℝ (pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ g₁ (Φ x) -
        pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ g₂ (Φ x)) (mfderiv I 𝓘(ℝ, F) Φ x w)
    rw [inner_sub_left, inner_sub_left, inner_pushTangent, inner_pushTangent]
    have hinv : Φ.symm (Φ x) = x := Φ.left_inv x
    generalize harg : mfderiv 𝓘(ℝ, F) I Φ.symm (Φ x) (mfderiv I 𝓘(ℝ, F) Φ x w) = v
    rw [harg] at hact
    revert v hact; rw [hinv]; intro v hact _; rw [hact]

/-- Almost-everywhere congruence of `HasWeakMGradientLp` for arbitrary finite-dimensional real
normed models (`1 < p`). -/
theorem hasWeakMGradientLp_congr_ae_general
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ} (hp : 1 < p)
    {u₁ u₂ : M → ℝ} {g₁ g₂ : (x : M) → TangentSpace I x}
    (h1 : HasWeakMGradientLp I p u₁ g₁)
    (hu : u₁ =ᵐ[TauCeti.riemannianVolume I M] u₂)
    (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume I M), g₁ x = g₂ x) :
    HasWeakMGradientLp I p u₂ g₂ := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hΦ_c1, hΦs_c1,
      hΦ_inner, hΦs_inner, hmp, hmps, -, -, -⟩ :=
    exists_euclideanModel_isometry (I := I) (M := M)
  have hg' : ∀ᵐ y ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N),
      pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ g₁ y =
        pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ g₂ y := by
    filter_upwards [hmps.quasiMeasurePreserving.ae hg] with y hy
    apply ext_inner_right ℝ; intro w; rw [inner_pushTangent, inner_pushTangent, hy]
  have hW' := hasWeakMGradientLp_congr_ae hp
    (hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦs_inner hmps h1)
    (hmps.quasiMeasurePreserving.ae hu) hg'
  have hback := hasWeakMGradientLp_pullTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦ_inner
    hmp hW'
  rw [pushTangent_symm_pushTangent Φ hΦ_c1 hΦs_c1 g₂] at hback
  convert hback using 1
  funext x; simp

end TransportUtilities

section ChartMetricAndPullback

/-- **Path-integral chart Lipschitz bound**: if a continuous linear map `A : E →L[ℝ] W` composed
with the chart differential `mfderiv (extChartAt I c)` has operator norm `≤ K` on the Riemannian
ball of radius `ρ` around `c`, then `‖A (extChartAt I c b - extChartAt I c a)‖ ≤ K * d(a, b)` for
all `a, b` within distance `ρ / 3` of `c`. -/
theorem norm_clm_extChartAt_sub_le
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (c : M) (A : E →L[ℝ] W) {K ρ : ℝ} (hK : 0 < K)
    (hsrc : ∀ z : M, (riemannianEDist I z c).toReal < ρ → z ∈ (extChartAt I c).source)
    (hbd : ∀ z : M, (riemannianEDist I z c).toReal < ρ →
      ‖A.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I c) z)‖ ≤ K) :
    ∀ a b : M, (riemannianEDist I a c).toReal < ρ / 3 →
      (riemannianEDist I b c).toReal < ρ / 3 →
      ‖A (extChartAt I c b - extChartAt I c a)‖ ≤ K * (riemannianEDist I a b).toReal := by
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let φ := extChartAt I c
  let δ : ℝ := ρ / 3
  intro a b ha hb
  rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I a c] at ha
  rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I b c] at hb
  rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I a b]
  have hab_lt : dist a b < 2 * δ := by
    calc dist a b ≤ dist a c + dist c b := dist_triangle a c b
      _ = dist a c + dist b c := by rw [dist_comm c b]
      _ < δ + δ := add_lt_add ha hb
      _ = 2 * δ := by ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := min (ε / K) (2 * δ - dist a b)
  have hε'_pos : 0 < ε' := lt_min (div_pos hε hK) (sub_pos.mpr hab_lt)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt
    I (show dist a b < dist a b + ε' / 2 by linarith)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, (riemannianEDist I (γ t) c).toReal < ρ := fun t ht ↦ by
    rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I (γ t) c]
    have hle1 : edist a (γ t) ≤ pathELength I γ 0 t := by
      rw [← hγ0]
      exact TauCeti.IsRiemannianManifold.edist_le_pathELength
        (hγ.mono (Icc_subset_Icc_right ht.2)) ht.1
    have hlt_len : edist a (γ t) < ENNReal.ofReal (dist a b + ε' / 2) :=
      (hle1.trans (pathELength_mono le_rfl ht.2)).trans_lt hlen
    have hdist_at : dist a (γ t) < dist a b + ε' / 2 := by
      rw [dist_edist]
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt_len
      rwa [ENNReal.toReal_ofReal (by linarith [dist_nonneg (x := a) (y := b)])] at h1
    have h2 : dist a b + ε' / 2 < 2 * δ := by linarith [min_le_right (ε / K) (2 * δ - dist a b)]
    calc dist (γ t) c ≤ dist (γ t) a + dist a c := dist_triangle _ _ _
      _ = dist a (γ t) + dist a c := by rw [dist_comm]
      _ < 2 * δ + δ := add_lt_add (hdist_at.trans h2) ha
      _ = ρ := by dsimp only [δ]; ring
  let γ' : ℝ → W := fun t ↦ A (φ (γ t))
  have hγ'_cmd : CMDiff[Icc (0 : ℝ) 1] 1 γ' :=
    A.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (I := I) (x := c)).comp hγ fun t ht ↦ by
      change γ t ∈ (chartAt H c).source
      simpa only [extChartAt_source] using hsrc (γ t) (hγ_mem t ht))
  have huniq : UniqueMDiffOn 𝓘(ℝ) (Icc (0 : ℝ) 1) := fun t ht ↦
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht)
  let K_nn : ℝ≥0 := ⟨K, hK.le⟩
  have henorm_le : ‖γ' 1 - γ' 0‖ₑ ≤ (K_nn : ℝ≥0∞) * pathELength I γ 0 1 := by
    calc ‖γ' 1 - γ' 0‖ₑ
        ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin γ' (Icc 0 1) t‖ₑ :=
          eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
            (contMDiffOn_iff_contDiffOn.mp hγ'_cmd) zero_le_one
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, (K_nn : ℝ≥0∞) * ‖mfderiv[Icc 0 1] γ t 1‖ₑ := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
          have ht_src : γ t ∈ (chartAt H c).source := by
            simpa only [extChartAt_source] using hsrc (γ t) (hγ_mem t ht)
          have hcomp1 := mfderiv_comp_mfderivWithin t
            (A.mdifferentiableAt.comp (γ t) (mdifferentiableAt_extChartAt (I := I) ht_src))
            (hγ.mdifferentiableOn one_ne_zero t ht) (huniq t ht)
          have hcomp2 := mfderiv_comp (γ t) A.mdifferentiableAt
            (mdifferentiableAt_extChartAt (I := I) ht_src)
          have hder : derivWithin γ' (Icc 0 1) t =
              (A.comp (mfderiv I 𝓘(ℝ, E) φ (γ t))) (mfderiv[Icc 0 1] γ t 1) := by
            have hmf : derivWithin γ' (Icc 0 1) t =
                (mfderiv[Icc 0 1] ((⇑A ∘ ↑(extChartAt I c)) ∘ γ) t) 1 := by
              rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]; rfl
            rw [hmf, hcomp1, hcomp2]
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mfderiv_eq]; rfl
          rw [hder, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul K_nn.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal <| (ContinuousLinearMap.le_opNorm _ _).trans <|
            mul_le_mul_of_nonneg_right (hbd (γ t) (hγ_mem t ht)) (norm_nonneg _)
      _ = (K_nn : ℝ≥0∞) * pathELength I γ 0 1 := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            pathELength_eq_lintegral_mfderivWithin_Icc]
  have hreal : ‖A (φ b - φ a)‖ ≤ K * (dist a b + ε' / 2) := by
    have hlt : ‖γ' 1 - γ' 0‖ₑ < (K_nn : ℝ≥0∞) * ENNReal.ofReal (dist a b + ε' / 2) :=
      henorm_le.trans_lt <| by
        rw [mul_comm (K_nn : ℝ≥0∞), mul_comm (K_nn : ℝ≥0∞)]
        exact ENNReal.mul_lt_mul_left (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp
          (show (K_nn : ℝ) ≠ 0 from hK.ne'))) ENNReal.coe_ne_top hlen
    have h1 := (ENNReal.toReal_le_toReal (ne_top_of_lt hlt)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)).mpr hlt.le
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, show (K_nn : ℝ) = K from rfl,
      ENNReal.toReal_ofReal (by linarith [dist_nonneg (x := a) (y := b)])] at h1
    simpa only [γ', hγ0, hγ1, map_sub, toReal_eNorm] using h1
  have hKε : K * (ε' / 2) ≤ ε := by
    have h1 : ε' ≤ ε / K := min_le_left _ _
    have h2 : K * ε' ≤ ε := by rwa [le_div_iff₀ hK, mul_comm] at h1
    linarith
  linarith

/-- Measurable extension of the inverse chart `(extChartAt I c).symm` on an open subset `Ω` of the
chart target whose pushforward dominates `μ.restrict Ω` by `m⁻¹ • dV`. -/
theorem exists_map_restrict_chartInv_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (c : M) (Ω : Opens E) (hΩt : (Ω : Set E) ⊆ (extChartAt I c).target)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ (Ω : Set E),
      m ≤ TauCeti.chartVolumeDensity (I := I) c ((extChartAt I c).symm y)) :
    let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
    have _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ f : E → M, (∀ y ∈ (Ω : Set E), f y = (extChartAt I c).symm y) ∧ Measurable f ∧
      (μ.restrict (Ω : Set E)).map f ≤ ENNReal.ofReal m⁻¹ • TauCeti.riemannianVolume I M := by
  classical
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  have _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  let μ := (Module.finBasis ℝ E).addHaar
  let f : E → M := (Ω : Set E).piecewise (extChartAt I c).symm fun _ ↦ c
  have hf_meas : Measurable f := ContinuousOn.measurable_piecewise
    ((continuousOn_extChartAt_symm c).mono hΩt) continuousOn_const Ω.isOpen.measurableSet
  refine ⟨f, fun _ hy ↦ piecewise_eq_of_mem _ _ _ hy, hf_meas, Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf_meas hs, smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hf_meas hs)]
  rw [setLIntegral_congr_fun Ω.isOpen.measurableSet
    (f := (f ⁻¹' s).indicator 1) (g := fun y ↦ s.indicator 1 ((extChartAt I c).symm y))
    fun y hy ↦ by
      dsimp only
      by_cases h : (extChartAt I c).symm y ∈ s
      · rw [Set.indicator_of_mem (by simpa [f, piecewise_eq_of_mem _ _ _ hy] using h),
          Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (by simpa [f, piecewise_eq_of_mem _ _ _ hy] using h),
          Set.indicator_of_notMem h]]
  exact TauCeti.setLIntegral_comp_extChartAt_symm_le_mul_lintegral (I := I) (M := M) c
    Ω.isOpen hΩt hm hρ (s.indicator 1)

/-- **Uniform local chart-pullback gradient bound**: around any `c : M` on a compact boundaryless
`C¹` Riemannian manifold modeled on an inner-product space `E`, there exist `r > 0`, `M_g > 0`,
and a continuous linear chart pullback `T : w1pSub p →L[ℝ] W1p μ (ball (φ c) (r/2)) p` controlling
the Euclidean `L^p` gradient norm by `M_g * (∫ ‖g‖^p dV)^(1/p)`. -/
theorem exists_chartPullback_grad_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (c : M) :
    let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
    have _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ (r : ℝ) (M_g : ℝ), 0 < r ∧ 0 < M_g ∧ ball (extChartAt I c c) r ⊆ (extChartAt I c).target ∧
      ∃ T : w1pSub (I := I) (M := M) p →L[ℝ]
          TauCeti.W1p μ ⟨ball (extChartAt I c c) (r / 2), isOpen_ball⟩ (ENNReal.ofReal p),
        ∀ (u : M → ℝ) (g : (x : M) → TangentSpace I x) (w : w1pSub (I := I) (M := M) p),
          w1pValL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M] u →
          w1pGradL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M]
            (fun x ↦ w1pFrame (I := I) (M := M) x (g x)) →
          TauCeti.W1p.value (T w) =ᵐ[μ.restrict (ball (extChartAt I c c) (r / 2))]
            (fun y ↦ u ((extChartAt I c).symm y)) ∧
          (eLpNorm (TauCeti.W1p.gradient (T w)) (ENNReal.ofReal p)
              (μ.restrict (ball (extChartAt I c c) (r / 2)))).toReal ≤
            M_g * (∫ z, ‖g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) := by
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  have _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  let μ := (Module.finBasis ℝ E).addHaar
  let dV := TauCeti.riemannianVolume I M
  let φ := extChartAt I c
  let pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨_, _, r, hr, hrt, hball⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) c
  let Ω : Opens E := ⟨ball (φ c) (r / 2), isOpen_ball⟩
  have hΩ_sub : closure (Ω : Set E) ⊆ φ.target :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      ((closedBall_subset_ball (half_lt_self hr)).trans hrt)
  have hΩ_cpt : IsCompact (closure (Ω : Set E)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hΩ_t : (Ω : Set E) ⊆ φ.target := subset_closure.trans hΩ_sub
  obtain ⟨T, _, hTw⟩ := exists_chartPullback_clm (I := I) (M := M) (μ := μ) hp c Ω hΩ_cpt hΩ_sub
  have hm_pos : 0 < TauCeti.chartVolumeDensity (I := I) c c / 2 :=
    half_pos (TauCeti.chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c))
  obtain ⟨f, hf_eq, hf_meas, hmap_le⟩ := exists_map_restrict_chartInv_le (I := I) c Ω hΩ_t hm_pos
    fun y hy ↦ (hball y (ball_subset_ball (by linarith) hy)).2.1.le
  have hqmp := QuasiMeasurePreserving.of_map_le_smul hf_meas.aemeasurable hmap_le
  let P : Lp ℝ pE dV →L[ℝ] Lp ℝ pE (μ.restrict (Ω : Set E)) :=
    Lp.compOfMapLeSmul ℝ hf_meas.aemeasurable ENNReal.ofReal_ne_top hmap_le
  let b := stdOrthonormalBasis ℝ E
  have hci : ∀ i, ∃ Ci ≥ (0 : ℝ), ∀ y ∈ closure (Ω : Set E),
      ‖mfderiv 𝓘(ℝ, E) I φ.symm y (b i)‖ ≤ Ci := fun i ↦ by
    have hcont : ContinuousOn (fun y ↦ ‖mfderiv 𝓘(ℝ, E) I φ.symm y (b i)‖)
        (closure (Ω : Set E)) :=
      ((contMDiffOn_extChartAt_symm c).continuousOn_norm_mfderiv le_rfl
        (isOpen_extChartAt_target c) (b i)).mono hΩ_sub
    obtain ⟨_, _, hy₀⟩ := hΩ_cpt.exists_isMaxOn ⟨φ c, subset_closure (mem_ball_self (half_pos hr))⟩
      hcont
    exact ⟨_, norm_nonneg _, fun _ hy ↦ hy₀ hy⟩
  choose Ci hCi0 hCi using hci
  let C_grad : ℝ := ∑ i, Ci i
  have hCgrad0 : 0 ≤ C_grad := Finset.sum_nonneg fun i _ ↦ hCi0 i
  have hgrad_bd : ∀ y ∈ (Ω : Set E), ∀ v : TangentSpace I (φ.symm y),
      ‖chartGradientRep (I := I) c y v‖ ≤ C_grad * ‖v‖ := fun y hy v ↦ by
    let g0 : E := chartGradientRep (I := I) c y v
    by_cases hg0 : g0 = 0
    · rw [show chartGradientRep (I := I) c y v = 0 from hg0, norm_zero]
      exact mul_nonneg hCgrad0 (norm_nonneg v)
    · have hsq : ‖g0‖ ^ 2 ≤ C_grad * ‖v‖ * ‖g0‖ := by
        rw [← real_inner_self_eq_norm_sq, inner_chartGradientRep]
        let L : E →L[ℝ] TangentSpace I (φ.symm y) := mfderiv 𝓘(ℝ, E) I φ.symm y
        have hLw : L g0 = ∑ i, inner ℝ (b i) g0 • L (b i) := by
          conv_lhs => rw [← b.sum_repr' g0]
          rw [map_sum]; simp_rw [map_smul]
        calc inner ℝ v (L g0) ≤ ‖v‖ * ‖L g0‖ := real_inner_le_norm _ _
          _ ≤ ‖v‖ * ∑ i, ‖inner ℝ (b i) g0 • L (b i)‖ := by
              rw [hLw]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
          _ ≤ ‖v‖ * ∑ i, ‖g0‖ * Ci i := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (norm_nonneg _)
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (by simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) g0)
                (hCi i y (subset_closure hy)) (norm_nonneg _) (norm_nonneg _)
          _ = C_grad * ‖v‖ * ‖g0‖ := by rw [← Finset.mul_sum]; ring
      have hpos : 0 < ‖g0‖ := norm_pos_iff.mpr hg0
      nlinarith
  refine ⟨r, ‖P‖ * C_grad + 1, hr, by positivity, hrt, T, fun u g w hwv hwg ↦ ?_⟩
  obtain ⟨hUv, hUg⟩ := hTw u g w hwv hwg
  refine ⟨hUv, ?_⟩
  have hg_mem : MemLp (fun x ↦ ‖g x‖) pE dV :=
    ((hasWeakMGradientLp_iff ..).mp (hasWeakMGradientLp_of_mem_w1pSub hp w hwv hwg)).2.1
  let N : Lp ℝ pE dV := hg_mem.toLp _
  have hP_ae : P (C_grad • N) =ᵐ[μ.restrict (Ω : Set E)] fun y ↦ C_grad * ‖g (φ.symm y)‖ := by
    have h2 : (C_grad • N : Lp ℝ pE dV) =ᵐ[dV] fun x ↦ C_grad * ‖g x‖ := by
      filter_upwards [Lp.coeFn_smul C_grad N, hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]; exact congrArg (C_grad * ·) h2
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hf_meas.aemeasurable ENNReal.ofReal_ne_top
        hmap_le (C_grad • N), hqmp.ae_eq_comp h2, ae_restrict_mem Ω.isOpen.measurableSet]
        with y ha hb hy
    rw [ha, hb, Function.comp_apply, hf_eq y hy]
  have hnorm_le : ‖TauCeti.W1p.gradient (T w)‖ ≤ ‖P (C_grad • N)‖ :=
    Lp.norm_le_norm_of_ae_le <| by
      filter_upwards [hUg, hP_ae, ae_restrict_mem Ω.isOpen.measurableSet] with y ha hb hy
      rw [ha, hb, Real.norm_of_nonneg (mul_nonneg hCgrad0 (norm_nonneg _))]
      exact hgrad_bd y hy _
  have hN_eq : ‖N‖ = (∫ z, ‖g z‖ ^ p ∂dV) ^ (1 / p) := by
    have h1 := lp_norm_rpow_eq_integral hp0 N
    have h2 : ∫ z, ‖N z‖ ^ p ∂dV = ∫ z, ‖g z‖ ^ p ∂dV :=
      integral_congr_ae (hg_mem.coeFn_toLp.mono fun x hx ↦ by
        change ‖(hg_mem.toLp _) x‖ ^ p = ‖g x‖ ^ p
        rw [hx, Real.norm_of_nonneg (norm_nonneg _)])
    rw [h2] at h1; rw [← Real.rpow_rpow_inv (norm_nonneg N) hp0.ne', h1, one_div]
  have hE_nn : 0 ≤ (∫ z, ‖g z‖ ^ p ∂dV) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  calc (eLpNorm (TauCeti.W1p.gradient (T w)) pE (μ.restrict (Ω : Set E))).toReal
      = ‖TauCeti.W1p.gradient (T w)‖ := (Lp.norm_def _).symm
    _ ≤ ‖P‖ * C_grad * (∫ z, ‖g z‖ ^ p ∂dV) ^ (1 / p) := by
        calc ‖TauCeti.W1p.gradient (T w)‖ ≤ ‖P (C_grad • N)‖ := hnorm_le
          _ ≤ ‖P‖ * ‖C_grad • N‖ := P.le_opNorm _
          _ = ‖P‖ * C_grad * (∫ z, ‖g z‖ ^ p ∂dV) ^ (1 / p) := by
              rw [norm_smul, Real.norm_of_nonneg hCgrad0, hN_eq, mul_assoc]
    _ ≤ (‖P‖ * C_grad + 1) * (∫ z, ‖g z‖ ^ p ∂dV) ^ (1 / p) := by nlinarith

/-- **Local-to-global Lipschitz lifting on compact connected boundaryless Riemannian manifolds**:
if `u : M → ℝ` is locally `L`-Lipschitz for `riemannianEDist I` around every point of `M`, then
`u` is globally `L`-Lipschitz for `riemannianEDist I`. -/
theorem lipschitz_of_local_riemannianEDist_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hloc : ∀ c : M, ∃ U : Set M, IsOpen U ∧ c ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, |u a - u b| ≤ L * (riemannianEDist I a b).toReal) :
    ∀ x y : M, |u x - u y| ≤ L * (riemannianEDist I x y).toReal := by
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  intro x y
  rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x y]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := ε / (L + 1)
  have hε'_pos : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt
    I (show dist x y < dist x y + ε' by linarith)
  choose U hU_open hcU hU_bd using hloc
  let γExt : ℝ → M := fun s ↦ γ (Set.projIcc (0 : ℝ) 1 zero_le_one s)
  have hγExt_cont : Continuous γExt :=
    hγ.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun s ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one s).property
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun c : M ↦ (hU_open c).preimage hγExt_cont)
    (fun t _ ↦ mem_iUnion.mpr ⟨γExt t, hcU (γExt t)⟩)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
    subst hm0; linarith [div_pos zero_lt_one hη]
  have hstep_lt : (1 : ℝ) / (m : ℝ) < η := by
    rw [div_lt_iff₀ (by exact_mod_cast hm_pos : (0 : ℝ) < m)]
    linarith [(div_lt_iff₀ hη).mp hm]
  let t (k : ℕ) : ℝ := (k : ℝ) / (m : ℝ)
  have ht_mem (k : ℕ) (hk : k ≤ m) : t k ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity,
      (div_le_one (by exact_mod_cast hm_pos : (0 : ℝ) < m)).mpr (by exact_mod_cast hk)⟩
  have hγExt_eq (k : ℕ) (hk : k ≤ m) : γExt (t k) = γ (t k) := by
    simp only [γExt, Set.projIcc_of_mem zero_le_one (ht_mem k hk)]
  have hpiece : ∀ k < m, |u (γ (t k)) - u (γ (t (k + 1)))| ≤
      L * (pathELength I γ (t k) (t (k + 1))).toReal := fun k hk ↦ by
    obtain ⟨c, hc⟩ := hleb (t k) (ht_mem k hk.le)
    have hk_in : γ (t k) ∈ U c := by rw [← hγExt_eq k hk.le]; exact hc (mem_ball_self hη)
    have hk1_in : γ (t (k + 1)) ∈ U c := by
      rw [← hγExt_eq (k + 1) hk]; refine hc (mem_ball.mpr ?_)
      rw [Real.dist_eq, show t (k + 1) - t k = 1 / (m : ℝ) by
        dsimp only [t]; push_cast
        field_simp [(by exact_mod_cast hm_pos.ne' : (m : ℝ) ≠ 0)]; ring,
        abs_of_pos (by positivity)]
      exact hstep_lt
    have htk_le : t k ≤ t (k + 1) := by dsimp only [t]; gcongr; exact_mod_cast Nat.le_succ k
    have hle2 : riemannianEDist I (γ (t k)) (γ (t (k + 1))) ≤
        pathELength I γ (t k) (t (k + 1)) :=
      riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc (ht_mem k hk.le).1 (ht_mem (k + 1) hk).2)) rfl rfl htk_le
    have hfin : pathELength I γ (t k) (t (k + 1)) ≠ ⊤ :=
      ((pathELength_mono (ht_mem k hk.le).1 (ht_mem (k + 1) hk).2).trans_lt
        (hlen.trans_le le_top)).ne
    exact (hU_bd c _ hk_in _ hk1_in).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hle2) hL)
  have hsum_len : ∀ k ≤ m,
      ∑ j ∈ Finset.range k, pathELength I γ (t j) (t (j + 1)) = pathELength I γ 0 (t k) := by
    intro k hk; induction k with
    | zero => simp [t, pathELength_eq_lintegral_mfderiv_Ioo]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      exact pathELength_add (ht_mem k (Nat.le_of_succ_le hk)).1
        (by dsimp only [t]; gcongr; exact_mod_cast Nat.le_succ k)
  have hsum_abs : ∀ k ≤ m,
      |u (γ 0) - u (γ (t k))| ≤ ∑ j ∈ Finset.range k, |u (γ (t j)) - u (γ (t (j + 1)))| := by
    intro k hk; induction k with
    | zero => simp [t]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [abs_sub_le (u (γ 0)) (u (γ (t k))) (u (γ (t (k + 1)))), ih (Nat.le_of_succ_le hk)]
  have htm : t m = 1 := div_self (by exact_mod_cast hm_pos.ne')
  have hfin_j : ∀ j ∈ Finset.range m, pathELength I γ (t j) (t (j + 1)) ≠ ⊤ := fun j hj ↦ by
    have hjlt : j < m := Finset.mem_range.mp hj
    exact ((pathELength_mono (ht_mem j hjlt.le).1 (ht_mem (j + 1) hjlt).2).trans_lt
      (hlen.trans_le le_top)).ne
  have hlen_real : (pathELength I γ 0 1).toReal ≤ dist x y + ε' := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen.le
    rwa [ENNReal.toReal_ofReal (by linarith [dist_nonneg (x := x) (y := y)])] at h1
  have hLε : L * ε' ≤ ε := by
    dsimp only [ε']; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  calc |u x - u y| = |u (γ 0) - u (γ (t m))| := by rw [hγ0, htm, hγ1]
    _ ≤ ∑ j ∈ Finset.range m, L * (pathELength I γ (t j) (t (j + 1))).toReal :=
        (hsum_abs m le_rfl).trans (Finset.sum_le_sum fun j hj ↦ hpiece j (Finset.mem_range.mp hj))
    _ = L * (pathELength I γ 0 1).toReal := by
        rw [← Finset.mul_sum, ← ENNReal.toReal_sum hfin_j, hsum_len m le_rfl, htm]
    _ ≤ L * dist x y + ε := by linarith [mul_le_mul_of_nonneg_left hlen_real hL]

end ChartMetricAndPullback

end RiemannianManifold

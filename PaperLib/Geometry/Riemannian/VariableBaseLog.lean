/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BallLogarithm
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Variable-Base Exponential Diffeomorphism, Semicontinuity, and Log Regularity

This module develops the variable-base theory of normal neighborhoods, the pointwise injectivity
radius `TauCeti.Manifold.injectivityRadiusAt`, and the canonical Riemannian ball logarithm
`RiemannianGeometry.riemannianBallLog`:

1. **Variable-base local diffeomorphism**: on any smooth boundaryless finite-dimensional Hausdorff
   Riemannian manifold `M`, the tangent-bundle exponential map `(x, v) ↦ (x, exp_x v)` is a `C^∞`
   local diffeomorphism at every `(p, v₀)` with `v₀ ∈ injectivityBall I M p`
   (`RiemannianGeometry.isLocalDiffeomorphAt_prodMk_proj_riemannianExp`).
2. **Compact-neighborhood open-set injectivity**: a continuous map into a Hausdorff space that is
   injective on a compact set `K` and locally injective and continuous around every point of `K` is
   injective on an open neighborhood of `K`
   (`RiemannianGeometry.exists_isOpen_superset_injOn_of_isCompact`).
3. **Openness of normal-ball radii and lower semicontinuity**: on a complete boundaryless smooth
   Riemannian manifold, whenever `ENNReal.ofReal r < injectivityRadiusAt I M p` (`0 < r`), there
   exist `s₁ > r` and an open neighborhood `U` of `p` on which `Metric.ball 0 s₁` is a normal domain
   and `ENNReal.ofReal s₁ ≤ injectivityRadiusAt I M x`
   (`RiemannianGeometry.exists_mem_nhds_forall_isNormalDomain_ball_of_lt`). Consequently,
   `TauCeti.Manifold.injectivityRadiusAt` is lower semicontinuous
   (`RiemannianGeometry.lowerSemicontinuous_injectivityRadiusAt`).
4. **Joint smoothness and continuity of the variable-base logarithm**: on product neighborhoods
   `U ×ˢ Metric.ball p r` (`RiemannianGeometry.exists_isOpen_nhds_contMDiffOn_riemannianBallLog`)
   and at every `(p, q)` with `q ∈ Metric.eball p (injectivityRadiusAt I M p)`, the map
   `(x, y) ↦ ⟨x, riemannianBallLog I M x y⟩` into `TangentBundle I M` is `C^∞` smooth and
   jointly continuous (`RiemannianGeometry.contMDiffAt_riemannianBallLog_prod`,
   `RiemannianGeometry.continuousAt_riemannianBallLog_prod`), as are its coordinate representations
   in any smooth local orthonormal frame or normal orthonormal frame
   (`RiemannianGeometry.contMDiffAt_normalOrthonormalFrame_riemannianBallLog_prod`,
   `RiemannianGeometry.continuousAt_normalOrthonormalFrame_riemannianBallLog_prod`).
5. **Almost-everywhere convergence and Karcher optimality limits**: if a finite measure `P` is
   supported `P`-a.e. in `Metric.ball p r` (`ENNReal.ofReal r < injectivityRadiusAt I M p`) and
   `u k → p`, then `P`-a.e. `x` eventually lies in
   `Metric.eball (u k) (injectivityRadiusAt I M (u k))` with converging orthonormal-frame logarithm
   coordinates, and vanishing Karcher gradients `∫ x, riemannianBallLog I M (u k) x ∂P = 0` pass to
   the limit `∫ x, riemannianBallLog I M p x ∂P = 0`
   (`RiemannianGeometry.integral_riemannianBallLog_eq_zero_of_tendsto`).

## Main declarations

* `RiemannianGeometry.isLocalDiffeomorphAt_prodMk_proj_riemannianExp`
* `RiemannianGeometry.exists_isOpen_superset_injOn_of_isCompact`
* `RiemannianGeometry.exists_mem_nhds_forall_isNormalDomain_ball_of_lt`
* `RiemannianGeometry.lowerSemicontinuous_injectivityRadiusAt`
* `RiemannianGeometry.ball_subset_eball_injectivityRadiusAt_of_le`
* `RiemannianGeometry.exists_isOpen_nhds_contMDiffOn_riemannianBallLog`
* `RiemannianGeometry.contMDiffAt_riemannianBallLog_prod`
* `RiemannianGeometry.continuousAt_riemannianBallLog_prod`
* `TauCeti.Manifold.IsNormalDomain.normalOrthonormalBasis`
* `TauCeti.Manifold.IsNormalDomain.normalOrthonormalBasis_apply`
* `TauCeti.Manifold.IsNormalDomain.normalOrthonormalBasis_repr_apply`
* `TauCeti.Manifold.IsNormalDomain.normalOrthonormalBasis_self`
* `TauCeti.Manifold.IsNormalDomain.isLocalFrameOn_normalOrthonormalBasis`
* `RiemannianGeometry.contMDiffAt_orthonormalBasis_riemannianBallLog_prod`
* `RiemannianGeometry.continuousAt_orthonormalBasis_riemannianBallLog_prod`
* `RiemannianGeometry.contMDiffAt_normalOrthonormalFrame_riemannianBallLog_prod`
* `RiemannianGeometry.continuousAt_normalOrthonormalFrame_riemannianBallLog_prod`
* `RiemannianGeometry.ae_eventually_mem_eball_and_tendsto_orthonormalBasis_riemannianBallLog`
* `RiemannianGeometry.ae_eventually_mem_eball_and_tendsto_normalOrthonormalFrame_riemannianBallLog`
* `RiemannianGeometry.integral_riemannianBallLog_eq_zero_of_tendsto`
* `RiemannianGeometry.integral_riemannianBallLog_eq_zero_of_isLocalMin_dist_sq_tendsto`

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3 and Ch. 13, §2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 6 & 10.
* H. Karcher, *Riemannian center of mass and mollifier smoothing*, Comm. Pure Appl. Math. 30
  (1977), 509–541.
* Meshal Abuqrais, Davide Pigoli, *A Riemannian covariance for manifold-valued data*,
  arXiv:2410.06164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace RiemannianGeometry

section VariableBaseLocalDiffeo

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Variable-base exponential local diffeomorphism.** The map `(x, v) ↦ (x, exp_x v)` from the
tangent bundle to `M × M` is a `C^∞` local diffeomorphism at every `(p, v₀)` with
`v₀ ∈ injectivityBall I M p`. -/
theorem isLocalDiffeomorphAt_prodMk_proj_riemannianExp
    {p : M} {v₀ : TangentSpace I p} (hv₀ : v₀ ∈ injectivityBall I M p) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)) ⟨p, v₀⟩ := by
  set F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.snd)
  set e := trivializationAt E (TangentSpace I) p
  have hp_base : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  have hp_src : (⟨p, v₀⟩ : TangentBundle I M) ∈ e.source := e.mem_source.2 hp_base
  set w₀ : E := (e ⟨p, v₀⟩).2
  have hz₀_tgt : (p, w₀) ∈ e.target := e.mem_target.2 hp_base
  have he_eq : e ⟨p, v₀⟩ = (p, w₀) := Prod.ext (e.coe_fst hp_src) rfl
  have he_symm_z₀ : e.toOpenPartialHomeomorph.symm (p, w₀) = ⟨p, v₀⟩ := by
    rw [← he_eq]
    exact e.left_inv hp_src
  have hsymm : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, E)) I.tangent ∞
      e.toOpenPartialHomeomorph.symm (p, w₀) :=
    e.isLocalDiffeomorphAt_symm hz₀_tgt
  rw [← he_symm_z₀, ← hsymm.comp_iff_right]
  set G : M × E → M × M := F ∘ e.toOpenPartialHomeomorph.symm
  set U_exp : Set (TangentBundle I M) := {z | z.snd ∈ expDomain I M z.proj}
  set W : Set (M × E) := e.target ∩ e.toOpenPartialHomeomorph.symm ⁻¹' U_exp
  have hW_open : IsOpen W :=
    e.toOpenPartialHomeomorph.continuousOn_symm.isOpen_inter_preimage
      e.open_target isOpen_setOfPred_mem_expDomain
  have hz₀_W : (p, w₀) ∈ W := by
    refine ⟨hz₀_tgt, ?_⟩
    rw [mem_preimage, he_symm_z₀]
    exact (isNormalDomain_injectivityBall p).subset_expDomain hv₀
  have hG_smooth : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ G W :=
    contMDiffOn_prodMk_proj_riemannianExp.comp (e.contMDiffOn_symm.mono inter_subset_left)
      fun _ hz ↦ hz.2
  have hG_diff : MDifferentiableAt (I.prod 𝓘(ℝ, E)) (I.prod I) G (p, w₀) :=
    (hG_smooth.contMDiffAt (hW_open.mem_nhds hz₀_W)).mdifferentiableAt (by simp)
  set G₁ : M × E → M := fun z ↦ (G z).1
  set G₂ : M × E → M := fun z ↦ (G z).2
  have hG₁ : MDifferentiableAt (I.prod 𝓘(ℝ, E)) I G₁ (p, w₀) :=
    mdifferentiableAt_fst.comp (p, w₀) hG_diff
  have hG₂ : MDifferentiableAt (I.prod 𝓘(ℝ, E)) I G₂ (p, w₀) :=
    mdifferentiableAt_snd.comp (p, w₀) hG_diff
  have hG_prod : G = fun z ↦ (G₁ z, G₂ z) := rfl
  have hG₁_eq : G₁ =ᶠ[𝓝 (p, w₀)] Prod.fst := by
    filter_upwards [e.open_target.mem_nhds hz₀_tgt] with z hz
    have hzs : e.toOpenPartialHomeomorph.symm z ∈ e.source := e.map_target hz
    change (e.toOpenPartialHomeomorph (e.toOpenPartialHomeomorph.symm z)).1 = z.1
    rw [e.toOpenPartialHomeomorph.right_inv hz]
  let L_fib : E ≃L[ℝ] TangentSpace I p := (e.continuousLinearEquivAt ℝ p hp_base).symm
  have hL_apply : ∀ w : E, L_fib w = e.symm p w :=
    congrFun (e.continuousLinearEquivAt_symm_apply ℝ p hp_base)
  have hL_w₀ : L_fib w₀ = v₀ := by
    have hw₀' : w₀ = e.continuousLinearEquivAt ℝ p hp_base v₀ := by
      rw [e.coe_continuousLinearEquivAt_eq hp_base,
        e.continuousLinearMapAt_apply_of_mem ℝ hp_base v₀]
    rw [hw₀', ContinuousLinearEquiv.symm_apply_apply]
  have hg_eq : (fun w : E ↦ G₂ (p, w)) = riemannianExp I M p ∘ L_fib := by
    funext w
    have hmem : (p, w) ∈ e.target := e.mem_target.2 hp_base
    change riemannianExp I M (e.toOpenPartialHomeomorph.symm (p, w)).proj
      (e.toOpenPartialHomeomorph.symm (p, w)).snd = riemannianExp I M p (L_fib w)
    rw [← e.mk_symm hp_base w, hL_apply w]
  have hexp_loc : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞
      (riemannianExp I M p) (L_fib w₀) := by
    rw [hL_w₀]
    exact (isNormalDomain_injectivityBall p).isLocalDiffeomorphOn ⟨v₀, hv₀⟩
  have hg_loc : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (fun w : E ↦ G₂ (p, w)) w₀ := by
    rw [hg_eq]
    have hL_loc : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) ∞ L_fib w₀ :=
      L_fib.toDiffeomorph.isLocalDiffeomorph w₀
    exact hL_loc.comp (hg := hexp_loc)
  obtain ⟨B, hB⟩ := hg_loc.isInvertible_mfderiv (by simp)
  set e_dom := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, E)) (p, w₀)
  set e_cod := tangentSpaceProdEquiv (I := I) (J := I) (G (p, w₀))
  set D₂ := mfderiv (I.prod 𝓘(ℝ, E)) I G₂ (p, w₀)
  let A : TangentSpace I p →L[ℝ] TangentSpace I (G (p, w₀)).2 :=
    D₂.comp (e_dom.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (TangentSpace I p) (TangentSpace 𝓘(ℝ, E) w₀)))
  have hB_eq : ∀ u₂ : TangentSpace 𝓘(ℝ, E) w₀, B u₂ = D₂ (e_dom.symm (0, u₂)) := by
    intro u₂
    have hmk : HasMFDerivAt 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E)) (fun x : E ↦ (p, x)) w₀
        ((0 : TangentSpace 𝓘(ℝ, E) w₀ →L[ℝ] TangentSpace I p).prod
          (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) w₀))) :=
      (hasMFDerivAt_const p w₀).prodMk (hasMFDerivAt_id w₀)
    have hcomp : mfderiv 𝓘(ℝ, E) I (fun x : E ↦ G₂ (p, x)) w₀ u₂ =
        D₂ (mfderiv 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E)) (fun x : E ↦ (p, x)) w₀ u₂) :=
      mfderiv_comp_apply w₀ hG₂ hmk.mdifferentiableAt u₂
    have hmk_val : mfderiv 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E)) (fun x : E ↦ (p, x)) w₀ u₂ =
        e_dom.symm (0, u₂) := by
      apply e_dom.injective
      rw [e_dom.apply_symm_apply, hmk.mfderiv, tangentSpaceProdEquiv_apply]
      rfl
    change (B : TangentSpace 𝓘(ℝ, E) w₀ →L[ℝ] TangentSpace I (G₂ (p, w₀))) u₂ =
      D₂ (e_dom.symm (0, u₂))
    rw [hB]
    exact hcomp.trans (congrArg D₂ hmk_val)
  let S : (TangentSpace I p × TangentSpace 𝓘(ℝ, E) w₀) ≃L[ℝ]
      (TangentSpace I (G (p, w₀)).1 × TangentSpace I (G (p, w₀)).2) :=
    (tangentSpaceCast I p (G₁ (p, w₀))).skewProd B A
  refine isLocalDiffeomorphAt_of_mfderiv_eq hG_smooth hW_open hz₀_W
    BoundarylessManifold.isInteriorPoint (by simp) (e := (e_dom.trans S).trans e_cod.symm) ?_
  refine ContinuousLinearMap.ext fun u ↦ e_cod.injective ?_
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := e_dom.symm.surjective u
  have hS_app : e_cod (((e_dom.trans S).trans e_cod.symm) (e_dom.symm (u₁, u₂))) =
      (tangentSpaceCast I p (G₁ (p, w₀)) u₁, B u₂ + A u₁) := by
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact (tangentSpaceCast I p (G₁ (p, w₀))).skewProd_apply B A (u₁, u₂)
  have hG_app : e_cod (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod I) G (p, w₀) (e_dom.symm (u₁, u₂))) =
      (mfderiv (I.prod 𝓘(ℝ, E)) I G₁ (p, w₀) (e_dom.symm (u₁, u₂)),
       D₂ (e_dom.symm (u₁, u₂))) := by
    rw [tangentSpaceProdEquiv_apply, hG_prod, mfderiv_prodMk hG₁ hG₂]
    rfl
  rw [ContinuousLinearEquiv.coe_coe, hS_app, hG_app]
  refine Prod.ext ?_ ?_
  · dsimp only
    have hG₁_der := DFunLike.congr_fun
      (hG₁_eq.mfderiv_eq (I := I.prod 𝓘(ℝ, E)) (I' := I)) (e_dom.symm (u₁, u₂))
    rw [hG₁_der, (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, E)) (p, w₀)).mfderiv]
    refine congrArg (tangentSpaceCast I p (G₁ (p, w₀))) ?_
    exact (congrArg Prod.fst
      (tangentSpaceProdEquiv_symm_apply (I := I) (J := 𝓘(ℝ, E)) (p, w₀) (u₁, u₂))).symm
  · dsimp only
    have hsplit : e_dom.symm (u₁, u₂) = e_dom.symm (u₁, 0) + e_dom.symm (0, u₂) := by
      rw [← map_add]
      congr 1
      ext <;> simp
    rw [hsplit, map_add, add_comm, hB_eq u₂]
    rfl

end VariableBaseLocalDiffeo

section CompactInjectivity

/-- If a map `f : X → Y` into a Hausdorff space is injective on a compact set `K` and each point
of `K` admits an open neighborhood on which `f` is injective and continuous, then `f` is injective
on an open superset of `K`. -/
theorem exists_isOpen_superset_injOn_of_isCompact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {K : Set X} (hK : IsCompact K) (hinj : InjOn f K)
    (hloc : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U ∧ ContinuousOn f U) :
    ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ InjOn f O := by
  have hcont : ∀ x ∈ K, ContinuousAt f x := fun x hx ↦ by
    obtain ⟨U, hUo, hxU, -, hUc⟩ := hloc x hx
    exact hUc.continuousAt (hUo.mem_nhds hxU)
  have hnhds : ∀ x ∈ K, ∃ u ∈ 𝓝 x, InjOn f u := fun x hx ↦ by
    obtain ⟨U, hUo, hxU, hUi, -⟩ := hloc x hx
    exact ⟨U, hUo.mem_nhds hxU, hUi⟩
  exact hinj.exists_isOpen_superset hK hcont hnhds

end CompactInjectivity

section InjectivityRadiusSemicontinuity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

include I in
omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem exists_compact_nhds_manifold (p : M) :
    ∃ K₀ : Set M, IsCompact K₀ ∧ K₀ ∈ 𝓝 p := by
  let e := extChartAt I p
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := I) p)
    (e p) (mem_extChartAt_target (I := I) p)
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hcball : Metric.closedBall (e p) δ' ⊆ e.target :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  refine ⟨e.symm '' Metric.closedBall (e p) δ',
    (isCompact_closedBall (e p) δ').image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) p).mono hcball), ?_⟩
  refine mem_of_superset
    ((isOpen_extChartAt_preimage' (I := I) p Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source (I := I) p, Metric.mem_ball_self hδ'⟩) ?_
  rintro x ⟨hx_src, hx_ball⟩
  refine ⟨e x, Metric.ball_subset_closedBall hx_ball, e.left_inv hx_src⟩

/-- **Openness of normal-ball radii.** If `0 < r` and
`ENNReal.ofReal r < injectivityRadiusAt I M p`, there exist `s₁ > r` and an open neighborhood `U`
of `p` such that for all `x ∈ U`, `Metric.ball 0 s₁` is a normal domain at `x` and
`ENNReal.ofReal s₁ ≤ injectivityRadiusAt I M x`. -/
theorem exists_mem_nhds_forall_isNormalDomain_ball_of_lt
    {p : M} {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p) :
    ∃ s₁ > r, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, IsNormalDomain I M x (Metric.ball 0 s₁) ∧
        ENNReal.ofReal s₁ ≤ injectivityRadiusAt I M x := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨R, hrR, hRlt⟩ := exists_radius_btwn_of_lt hr hlt
  set s₁ : ℝ := (r + R) / 2
  have hrs₁ : r < s₁ := by dsimp [s₁]; linarith
  have hs₁R : s₁ < R := by dsimp [s₁]; linarith
  have hs₁_pos : 0 < s₁ := hr.trans hrs₁
  set F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.snd)
  set O : Set (TangentBundle I M) :=
    {z | IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F z} ∩ {z | z.snd ∈ expDomain I M z.proj}
  have hO_open : IsOpen O :=
    (isOpen_iff_mem_nhds.mpr fun _ (hz : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F _) ↦
      hz.eventually).inter isOpen_setOfPred_mem_expDomain
  have hp_O : ∀ v : TangentSpace I p, ‖v‖ ≤ R → (⟨p, v⟩ : TangentBundle I M) ∈ O := by
    intro v hv
    have hv_inj : v ∈ injectivityBall I M p :=
      closedBall_subset_injectivityBall_of_lt hRlt (mem_closedBall_zero_iff.mpr hv)
    exact ⟨isLocalDiffeomorphAt_prodMk_proj_riemannianExp hv_inj,
      (isNormalDomain_injectivityBall p).subset_expDomain hv_inj⟩
  set K_p : Set (TangentBundle I M) :=
    (TotalSpace.mk p : TangentSpace I p → TangentBundle I M) '' Metric.closedBall 0 s₁
  have hKp_compact : IsCompact K_p :=
    (isCompact_closedBall (0 : TangentSpace I p) s₁).image
      (contMDiff_totalSpaceMk (n := 0) (𝕜 := ℝ) (F := E) (E := TangentSpace I)
        (IB := I) p).continuous
  have hKp_inj : InjOn F K_p := by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hF
    rw [mem_closedBall_zero_iff] at hv₁ hv₂
    have hv₁_inj : v₁ ∈ injectivityBall I M p :=
      closedBall_subset_injectivityBall_of_lt hRlt
        (mem_closedBall_zero_iff.mpr (hv₁.trans hs₁R.le))
    have hv₂_inj : v₂ ∈ injectivityBall I M p :=
      closedBall_subset_injectivityBall_of_lt hRlt
        (mem_closedBall_zero_iff.mpr (hv₂.trans hs₁R.le))
    have hexp : riemannianExp I M p v₁ = riemannianExp I M p v₂ := congrArg Prod.snd hF
    rw [(isNormalDomain_injectivityBall p).injOn hv₁_inj hv₂_inj hexp]
  have hKp_loc : ∀ z ∈ K_p, IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F z := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    exact (hp_O v (hv.trans hs₁R.le)).1
  obtain ⟨W_inj, hW_open, hKp_sub, hW_inj, -⟩ :=
    hKp_inj.exists_isOpen_superset_isLocalDiffeomorphOn hKp_compact hKp_loc
  obtain ⟨K₀, hK₀_compact, hK₀_nhds⟩ := exists_compact_nhds_manifold (I := I) p
  set C₁ : Set (TangentBundle I M) := {z : TangentBundle I M | z.proj ∈ K₀ ∧ ‖z.snd‖ ≤ s₁}
  have hC₁_compact : IsCompact C₁ := hK₀_compact.norm_le_bundle s₁
  set bad : Set M := TotalSpace.proj '' (C₁ \ (O ∩ W_inj))
  have hbad_closed : IsClosed bad :=
    ((hC₁_compact.diff (hO_open.inter hW_open)).image
      (FiberBundle.continuous_proj E (TangentSpace I))).isClosed
  have hp_not_bad : p ∉ bad := by
    rintro ⟨⟨x, v⟩, ⟨⟨_, hv_norm⟩, hnot⟩, hproj⟩
    change x = p at hproj
    subst hproj
    have hv_mem : (⟨x, v⟩ : TangentBundle I M) ∈ K_p :=
      ⟨v, mem_closedBall_zero_iff.mpr hv_norm, rfl⟩
    exact hnot ⟨hp_O v (hv_norm.trans hs₁R.le), hKp_sub hv_mem⟩
  refine ⟨s₁, hrs₁, interior K₀ \ bad, isOpen_interior.sdiff hbad_closed,
    ⟨mem_interior_iff_mem_nhds.mpr hK₀_nhds, hp_not_bad⟩, fun x hx ↦ ?_⟩
  have hmem : ∀ v : TangentSpace I x, ‖v‖ ≤ s₁ → (⟨x, v⟩ : TangentBundle I M) ∈ O ∩ W_inj := by
    intro v hv
    by_contra hnot
    exact hx.2 ⟨⟨x, v⟩, ⟨⟨interior_subset hx.1, hv⟩, hnot⟩, rfl⟩
  have hnorm : IsNormalDomain I M x (Metric.ball 0 s₁) := by
    refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hs₁_pos,
      (convex_ball 0 s₁).starConvex (Metric.mem_ball_self hs₁_pos), ?_, ?_, ?_⟩
    · intro v hv
      exact (hmem v (mem_ball_zero_iff.mp hv).le).1.2
    · intro v hv w hw hexp
      have hv_mem := (hmem v (mem_ball_zero_iff.mp hv).le).2
      have hw_mem := (hmem w (mem_ball_zero_iff.mp hw).le).2
      have hFeq : F (⟨x, v⟩ : TangentBundle I M) = F ⟨x, w⟩ := Prod.ext rfl hexp
      exact TotalSpace.mk_inj.mp (hW_inj hv_mem hw_mem hFeq)
    · rintro ⟨v, hv⟩
      have hzv := (hmem v (mem_ball_zero_iff.mp hv).le).1
      exact isLocalDiffeomorphAt_riemannianExp_of_prodMk hzv.2 hzv.1
  exact ⟨hnorm, (isNormalDomain_ball_iff x s₁).mp hnorm |>.2⟩

/-- **Lower semicontinuity of the pointwise injectivity radius.** -/
theorem lowerSemicontinuous_injectivityRadiusAt :
    LowerSemicontinuous (injectivityRadiusAt I M) := by
  intro p y hy
  rcases eq_or_ne y 0 with rfl | hy0
  · exact Filter.Eventually.of_forall fun x ↦ zero_lt_injectivityRadiusAt x
  · have hy_pos : 0 < y := pos_iff_ne_zero.mpr hy0
    have hy_top : y ≠ ⊤ := ne_top_of_lt hy
    set r : ℝ := y.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hy0 hy_top
    have hy_eq : ENNReal.ofReal r = y := ENNReal.ofReal_toReal hy_top
    obtain ⟨s₁, hrs₁, U, hUo, hpU, hU⟩ :=
      exists_mem_nhds_forall_isNormalDomain_ball_of_lt hr_pos (hy_eq ▸ hy)
    have hs₁_pos : 0 < s₁ := hr_pos.trans hrs₁
    filter_upwards [hUo.mem_nhds hpU] with x hx
    calc y = ENNReal.ofReal r := hy_eq.symm
      _ < ENNReal.ofReal s₁ := (ENNReal.ofReal_lt_ofReal_iff hs₁_pos).mpr hrs₁
      _ ≤ injectivityRadiusAt I M x := (hU x hx).2

end InjectivityRadiusSemicontinuity

section VariableBaseLog

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
/-- If `ENNReal.ofReal s₁ ≤ injectivityRadiusAt I M x` and `x ∈ Metric.ball p ((s₁ - r) / 2)`,
then `Metric.ball p r ⊆ Metric.eball x (injectivityRadiusAt I M x)`. -/
theorem ball_subset_eball_injectivityRadiusAt_of_le
    {p x : M} {r s₁ : ℝ} (hs₁ : ENNReal.ofReal s₁ ≤ injectivityRadiusAt I M x)
    (hx : x ∈ Metric.ball p ((s₁ - r) / 2)) :
    Metric.ball p r ⊆ Metric.eball x (injectivityRadiusAt I M x) := by
  intro y hy
  rw [Metric.mem_ball] at hx hy
  have hxp0 : 0 ≤ dist x p := dist_nonneg
  have hdist : dist x y < s₁ := by
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = dist x p + dist y p := by rw [dist_comm p y]
      _ < (s₁ - r) / 2 + r := add_lt_add hx hy
      _ = (r + s₁) / 2 := by ring
      _ < s₁ := by linarith
  rw [Metric.mem_eball, edist_comm, edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hdist)).mpr hdist |>.trans_le hs₁

omit [FiniteDimensional ℝ E] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem ball_subset_eball_ofReal_of_mem_ball
    {p x : M} {r s₁ : ℝ} (hx : x ∈ Metric.ball p ((s₁ - r) / 2)) :
    Metric.ball p r ⊆ Metric.eball x (ENNReal.ofReal s₁) := by
  intro y hy
  rw [Metric.mem_ball] at hx hy
  have hxp0 : 0 ≤ dist x p := dist_nonneg
  have hdist : dist x y < s₁ := by
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = dist x p + dist y p := by rw [dist_comm p y]
      _ < (s₁ - r) / 2 + r := add_lt_add hx hy
      _ = (r + s₁) / 2 := by ring
      _ < s₁ := by linarith
  rw [Metric.mem_eball, edist_comm, edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hdist)).mpr hdist

/-- **Joint smoothness of the variable-base Riemannian logarithm on product neighborhoods.**
Given `p : M` and `0 < r` with `ENNReal.ofReal r < injectivityRadiusAt I M p`, there exist `s₁ > r`
and an open neighborhood `U` of `p` such that:
1. for all `x ∈ U`, `IsNormalDomain I M x (Metric.ball 0 s₁)`,
   `ENNReal.ofReal s₁ ≤ injectivityRadiusAt I M x`, and
   `Metric.ball p r ⊆ Metric.eball x (injectivityRadiusAt I M x)`;
2. `(q : M × M) ↦ (⟨q.1, riemannianBallLog I M q.1 q.2⟩ : TangentBundle I M)` is `C^∞` smooth on
   `U ×ˢ Metric.ball p r`. -/
theorem exists_isOpen_nhds_contMDiffOn_riemannianBallLog
    {p : M} {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p) :
    ∃ s₁ > r, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      (∀ x ∈ U, IsNormalDomain I M x (Metric.ball 0 s₁) ∧
        ENNReal.ofReal s₁ ≤ injectivityRadiusAt I M x ∧
        Metric.ball p r ⊆ Metric.eball x (injectivityRadiusAt I M x)) ∧
      ContMDiffOn (I.prod I) I.tangent ∞
        (fun q : M × M ↦ (⟨q.1, riemannianBallLog I M q.1 q.2⟩ : TangentBundle I M))
        (U ×ˢ Metric.ball p r) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨s₁, hrs₁, U₀, hU₀_open, hpU₀, hU₀⟩ :=
    exists_mem_nhds_forall_isNormalDomain_ball_of_lt hr hlt
  set δ : ℝ := (s₁ - r) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hrs₁)
  set U : Set M := U₀ ∩ Metric.ball p δ
  have hU_open : IsOpen U := hU₀_open.inter Metric.isOpen_ball
  have hpU : p ∈ U := ⟨hpU₀, Metric.mem_ball_self hδ⟩
  have hU_prop : ∀ x ∈ U, IsNormalDomain I M x (Metric.ball 0 s₁) ∧
      ENNReal.ofReal s₁ ≤ injectivityRadiusAt I M x ∧
      Metric.ball p r ⊆ Metric.eball x (injectivityRadiusAt I M x) := fun x hx ↦
    ⟨(hU₀ x hx.1).1, (hU₀ x hx.1).2,
      ball_subset_eball_injectivityRadiusAt_of_le (hU₀ x hx.1).2 hx.2⟩
  refine ⟨s₁, hrs₁, U, hU_open, hpU, hU_prop, ?_⟩
  set F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.snd)
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  have hy₀_eball : y₀ ∈ Metric.eball x₀ (injectivityRadiusAt I M x₀) :=
    (hU_prop x₀ hx₀).2.2 hy₀
  set v₀ : TangentSpace I x₀ := riemannianBallLog I M x₀ y₀
  have hv₀_mem : v₀ ∈ injectivityBall I M x₀ := riemannianBallLog_mem hy₀_eball
  have hv₀_norm : ‖v₀‖ < s₁ := by
    rw [← dist_eq_norm_riemannianBallLog hy₀_eball]
    have hy₀_s₁ := ball_subset_eball_ofReal_of_mem_ball hx₀.2 hy₀
    rw [Metric.mem_eball, edist_comm, edist_dist] at hy₀_s₁
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt
      (by
        have h1 := Metric.mem_ball.mp hx₀.2
        have h2 := Metric.mem_ball.mp hy₀
        calc dist x₀ y₀ ≤ dist x₀ p + dist p y₀ := dist_triangle x₀ p y₀
          _ = dist x₀ p + dist y₀ p := by rw [dist_comm p y₀]
          _ < δ + r := add_lt_add h1 h2
          _ = (r + s₁) / 2 := by dsimp [δ]; ring
          _ < s₁ := by linarith))).mp hy₀_s₁
  have hF_loc : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F ⟨x₀, v₀⟩ :=
    isLocalDiffeomorphAt_prodMk_proj_riemannianExp hv₀_mem
  set φ := hF_loc.localInverse
  have hφ_src : φ.source ∈ 𝓝 (x₀, y₀) := by
    have hmem : F ⟨x₀, v₀⟩ ∈ φ.source := hF_loc.localInverse_mem_source
    have hF_eq : F ⟨x₀, v₀⟩ = (x₀, y₀) :=
      Prod.ext rfl (riemannianExp_riemannianBallLog hy₀_eball)
    rw [hF_eq] at hmem
    exact hF_loc.localInverse_open_source.mem_nhds hmem
  have hφ_smooth : ContMDiffAt (I.prod I) I.tangent ∞ φ (x₀, y₀) := by
    have hmem : F ⟨x₀, v₀⟩ = (x₀, y₀) :=
      Prod.ext rfl (riemannianExp_riemannianBallLog hy₀_eball)
    simpa only [hmem] using hF_loc.contMDiffAt_localInverse
  have hφ_norm : ∀ᶠ z in 𝓝 (x₀, y₀), ‖(φ z).snd‖ < s₁ := by
    have hcont : ContinuousAt (fun z : M × M ↦ ‖(φ z).snd‖) (x₀, y₀) :=
      (TauCeti.continuous_norm_bundle E (TangentSpace I)).continuousAt.comp
        hφ_smooth.continuousAt
    have hval : ‖(φ (x₀, y₀)).snd‖ < s₁ := by
      have hF_eq : F ⟨x₀, v₀⟩ = (x₀, y₀) :=
        Prod.ext rfl (riemannianExp_riemannianBallLog hy₀_eball)
      have hleft : φ (x₀, y₀) = ⟨x₀, v₀⟩ := by
        rw [← hF_eq]
        exact hF_loc.localInverse_left_inv hF_loc.localInverse_mem_target
      rw [hleft]
      exact hv₀_norm
    exact hcont.eventually (Iio_mem_nhds hval)
  have hprod_nhds : (U ×ˢ Metric.ball p r) ∈ 𝓝 (x₀, y₀) :=
    (hU_open.prod Metric.isOpen_ball).mem_nhds ⟨hx₀, hy₀⟩
  refine hφ_smooth.contMDiffWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_eventually_nhds ?_) ?_
  · filter_upwards [hprod_nhds, hφ_src, hφ_norm] with ⟨x, y⟩ ⟨hxU, hyB⟩ hz_src hz_norm
    have hFeq : F (φ (x, y)) = (x, y) := hF_loc.localInverse_right_inv hz_src
    have hproj : (φ (x, y)).proj = x := congrArg Prod.fst hFeq
    generalize hφxy : φ (x, y) = q at hproj hz_norm hFeq
    rcases q with ⟨x', v'⟩
    change x' = x at hproj
    subst hproj
    have hw_ball : v' ∈ Metric.ball (0 : TangentSpace I x') s₁ := mem_ball_zero_iff.mpr hz_norm
    have hy_eb : y ∈ Metric.eball x' (injectivityRadiusAt I M x') := (hU_prop x' hxU).2.2 hyB
    have hlog_ball : riemannianBallLog I M x' y ∈ Metric.ball (0 : TangentSpace I x') s₁ := by
      rw [mem_ball_zero_iff, ← dist_eq_norm_riemannianBallLog hy_eb]
      have hy_s₁ := ball_subset_eball_ofReal_of_mem_ball hxU.2 hyB
      rw [Metric.mem_eball, edist_comm, edist_dist] at hy_s₁
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt (by
        have h1 := Metric.mem_ball.mp hxU.2
        have h2 := Metric.mem_ball.mp hyB
        calc dist x' y ≤ dist x' p + dist p y := dist_triangle x' p y
          _ = dist x' p + dist y p := by rw [dist_comm p y]
          _ < δ + r := add_lt_add h1 h2
          _ = (r + s₁) / 2 := by dsimp [δ]; ring
          _ < s₁ := by linarith))).mp hy_s₁
    have hw_eq : v' = riemannianBallLog I M x' y :=
      (hU_prop x' hxU).1.injOn hw_ball hlog_ball
        ((congrArg Prod.snd hFeq).trans (riemannianExp_riemannianBallLog hy_eb).symm)
    change (⟨x', riemannianBallLog I M x' y⟩ : TangentBundle I M) = ⟨x', v'⟩
    rw [hw_eq]
  · have hF_eq : F ⟨x₀, v₀⟩ = (x₀, y₀) :=
      Prod.ext rfl (riemannianExp_riemannianBallLog hy₀_eball)
    change (⟨x₀, v₀⟩ : TangentBundle I M) = φ (x₀, y₀)
    rw [← hF_eq]
    exact (hF_loc.localInverse_left_inv hF_loc.localInverse_mem_target).symm

/-- **Joint smoothness of the variable-base Riemannian logarithm.** If
`q ∈ Metric.eball p (injectivityRadiusAt I M p)`, then
`(x, y) ↦ ⟨x, riemannianBallLog I M x y⟩` is `C^∞` smooth at `(p, q)`. -/
theorem contMDiffAt_riemannianBallLog_prod
    {p q : M} (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    ContMDiffAt (I.prod I) I.tangent ∞
      (fun z : M × M ↦ (⟨z.1, riemannianBallLog I M z.1 z.2⟩ : TangentBundle I M)) (p, q) := by
  rw [Metric.mem_eball, edist_comm, edist_dist] at hq
  obtain ⟨r, _, hqr, hrlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hq
  have hr_pos : 0 < r :=
    ENNReal.ofReal_pos.mp (zero_le.trans_lt hqr)
  have hq_ball : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hqr
  obtain ⟨_, _, U, hUo, hpU, _, hsmooth⟩ :=
    exists_isOpen_nhds_contMDiffOn_riemannianBallLog hr_pos hrlt
  exact hsmooth.contMDiffAt ((hUo.prod Metric.isOpen_ball).mem_nhds ⟨hpU, hq_ball⟩)

/-- **Joint continuity of the variable-base Riemannian logarithm.** If
`q ∈ Metric.eball p (injectivityRadiusAt I M p)`, then
`(x, y) ↦ ⟨x, riemannianBallLog I M x y⟩` is continuous at `(p, q)`. -/
theorem continuousAt_riemannianBallLog_prod
    {p q : M} (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    ContinuousAt
      (fun z : M × M ↦ (⟨z.1, riemannianBallLog I M z.1 z.2⟩ : TangentBundle I M)) (p, q) :=
  (contMDiffAt_riemannianBallLog_prod hq).continuousAt

end VariableBaseLog

end RiemannianGeometry

namespace TauCeti.Manifold.IsNormalDomain

section NormalOrthonormalBasis

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The orthonormal basis field on `M` agreeing with `normalOrthonormalFrame I M p₀ U b` on
`riemannianExp I M p₀ '' U`, with a canonical orthonormal basis fallback outside. -/
def normalOrthonormalBasis {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {p₀ : M} {U : Set (TangentSpace I p₀)} (h : IsNormalDomain I M p₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p₀)) (x : M) :
    OrthonormalBasis ι ℝ (TangentSpace I x) := by
  classical
  exact if hx : x ∈ riemannianExp I M p₀ '' U then
    OrthonormalBasis.mk (h.orthonormal_normalOrthonormalFrame b hx)
      ((h.isLocalFrameOn_normalOrthonormalFrame b).generating hx)
  else
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (Fintype.equivFinOfCardEq (by
        rw [TauCeti.finrank_tangentSpace, ← Module.finrank_eq_card_basis b.toBasis,
          TauCeti.finrank_tangentSpace])).symm

/-- On the normal neighborhood `riemannianExp I M p₀ '' U`, `h.normalOrthonormalBasis b x`
evaluates to `normalOrthonormalFrame I M p₀ U b · x`. -/
@[simp]
theorem normalOrthonormalBasis_apply
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {p₀ : M} {U : Set (TangentSpace I p₀)} (h : IsNormalDomain I M p₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p₀)) {x : M}
    (hx : x ∈ riemannianExp I M p₀ '' U) (i : ι) :
    h.normalOrthonormalBasis b x i = normalOrthonormalFrame I M p₀ U b i x := by
  classical
  simp only [normalOrthonormalBasis, hx, ↓reduceDIte, OrthonormalBasis.coe_mk]

/-- On the normal neighborhood `riemannianExp I M p₀ '' U`, coordinates in
`h.normalOrthonormalBasis b x` are inner products with `normalOrthonormalFrame I M p₀ U b · x`. -/
@[simp]
theorem normalOrthonormalBasis_repr_apply
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {p₀ : M} {U : Set (TangentSpace I p₀)} (h : IsNormalDomain I M p₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p₀)) {x : M}
    (hx : x ∈ riemannianExp I M p₀ '' U) (v : TangentSpace I x) (i : ι) :
    (h.normalOrthonormalBasis b x).repr v i =
      ⟪normalOrthonormalFrame I M p₀ U b i x, v⟫_ℝ := by
  rw [OrthonormalBasis.repr_apply_apply, normalOrthonormalBasis_apply h b hx i]

/-- At the center `p₀`, `h.normalOrthonormalBasis b p₀` recovers `b`. -/
@[simp]
theorem normalOrthonormalBasis_self [I.Boundaryless] [T2Space M]
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {p₀ : M} {U : Set (TangentSpace I p₀)} (h : IsNormalDomain I M p₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p₀)) :
    h.normalOrthonormalBasis b p₀ = b := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [normalOrthonormalBasis_apply h b h.self_mem_image i, h.normalOrthonormalFrame_self b i]

/-- `h.normalOrthonormalBasis b` forms a smooth local frame on `riemannianExp I M p₀ '' U`. -/
theorem isLocalFrameOn_normalOrthonormalBasis
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {p₀ : M} {U : Set (TangentSpace I p₀)} (h : IsNormalDomain I M p₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p₀)) :
    IsLocalFrameOn I E ∞ (fun i x ↦ h.normalOrthonormalBasis b x i)
      (riemannianExp I M p₀ '' U) :=
  (h.isLocalFrameOn_normalOrthonormalFrame b).congr fun i _ hx ↦
    (h.normalOrthonormalBasis_apply b hx i).symm

end NormalOrthonormalBasis

end TauCeti.Manifold.IsNormalDomain

namespace RiemannianGeometry

section VariableBaseLogFrames

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Joint smoothness of variable-base log coordinates in any smooth local orthonormal frame.**
For any smooth local orthonormal frame `e` on an open set `V`, the coordinate map
`z ↦ (e z.1).repr (riemannianBallLog I M z.1 z.2)` into `EuclideanSpace ℝ ι` is `C^∞` smooth
at `(p, q)` whenever `p ∈ V` and `q ∈ Metric.eball p (injectivityRadiusAt I M p)`. -/
theorem contMDiffAt_orthonormalBasis_riemannianBallLog_prod
    {ι : Type*} [Fintype ι]
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) {p q : M} (hp : p ∈ V)
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, EuclideanSpace ℝ ι) ∞
      (fun z : M × M ↦ (e z.1).repr (riemannianBallLog I M z.1 z.2)) (p, q) := by
  let L : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  have hrepr : (fun z : M × M ↦ (e z.1).repr (riemannianBallLog I M z.1 z.2)) =
      fun z : M × M ↦ L (fun i ↦ ⟪e z.1 i, riemannianBallLog I M z.1 z.2⟫_ℝ) := by
    funext z
    ext i
    simp [L, OrthonormalBasis.repr_apply_apply]
  rw [hrepr]
  refine L.toContinuousLinearMap.contMDiff.contMDiffAt.comp (p, q) ?_
  rw [contMDiffAt_pi_module_iff]
  intro i
  have he_i : ContMDiffAt I I.tangent ∞
      (fun x : M ↦ (⟨x, e x i⟩ : TangentBundle I M)) p :=
    (he.contMDiffOn i).contMDiffAt (hV.mem_nhds hp)
  exact ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
    (b := Prod.fst) (he_i.comp (p, q) contMDiffAt_fst) (contMDiffAt_riemannianBallLog_prod hq)

/-- **Joint continuity of variable-base log coordinates in any smooth local orthonormal frame.** -/
theorem continuousAt_orthonormalBasis_riemannianBallLog_prod
    {ι : Type*} [Fintype ι]
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) {p q : M} (hp : p ∈ V)
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    ContinuousAt
      (fun z : M × M ↦ (e z.1).repr (riemannianBallLog I M z.1 z.2)) (p, q) :=
  (contMDiffAt_orthonormalBasis_riemannianBallLog_prod hV he hp hq).continuousAt

/-- **Joint smoothness of variable-base log coordinates in a normal orthonormal frame.** -/
theorem contMDiffAt_normalOrthonormalFrame_riemannianBallLog_prod
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {p₀ : M} {U : Set (TangentSpace I p₀)} (h : IsNormalDomain I M p₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p₀)) {p q : M}
    (hp : p ∈ riemannianExp I M p₀ '' U)
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, EuclideanSpace ℝ ι) ∞
      (fun z : M × M ↦
        (h.normalOrthonormalBasis b z.1).repr (riemannianBallLog I M z.1 z.2))
      (p, q) :=
  contMDiffAt_orthonormalBasis_riemannianBallLog_prod
    h.isOpen_image (h.isLocalFrameOn_normalOrthonormalBasis b) hp hq

/-- **Joint continuity of variable-base log coordinates in a normal orthonormal frame.** -/
theorem continuousAt_normalOrthonormalFrame_riemannianBallLog_prod
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {p₀ : M} {U : Set (TangentSpace I p₀)} (h : IsNormalDomain I M p₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p₀)) {p q : M}
    (hp : p ∈ riemannianExp I M p₀ '' U)
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    ContinuousAt
      (fun z : M × M ↦
        (h.normalOrthonormalBasis b z.1).repr (riemannianBallLog I M z.1 z.2))
      (p, q) :=
  (contMDiffAt_normalOrthonormalFrame_riemannianBallLog_prod h b hp hq).continuousAt

end VariableBaseLogFrames

section KarcherLimit

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Almost-everywhere convergence of variable-base log coordinates in a smooth local orthonormal
frame.** If `P` is supported `P`-a.e. in `Metric.ball p r` (`0 < r`,
`ENNReal.ofReal r < injectivityRadiusAt I M p`) and `u k → p`, then for `P`-a.e. `x`,
`x ∈ Metric.eball (u k) (injectivityRadiusAt I M (u k))` eventually and
`(e (u k)).repr (riemannianBallLog I M (u k) x) → (e p).repr (riemannianBallLog I M p x)`. -/
theorem ae_eventually_mem_eball_and_tendsto_orthonormalBasis_riemannianBallLog
    [MeasurableSpace M] {P : Measure M}
    {ι : Type*} [Fintype ι]
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V)
    {p : M} (hp : p ∈ V) {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p)
    (hP : ∀ᵐ x ∂P, x ∈ Metric.ball p r)
    {u : ℕ → M} (hu : Tendsto u atTop (𝓝 p)) :
    ∀ᵐ x ∂P,
      (∀ᶠ k in atTop, x ∈ Metric.eball (u k) (injectivityRadiusAt I M (u k))) ∧
      Tendsto (fun k ↦ (e (u k)).repr (riemannianBallLog I M (u k) x)) atTop
        (𝓝 ((e p).repr (riemannianBallLog I M p x))) := by
  obtain ⟨_, _, U, hUo, hpU, hU, _⟩ :=
    exists_isOpen_nhds_contMDiffOn_riemannianBallLog hr hlt
  have huU : ∀ᶠ k in atTop, u k ∈ U := hu.eventually (hUo.mem_nhds hpU)
  filter_upwards [hP] with x hx
  refine ⟨?_, ?_⟩
  · filter_upwards [huU] with k hk
    exact (hU (u k) hk).2.2 hx
  · have hx_eb : x ∈ Metric.eball p (injectivityRadiusAt I M p) := hU p hpU |>.2.2 hx
    have hcont := continuousAt_orthonormalBasis_riemannianBallLog_prod hV he hp hx_eb
    exact hcont.tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)

/-- **Almost-everywhere convergence of variable-base log coordinates in a normal orthonormal
frame.** -/
theorem ae_eventually_mem_eball_and_tendsto_normalOrthonormalFrame_riemannianBallLog
    [MeasurableSpace M] {P : Measure M}
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {p₀ : M} {U : Set (TangentSpace I p₀)} (h : IsNormalDomain I M p₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p₀))
    {p : M} (hp : p ∈ riemannianExp I M p₀ '' U) {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p)
    (hP : ∀ᵐ x ∂P, x ∈ Metric.ball p r)
    {u : ℕ → M} (hu : Tendsto u atTop (𝓝 p)) :
    ∀ᵐ x ∂P,
      (∀ᶠ k in atTop, x ∈ Metric.eball (u k) (injectivityRadiusAt I M (u k))) ∧
      Tendsto
        (fun k ↦ (h.normalOrthonormalBasis b (u k)).repr (riemannianBallLog I M (u k) x))
        atTop
        (𝓝 ((h.normalOrthonormalBasis b p).repr (riemannianBallLog I M p x))) :=
  ae_eventually_mem_eball_and_tendsto_orthonormalBasis_riemannianBallLog
    h.isOpen_image (h.isLocalFrameOn_normalOrthonormalBasis b) hp hr hlt hP hu

private theorem integrable_riemannianBallLog_of_ball_subset_eball
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {P : Measure M} [IsFiniteMeasure P]
    {p y : M} {r : ℝ} (hP : ∀ᵐ x ∂P, x ∈ Metric.ball p r)
    (hsub : Metric.ball p r ⊆ Metric.eball y (injectivityRadiusAt I M y)) :
    Integrable (riemannianBallLog I M y) P := by
  have hy_ae : ∀ᵐ x ∂P, x ∈ Metric.eball y (injectivityRadiusAt I M y) :=
    hP.mono fun _ hx ↦ hsub hx
  have hmeas : AEStronglyMeasurable (riemannianBallLog I M y) P := by
    rw [← Measure.restrict_eq_self_of_ae_mem hy_ae]
    exact (continuousOn_riemannianBallLog y).aestronglyMeasurable Metric.isOpen_eball.measurableSet
  refine Integrable.of_bound hmeas (dist y p + r) ?_
  filter_upwards [hP] with x hx
  rw [← dist_eq_norm_riemannianBallLog (hsub hx)]
  have hxp : dist x p < r := Metric.mem_ball.mp hx
  calc dist y x ≤ dist y p + dist p x := dist_triangle y p x
    _ = dist y p + dist x p := by rw [dist_comm p x]
    _ ≤ dist y p + r := add_le_add_left hxp.le (dist y p) |> fun h ↦ by linarith

/-- **Limit of vanishing Karcher gradients.** If `P` is a finite measure supported `P`-a.e. in
`Metric.ball p r` with `0 < r` and `ENNReal.ofReal r < injectivityRadiusAt I M p`, `u k → p`, and
`∫ x, riemannianBallLog I M (u k) x ∂P = 0` eventually, then
`∫ x, riemannianBallLog I M p x ∂P = 0`. -/
theorem integral_riemannianBallLog_eq_zero_of_tendsto
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {P : Measure M} [IsFiniteMeasure P]
    {p : M} {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p)
    (hP : ∀ᵐ x ∂P, x ∈ Metric.ball p r)
    {u : ℕ → M} (hu : Tendsto u atTop (𝓝 p))
    (hint : ∀ᶠ k in atTop, ∫ x, riemannianBallLog I M (u k) x ∂P = 0) :
    ∫ x, riemannianBallLog I M p x ∂P = 0 := by
  set m := Module.finrank ℝ E
  have hcard : Fintype.card (Fin m) = Module.finrank ℝ (TangentSpace I p) := by
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace]
  let b : OrthonormalBasis (Fin m) ℝ (TangentSpace I p) :=
    (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (Fintype.equivFinOfCardEq hcard).symm
  have hN := isNormalDomain_injectivityBall (I := I) (M := M) p
  let e := hN.normalOrthonormalBasis b
  obtain ⟨_, _, U, hUo, hpU, hU, _⟩ :=
    exists_isOpen_nhds_contMDiffOn_riemannianBallLog hr hlt
  have huU : ∀ᶠ k in atTop, u k ∈ U := hu.eventually (hUo.mem_nhds hpU)
  have hu_ball : ∀ᶠ k in atTop, u k ∈ Metric.ball p 1 :=
    hu.eventually (Metric.ball_mem_nhds p zero_lt_one)
  let F : ℕ → M → EuclideanSpace ℝ (Fin m) := fun k x ↦
    (e (u k)).repr (riemannianBallLog I M (u k) x)
  let F_lim : M → EuclideanSpace ℝ (Fin m) := fun x ↦
    (e p).repr (riemannianBallLog I M p x)
  have hF_meas : ∀ᶠ k in atTop, AEStronglyMeasurable (F k) P := by
    filter_upwards [huU] with k hk
    have hint_k := integrable_riemannianBallLog_of_ball_subset_eball hP (hU (u k) hk).2.2
    exact (e (u k)).repr.continuous.comp_aestronglyMeasurable hint_k.aestronglyMeasurable
  have hF_bound : ∃ C : ℝ, ∀ᶠ k in atTop, ∀ᵐ x ∂P, ‖F k x‖ ≤ C := by
    refine ⟨1 + r, ?_⟩
    filter_upwards [huU, hu_ball] with k hkU hk1
    filter_upwards [hP] with x hx
    have hx_eb : x ∈ Metric.eball (u k) (injectivityRadiusAt I M (u k)) :=
      (hU (u k) hkU).2.2 hx
    rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm_riemannianBallLog hx_eb]
    have h1 : dist (u k) p < 1 := Metric.mem_ball.mp hk1
    have h2 : dist x p < r := Metric.mem_ball.mp hx
    calc dist (u k) x ≤ dist (u k) p + dist p x := dist_triangle (u k) p x
      _ = dist (u k) p + dist x p := by rw [dist_comm p x]
      _ ≤ 1 + r := add_le_add h1.le h2.le
  have hF_lim : ∀ᵐ x ∂P, Tendsto (fun k ↦ F k x) atTop (𝓝 (F_lim x)) := by
    have hae := ae_eventually_mem_eball_and_tendsto_normalOrthonormalFrame_riemannianBallLog
      hN b hN.self_mem_image hr hlt hP hu
    exact hae.mono fun x hx ↦ hx.2
  have htend := tendsto_integral_filter_of_norm_le_const hF_meas hF_bound hF_lim
  have htend_zero : Tendsto (fun k ↦ ∫ x, F k x ∂P) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin m))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [huU, hint] with k hkU hk0
    have hint_k := integrable_riemannianBallLog_of_ball_subset_eball hP (hU (u k) hkU).2.2
    have hcomm := (e (u k)).repr.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
      hint_k
    change (0 : EuclideanSpace ℝ (Fin m)) =
      ∫ x, (e (u k)).repr.toContinuousLinearEquiv.toContinuousLinearMap
        (riemannianBallLog I M (u k) x) ∂P
    rw [hcomm, hk0, map_zero]
  have hint_eq : ∫ x, F_lim x ∂P = 0 := tendsto_nhds_unique htend htend_zero
  have hint_p := integrable_riemannianBallLog_of_ball_subset_eball hP (hU p hpU).2.2
  have hcomm_p := (e p).repr.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    hint_p
  change ∫ x, (e p).repr.toContinuousLinearEquiv.toContinuousLinearMap
    (riemannianBallLog I M p x) ∂P = 0 at hint_eq
  rw [hcomm_p] at hint_eq
  exact (e p).repr.injective (hint_eq.trans (map_zero (e p).repr).symm)

/-- **Limit of Karcher local minimizers.** If `P` is a finite measure supported `P`-a.e. in
`Metric.ball p r` (`0 < r`, `ENNReal.ofReal r < injectivityRadiusAt I M p`), `u k → p`, and
each `u k` eventually locally minimizes `q ↦ ∫ x, dist x q ^ 2 ∂P`, then
`∫ x, riemannianBallLog I M p x ∂P = 0`. -/
theorem integral_riemannianBallLog_eq_zero_of_isLocalMin_dist_sq_tendsto
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {P : Measure M} [IsFiniteMeasure P]
    {p : M} {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p)
    (hP : ∀ᵐ x ∂P, x ∈ Metric.ball p r)
    {u : ℕ → M} (hu : Tendsto u atTop (𝓝 p))
    (hmin : ∀ᶠ k in atTop, IsLocalMin (fun q : M ↦ ∫ x, dist x q ^ 2 ∂P) (u k)) :
    ∫ x, riemannianBallLog I M p x ∂P = 0 := by
  obtain ⟨R, hrR, hRlt⟩ := exists_radius_btwn_of_lt hr hlt
  obtain ⟨s₁, hrs₁, U, hUo, hpU, hU⟩ :=
    exists_mem_nhds_forall_isNormalDomain_ball_of_lt (hr.trans hrR) hRlt
  set δ : ℝ := (R - r) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hrR)
  have huU : ∀ᶠ k in atTop, u k ∈ U := hu.eventually (hUo.mem_nhds hpU)
  have hu_ball : ∀ᶠ k in atTop, u k ∈ Metric.ball p δ :=
    hu.eventually (Metric.ball_mem_nhds p hδ)
  have hint : ∀ᶠ k in atTop, ∫ x, riemannianBallLog I M (u k) x ∂P = 0 := by
    filter_upwards [huU, hu_ball, hmin] with k hkU hk_ball hk_min
    have hR_pos : 0 < R := hr.trans hrR
    have hs₁_pos : 0 < s₁ := hR_pos.trans hrs₁
    have hR_lt : ENNReal.ofReal R < injectivityRadiusAt I M (u k) :=
      ((ENNReal.ofReal_lt_ofReal_iff hs₁_pos).mpr hrs₁).trans_le (hU (u k) hkU).2
    have hP_uk : ∀ᵐ x ∂P, x ∈ Metric.eball (u k) (ENNReal.ofReal R) :=
      hP.mono fun _ hx ↦ ball_subset_eball_ofReal_of_mem_ball hk_ball hx
    exact integral_riemannianBallLog_eq_zero_of_isLocalMin_dist_sq hR_pos hR_lt hP_uk hk_min
  exact integral_riemannianBallLog_eq_zero_of_tendsto hr hlt hP hu hint

end KarcherLimit

end RiemannianGeometry

end

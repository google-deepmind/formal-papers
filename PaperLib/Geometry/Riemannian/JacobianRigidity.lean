/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.JacobianComparison
public import PaperLib.Geometry.Riemannian.SpaceForm

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Jets
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Exponential Pullback Rigidity and Constant-Curvature Converses

Establishes the rigidity consequences of equality in the curvature-free geodesic sphere mean
curvature and radial area density comparisons (`JacobianComparison`), together with their
constant-curvature converses and a concrete nontrivial witness on `S²`.

## Main declarations (in `TauCeti.Manifold`)

* `mfderiv_riemannianExp_smul_of_geodesicSphereMeanCurvature_eq`,
  `inner_mfderiv_riemannianExp_of_inner_eq_zero_of_geodesicSphereMeanCurvature_eq`,
  `inner_mfderiv_riemannianExp_of_forall_geodesicSphereMeanCurvature_eq`:
  exponential differential and full pullback metric from mean-curvature equality.
* `exists_riemannianIsometry_normalBall_spaceForm_of_forall_geodesicSphereMeanCurvature_eq`,
  `exists_riemannianIsometry_normalBall_spaceForm_of_forall_radialAreaDensity_eq`:
  smooth `RiemannianIsometry` between an open normal ball and the model normal ball of a complete
  constant-curvature-`k` space form, preserving the center.
* `hasSectionalCurvatureAt_on_normalBall_of_forall_geodesicSphereMeanCurvature_eq`,
  `hasSectionalCurvatureAt_on_normalBall_of_forall_radialAreaDensity_eq`,
  `hasSectionalCurvatureAt_of_forall_geodesicSphereMeanCurvature_eq`,
  `hasSectionalCurvatureAt_of_forall_radialAreaDensity_eq`,
  `hasConstantSectionalCurvature_of_forall_geodesicSphereMeanCurvature_eq`,
  `hasConstantSectionalCurvature_of_forall_radialAreaDensity_eq`:
  local, normal-ball, and global constant sectional curvature `k` in all dimensions `n ≥ 1`.
* `ricciTensor_eq_of_hasSectionalCurvatureAt`,
  `ricciTensor_curveVelocity_eq_of_hasSectionalCurvatureAt`,
  `lt_firstConjugateTime_of_hasSectionalCurvatureAt`,
  `radialAreaDensity_eq_modelSine_pow_of_hasSectionalCurvatureAt`,
  `geodesicSphereMeanCurvature_eq_mul_modelCotangent_of_hasSectionalCurvatureAt`,
  `geodesicSphereMeanCurvature_eq_of_hasSectionalCurvatureAt`,
  `radialAreaDensity_eq_exp_integral_of_hasSectionalCurvatureAt`,
  `unitTwoSphere_jacobianRigidity_witness`:
  constant-curvature converses along radial geodesics and concrete witness on `S²`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  TopologicalSpace
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### Private Helpers -/

section Helpers

private theorem curvatureSine_mul_sq_one (k : ℝ) {t : ℝ} (ht : 0 < t) :
    curvatureSine (k * t ^ 2) 1 = modelSine k t / t := by
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · rw [curvatureSine_of_pos (mul_pos hk ht2), modelSine_of_pos hk,
      Real.sqrt_mul hk.le, Real.sqrt_sq ht.le, mul_one, div_div]
  · simp [ht.ne']
  · have hnk : 0 < -k := neg_pos.mpr hk
    rw [curvatureSine_of_neg (mul_neg_of_neg_of_pos hk ht2), modelSine_of_neg hk,
      show -(k * t ^ 2) = -k * t ^ 2 by ring, Real.sqrt_mul hnk.le, Real.sqrt_sq ht.le,
      mul_one, div_div]

section SingleManifoldHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def tCastIso {q₁ q₂ : M} (hq : q₁ = q₂) :
    TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

private theorem tCastIso_apply {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tCastIso (I := I) hq u = u := by
  subst hq; rfl

private def withMetricRiemannianIsometry [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = g.toRiemannianMetric) :
    RiemannianIsometry I I (WithMetric g) M where
  toDiffeomorph := WithMetric.diffeomorph g ∞
  inner_mfderiv' x v w := by
    rw [show ⇑(WithMetric.diffeomorph g ∞) = WithMetric.ofWithMetric from
      WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
    change RiemannianBundle.g.inner x.ofWithMetric _ _ = _
    rw [hg]; rfl

private theorem isLocalRiemannianIsometry_subtypeVal_open (U : Opens M) :
    IsLocalRiemannianIsometry I I (Subtype.val : U → M) where
  contMDiff := contMDiff_subtypeVal
  isInvertible_mfderiv x := ⟨tangentSpaceOpenEquiv (I := I) x, (mfderiv_subtype_val x).symm⟩
  inner_mfderiv x v w := by rw [mfderiv_subtype_val, inner_tangentSpace_open]; rfl

end SingleManifoldHelpers

section TwoManifoldHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private theorem isNormalDomain_ball_of_riemannianIsometry [I.Boundaryless] [J.Boundaryless]
    (Φ : RiemannianIsometry I J M N) {p : M} {r : ℝ}
    (hU : IsNormalDomain J N (Φ p) (Metric.ball 0 r)) :
    IsNormalDomain I M p (Metric.ball 0 r) := by
  have hr : 0 < r := by simpa [mem_ball_zero_iff] using hU.zero_mem
  have hmaps : MapsTo (mfderiv I J Φ p) (Metric.ball (0 : TangentSpace I p) r)
      (Metric.ball (0 : TangentSpace J (Φ p)) r) := fun v hv ↦ by
    rw [mem_ball_zero_iff, Φ.norm_mfderiv]; exact mem_ball_zero_iff.1 hv
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball (0 : TangentSpace I p) r).starConvex (Metric.mem_ball_self hr),
    fun v hv ↦ Φ.mfderiv_mem_expDomain_iff.1 (hU.subset_expDomain (hmaps hv)),
    fun v hv w hw hvw ↦ Φ.mfderiv_injective p (hU.injOn (hmaps hv) (hmaps hw) (by
      rw [Φ.riemannianExp_mfderiv, Φ.riemannianExp_mfderiv, hvw])), fun ⟨v, hv⟩ ↦ ?_⟩
  let dΦ : TangentSpace I p ≃L[ℝ] TangentSpace J (Φ p) :=
    Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p
  have hdΦ (w : TangentSpace I p) : dΦ w = mfderiv I J Φ p w :=
    DFunLike.congr_fun (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)) w
  have hcomp : riemannianExp I M p = Φ.symm ∘ (riemannianExp J N (Φ p) ∘ dΦ) := funext fun w ↦ by
    simp only [Function.comp_apply, hdΦ, Φ.riemannianExp_mfderiv, Φ.symm_apply_apply]
  have hld1 : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J (Φ p)) ∞ dΦ v := by
    simpa [ContinuousLinearEquiv.coe_toDiffeomorph] using dΦ.toDiffeomorph.isLocalDiffeomorph v
  rw [hcomp]
  exact IsLocalDiffeomorphAt.comp I M
    (IsLocalDiffeomorphAt.comp J N hld1
      (hU.isLocalDiffeomorphOn ⟨dΦ v, by rw [hdΦ]; exact hmaps hv⟩))
    (Φ.symm.toDiffeomorph.isLocalDiffeomorph _)

private theorem hasSectionalCurvatureAt_iff_of_isLocalRiemannianIsometry [T2Space N]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) (x : M) (k : ℝ) :
    (leviCivitaConnection J N).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection J) (f x) k ↔
      (leviCivitaConnection I M).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection I) x k := by
  obtain ⟨e0, he0⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let e := e0.toLinearEquiv
  have he (u : TangentSpace I x) : e u = mfderiv I J f x u := he0 u
  have hli (u v : TangentSpace I x) :
      LinearIndependent ℝ ![e u, e v] ↔ LinearIndependent ℝ ![u, v] := by
    have hcomp : e ∘ ![u, v] = ![e u, e v] := by ext i; fin_cases i <;> simp
    rw [← hcomp]; exact e.toLinearMap.linearIndependent_iff (LinearEquiv.ker e)
  rw [CovariantDerivative.hasSectionalCurvatureAt_iff,
    CovariantDerivative.hasSectionalCurvatureAt_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h u' v' huv ↦ ?_⟩
  · rw [← hf.sectionalCurvature_mfderiv, ← he, ← he]
    exact h _ _ ((hli u v).2 huv)
  · obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨v, rfl⟩ := e.surjective v'
    rw [he, he, hf.sectionalCurvature_mfderiv]
    exact h u v ((hli u v).1 huv)

/-- Smooth `RiemannianIsometry` between open normal balls of equal radius when the exponential
pullback metric on `M` matches that of the constant-curvature-`k` manifold `N`. -/
private theorem exists_riemannianIsometry_normalBall_of_pullback
    [I.Boundaryless] [J.Boundaryless] [T2Space N]
    {p : M} {p₀ : N} {r k : ℝ}
    (hfin : Module.finrank ℝ E = Module.finrank ℝ F)
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hU₀ : IsNormalDomain J N p₀ (Metric.ball 0 r))
    (hK₀ : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) k)
    (hpull : ∀ z ∈ Metric.ball (0 : TangentSpace I p) r, ∀ w₁ w₂ : TangentSpace I p,
      ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₁,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₂⟫_ℝ =
        ⟪(ℝ ∙ z).starProjection w₁, (ℝ ∙ z).starProjection w₂⟫_ℝ +
          curvatureSine (k * ‖z‖ ^ 2) 1 ^ 2 *
            ⟪w₁ - (ℝ ∙ z).starProjection w₁, w₂ - (ℝ ∙ z).starProjection w₂⟫_ℝ) :
    ∃ Φ : RiemannianIsometry I J
        (⟨riemannianExp I M p '' Metric.ball 0 r, hU.isOpen_image⟩ : Opens M)
        (⟨riemannianExp J N p₀ '' Metric.ball 0 r, hU₀.isOpen_image⟩ : Opens N),
      Φ ⟨p, hU.self_mem_image⟩ = ⟨p₀, hU₀.self_mem_image⟩ := by
  have hfin_ts : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ (TangentSpace J p₀) := by
    rw [TauCeti.finrank_tangentSpace (I := I), TauCeti.finrank_tangentSpace (I := J), hfin]
  let L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J p₀ :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hfin_ts)).repr.trans
      (stdOrthonormalBasis ℝ (TangentSpace J p₀)).repr.symm
  let φL : TangentSpace I p →L[ℝ] TangentSpace J p₀ :=
    L.toContinuousLinearEquiv.toContinuousLinearMap
  let U_M : Opens M := ⟨riemannianExp I M p '' Metric.ball 0 r, hU.isOpen_image⟩
  let U_N : Opens N := ⟨riemannianExp J N p₀ '' Metric.ball 0 r, hU₀.isOpen_image⟩
  have hL_ball : MapsTo L (Metric.ball (0 : TangentSpace I p) r)
      (Metric.ball (0 : TangentSpace J p₀) r) := fun v hv ↦ by
    rw [mem_ball_zero_iff, L.norm_map]; exact mem_ball_zero_iff.mp hv
  have hLs_ball : MapsTo L.symm (Metric.ball (0 : TangentSpace J p₀) r)
      (Metric.ball (0 : TangentSpace I p) r) := fun v hv ↦ by
    rw [mem_ball_zero_iff, L.symm.norm_map]; exact mem_ball_zero_iff.mp hv
  let f : U_M → U_N := fun x ↦
    ⟨riemannianExp J N p₀ (φL (riemannianLog I M p (Metric.ball 0 r) x.val)),
      mem_image_of_mem _ (hL_ball (riemannianLog_mem x.property))⟩
  let g : U_N → U_M := fun y ↦
    ⟨riemannianExp I M p (L.symm (riemannianLog J N p₀ (Metric.ball 0 r) y.val)),
      mem_image_of_mem _ (hLs_ball (riemannianLog_mem y.property))⟩
  have hf_sm : ContMDiff I J ∞ f := (ContMDiff.subtypeVal_comp_iff U_N f).1 <|
    ((contMDiffOn_riemannianExp p₀).mono hU₀.subset_expDomain).comp_contMDiff
      (φL.contMDiff.comp (hU.contMDiffOn_riemannianLog.comp_contMDiff contMDiff_subtypeVal
        fun x ↦ x.property)) fun x ↦ hL_ball (riemannianLog_mem x.property)
  have hg_sm : ContMDiff J I ∞ g := (ContMDiff.subtypeVal_comp_iff U_M g).1 <|
    ((contMDiffOn_riemannianExp p).mono hU.subset_expDomain).comp_contMDiff
      (L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
        (hU₀.contMDiffOn_riemannianLog.comp_contMDiff contMDiff_subtypeVal fun y ↦ y.property))
      fun y ↦ hLs_ball (riemannianLog_mem y.property)
  refine ⟨{
    toDiffeomorph :=
      { toFun := f, invFun := g, contMDiff_toFun := hf_sm, contMDiff_invFun := hg_sm
        left_inv := fun x ↦ Subtype.ext <| by
          change riemannianExp I M p (L.symm (riemannianLog J N p₀ (Metric.ball 0 r)
            (riemannianExp J N p₀ (L (riemannianLog I M p (Metric.ball 0 r) x.val))))) = x.val
          rw [hU₀.riemannianLog_riemannianExp (hL_ball (riemannianLog_mem x.property)),
            L.symm_apply_apply, riemannianExp_riemannianLog x.property]
        right_inv := fun y ↦ Subtype.ext <| by
          change riemannianExp J N p₀ (L (riemannianLog I M p (Metric.ball 0 r)
            (riemannianExp I M p (L.symm (riemannianLog J N p₀ (Metric.ball 0 r) y.val))))) = y.val
          rw [hU.riemannianLog_riemannianExp (hLs_ball (riemannianLog_mem y.property)),
            L.apply_symm_apply, riemannianExp_riemannianLog y.property] }
    inner_mfderiv' := fun x u₁ u₂ ↦ by
      set v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) x.val
      have hv : v ∈ Metric.ball (0 : TangentSpace I p) r := riemannianLog_mem x.property
      have hv_exp : riemannianExp I M p v = x.val := riemannianExp_riemannianLog x.property
      have hLv : L v ∈ Metric.ball (0 : TangentSpace J p₀) r := hL_ball hv
      let w : TangentSpace I x → TangentSpace I p := fun u ↦
        mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r)) x.val
          (mfderiv I I (Subtype.val : U_M → M) x u)
      have hval_M (u : TangentSpace I x) :
          tCastIso (I := I) hv_exp
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (w u)) =
            mfderiv I I (Subtype.val : U_M → M) x u := by
        have hw_eq : (w u : TangentSpace 𝓘(ℝ, TangentSpace I p) v) =
            mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
              (riemannianExp I M p v)
              ((tCastIso (I := I) hv_exp).symm (mfderiv I I (Subtype.val : U_M → M) x u)) := by
          dsimp only [w]
          generalize hq : riemannianExp I M p v = q at hv_exp ⊢; subst hv_exp; rfl
        have h1 : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (w u) =
            (tCastIso (I := I) hv_exp).symm (mfderiv I I (Subtype.val : U_M → M) x u) := by
          rw [hw_eq]
          exact DFunLike.congr_fun (hU.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) _
        exact (congrArg (tCastIso (I := I) hv_exp) h1).trans
          (LinearIsometryEquiv.apply_symm_apply _ _)
      have hval_N (u : TangentSpace I x) :
          mfderiv J J (Subtype.val : U_N → N) (f x) (mfderiv I J f x u) =
            mfderiv 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (L v) (L (w u)) := by
        have hd1 : MDifferentiableAt I I (Subtype.val : U_M → M) x :=
          (contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)
        have hd2 := hU.mdifferentiableAt_riemannianLog x.property
        have hd3 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J p₀) φL v :=
          (φL.contMDiff (n := ∞)).mdifferentiableAt (by simp)
        have hd4 : MDifferentiableAt 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (φL v) :=
          ((contMDiffOn_riemannianExp p₀).contMDiffAt
            ((isOpen_expDomain p₀).mem_nhds (hU₀.subset_expDomain hLv))).mdifferentiableAt (by simp)
        have hd_f : MDifferentiableAt I J f x := hf_sm.mdifferentiableAt (by simp)
        have hd_vN : MDifferentiableAt J J (Subtype.val : U_N → N) (f x) :=
          (contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)
        have hL_d : mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J p₀) φL v (w u) =
            L (w u) := by rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
        exact (mfderiv_comp_apply x hd_vN hd_f u).symm.trans
          ((mfderiv_comp_apply x hd4 (hd3.comp x (hd2.comp x hd1)) u).trans (by
            rw [mfderiv_comp_apply x hd3 (hd2.comp x hd1) u, mfderiv_comp_apply x hd2 hd1 u]
            exact congrArg (mfderiv 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (L v)) hL_d))
      have hproj (z : TangentSpace I p) :
          (ℝ ∙ L v).starProjection (L z) = L ((ℝ ∙ v).starProjection z) := by
        rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton]
        simp only [RCLike.ofReal_real_eq_id, id_eq, L.inner_map_map, L.norm_map, map_smul]
      let z₁ : TangentSpace J p₀ := L (w u₁)
      let z₂ : TangentSpace J p₀ := L (w u₂)
      have hN := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (hU₀.subset_expDomain hLv)
        (fun _ _ ↦ hK₀.hasSectionalCurvatureAt _) z₁ z₂
      change ⟪mfderiv I J f x u₁, mfderiv I J f x u₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ
      rw [inner_tangentSpace_open, inner_tangentSpace_open]
      change ⟪tangentSpaceOpenEquiv (I := J) (f x) (mfderiv I J f x u₁),
          tangentSpaceOpenEquiv (I := J) (f x) (mfderiv I J f x u₂)⟫_ℝ =
        ⟪tangentSpaceOpenEquiv (I := I) x u₁, tangentSpaceOpenEquiv (I := I) x u₂⟫_ℝ
      simp only [show ∀ u, tangentSpaceOpenEquiv (I := J) (f x) u =
          mfderiv J J (Subtype.val : U_N → N) (f x) u from fun _ ↦ by rw [mfderiv_subtype_val]; rfl,
        show ∀ u, tangentSpaceOpenEquiv (I := I) x u =
          mfderiv I I (Subtype.val : U_M → M) x u from fun _ ↦ by rw [mfderiv_subtype_val]; rfl,
        hval_N u₁, hval_N u₂]
      change ⟪mfderiv 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (L v) z₁,
          mfderiv 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (L v) z₂⟫_ℝ = _
      rw [hN, hproj (w u₁), hproj (w u₂), ← map_sub, ← map_sub,
        L.inner_map_map, L.inner_map_map, L.norm_map, ← hpull v hv (w u₁) (w u₂),
        ← (tCastIso (I := I) hv_exp).inner_map_map, hval_M u₁, hval_M u₂] },
    Subtype.ext (by
      change riemannianExp J N p₀ _ = p₀
      rw [hU.riemannianLog_self, map_zero, riemannianExp_zero])⟩

end TwoManifoldHelpers

/-- Complete constant-curvature space-form model for any `k : ℝ`, dimension `d + 1 ≥ 1`, and
radius `r > 0` satisfying `0 < k → r ≤ π / √k`. -/
private theorem exists_spaceForm_normalBall_of_le_pi (k : ℝ) (d : ℕ) {r : ℝ} (hr : 0 < r)
    (hk : 0 < k → r ≤ Real.pi / Real.sqrt k) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : Fact (Module.finrank ℝ F = d + 1))
      (N : Type) (_ : MetricSpace N) (_ : CompleteSpace N) (_ : ChartedSpace F N)
      (_ : IsManifold 𝓘(ℝ, F) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsRiemannianManifold 𝓘(ℝ, F) N)
      (p₀ : N),
      (leviCivitaConnection 𝓘(ℝ, F) N).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) k ∧
      IsNormalDomain 𝓘(ℝ, F) N p₀ (Metric.ball 0 r) := by
  by_cases hkp : 0 < k
  · let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let gS := TauCeti.sphereModelMetric d hkp
    let N := WithMetric gS
    have hT3 : T3Space N := (WithMetric.homeomorph gS).isEmbedding.t3Space
    have hPre : PreconnectedSpace N := by
      have _ : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
        Subtype.preconnectedSpace (isPathConnected_sphere
          (E := EuclideanSpace ℝ (Fin (d + 2))) (by
            rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega)
          0 zero_le_one).isConnected.isPreconnected
      exact DenseRange.preconnectedSpace (WithMetric.homeomorph gS).symm.surjective.denseRange
        (WithMetric.homeomorph gS).symm.continuous
    let _ : MetricSpace N := MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) N
    let p₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let p₀ : N := WithMetric.toWithMetric gS p₁
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) := ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
          TangentSpace (𝓡 (d + 1)) x) := Bundle.instIsContMDiffRiemannianBundle gS
    let Φ := withMetricRiemannianIsometry gS rfl
    have hΦp : Φ p₀ = p₁ := by
      rw [← RiemannianIsometry.coe_toDiffeomorph]
      change (WithMetric.diffeomorph gS ∞) p₀ = p₁; rw [WithMetric.coe_diffeomorph]
    exact ⟨EuclideanSpace ℝ (Fin (d + 1)), inferInstance, inferInstance, inferInstance,
      ⟨finrank_euclideanSpace_fin⟩, N, inferInstance, complete_of_compact, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, p₀,
      (Φ.hasConstantSectionalCurvature_iff k).1
        (TauCeti.hasConstantSectionalCurvature_sphereModel d hkp),
      isNormalDomain_ball_of_riemannianIsometry Φ
        (hΦp.symm ▸ TauCeti.isNormalDomain_ball_sphereModel d hkp hr (hk hkp) p₁)⟩
  · exact TauCeti.exists_spaceForm_normalBall k d
      (TauCeti.InRadialComparisonDomain.of_nonpos (not_lt.mp hkp) hr)

private theorem hasSectionalCurvatureAt_of_normalBall_pullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {r k : ℝ} (hr : 0 < r)
    (hk : 0 < k → r ≤ Real.pi / Real.sqrt k)
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hpull : ∀ z ∈ Metric.ball (0 : TangentSpace I p) r, ∀ w₁ w₂ : TangentSpace I p,
      ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₁,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₂⟫_ℝ =
        ⟪(ℝ ∙ z).starProjection w₁, (ℝ ∙ z).starProjection w₂⟫_ℝ +
          curvatureSine (k * ‖z‖ ^ 2) 1 ^ 2 *
            ⟪w₁ - (ℝ ∙ z).starProjection w₁, w₂ - (ℝ ∙ z).starProjection w₂⟫_ℝ)
    {q : M} (hq : q ∈ riemannianExp I M p '' Metric.ball 0 r) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) q k := by
  obtain ⟨F, _, _, _, hF_dim, N, _, _, _, _, _, _, _, p₀, hK₀, hU₀⟩ :=
    exists_spaceForm_normalBall_of_le_pi k (Module.finrank ℝ E - 1) hr hk
  have hfin : Module.finrank ℝ E = Module.finrank ℝ F := by have h1 := hF_dim.out; omega
  obtain ⟨Φ, _⟩ := exists_riemannianIsometry_normalBall_of_pullback hfin hU hU₀ hK₀ hpull
  let U_M : Opens M := ⟨riemannianExp I M p '' Metric.ball 0 r, hU.isOpen_image⟩
  let U_N : Opens N := ⟨riemannianExp 𝓘(ℝ, F) N p₀ '' Metric.ball 0 r, hU₀.isOpen_image⟩
  have h1 := (hasSectionalCurvatureAt_iff_of_isLocalRiemannianIsometry
    (isLocalRiemannianIsometry_subtypeVal_open U_N) (Φ ⟨q, hq⟩) k).mp
    (hK₀.hasSectionalCurvatureAt (Φ ⟨q, hq⟩).val)
  exact (hasSectionalCurvatureAt_iff_of_isLocalRiemannianIsometry
    (isLocalRiemannianIsometry_subtypeVal_open U_M) ⟨q, hq⟩ k).mpr
    ((Φ.hasSectionalCurvatureAt_map_iff ⟨q, hq⟩ k).mp h1)

end Helpers

/-! ### 1. Exponential Pullback Metric from Mean-Curvature Equality -/

section PullbackMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem isGeodesicCurveOn_expRay {p : M} {v : TangentSpace I p} {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p) :
    IsGeodesicCurveOn I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r) :=
  ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
    (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc hr)
    (ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom))

private theorem curveVelocityWithin_expRay_zero {p : M} {v : TangentSpace I p} {r : ℝ}
    (hr : 0 < r) (hdom : r • v ∈ expDomain I M p) :
    (curveVelocityWithin I (fun s : ℝ ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0 :
      TangentSpace I p) = v := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  rw [curveVelocityWithin_subset hsub (uniqueDiffOn_Icc hr 0 (left_mem_Icc.mpr hr.le))
      (((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
        (fun s _ ↦ riemannianExp_smul p v s)).mdifferentiableOn 0 zero_mem_geodesicInterval),
    curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval),
    curveVelocity_riemannianExp_smul_zero]

/-- **Mean-curvature equality determines the orthogonal exponential differential.**
If equality holds in `geodesicSphereMeanCurvature_le` at `(p, v, r)`, then along
`γ(t) = exp_p(t • v)` on `[0, r]`, every `w ⊥ v` satisfies
`d(exp_p)_{t • v} (t • w) = modelSine k t • geodesicParallelSection hγ hr.le w t`. -/
theorem mfderiv_riemannianExp_smul_of_geodesicSphereMeanCurvature_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : geodesicSphereMeanCurvature I M p v r =
      ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
        ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k))
    (hγ : IsGeodesicCurveOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r))
    {w : TangentSpace I p} (hw : ⟪w, v⟫_ℝ = 0) {t : ℝ} (ht : t ∈ Icc 0 r) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w) =
      modelSine k t • geodesicParallelSection hγ hr.le w t := by
  have hγ0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  let u : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) := w
  have hu_perp : ⟪u,
      curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0⟫_ℝ = 0 := by
    rw [← (tCastIso (I := I) hγ0).inner_map_map, tCastIso_apply, tCastIso_apply]
    change ⟪w, (curveVelocityWithin I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 r) 0 :
      TangentSpace I p)⟫_ℝ = 0
    rw [curveVelocityWithin_expRay_zero hr hdom]; exact hw
  have hJ := isJacobiFieldOn_modelSine_smul_of_geodesicSphereMeanCurvature_eq
    hdim hv hr hdom hlt k hk heq hγ hu_perp
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have h0 : (0 : ℝ) ∈ Icc 0 r := left_mem_Icc.mpr hr.le
  have hE_coord : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ riemannianExp I M p (s • v))
        (geodesicParallelSection hγ hr.le u) (riemannianExp I M p ((0 : ℝ) • v)))
      (Icc 0 r) 0 :=
    differentiableWithinAt_sectionCoord _ _
      ((contMDiffOn_geodesicParallelSection hγ hr.le u 0 h0).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hDX0 : alongCurveWithin (leviCivitaConnection I M)
      (fun s ↦ riemannianExp I M p (s • v))
      (fun s ↦ modelSine k s • geodesicParallelSection hγ hr.le u s) (Icc 0 r) 0 = w := by
    rw [alongCurveWithin_smul (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M p (s • v)) (geodesicParallelSection hγ hr.le u) (modelSine k)
        (Icc 0 r) (hasDerivAt_modelSine k 0).differentiableAt.differentiableWithinAt hE_coord,
      (hasDerivAt_modelSine k 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr 0 h0),
      modelCosine_zero, modelSine_zero,
      alongCurveWithin_geodesicParallelSection hγ hr.le u h0,
      geodesicParallelSection_apply_left hγ hr.le u, one_smul,
      zero_smul ℝ (0 : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v))), add_zero]
  exact (hJ.eq_mfderiv_riemannianExp isPreconnected_Icc hsub h0
    (by simp [modelSine_zero]) hDX0 ht).symm

/-- **Mean-curvature equality determines the orthogonal exponential pullback inner product.**
If equality holds in `geodesicSphereMeanCurvature_le` at `(p, v, r)`, then for all `t ∈ (0, r]` and
all `w₁, w₂ ⊥ v`,
`⟪d(exp_p)_{t • v} w₁, d(exp_p)_{t • v} w₂⟫ = (modelSine k t / t)^2 * ⟪w₁, w₂⟫`. -/
theorem inner_mfderiv_riemannianExp_of_inner_eq_zero_of_geodesicSphereMeanCurvature_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : geodesicSphereMeanCurvature I M p v r =
      ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
        ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k))
    {t : ℝ} (ht : t ∈ Ioc 0 r) {w₁ w₂ : TangentSpace I p}
    (hw₁ : ⟪w₁, v⟫_ℝ = 0) (hw₂ : ⟪w₂, v⟫_ℝ = 0) :
    ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w₁,
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w₂⟫_ℝ =
      (modelSine k t / t) ^ 2 * ⟪w₁, w₂⟫_ℝ := by
  have hγ := isGeodesicCurveOn_expRay hr hdom
  have htI : t ∈ Icc 0 r := ⟨ht.1.le, ht.2⟩
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (t • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
  have hmap (w : TangentSpace I p) (hw : ⟪w, v⟫_ℝ = 0) :
      L w = (modelSine k t / t) • geodesicParallelSection hγ hr.le w t := by
    have h1 : L (t • w) = modelSine k t • geodesicParallelSection hγ hr.le w t :=
      mfderiv_riemannianExp_smul_of_geodesicSphereMeanCurvature_eq
        hdim hv hr hdom hlt k hk heq hγ hw htI
    rw [L.map_smul] at h1
    rw [← inv_smul_smul₀ ht.1.ne' (L w), h1, smul_smul, div_eq_inv_mul]
  have hγ0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  let u₁ : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) := w₁
  let u₂ : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) := w₂
  change ⟪L w₁, L w₂⟫_ℝ = _
  rw [hmap w₁ hw₁, hmap w₂ hw₂, real_inner_smul_left, real_inner_smul_right,
    inner_geodesicParallelSection hγ hr.le u₁ u₂ htI,
    ← (tCastIso (I := I) hγ0).inner_map_map, tCastIso_apply, tCastIso_apply]
  ring

/-- **Full exponential pullback metric from isotropic mean-curvature equality.**
If equality holds in `geodesicSphereMeanCurvature_le` at `(p, v, r)` for every unit tangent vector
`v ∈ T_p M`, then for every `z ∈ Metric.closedBall 0 r` and all `w₁, w₂ ∈ T_p M`, the exponential
pullback metric at `z` equals the constant-curvature-`k` model pullback metric. -/
theorem inner_mfderiv_riemannianExp_of_forall_geodesicSphereMeanCurvature_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {r : ℝ} (hr : 0 < r)
    (hdom : ∀ v : TangentSpace I p, ‖v‖ = 1 → r • v ∈ expDomain I M p)
    (hlt : ∀ v : TangentSpace I p, ‖v‖ = 1 → ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : ∀ v : TangentSpace I p, ‖v‖ = 1 →
      geodesicSphereMeanCurvature I M p v r =
        ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
          ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
            ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
              ((Module.finrank ℝ E : ℝ) - 1) * k))
    {z : TangentSpace I p} (hz : z ∈ Metric.closedBall (0 : TangentSpace I p) r)
    (w₁ w₂ : TangentSpace I p) :
    ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₁,
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₂⟫_ℝ =
      ⟪(ℝ ∙ z).starProjection w₁, (ℝ ∙ z).starProjection w₂⟫_ℝ +
        curvatureSine (k * ‖z‖ ^ 2) 1 ^ 2 *
          ⟪w₁ - (ℝ ∙ z).starProjection w₁, w₂ - (ℝ ∙ z).starProjection w₂⟫_ℝ := by
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : riemannianExp I M p 0 = p := riemannianExp_zero p
    have hproj (w : TangentSpace I p) : (ℝ ∙ (0 : TangentSpace I p)).starProjection w = 0 := by
      rw [Submodule.starProjection_singleton]; simp
    rw [hproj w₁, hproj w₂, norm_zero, zero_pow two_ne_zero, mul_zero,
      curvatureSine_zero_left, one_pow, one_mul, inner_zero_left, zero_add, sub_zero, sub_zero,
      ← (tCastIso (I := I) h0).inner_map_map, tCastIso_apply, tCastIso_apply]
    simp only [mfderiv_riemannianExp_apply_zero]
  · have ht_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have ht_le : ‖z‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hz
    let v : TangentSpace I p := ‖z‖⁻¹ • z
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
    have hzv : ‖z‖ • v = z := smul_inv_smul₀ ht_pos.ne' z
    have hz_dom : z ∈ expDomain I M p := hzv ▸ mem_geodesicInterval_iff_smul_mem_expDomain.mp
      (ordConnected_geodesicInterval.out zero_mem_geodesicInterval
        (mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hdom v hv)) ⟨ht_pos.le, ht_le⟩)
    let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p z) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z
    let p₁ := (ℝ ∙ z).starProjection w₁
    let p₂ := (ℝ ∙ z).starProjection w₂
    let u₁ := w₁ - p₁
    let u₂ := w₂ - p₂
    have hperp (w : TangentSpace I p) : ⟪w - (ℝ ∙ z).starProjection w, z⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_span_singleton_self z)
    have hperp_v (w : TangentSpace I p) : ⟪w - (ℝ ∙ z).starProjection w, v⟫_ℝ = 0 := by
      dsimp only [v]; rw [real_inner_smul_right, hperp w, mul_zero]
    have hproj (w : TangentSpace I p) : (ℝ ∙ z).starProjection w = (⟪z, w⟫_ℝ / ‖z‖ ^ 2) • z := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        Submodule.starProjection_singleton (𝕜 := ℝ) (v := z) w
    have hrad (u : TangentSpace I p) : ⟪L z, L u⟫_ℝ = ⟪z, u⟫_ℝ :=
      inner_mfderiv_riemannianExp_radial hz_dom
    have hLp₁₂ : ⟪L p₁, L p₂⟫_ℝ = ⟪p₁, p₂⟫_ℝ := by
      change ⟪L ((ℝ ∙ z).starProjection w₁), L ((ℝ ∙ z).starProjection w₂)⟫_ℝ =
        ⟪(ℝ ∙ z).starProjection w₁, (ℝ ∙ z).starProjection w₂⟫_ℝ
      rw [hproj w₁, hproj w₂, L.map_smul, L.map_smul, real_inner_smul_left, real_inner_smul_right,
        hrad, real_inner_smul_left, real_inner_smul_right]
    have hLp₁u₂ : ⟪L p₁, L u₂⟫_ℝ = 0 := by
      change ⟪L ((ℝ ∙ z).starProjection w₁), L u₂⟫_ℝ = 0
      rw [hproj w₁, L.map_smul, real_inner_smul_left, hrad, real_inner_comm u₂ z, hperp w₂,
        mul_zero]
    have hLu₁p₂ : ⟪L u₁, L p₂⟫_ℝ = 0 := by
      change ⟪L u₁, L ((ℝ ∙ z).starProjection w₂)⟫_ℝ = 0
      rw [hproj w₂, L.map_smul, real_inner_smul_right, real_inner_comm (L z) (L u₁), hrad,
        real_inner_comm u₁ z, hperp w₁, mul_zero]
    have hLu : ⟪L u₁, L u₂⟫_ℝ = curvatureSine (k * ‖z‖ ^ 2) 1 ^ 2 * ⟪u₁, u₂⟫_ℝ := by
      rw [curvatureSine_mul_sq_one k ht_pos]
      have h := inner_mfderiv_riemannianExp_of_inner_eq_zero_of_geodesicSphereMeanCurvature_eq
        hdim hv hr (hdom v hv) (hlt v hv) k hk (heq v hv) ⟨ht_pos, ht_le⟩
        (hperp_v w₁) (hperp_v w₂)
      dsimp only [L]; generalize hq : ‖z‖ • v = q at hzv h ⊢; subst hzv; exact h
    change ⟪L w₁, L w₂⟫_ℝ = ⟪p₁, p₂⟫_ℝ + curvatureSine (k * ‖z‖ ^ 2) 1 ^ 2 * ⟪u₁, u₂⟫_ℝ
    conv_lhs => rw [(add_sub_cancel p₁ w₁).symm, (add_sub_cancel p₂ w₂).symm, L.map_add, L.map_add]
    rw [inner_add_left, inner_add_right, inner_add_right, hLp₁₂, hLp₁u₂, hLu₁p₂, hLu,
      add_zero, zero_add]

end PullbackMetric

/-! ### 2. Normal-Ball Space-Form Isometry and Curvature Rigidity -/

section Rigidity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Normal-ball isometry to a space form from isotropic mean-curvature equality.**
Maps the open normal ball `exp_p '' Metric.ball 0 r` smoothly and isometrically onto the radius-`r`
normal ball of a complete space form of constant sectional curvature `k`, preserving the center. -/
theorem exists_riemannianIsometry_normalBall_spaceForm_of_forall_geodesicSphereMeanCurvature_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {r : ℝ} (hr : 0 < r)
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hdom : ∀ v : TangentSpace I p, ‖v‖ = 1 → r • v ∈ expDomain I M p)
    (hlt : ∀ v : TangentSpace I p, ‖v‖ = 1 → ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : ∀ v : TangentSpace I p, ‖v‖ = 1 →
      geodesicSphereMeanCurvature I M p v r =
        ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
          ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
            ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
              ((Module.finrank ℝ E : ℝ) - 1) * k)) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : Fact (Module.finrank ℝ F = Module.finrank ℝ E))
      (N : Type) (_ : MetricSpace N) (_ : CompleteSpace N) (_ : ChartedSpace F N)
      (_ : IsManifold 𝓘(ℝ, F) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsRiemannianManifold 𝓘(ℝ, F) N)
      (p₀ : N) (hU₀ : IsNormalDomain 𝓘(ℝ, F) N p₀ (Metric.ball 0 r))
      (Φ : RiemannianIsometry I 𝓘(ℝ, F)
        (⟨riemannianExp I M p '' Metric.ball 0 r, hU.isOpen_image⟩ : Opens M)
        (⟨riemannianExp 𝓘(ℝ, F) N p₀ '' Metric.ball 0 r, hU₀.isOpen_image⟩ : Opens N)),
      (leviCivitaConnection 𝓘(ℝ, F) N).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) k ∧
      Φ ⟨p, hU.self_mem_image⟩ = ⟨p₀, hU₀.self_mem_image⟩ := by
  obtain ⟨F, _, _, _, hF_dim, N, _, _, _, _, _, _, _, p₀, hK₀, hU₀⟩ :=
    exists_spaceForm_normalBall_of_le_pi k (Module.finrank ℝ E - 1) hr fun hk_pos ↦ (hk hk_pos).le
  have hfin : Module.finrank ℝ E = Module.finrank ℝ F := by have h1 := hF_dim.out; omega
  obtain ⟨Φ, hΦp⟩ := exists_riemannianIsometry_normalBall_of_pullback hfin hU hU₀ hK₀
    fun _ hz w₁ w₂ ↦ inner_mfderiv_riemannianExp_of_forall_geodesicSphereMeanCurvature_eq
      hdim hr hdom hlt k hk heq (Metric.ball_subset_closedBall hz) w₁ w₂
  exact ⟨F, inferInstance, inferInstance, inferInstance, ⟨hfin.symm⟩, N, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, p₀,
    hU₀, Φ, hK₀, hΦp⟩

/-- **Normal-ball isometry to a space form from isotropic radial-area-density equality.**
Equality in `radialAreaDensity_le_exp_integral` for all unit `v ∈ T_p M` yields a center-preserving
smooth isometry onto the radius-`r` normal ball of a complete curvature-`k` space form. -/
theorem exists_riemannianIsometry_normalBall_spaceForm_of_forall_radialAreaDensity_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {r : ℝ} (hr : 0 < r)
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hdom : ∀ v : TangentSpace I p, ‖v‖ = 1 → r • v ∈ expDomain I M p)
    (hlt : ∀ v : TangentSpace I p, ‖v‖ = 1 → ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : ∀ v : TangentSpace I p, ‖v‖ = 1 →
      radialAreaDensity I M p v r =
        Real.exp (-∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
          (modelSine k t / modelSine k τ) ^ 2 *
            ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
              ((Module.finrank ℝ E : ℝ) - 1) * k)) *
          (modelSine k r) ^ (Module.finrank ℝ E - 1)) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : Fact (Module.finrank ℝ F = Module.finrank ℝ E))
      (N : Type) (_ : MetricSpace N) (_ : CompleteSpace N) (_ : ChartedSpace F N)
      (_ : IsManifold 𝓘(ℝ, F) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsRiemannianManifold 𝓘(ℝ, F) N)
      (p₀ : N) (hU₀ : IsNormalDomain 𝓘(ℝ, F) N p₀ (Metric.ball 0 r))
      (Φ : RiemannianIsometry I 𝓘(ℝ, F)
        (⟨riemannianExp I M p '' Metric.ball 0 r, hU.isOpen_image⟩ : Opens M)
        (⟨riemannianExp 𝓘(ℝ, F) N p₀ '' Metric.ball 0 r, hU₀.isOpen_image⟩ : Opens N)),
      (leviCivitaConnection 𝓘(ℝ, F) N).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) k ∧
      Φ ⟨p, hU.self_mem_image⟩ = ⟨p₀, hU₀.self_mem_image⟩ :=
  exists_riemannianIsometry_normalBall_spaceForm_of_forall_geodesicSphereMeanCurvature_eq
    hdim hr hU hdom hlt k hk fun v hv ↦
      geodesicSphereMeanCurvature_eq_of_radialAreaDensity_eq_exp_integral
        hdim hv hr (hdom v hv) (hlt v hv) k hk (heq v hv) r ⟨hr, le_rfl⟩

/-- **Constant sectional curvature on a normal ball from isotropic mean-curvature equality.** -/
theorem hasSectionalCurvatureAt_on_normalBall_of_forall_geodesicSphereMeanCurvature_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {r : ℝ} (hr : 0 < r)
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hdom : ∀ v : TangentSpace I p, ‖v‖ = 1 → r • v ∈ expDomain I M p)
    (hlt : ∀ v : TangentSpace I p, ‖v‖ = 1 → ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : ∀ v : TangentSpace I p, ‖v‖ = 1 →
      geodesicSphereMeanCurvature I M p v r =
        ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
          ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
            ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
              ((Module.finrank ℝ E : ℝ) - 1) * k))
    {q : M} (hq : q ∈ riemannianExp I M p '' Metric.ball 0 r) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) q k :=
  hasSectionalCurvatureAt_of_normalBall_pullback hdim hr (fun hk_pos ↦ (hk hk_pos).le) hU
    (fun _ hz w₁ w₂ ↦ inner_mfderiv_riemannianExp_of_forall_geodesicSphereMeanCurvature_eq
      hdim hr hdom hlt k hk heq (Metric.ball_subset_closedBall hz) w₁ w₂) hq

/-- **Constant sectional curvature on a normal ball from radial-area-density equality.** -/
theorem hasSectionalCurvatureAt_on_normalBall_of_forall_radialAreaDensity_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {r : ℝ} (hr : 0 < r)
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hdom : ∀ v : TangentSpace I p, ‖v‖ = 1 → r • v ∈ expDomain I M p)
    (hlt : ∀ v : TangentSpace I p, ‖v‖ = 1 → ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : ∀ v : TangentSpace I p, ‖v‖ = 1 →
      radialAreaDensity I M p v r =
        Real.exp (-∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
          (modelSine k t / modelSine k τ) ^ 2 *
            ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
              ((Module.finrank ℝ E : ℝ) - 1) * k)) *
          (modelSine k r) ^ (Module.finrank ℝ E - 1))
    {q : M} (hq : q ∈ riemannianExp I M p '' Metric.ball 0 r) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) q k :=
  hasSectionalCurvatureAt_on_normalBall_of_forall_geodesicSphereMeanCurvature_eq
    hdim hr hU hdom hlt k hk
    (fun v hv ↦ geodesicSphereMeanCurvature_eq_of_radialAreaDensity_eq_exp_integral
      hdim hv hr (hdom v hv) (hlt v hv) k hk (heq v hv) r ⟨hr, le_rfl⟩) hq

/-- **Pointwise constant sectional curvature at `p` from isotropic mean-curvature equality.**
Does not assume `IsNormalDomain` at radius `r`. -/
theorem hasSectionalCurvatureAt_of_forall_geodesicSphereMeanCurvature_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {r : ℝ} (hr : 0 < r)
    (hdom : ∀ v : TangentSpace I p, ‖v‖ = 1 → r • v ∈ expDomain I M p)
    (hlt : ∀ v : TangentSpace I p, ‖v‖ = 1 → ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : ∀ v : TangentSpace I p, ‖v‖ = 1 →
      geodesicSphereMeanCurvature I M p v r =
        ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
          ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
            ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
              ((Module.finrank ℝ E : ℝ) - 1) * k)) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) p k := by
  obtain ⟨r₀, hr₀, hU₀⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  have hr' : 0 < min r r₀ := lt_min hr hr₀
  have hU' : IsNormalDomain I M p (Metric.ball 0 (min r r₀)) :=
    hU₀.ball (Metric.ball_subset_ball (min_le_right _ _)) hr'
  exact hasSectionalCurvatureAt_of_normalBall_pullback hdim hr'
    (fun hk_pos ↦ ((min_le_left r r₀).trans_lt (hk hk_pos)).le) hU'
    (fun _ hz w₁ w₂ ↦ inner_mfderiv_riemannianExp_of_forall_geodesicSphereMeanCurvature_eq
      hdim hr hdom hlt k hk heq
      ((Metric.ball_subset_ball (min_le_left r r₀)).trans Metric.ball_subset_closedBall hz) w₁ w₂)
    hU'.self_mem_image

/-- **Pointwise constant sectional curvature at `p` from isotropic radial-area-density equality.**
Does not assume `IsNormalDomain` at radius `r`. -/
theorem hasSectionalCurvatureAt_of_forall_radialAreaDensity_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {r : ℝ} (hr : 0 < r)
    (hdom : ∀ v : TangentSpace I p, ‖v‖ = 1 → r • v ∈ expDomain I M p)
    (hlt : ∀ v : TangentSpace I p, ‖v‖ = 1 → ENNReal.ofReal r < firstConjugateTime I M p v)
    (k : ℝ) (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (heq : ∀ v : TangentSpace I p, ‖v‖ = 1 →
      radialAreaDensity I M p v r =
        Real.exp (-∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
          (modelSine k t / modelSine k τ) ^ 2 *
            ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
              (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
              ((Module.finrank ℝ E : ℝ) - 1) * k)) *
          (modelSine k r) ^ (Module.finrank ℝ E - 1)) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) p k :=
  hasSectionalCurvatureAt_of_forall_geodesicSphereMeanCurvature_eq
    hdim hr hdom hlt k hk fun v hv ↦
      geodesicSphereMeanCurvature_eq_of_radialAreaDensity_eq_exp_integral
        hdim hv hr (hdom v hv) (hlt v hv) k hk (heq v hv) r ⟨hr, le_rfl⟩

/-- **Global constant sectional curvature from mean-curvature equality at every point.** -/
theorem hasConstantSectionalCurvature_of_forall_geodesicSphereMeanCurvature_eq
    (hdim : 1 ≤ Module.finrank ℝ E) (k : ℝ)
    (heq : ∀ p : M, ∃ r : ℝ, 0 < r ∧ (0 < k → r < Real.pi / Real.sqrt k) ∧
      (∀ v : TangentSpace I p, ‖v‖ = 1 → r • v ∈ expDomain I M p) ∧
      (∀ v : TangentSpace I p, ‖v‖ = 1 → ENNReal.ofReal r < firstConjugateTime I M p v) ∧
      (∀ v : TangentSpace I p, ‖v‖ = 1 →
        geodesicSphereMeanCurvature I M p v r =
          ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
            ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
              ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
                (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
                (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
                ((Module.finrank ℝ E : ℝ) - 1) * k))) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k :=
  (CovariantDerivative.hasConstantSectionalCurvature_iff _ _ _).mpr fun p ↦ by
    obtain ⟨r, hr, hk, hdom, hlt, hH⟩ := heq p
    exact hasSectionalCurvatureAt_of_forall_geodesicSphereMeanCurvature_eq
      hdim hr hdom hlt k hk hH

/-- **Global constant sectional curvature from radial-area-density equality at every point.** -/
theorem hasConstantSectionalCurvature_of_forall_radialAreaDensity_eq
    (hdim : 1 ≤ Module.finrank ℝ E) (k : ℝ)
    (heq : ∀ p : M, ∃ r : ℝ, 0 < r ∧ (0 < k → r < Real.pi / Real.sqrt k) ∧
      (∀ v : TangentSpace I p, ‖v‖ = 1 → r • v ∈ expDomain I M p) ∧
      (∀ v : TangentSpace I p, ‖v‖ = 1 → ENNReal.ofReal r < firstConjugateTime I M p v) ∧
      (∀ v : TangentSpace I p, ‖v‖ = 1 →
        radialAreaDensity I M p v r =
          Real.exp (-∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
            (modelSine k t / modelSine k τ) ^ 2 *
              ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
                (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
                (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
                ((Module.finrank ℝ E : ℝ) - 1) * k)) *
            (modelSine k r) ^ (Module.finrank ℝ E - 1))) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k :=
  (CovariantDerivative.hasConstantSectionalCurvature_iff _ _ _).mpr fun p ↦ by
    obtain ⟨r, hr, hk, hdom, hlt, hF⟩ := heq p
    exact hasSectionalCurvatureAt_of_forall_radialAreaDensity_eq hdim hr hdom hlt k hk hF

end Rigidity

/-! ### 3. Constant-Curvature Converses -/

section ConstantCurvatureConverse

section Ricci

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Ricci curvature in constant sectional curvature.**
At a point `q` of sectional curvature `k`, `Ric_q(u, u) = (n - 1) * k * ‖u‖²`. -/
theorem ricciTensor_eq_of_hasSectionalCurvatureAt {q : M} {k : ℝ}
    (hK : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) q k)
    (u : TangentSpace I q) :
    (leviCivitaConnection I M).ricciTensor q u u =
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖u‖ ^ 2 := by
  have hric := (leviCivitaConnection I M).ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub q k
    (hK.curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero I))
  simpa only [LinearMap.smul_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
    TauCeti.finrank_tangentSpace (I := I)] using
      LinearMap.congr_fun (LinearMap.congr_fun hric u) u

/-- **Radial Ricci curvature along a unit-speed geodesic in constant sectional curvature.**
If `γ(t) = exp_p(t • v)` (`‖v‖ = 1`) has sectional curvature `k` at `γ(t)`, then
`Ric(γ'(t), γ'(t)) = (n - 1) * k`. -/
theorem ricciTensor_curveVelocity_eq_of_hasSectionalCurvatureAt [I.Boundaryless]
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r t : ℝ}
    (hdom : r • v ∈ expDomain I M p) (ht : t ∈ Icc 0 r) {k : ℝ}
    (hK : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • v)) k) :
    (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
      (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
      (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) =
      ((Module.finrank ℝ E : ℝ) - 1) * k := by
  have ht_dom : t • v ∈ expDomain I M p := mem_geodesicInterval_iff_smul_mem_expDomain.mp
    (ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom) ht)
  rw [ricciTensor_eq_of_hasSectionalCurvatureAt hK, curveVelocity_riemannianExp_smul ht_dom,
    ← real_inner_self_eq_norm_sq, inner_mfderiv_riemannianExp_unit_radial ht_dom hv, mul_one]

end Ricci

section RadialFormulas

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem injective_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t)
    (hdom : t • v ∈ expDomain I M p) {k : ℝ} (hk : 0 < k → t < Real.pi / Real.sqrt k)
    (hK : ∀ s ∈ Icc (0 : ℝ) t, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (s • v)) k) :
    Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  let w' : TangentSpace I p := w
  have hK1 : ∀ s ∈ Icc (0 : ℝ) 1, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (s • (t • v))) k :=
    fun s hs ↦ by
      rw [smul_smul]; exact hK (s * t) ⟨mul_nonneg hs.1 ht.le, by nlinarith [hs.2, ht]⟩
  have hinner := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hdom hK1 w' w'
  have hw' : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w' = 0 := hw
  rw [hw', inner_zero_left] at hinner
  have hs_pos : 0 < curvatureSine (k * ‖t • v‖ ^ 2) 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, hv, mul_one, curvatureSine_mul_sq_one k ht]
    exact div_pos (modelSine_pos ht hk) ht
  set a : ℝ := ⟪(ℝ ∙ (t • v)).starProjection w', (ℝ ∙ (t • v)).starProjection w'⟫_ℝ
  set b : ℝ := ⟪w' - (ℝ ∙ (t • v)).starProjection w', w' - (ℝ ∙ (t • v)).starProjection w'⟫_ℝ
  have ha_nn : 0 ≤ a := real_inner_self_nonneg
  have hb_nn : 0 ≤ b := real_inner_self_nonneg
  have ha0 : a = 0 := by nlinarith [pow_pos hs_pos 2]
  have hb0 : b = 0 := by nlinarith [pow_pos hs_pos 2]
  exact (sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 hb0)).trans
    ((inner_self_eq_zero (𝕜 := ℝ)).1 ha0)

/-- **Non-conjugacy in constant sectional curvature before the first model zero.** -/
theorem lt_firstConjugateTime_of_hasSectionalCurvatureAt
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) {k : ℝ} (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (hK : ∀ t ∈ Icc (0 : ℝ) r, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • v)) k) :
    ENNReal.ofReal r < firstConjugateTime I M p v := by
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have hle : ENNReal.ofReal r ≤ firstConjugateTime I M p v := by
    rw [firstConjugateTime_def]
    refine le_iInf₂ fun t ⟨ht_pos, hconj⟩ ↦ ?_
    by_contra hlt; push Not at hlt
    have htr : t < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hlt
    have ht_dom : t • v ∈ expDomain I M p :=
      mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht_pos.le, htr.le⟩)
    have ht_sub : Icc 0 t ⊆ geodesicInterval I M p v :=
      ordConnected_geodesicInterval.out zero_mem_geodesicInterval
        (mem_geodesicInterval_iff_smul_mem_expDomain.mpr ht_dom)
    have hinj := injective_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hv ht_pos ht_dom
      (fun hk_pos ↦ htr.trans (hk hk_pos)) fun s hs ↦ hK s ⟨hs.1, hs.2.trans htr.le⟩
    exact (isConjugateOn_iff_not_injective_mfderiv_riemannianExp
      (isGeodesicCurveOn_expRay ht_pos ht_dom) isPreconnected_Icc ht_sub
      (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le) ht_pos.ne').mp hconj hinj
  exact lt_firstConjugateTime_of_le_of_injective_mfderiv hr hdom hle
    (injective_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hv hr hdom hk hK)

/-- **Radial area density in constant sectional curvature:**
`radialAreaDensity I M p v r = (modelSine k r) ^ (n - 1)` when `K ≡ k` along `exp_p([0, r] • v)`. -/
theorem radialAreaDensity_eq_modelSine_pow_of_hasSectionalCurvatureAt
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {k : ℝ} (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (hK : ∀ t ∈ Icc (0 : ℝ) r, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • v)) k) :
    radialAreaDensity I M p v r = (modelSine k r) ^ (Module.finrank ℝ E - 1) := by
  let m := Module.finrank ℝ E - 1
  have hf0 : Orthonormal ℝ (({none} : Set (Option (Fin m))).domRestrict
      (fun _ : Option (Fin m) ↦ v)) :=
    ⟨fun _ ↦ hv, fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ absurd (Subtype.ext (ha.trans hb.symm)) hab⟩
  have hcard : Module.finrank ℝ (TangentSpace I p) = Fintype.card (Option (Fin m)) := by
    rw [Fintype.card_option, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I)]; omega
  obtain ⟨bp, hbp_eq⟩ := hf0.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbp_none : bp none = v := hbp_eq none rfl
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)).toLinearMap
  have hK1 : ∀ t ∈ Icc (0 : ℝ) 1, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • (r • v))) k :=
    fun t ht ↦ by rw [smul_smul]; exact hK (t * r) ⟨mul_nonneg ht.1 hr.le, by nlinarith [ht.2, hr]⟩
  have hsin_eq : curvatureSine (k * ‖r • v‖ ^ 2) 1 = modelSine k r / r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hv, mul_one, curvatureSine_mul_sq_one k hr]
  let d : Option (Fin m) → ℝ := Option.elim' 1 (fun _ ↦ (modelSine k r / r) ^ 2)
  have hperp_v (i : Fin m) : ⟪v, bp (some i)⟫_ℝ = 0 := by
    rw [← hbp_none]; exact bp.orthonormal.2 (Option.some_ne_none i).symm
  have hperp_rv (i : Fin m) : ⟪bp (some i), r • v⟫_ℝ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, hperp_v i, mul_zero]
  have hrad0 (i : Fin m) : ⟪T v, T (bp (some i))⟫_ℝ = 0 := by
    have hrad : ⟪T (r • v), T (bp (some i))⟫_ℝ = ⟪r • v, bp (some i)⟫_ℝ :=
      inner_mfderiv_riemannianExp_radial hdom
    rw [map_smul, real_inner_smul_left, real_inner_smul_left, hperp_v i, mul_zero] at hrad
    exact (mul_eq_zero.mp hrad).resolve_left hr.ne'
  have hgram : Matrix.gram ℝ (fun a ↦ T (bp a)) = Matrix.diagonal d := by
    ext a b; simp only [Matrix.gram_apply, Matrix.diagonal_apply]
    cases a with
    | none => cases b with
      | none =>
        simp only [↓reduceIte, d, Option.elim'_none, hbp_none]
        exact inner_mfderiv_riemannianExp_unit_radial hdom hv
      | some j => simp only [reduceCtorEq, ↓reduceIte, hbp_none]; exact hrad0 j
    | some i => cases b with
      | none =>
        simp only [reduceCtorEq, ↓reduceIte, hbp_none]; rw [real_inner_comm]; exact hrad0 i
      | some j =>
        simp only [Option.some.injEq, d, Option.elim'_some]
        rw [show ⟪T (bp (some i)), T (bp (some j))⟫_ℝ =
            curvatureSine (k * ‖r • v‖ ^ 2) 1 ^ 2 * ⟪bp (some i), bp (some j)⟫_ℝ from
          inner_mfderiv_riemannianExp_of_inner_eq_zero_of_hasSectionalCurvatureAt hdom hK1
            (bp (some i)) (bp (some j)) (hperp_rv i) (hperp_rv j), hsin_eq]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, real_inner_self_eq_norm_sq, bp.orthonormal.1, one_pow, mul_one]
        · simp only [hij, ↓reduceIte,
            bp.orthonormal.2 (fun h ↦ hij (Option.some.inj h)), mul_zero]
  have hsq : T.normDet ^ 2 = ((modelSine k r / r) ^ m) ^ 2 := by
    have h1 := LinearMap.normDet_sq_eq_det_gram T bp
    simp only [RCLike.ofReal_real_eq_id, id_eq, hgram, Matrix.det_diagonal,
      Fintype.prod_option, d, Option.elim'_none, Option.elim'_some, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at h1
    rw [h1, ← pow_mul, mul_comm 2 m, pow_mul]
  have hnd : T.normDet = (modelSine k r / r) ^ m :=
    (sq_eq_sq₀ (LinearMap.normDet_nonneg T)
      (pow_nonneg (div_nonneg (modelSine_pos hr hk).le hr.le) m)).mp hsq
  rw [radialAreaDensity_def]
  change r ^ m * T.normDet = (modelSine k r) ^ m
  rw [hnd, div_pow, mul_div_cancel₀ _ (pow_ne_zero m hr.ne')]

/-- **Geodesic sphere mean curvature in constant sectional curvature:**
`geodesicSphereMeanCurvature I M p v r = (n - 1) * modelCotangent k r`. -/
theorem geodesicSphereMeanCurvature_eq_mul_modelCotangent_of_hasSectionalCurvatureAt
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {k : ℝ} (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (hK : ∀ t ∈ Icc (0 : ℝ) r, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • v)) k) :
    geodesicSphereMeanCurvature I M p v r =
      ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r := by
  have hd1 := (hasDerivAt_log_radialAreaDensity hv hr hdom
    (lt_firstConjugateTime_of_hasSectionalCurvatureAt hv hr hdom hk hK) hdim).hasDerivWithinAt
    (s := Ioc 0 r)
  have hd2 : HasDerivWithinAt
      (fun t ↦ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log (modelSine k t))
      (((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r) (Ioc 0 r) r := by
    refine HasDerivAt.hasDerivWithinAt ?_
    rw [Nat.cast_sub hdim, Nat.cast_one]
    exact (((hasDerivAt_modelSine k r).log (modelSine_pos hr hk).ne').const_mul _).congr_deriv
      (congrArg _ (show modelCosine k r / modelSine k r = modelCotangent k r from rfl))
  have hsub : Icc 0 r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have heq_on : ∀ t ∈ Ioc 0 r, Real.log (radialAreaDensity I M p v t) =
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.log (modelSine k t) := fun t ht ↦ by
    rw [radialAreaDensity_eq_modelSine_pow_of_hasSectionalCurvatureAt hdim hv ht.1
        (mem_geodesicInterval_iff_smul_mem_expDomain.mp (hsub ⟨ht.1.le, ht.2⟩))
        (fun hk_pos ↦ ht.2.trans_lt (hk hk_pos))
        (fun s hs ↦ hK s ⟨hs.1, hs.2.trans ht.2⟩), Real.log_pow]
  have hu := uniqueDiffOn_Ioc 0 r r ⟨hr, le_rfl⟩
  rw [← hd1.derivWithin hu, ← (hd2.congr heq_on (heq_on r ⟨hr, le_rfl⟩)).derivWithin hu]

/-- **Equality in `geodesicSphereMeanCurvature_le` for constant sectional curvature.** -/
theorem geodesicSphereMeanCurvature_eq_of_hasSectionalCurvatureAt
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {k : ℝ} (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (hK : ∀ t ∈ Icc (0 : ℝ) r, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • v)) k) :
    geodesicSphereMeanCurvature I M p v r =
      ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r -
        ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k) := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht_u ↦ by
      have ht : t ∈ Icc 0 r := uIcc_of_le hr.le ▸ ht_u
      rw [ricciTensor_curveVelocity_eq_of_hasSectionalCurvatureAt hv hdom ht (hK t ht), sub_self,
        mul_zero]),
    intervalIntegral.integral_zero, sub_zero]
  exact geodesicSphereMeanCurvature_eq_mul_modelCotangent_of_hasSectionalCurvatureAt
    hdim hv hr hdom hk hK

/-- **Equality in `radialAreaDensity_le_exp_integral` for constant sectional curvature.** -/
theorem radialAreaDensity_eq_exp_integral_of_hasSectionalCurvatureAt
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) (hdom : r • v ∈ expDomain I M p)
    {k : ℝ} (hk : 0 < k → r < Real.pi / Real.sqrt k)
    (hK : ∀ t ∈ Icc (0 : ℝ) r, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • v)) k) :
    radialAreaDensity I M p v r =
      Real.exp (-∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        (modelSine k t / modelSine k τ) ^ 2 *
          ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
            (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
            ((Module.finrank ℝ E : ℝ) - 1) * k)) *
        (modelSine k r) ^ (Module.finrank ℝ E - 1) := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun τ hτ_u ↦ by
      have hτ : τ ∈ Icc 0 r := uIcc_of_le hr.le ▸ hτ_u
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht_u ↦ by
          have ht : t ∈ Icc 0 r :=
            let ht' : t ∈ Icc 0 τ := uIcc_of_le hτ.1 ▸ ht_u; ⟨ht'.1, ht'.2.trans hτ.2⟩
          rw [ricciTensor_curveVelocity_eq_of_hasSectionalCurvatureAt hv hdom ht (hK t ht),
            sub_self, mul_zero]),
        intervalIntegral.integral_zero]),
    intervalIntegral.integral_zero, neg_zero, Real.exp_zero, one_mul]
  exact radialAreaDensity_eq_modelSine_pow_of_hasSectionalCurvatureAt hdim hv hr hdom hk hK

end RadialFormulas

end ConstantCurvatureConverse

/-! ### 4. Concrete Nontrivial Witness on the Round Unit 2-Sphere -/

section Witness

/-- **Concrete witness on the round unit `2`-sphere.**
Verifies `[Nontrivial]`, the curvature-`1` formulas `radialAreaDensity = Real.sin r` and
`geodesicSphereMeanCurvature = Real.cos r / Real.sin r`, and rigidity recovery of
`HasSectionalCurvatureAt ... q 1` on `exp_p '' Metric.ball 0 r` for `0 < r < π`. -/
theorem unitTwoSphere_jacobianRigidity_witness
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {r : ℝ} (hr : 0 < r) (hrpi : r < Real.pi) :
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (∀ v : TangentSpace (𝓡 2) p, ‖v‖ = 1 →
      radialAreaDensity (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p v r =
        Real.sin r ∧
      geodesicSphereMeanCurvature (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p v r =
        Real.cos r / Real.sin r) ∧
    (∀ q ∈ riemannianExp (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p ''
        Metric.ball 0 r,
      (leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) q 1) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hK (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (hasConstantSectionalCurvature_sphere
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).hasSectionalCurvatureAt x
  have hU_pi := TauCeti.isNormalDomain_ball_unitSphere (n := 2) p Real.pi_pos le_rfl
  have hU := TauCeti.isNormalDomain_ball_unitSphere (n := 2) p hr hrpi.le
  have hdom (v : TangentSpace (𝓡 2) p) (hv : ‖v‖ = 1) :
      r • v ∈ expDomain (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p :=
    hU_pi.subset_expDomain (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, hv, mul_one]; exact hrpi)
  have hk : (0 : ℝ) < 1 → r < Real.pi / Real.sqrt 1 := fun _ ↦ by simpa [Real.sqrt_one] using hrpi
  have hlt (v : TangentSpace (𝓡 2) p) (hv : ‖v‖ = 1) :=
    lt_firstConjugateTime_of_hasSectionalCurvatureAt hv hr (hdom v hv) hk fun _ _ ↦ hK _
  have hcos1 : modelCosine 1 r = Real.cos r := by
    have h1 := (hasDerivAt_modelSine 1 r).unique
      ((hasDerivAt_curvatureSine 1 r).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ modelSine_eq_curvatureSine 1 t))
    simpa [curvatureCosine_of_pos one_pos, Real.sqrt_one] using h1
  have hsin1 : modelSine 1 r = Real.sin r := by
    simpa [Real.sqrt_one] using modelSine_of_pos one_pos r
  refine ⟨⟨⟨p, -p, ne_neg_of_mem_unit_sphere ℝ p⟩⟩, fun v hv ↦ ⟨?_, ?_⟩, fun q hq ↦
    hasSectionalCurvatureAt_on_normalBall_of_forall_radialAreaDensity_eq hdim hr hU hdom hlt 1 hk
      (fun w hw ↦ radialAreaDensity_eq_exp_integral_of_hasSectionalCurvatureAt
        hdim hw hr (hdom w hw) hk fun _ _ ↦ hK _) hq⟩
  · simpa [finrank_euclideanSpace_fin, hsin1] using
      radialAreaDensity_eq_modelSine_pow_of_hasSectionalCurvatureAt hdim hv hr (hdom v hv) hk
        fun _ _ ↦ hK _
  · have hcot : modelCotangent 1 r = Real.cos r / Real.sin r := by
      change modelCosine 1 r / modelSine 1 r = Real.cos r / Real.sin r; rw [hcos1, hsin1]
    rw [geodesicSphereMeanCurvature_eq_mul_modelCotangent_of_hasSectionalCurvatureAt
      hdim hv hr (hdom v hv) hk (fun _ _ ↦ hK _), hcot, finrank_euclideanSpace_fin]; norm_num

end Witness

end TauCeti.Manifold

end

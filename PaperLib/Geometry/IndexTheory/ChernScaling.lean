/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.ChernCutoff
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Unit
public import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Local Annulus Scaling Limit for the Chern Transgression Form

Given a smooth function `f` on a `2r`-dimensional oriented smooth Riemannian manifold `M`
(`1 ≤ r`) with a nondegenerate critical point `p` and a normal ball `exp_p '' ball 0 R`, this
module proves `TauCeti.tendsto_integralTopForm_localAnnulusForm`: as the annulus radius `ε → 0⁺`,
the integral of `localAnnulusForm` for the unit gradient of `f` converges to
`(-1) ^ manifoldMorseIndex (𝓡 (2 * r)) f p`.
-/

open Bundle CovariantDerivative FiberBundle Filter MeasureTheory Metric Set TauCeti.Manifold
open scoped ContDiff RealInnerProductSpace Manifold Topology

namespace TauCeti

public section

variable {r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
  [T2Space M] [IsManifold (𝓡 (2 * r)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
    (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]

/-- Derivative at `0` of the normal-coordinate parametrization `y ↦ exp_p (b.repr.symm y)`. -/
private theorem mfderiv_normalExp_zero {p : M} {R : ℝ} (hR : 0 < R)
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (v : EuclideanSpace ℝ (Fin (2 * r))) :
    mfderiv (𝓡 (2 * r)) (𝓡 (2 * r))
      (fun y : EuclideanSpace ℝ (Fin (2 * r)) ↦ riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y))
      0 v = b.repr.symm v := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  have h1 : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 (2 * r)) p) (𝓡 (2 * r))
      (riemannianExp (𝓡 (2 * r)) M p) 0 :=
    (hN.isLocalDiffeomorphOn ⟨0, mem_ball_self hR⟩).contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 (2 * r)) 𝓘(ℝ, TangentSpace (𝓡 (2 * r)) p) b.repr.symm 0 :=
    ((b.repr.symm.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff 0).mdifferentiableAt
      (by simp)
  have hcomp := mfderiv_comp (0 : E) (by simpa only [map_zero] using h1) h2
  have hval := ContinuousLinearMap.ext_iff.mp hcomp v
  have hsymm : mfderiv (𝓡 (2 * r)) 𝓘(ℝ, TangentSpace (𝓡 (2 * r)) p) b.repr.symm 0 v =
      b.repr.symm v := by
    have h := ContinuousLinearMap.ext_iff.mp
      (mfderiv_eq_fderiv (𝕜 := ℝ) (f := (b.repr.symm : E → TangentSpace (𝓡 (2 * r)) p))
        (x := (0 : E))) v
    refine h.trans ?_
    change fderiv ℝ b.repr.symm.toContinuousLinearEquiv 0 v = b.repr.symm v
    rw [b.repr.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv]; rfl
  have hexp : ∀ w, w = 0 →
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 (2 * r)) p) (𝓡 (2 * r))
        (riemannianExp (𝓡 (2 * r)) M p) w (b.repr.symm v) = b.repr.symm v := by
    rintro _ rfl
    exact mfderiv_riemannianExp_apply_zero p (b.repr.symm v)
  refine hval.trans ?_
  change mfderiv 𝓘(ℝ, TangentSpace (𝓡 (2 * r)) p) (𝓡 (2 * r))
    (riemannianExp (𝓡 (2 * r)) M p) (b.repr.symm 0)
    (mfderiv (𝓡 (2 * r)) 𝓘(ℝ, TangentSpace (𝓡 (2 * r)) p) b.repr.symm 0 v) = b.repr.symm v
  rw [hsymm]
  exact hexp _ (map_zero _)

/-- Derivative at `0` of the normal-coordinate gradient `G` equals the Hessian operator `H`. -/
private theorem normal_grad_hasFDerivAt
    {f : M → ℝ} (hf : ContMDiff (𝓡 (2 * r)) 𝓘(ℝ) ∞ f)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint (𝓡 (2 * r)) f p)
    {R : ℝ} (hR : 0 < R) (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (H : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r)))
    (hH_inner : ∀ v w, ⟪H v, w⟫ =
      criticalHessian (𝓡 (2 * r)) f p (b.repr.symm v) (b.repr.symm w))
    (hq_sm : ContMDiffOn (𝓡 (2 * r)) (𝓡 (2 * r)) ∞
      (fun y : EuclideanSpace ℝ (Fin (2 * r)) ↦
        riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)) (Metric.ball 0 R))
    (hG_sm : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (2 * r)) ↦ WithLp.toLp 2 (fun i ↦
        ⟪Manifold.mgradient (𝓡 (2 * r)) f (riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)),
          normalOrthonormalFrame (𝓡 (2 * r)) M p (Metric.ball 0 R) b i
            (riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y))⟫)) (Metric.ball 0 R)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (2 * r)) ↦ WithLp.toLp 2 (fun i ↦
        ⟪Manifold.mgradient (𝓡 (2 * r)) f (riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)),
          normalOrthonormalFrame (𝓡 (2 * r)) M p (Metric.ball 0 R) b i
            (riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y))⟫))
      (H : EuclideanSpace ℝ (Fin (2 * r)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) 0 := by
  let _ : IsManifold (𝓡 (2 * r)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let bE := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  let q : E → M := fun y ↦ riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)
  let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (Metric.ball 0 R) b
  let G : E → E := fun y ↦
    WithLp.toLp 2 (fun i ↦ ⟪Manifold.mgradient (𝓡 (2 * r)) f (q y), e i (q y)⟫)
  have hcrit : mvfderiv (𝓡 (2 * r)) f p = 0 := mem_criticalPoints.mp hp.mem_criticalPoints
  have hgrad_p : Manifold.mgradient (𝓡 (2 * r)) f p = 0 := mgradient_eq_zero_iff.mpr hcrit
  have hq0 : q 0 = p := by simp [q]
  have hgrad_sm : ContMDiff (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
      (fun x : M ↦ (⟨x, Manifold.mgradient (𝓡 (2 * r)) f x⟩ :
        TangentBundle (𝓡 (2 * r)) M)) :=
    fun x ↦ Manifold.contMDiffAt_mgradient (n := ∞) (by simpa using hf x)
  have hdiff0 : DifferentiableAt ℝ G 0 :=
    (hG_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).differentiableAt (by simp)
  refine hdiff0.hasFDerivAt.congr_fderiv ?_
  ext v i
  have hproj : HasFDerivAt (⇑(EuclideanSpace.proj i) ∘ G)
      ((EuclideanSpace.proj i).comp (fderiv ℝ G 0)) 0 :=
    (EuclideanSpace.proj i).hasFDerivAt.comp 0 hdiff0.hasFDerivAt
  have hcoord_eq : fderiv ℝ (fun y : E ↦ G y i) 0 v = (fderiv ℝ G 0 v) i := by
    change fderiv ℝ (⇑(EuclideanSpace.proj i) ∘ G) 0 v = _
    rw [hproj.fderiv]; rfl
  rw [← hcoord_eq]
  let g_i : M → ℝ := fun x ↦ ⟪Manifold.mgradient (𝓡 (2 * r)) f x, e i x⟫
  have hg_diff : MDiffAt g_i p := by
    have h2 : ContMDiffAt (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
        (fun x : M ↦ (⟨x, e i x⟩ : TangentBundle (𝓡 (2 * r)) M)) p :=
      (hN.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
        (hN.isOpen_image.mem_nhds hN.self_mem_image)
    exact (ContMDiffAt.inner_bundle (IB := 𝓡 (2 * r)) (F := E)
      (E := fun x : M ↦ TangentSpace (𝓡 (2 * r)) x) (b := id)
      (hgrad_sm p) h2).mdifferentiableAt (by simp)
  have hq_diff0 : MDiffAt q 0 :=
    (hq_sm.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).mdifferentiableAt (by simp)
  have hchain : fderiv ℝ (fun y : E ↦ G y i) 0 v =
      mvfderiv (𝓡 (2 * r)) g_i p (b.repr.symm v) := by
    have h1 : fderiv ℝ (fun y : E ↦ G y i) 0 v =
        mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (g_i ∘ q) 0 v := by
      rw [← mvfderiv_eq_fderiv_apply (fun y : E ↦ G y i) 0 v]
      exact (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (g_i ∘ q) 0 v).trans
        (NormedSpace.fromTangentSpace_apply _ _)
    have h2 : mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (g_i ∘ q) 0 v =
        mfderiv (𝓡 (2 * r)) 𝓘(ℝ) g_i (q 0) (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) q 0 v) :=
      ContinuousLinearMap.ext_iff.mp
        (mfderiv_comp 0 (by rwa [hq0] : MDiffAt g_i (q 0)) hq_diff0) v
    have h3a : mfderiv (𝓡 (2 * r)) 𝓘(ℝ) g_i (q 0) (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) q 0 v) =
        mfderiv (𝓡 (2 * r)) 𝓘(ℝ) g_i (q 0) (b.repr.symm v) :=
      congrArg (mfderiv (𝓡 (2 * r)) 𝓘(ℝ) g_i (q 0)) (mfderiv_normalExp_zero hR hN b v)
    have h3b : ∀ x, x = p →
        mfderiv (𝓡 (2 * r)) 𝓘(ℝ) g_i x (b.repr.symm v) =
          mvfderiv (𝓡 (2 * r)) g_i p (b.repr.symm v) := by
      intro x hx
      subst hx
      exact ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply g_i x (b.repr.symm v)).trans
        (NormedSpace.fromTangentSpace_apply _ _)).symm
    exact h1.trans (h2.trans (h3a.trans (h3b (q 0) hq0)))
  rw [hchain]
  have hgrad_diff : MDiffAt (T% (Manifold.mgradient (𝓡 (2 * r)) f)) p :=
    (hgrad_sm p).mdifferentiableAt (by simp)
  have he_diff : MDiffAt (T% (e i)) p :=
    ((hN.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
      (hN.isOpen_image.mem_nhds hN.self_mem_image)).mdifferentiableAt (by simp)
  have hmet := (isMetricCompatible_leviCivitaConnection (𝓡 (2 * r))).mvfderiv_inner_eq
    (FiberBundle.extend E (b.repr.symm v)) hgrad_diff he_diff
  dsimp only at hmet
  rw [FiberBundle.extend_apply_self, hgrad_p, inner_zero_left, add_zero] at hmet
  have hei : e i p = b i := hN.normalOrthonormalFrame_self b i
  rw [hei] at hmet
  change mvfderiv (𝓡 (2 * r)) g_i p (b.repr.symm v) = (H v) i
  rw [hmet, ← criticalHessian_apply_eq_inner_covariantDerivative
    ((hf p).of_le (by simp)) BoundarylessManifold.isInteriorPoint hcrit
    (isMetricCompatible_leviCivitaConnection (𝓡 (2 * r)))]
  have hbi : b i = b.repr.symm (bE i) := by
    apply b.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext j; simp [bE, EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_self]
  rw [hbi, ← hH_inner v (bE i), real_inner_comm]
  exact EuclideanSpace.basisFun_inner (Fin (2 * r)) ℝ (H v) i

/-- Normal-coordinate gradient `G y = (⟪grad f (q y), e i (q y)⟫)_i`: smoothness, vanishing at
`0`, derivative `fderiv G 0 = H`, norm identity, and orientation preservation of `q` near `0`. -/
private theorem normal_grad_props
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r)))
    {f : M → ℝ} (hf : ContMDiff (𝓡 (2 * r)) 𝓘(ℝ) ∞ f)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint (𝓡 (2 * r)) f p)
    {R : ℝ} (hR : 0 < R) (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hb_or : b.toBasis.orientation = o.orientationAt p)
    (H : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r)))
    (hH_inner : ∀ v w, ⟪H v, w⟫ =
      criticalHessian (𝓡 (2 * r)) f p (b.repr.symm v) (b.repr.symm w)) :
    let E := EuclideanSpace ℝ (Fin (2 * r))
    let q : E → M := fun y ↦ riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)
    let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (Metric.ball 0 R) b
    let G : E → E := fun y ↦
      WithLp.toLp 2 (fun i ↦ ⟪Manifold.mgradient (𝓡 (2 * r)) f (q y), e i (q y)⟫)
    let s : Π x : M, TangentSpace (𝓡 (2 * r)) x :=
      fun x ↦ NormedSpace.normalize (Manifold.mgradient (𝓡 (2 * r)) f x)
    ContMDiffOn (𝓡 (2 * r)) (𝓡 (2 * r)) ∞ q (Metric.ball 0 R) ∧
      G 0 = 0 ∧ ContDiffOn ℝ ∞ G (Metric.ball 0 R) ∧ HasFDerivAt G (H : E →L[ℝ] E) 0 ∧
      (∀ y ∈ Metric.ball (0 : E) R, ‖G y‖ = ‖Manifold.mgradient (𝓡 (2 * r)) f (q y)‖) ∧
      (∀ y ∈ Metric.ball (0 : E) R, ∀ i, chernU s e i (q y) = (‖G y‖⁻¹ • G y) i) ∧
      (∀ᶠ y in 𝓝 (0 : E),
        Manifold.Orientation.IsOrientationPreservingAt (stdOrientation r) o q y) := by
  let _ : IsManifold (𝓡 (2 * r)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  intro E q e G s
  let bE := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  have hq_mem (y : E) (hy : y ∈ Metric.ball (0 : E) R) :
      q y ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R := by
    refine ⟨b.repr.symm y, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hy ⊢
    simpa only [LinearIsometryEquiv.norm_map] using hy
  have hexp_sm : ContMDiffOn 𝓘(ℝ, TangentSpace (𝓡 (2 * r)) p) (𝓡 (2 * r)) ∞
      (riemannianExp (𝓡 (2 * r)) M p) (Metric.ball 0 R) :=
    fun v hv ↦ (hN.isLocalDiffeomorphOn ⟨v, hv⟩).contMDiffAt.contMDiffWithinAt
  have hq_sm : ContMDiffOn (𝓡 (2 * r)) (𝓡 (2 * r)) ∞ q (Metric.ball 0 R) := by
    have hmap : MapsTo b.repr.symm (Metric.ball (0 : E) R) (Metric.ball 0 R) := fun y hy ↦ by
      rw [mem_ball_zero_iff] at hy ⊢
      simpa only [LinearIsometryEquiv.norm_map] using hy
    exact hexp_sm.comp
      ((b.repr.symm.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff.contMDiffOn) hmap
  have hcrit : mvfderiv (𝓡 (2 * r)) f p = 0 := mem_criticalPoints.mp hp.mem_criticalPoints
  have hgrad_p : Manifold.mgradient (𝓡 (2 * r)) f p = 0 := mgradient_eq_zero_iff.mpr hcrit
  have hq0 : q 0 = p := by simp [q]
  have hG0 : G 0 = 0 := by
    ext i
    change ⟪Manifold.mgradient (𝓡 (2 * r)) f (q 0), e i (q 0)⟫ = 0
    rw [hq0, hgrad_p, inner_zero_left]
  have hgrad_sm : ContMDiff (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
      (fun x : M ↦ (⟨x, Manifold.mgradient (𝓡 (2 * r)) f x⟩ :
        TangentBundle (𝓡 (2 * r)) M)) :=
    fun x ↦ Manifold.contMDiffAt_mgradient (n := ∞) (by simpa using hf x)
  have hG_sm : ContDiffOn ℝ ∞ G (Metric.ball 0 R) := by
    have hcoord (i : Fin (2 * r)) : ContDiffOn ℝ ∞ (fun y : E ↦ G y i) (Metric.ball 0 R) := by
      have h1 : ContMDiffOn (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
          (fun y : E ↦ (⟨q y, Manifold.mgradient (𝓡 (2 * r)) f (q y)⟩ :
            TangentBundle (𝓡 (2 * r)) M)) (Metric.ball 0 R) :=
        hgrad_sm.comp_contMDiffOn hq_sm
      have h2 : ContMDiffOn (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
          (fun y : E ↦ (⟨q y, e i (q y)⟩ : TangentBundle (𝓡 (2 * r)) M)) (Metric.ball 0 R) :=
        (hN.contMDiffOn_normalOrthonormalFrame b i).comp hq_sm hq_mem
      have hmd : ContMDiffOn (𝓡 (2 * r)) 𝓘(ℝ) ∞ (fun y : E ↦ G y i) (Metric.ball 0 R) := by
        simpa [G] using ContMDiffOn.inner_bundle (IB := 𝓡 (2 * r)) (F := E)
          (E := fun x : M ↦ TangentSpace (𝓡 (2 * r)) x) (b := q) h1 h2
      exact contMDiffOn_iff_contDiffOn.mp hmd
    have hG_sum : G = fun y ↦ ∑ i : Fin (2 * r), G y i • bE i := funext fun y ↦ by
      ext j
      simp [bE, EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [hG_sum]
    exact ContDiffOn.sum fun i _ ↦ (hcoord i).smul contDiffOn_const
  have hG_fderiv0 : HasFDerivAt G (H : E →L[ℝ] E) 0 :=
    normal_grad_hasFDerivAt hf hp hR hN b H hH_inner hq_sm hG_sm
  have hnorm_G (y : E) (hy : y ∈ Metric.ball (0 : E) R) :
      ‖G y‖ = ‖Manifold.mgradient (𝓡 (2 * r)) f (q y)‖ := by
    let b_y := ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt
      (hq_mem y hy)).toOrthonormalBasis (by
        convert hN.orthonormal_normalOrthonormalFrame b (hq_mem y hy) using 1
        funext j
        exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe (hq_mem y hy) j)
    have hby (j : Fin (2 * r)) : b_y j = e j (q y) := by
      rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
      exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe (hq_mem y hy) j
    have hrepr : b_y.repr (Manifold.mgradient (𝓡 (2 * r)) f (q y)) = G y := by
      ext j; simp only [OrthonormalBasis.repr_apply_apply, hby, G, real_inner_comm]
    rw [← hrepr, LinearIsometryEquiv.norm_map]
  have hchernU_G (y : E) (hy : y ∈ Metric.ball (0 : E) R) (i : Fin (2 * r)) :
      chernU s e i (q y) = (‖G y‖⁻¹ • G y) i := by
    rw [chernU_apply, hnorm_G y hy]
    change ⟪‖Manifold.mgradient (𝓡 (2 * r)) f (q y)‖⁻¹ • Manifold.mgradient (𝓡 (2 * r)) f (q y),
      e i (q y)⟫ = _
    rw [real_inner_smul_left]
    rfl
  have hbi (i : Fin (2 * r)) : b.repr.symm (bE i) = b i := by
    apply b.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext j; simp [bE, EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_self]
  have hq_or0 : Manifold.Orientation.IsOrientationPreservingAt (stdOrientation r) o q 0 := by
    let bE0 : Module.Basis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) (0 : E)) := bE.toBasis
    let b0 : Module.Basis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) (q 0)) := b.toBasis
    refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_basis bE0 b0
      (fun i ↦ (mfderiv_normalExp_zero hR hN b (bE i)).trans (hbi i))).mpr ?_
    have hor_0 : bE0.orientation = (stdOrientation r).orientationAt 0 := by
      rw [stdOrientation_def, Manifold.Orientation.orientationAt_model]; rfl
    have hor_q0 : b0.orientation = o.orientationAt (q 0) := by
      change b.toBasis.orientation = o.orientationAt (q 0)
      rw [hq0, hb_or]
    exact iff_of_true hor_0 hor_q0
  have hq_or_ev : ∀ᶠ y in 𝓝 (0 : E),
      Manifold.Orientation.IsOrientationPreservingAt (stdOrientation r) o q y :=
    Manifold.Orientation.eventually_isOrientationPreservingAt
      ((hq_sm.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).of_le (by simp)) hq_or0
  exact ⟨hq_sm, hG0, hG_sm, hG_fderiv0, hnorm_G, hchernU_G, hq_or_ev⟩

/-- Mean-value linear lower bound `c₀ * ‖y‖ ≤ ‖G y‖` on `closedBall 0 (2 * ρ)` for `G 0 = 0`
with invertible derivative `H` at `0`. -/
private theorem exists_linear_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {H : E ≃L[ℝ] E} {R r_o : ℝ} (hR : 0 < R) (hr_o : 0 < r_o)
    (hG0 : G 0 = 0) (hG_sm : ContDiffOn ℝ ∞ G (Metric.ball 0 R))
    (hG_fd : HasFDerivAt G (H : E →L[ℝ] E) 0) :
    ∃ ρ > 0, ∃ c₀ > 0, 3 * ρ < R ∧ 3 * ρ < r_o ∧
      ∀ y ∈ Metric.closedBall (0 : E) (2 * ρ), c₀ * ‖y‖ ≤ ‖G y‖ := by
  let c₀ : ℝ := (2 * (‖(H.symm : E →L[ℝ] E)‖ + 1))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (by positivity)
  have hH_lower (y : E) : 2 * c₀ * ‖y‖ ≤ ‖H y‖ := by
    have hle : ‖y‖ ≤ ‖(H.symm : E →L[ℝ] E)‖ * ‖H y‖ := by
      have := (H.symm : E →L[ℝ] E).le_opNorm (H y)
      simpa only [ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] using this
    have hle' : ‖y‖ ≤ (‖(H.symm : E →L[ℝ] E)‖ + 1) * ‖H y‖ :=
      hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hpos : 0 < ‖(H.symm : E →L[ℝ] E)‖ + 1 := by positivity
    calc 2 * c₀ * ‖y‖ = (‖(H.symm : E →L[ℝ] E)‖ + 1)⁻¹ * ‖y‖ := by
          dsimp [c₀]; field_simp [hpos.ne']
      _ ≤ ‖H y‖ := by rwa [inv_mul_le_iff₀ hpos]
  have hcont : ContinuousAt (fderiv ℝ G) 0 :=
    (hG_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt_fderiv (by simp)
  have hclose : ∀ᶠ y in 𝓝 (0 : E), ‖fderiv ℝ G y - (H : E →L[ℝ] E)‖ < c₀ := by
    filter_upwards [(Metric.tendsto_nhds.mp hcont) c₀ hc₀_pos] with y hy
    rwa [dist_eq_norm, hG_fd.fderiv] at hy
  obtain ⟨r_m, hr_m_pos, hr_m⟩ := Metric.eventually_nhds_iff_ball.mp hclose
  let ρ : ℝ := (min (min R r_o) r_m) / 4
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have h3R : 3 * ρ < R := by
    have : min (min R r_o) r_m ≤ R := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [ρ]; linarith
  have h3o : 3 * ρ < r_o := by
    have : min (min R r_o) r_m ≤ r_o := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [ρ]; linarith
  have h2m : 2 * ρ < r_m := by
    have : min (min R r_o) r_m ≤ r_m := min_le_right _ _
    dsimp [ρ]; linarith
  refine ⟨ρ, hρ_pos, c₀, hc₀_pos, h3R, h3o, fun y hy ↦ ?_⟩
  let r_u : ℝ := min R r_m
  have hr_u_pos : 0 < r_u := lt_min hR hr_m_pos
  have hy_u : y ∈ Metric.ball (0 : E) r_u := by
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_ball_zero_iff]
    exact lt_min (by linarith) (by linarith)
  have hdiff_on : DifferentiableOn ℝ (fun x ↦ G x - H x) (Metric.ball 0 r_u) := by
    intro x hx
    have hxR : x ∈ Metric.ball (0 : E) R := ball_subset_ball (min_le_left _ _) hx
    exact ((hG_sm.contDiffAt (isOpen_ball.mem_nhds hxR)).differentiableAt (by simp)
      |>.sub H.differentiableAt).differentiableWithinAt
  have hbound : ∀ x ∈ Metric.ball (0 : E) r_u,
      ‖fderivWithin ℝ (fun w ↦ G w - H w) (Metric.ball 0 r_u) x‖ ≤ c₀ := by
    intro x hx
    have hxR : x ∈ Metric.ball (0 : E) R := ball_subset_ball (min_le_left _ _) hx
    have hxrm : x ∈ Metric.ball (0 : E) r_m := ball_subset_ball (min_le_right _ _) hx
    have hGd : DifferentiableAt ℝ G x :=
      (hG_sm.contDiffAt (isOpen_ball.mem_nhds hxR)).differentiableAt (by simp)
    have hsub : HasFDerivAt (fun w ↦ G w - H w) (fderiv ℝ G x - (H : E →L[ℝ] E)) x :=
      hGd.hasFDerivAt.sub H.hasFDerivAt
    rw [hsub.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hx)]
    exact (hr_m x hxrm).le
  have hmvt := Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiff_on hbound
    (convex_ball 0 r_u) (mem_ball_self hr_u_pos) hy_u
  simp only [hG0, map_zero, sub_zero] at hmvt
  have htri := norm_sub_norm_le (H y) (G y)
  have hcomm : ‖H y - G y‖ = ‖G y - H y‖ := norm_sub_rev _ _
  linarith [hH_lower y]

/-- Uniform compact bounds for the normal-frame connection coefficients `conn`, curvature
components, `fderiv G`, and the cutoff derivative `d(chernCutoff ‖·‖)`. -/
private theorem exists_normal_frame_bounds {p : M} {R ρ : ℝ} (h2ρ : 2 * ρ < R)
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    {G : EuclideanSpace ℝ (Fin (2 * r)) → EuclideanSpace ℝ (Fin (2 * r))}
    (hG_sm : ContDiffOn ℝ ∞ G (Metric.ball 0 R))
    (hq_sm : ContMDiffOn (𝓡 (2 * r)) (𝓡 (2 * r)) ∞
      (fun y : EuclideanSpace ℝ (Fin (2 * r)) ↦
        riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)) (Metric.ball 0 R)) :
    let E := EuclideanSpace ℝ (Fin (2 * r))
    let bE := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
    let q : E → M := fun y ↦ riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)
    let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (Metric.ball 0 R) b
    let w : Fin (2 * r) → ∀ y : E, TangentSpace (𝓡 (2 * r)) (q y) :=
      fun j y ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) q y (bE j)
    let conn : Fin (2 * r) → Fin (2 * r) → RoughForm (𝓡 (2 * r)) M ℝ 1 :=
      fun a c ↦ chernTheta (e c) e a
    (∃ MG ≥ 0, ∀ y ∈ Metric.closedBall (0 : E) (2 * ρ), ‖fderiv ℝ G y‖ ≤ MG) ∧
    (∃ Mconn ≥ 0, ∀ a c j : Fin (2 * r), ∀ y ∈ Metric.closedBall (0 : E) (2 * ρ),
      |conn a c (q y) ![w j y]| ≤ Mconn) ∧
    (∃ Mcurv ≥ 0, ∀ a c j₁ j₂ : Fin (2 * r), ∀ y ∈ Metric.closedBall (0 : E) (2 * ρ),
      |⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor (q y)
        (w j₁ y) (w j₂ y) (e c (q y)), e a (q y)⟫| ≤ Mcurv) ∧
    (∃ Mχ ≥ 0, ∀ j : Fin (2 * r), ∀ z ∈ Metric.closedBall (0 : E) 2,
      |mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun ζ : E ↦ chernCutoff ‖ζ‖)) z
        ![(bE j : TangentSpace (𝓡 (2 * r)) z)]| ≤ Mχ) := by
  let _ : IsManifold (𝓡 (2 * r)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  intro E bE q e w conn
  have hq_mem (y : E) (hy : y ∈ Metric.ball (0 : E) R) :
      q y ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R := by
    refine ⟨b.repr.symm y, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hy ⊢
    simpa only [LinearIsometryEquiv.norm_map] using hy
  have hw_sm (j : Fin (2 * r)) :
      ContMDiffOn (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
        (fun y : E ↦ TotalSpace.mk' E (q y) (w j y)) (Metric.ball 0 R) :=
    hq_sm.contMDiffOn_totalSpaceMk_mfderiv_apply (by simp) isOpen_ball (bE j)
  -- Helper to extract a uniform bound from a family of continuous functions on a compact ball.
  have hfam_bound {ι : Type} [Fintype ι] {rad : ℝ} (F : ι → E → ℝ)
      (hF : ∀ i, ContinuousOn (F i) (Metric.closedBall 0 rad)) :
      ∃ M ≥ 0, ∀ i, ∀ y ∈ Metric.closedBall (0 : E) rad, |F i y| ≤ M := by
    have h1 (i : ι) : ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : E) rad, |F i y| ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) rad).exists_bound_of_continuousOn (hF i)
      exact ⟨M, fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy⟩
    choose Mf hMf using h1
    refine ⟨max 0 (∑ i : ι, max (Mf i) 0), le_max_left _ _, fun i y hy ↦ ?_⟩
    exact ((hMf i y hy).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)).trans
        (le_max_right _ _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : ContinuousOn (fun y : E ↦ ‖fderiv ℝ G y‖) (Metric.closedBall 0 (2 * ρ)) := by
      intro y hy
      have hyR : y ∈ Metric.ball (0 : E) R := by
        rw [mem_closedBall_zero_iff] at hy; rw [mem_ball_zero_iff]; linarith
      exact ((hG_sm.contDiffAt (isOpen_ball.mem_nhds hyR)).continuousAt_fderiv
        (by simp)).norm.continuousWithinAt
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : E) (2 * ρ)).exists_bound_of_continuousOn hcont
    exact ⟨max M1 0, le_max_right _ _, fun y hy ↦ by
      have := hM1 y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)⟩
  · have hcont (idx : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)) :
        ContinuousOn (fun y : E ↦ conn idx.1 idx.2.1 (q y) ![w idx.2.2 y])
          (Metric.closedBall 0 (2 * ρ)) := by
      rcases idx with ⟨a, c, j⟩
      intro y hy
      have hyR : y ∈ Metric.ball (0 : E) R := by
        rw [mem_closedBall_zero_iff] at hy; rw [mem_ball_zero_iff]; linarith
      have hcov : ContMDiffAt (𝓡 (2 * r)) ((𝓡 (2 * r)).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          (fun ζ : E ↦ TotalSpace.mk' (E →L[ℝ] E)
            (E := fun x : M ↦ (TangentSpace (𝓡 (2 * r)) x →L[ℝ] TangentSpace (𝓡 (2 * r)) x))
            (q ζ) ((leviCivitaConnection (𝓡 (2 * r)) M) (e c) (q ζ))) y :=
        ((contMDiffOn_leviCivitaConnection (I := 𝓡 (2 * r)) (M := M) (n := ∞) (m := ∞) (k := ∞)
          hN.isOpen_image (by simp) (by simp)
          (by simpa using hN.contMDiffOn_normalOrthonormalFrame b c)).contMDiffAt
            (hN.isOpen_image.mem_nhds (hq_mem y hyR))).comp y
          (hq_sm.contMDiffAt (isOpen_ball.mem_nhds hyR))
      have hw_at := (hw_sm j).contMDiffAt (isOpen_ball.mem_nhds hyR)
      have hea : ContMDiffAt (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
          (fun ζ : E ↦ TotalSpace.mk' E (q ζ) (e a (q ζ))) y :=
        ((hN.contMDiffOn_normalOrthonormalFrame b a).contMDiffAt
          (hN.isOpen_image.mem_nhds (hq_mem y hyR))).comp y
          (hq_sm.contMDiffAt (isOpen_ball.mem_nhds hyR))
      have hinner : ContMDiffAt (𝓡 (2 * r)) 𝓘(ℝ) ∞
          (fun ζ : E ↦ ⟪(leviCivitaConnection (𝓡 (2 * r)) M) (e c) (q ζ) (w j ζ),
            e a (q ζ)⟫) y :=
        (hcov.clm_bundle_apply hw_at).inner_bundle (IB := 𝓡 (2 * r)) (F := E)
          (E := fun x : M ↦ TangentSpace (𝓡 (2 * r)) x) (b := q) hea
      exact (hinner.continuousAt.congr (Filter.Eventually.of_forall fun ζ ↦
        (chernTheta_apply (e c) e a (q ζ) ![w j ζ]).symm)).continuousWithinAt
    obtain ⟨M, hM0, hM⟩ := hfam_bound
      (fun (idx : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)) (y : E) ↦
        conn idx.1 idx.2.1 (q y) ![w idx.2.2 y]) hcont
    exact ⟨M, hM0, fun a c j y hy ↦ hM (a, c, j) y hy⟩
  · have hcont (idx : Fin (2 * r) × Fin (2 * r) × Fin (2 * r) × Fin (2 * r)) :
        ContinuousOn (fun y : E ↦
          ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor (q y)
            (w idx.2.2.1 y) (w idx.2.2.2 y) (e idx.2.1 (q y)), e idx.1 (q y)⟫)
          (Metric.closedBall 0 (2 * ρ)) := by
      rcases idx with ⟨a, c, j₁, j₂⟩
      intro y hy
      have hyR : y ∈ Metric.ball (0 : E) R := by
        rw [mem_closedBall_zero_iff] at hy; rw [mem_ball_zero_iff]; linarith
      have hw1 := (hw_sm j₁).contMDiffAt (isOpen_ball.mem_nhds hyR)
      have hw2 := (hw_sm j₂).contMDiffAt (isOpen_ball.mem_nhds hyR)
      have hea := (hN.contMDiffOn_normalOrthonormalFrame b a).contMDiffAt
        (hN.isOpen_image.mem_nhds (hq_mem y hyR))
      have hec := (hN.contMDiffOn_normalOrthonormalFrame b c).contMDiffAt
        (hN.isOpen_image.mem_nhds (hq_mem y hyR))
      have hΩ := (contMDiffAt_chernOmega a c hea hec).comp y
        (hq_sm.contMDiffAt (isOpen_ball.mem_nhds hyR))
      have heval := hΩ.continuousAlternatingMap_bundle_apply
        (v := fun i ζ ↦ ![w j₁ ζ, w j₂ ζ] i)
        (fun i ↦ by fin_cases i <;> first | exact hw1 | exact hw2)
      have hscalar : ContinuousAt (fun ζ : E ↦ chernOmega e a c (q ζ) ![w j₁ ζ, w j₂ ζ]) y := by
        have h := (contMDiffAt_totalSpace_iff.mp heval).2.continuousAt
        exact h.congr (Filter.Eventually.of_forall fun ζ ↦ congrArg (chernOmega e a c (q ζ))
          (funext fun i ↦ by fin_cases i <;> rfl))
      exact (hscalar.congr (Filter.Eventually.of_forall fun ζ ↦
        chernOmega_apply e a c (q ζ) ![w j₁ ζ, w j₂ ζ])).continuousWithinAt
    obtain ⟨M, hM0, hM⟩ := hfam_bound
      (fun (idx : Fin (2 * r) × Fin (2 * r) × Fin (2 * r) × Fin (2 * r)) (y : E) ↦
        ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor (q y)
          (w idx.2.2.1 y) (w idx.2.2.2 y) (e idx.2.1 (q y)), e idx.1 (q y)⟫) hcont
    exact ⟨M, hM0, fun a c j₁ j₂ y hy ↦ hM (a, c, j₁, j₂) y hy⟩
  · have hcont (j : Fin (2 * r)) :
        ContinuousOn (fun z : E ↦
          mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun ζ : E ↦ chernCutoff ‖ζ‖)) z
            ![(bE j : TangentSpace (𝓡 (2 * r)) z)]) (Metric.closedBall 0 2) := by
      have hfd : Continuous (fun z : E ↦ fderiv ℝ (fun ζ : E ↦ chernCutoff ‖ζ‖) z (bE j)) :=
        (contDiff_chernCutoff_norm.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (hfd.congr fun z ↦
        ((mextDeriv_ofFunction_apply (I := 𝓡 (2 * r)) (fun ζ : E ↦ chernCutoff ‖ζ‖) z
          (bE j : TangentSpace (𝓡 (2 * r)) z)).trans
          (by rw [mfderiv_eq_fderiv]; rfl)).symm).continuousOn
    exact hfam_bound
      (fun (j : Fin (2 * r)) (z : E) ↦
        mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun ζ : E ↦ chernCutoff ‖ζ‖)) z
          ![(bE j : TangentSpace (𝓡 (2 * r)) z)]) hcont

/-- Generic bound on `|chernPhi o hr s k y v|` given pointwise bounds on `u`, `θ`, and `Ω` in a
positively oriented orthonormal frame `e` at `y`. -/
private theorem abs_chernPhi_le
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (k : Fin r) (y : M)
    (b_y : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) y))
    (hb_or : b_y.toBasis.orientation = o.orientationAt y)
    (he_eq : ∀ i, e i y = b_y i)
    (v : Fin (2 * r - 1) → TangentSpace (𝓡 (2 * r)) y)
    {B_θ C_curv : ℝ} (hB_θ : 0 ≤ B_θ)
    (hu : ∀ i, |⟪s y, e i y⟫| ≤ 1)
    (hθ : ∀ i j, |⟪(leviCivitaConnection (𝓡 (2 * r)) M) s y (v j), e i y⟫| ≤ B_θ)
    (hΩ : ∀ a c j₁ j₂,
      |⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor y (v j₁) (v j₂) (e c y),
        e a y⟫| ≤ C_curv) :
    |chernPhi o hr s k y v| ≤
      (1 / 2 ^ k.val) *
        ((Nat.factorial (2 * (r - 1 - k.val) + 1 + 2 * k.val) : ℝ) *
          ((Nat.factorial (2 * r) : ℝ) *
            (B_θ ^ (2 * (r - 1 - k.val) + 1) * C_curv ^ k.val))) := by
  rw [chernPhi_eq_chernPhiFrame_at o hr s e k y b_y hb_or he_eq, chernPhiFrame_apply]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ k.val)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsign_abs {n : ℕ} (τ₀ : Equiv.Perm (Fin n)) : |(Equiv.Perm.sign τ₀ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with h | h <;> simp [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ τ : Equiv.Perm (Fin (2 * (r - 1 - k.val) + 1 + 2 * k.val)), |_ * _|
      ≤ ∑ _τ : Equiv.Perm (Fin (2 * (r - 1 - k.val) + 1 + 2 * k.val)),
          ((Nat.factorial (2 * r) : ℝ) *
            (B_θ ^ (2 * (r - 1 - k.val) + 1) * C_curv ^ k.val)) := by
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        rw [abs_mul, hsign_abs τ, one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ σ : Equiv.Perm (Fin (2 * r)), |_ * _|
            ≤ ∑ _σ : Equiv.Perm (Fin (2 * r)),
                (B_θ ^ (2 * (r - 1 - k.val) + 1) * C_curv ^ k.val) := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              rw [abs_mul, hsign_abs σ, one_mul, abs_mul, abs_mul, Finset.abs_prod,
                Finset.abs_prod]
              have hprod1 :
                  (∏ j : Fin (2 * (r - 1 - k.val) + 1),
                    |⟪(leviCivitaConnection (𝓡 (2 * r)) M) s y
                      ((v ∘ Fin.cast (by have := k.isLt; omega)) (τ (Fin.castAdd (2 * k.val) j))),
                      e (σ ⟨j.val + 1, by have := j.isLt; omega⟩) y⟫|) ≤
                  B_θ ^ (2 * (r - 1 - k.val) + 1) := by
                calc _ ≤ ∏ _j : Fin (2 * (r - 1 - k.val) + 1), B_θ :=
                      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hθ _ _
                  _ = B_θ ^ (2 * (r - 1 - k.val) + 1) := by simp
              have hprod2 :
                  (∏ c : Fin k.val,
                    |⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor y
                      ((v ∘ Fin.cast (by have := k.isLt; omega))
                        (τ (Fin.natAdd (2 * (r - 1 - k.val) + 1)
                          ⟨2 * c.val, by have := c.isLt; omega⟩)))
                      ((v ∘ Fin.cast (by have := k.isLt; omega))
                        (τ (Fin.natAdd (2 * (r - 1 - k.val) + 1)
                          ⟨2 * c.val + 1, by have := c.isLt; omega⟩)))
                      (e (σ ⟨2 * (r - 1 - k.val) + 1 + 1 + 2 * c.val + 1,
                        by have := c.isLt; omega⟩) y),
                      e (σ ⟨2 * (r - 1 - k.val) + 1 + 1 + 2 * c.val,
                        by have := c.isLt; omega⟩) y⟫|) ≤ C_curv ^ k.val := by
                calc _ ≤ ∏ _c : Fin k.val, C_curv :=
                      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ hΩ _ _ _ _
                  _ = C_curv ^ k.val := by simp
              have hmul1 : |⟪s y, e (σ ⟨0, by omega⟩) y⟫| *
                  (∏ j : Fin (2 * (r - 1 - k.val) + 1), _) ≤ B_θ ^ (2 * (r - 1 - k.val) + 1) :=
                (mul_le_mul (hu _) hprod1 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                  zero_le_one).trans (by rw [one_mul])
              exact mul_le_mul hmul1 hprod2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                (pow_nonneg hB_θ _)
          _ = (Nat.factorial (2 * r) : ℝ) *
              (B_θ ^ (2 * (r - 1 - k.val) + 1) * C_curv ^ k.val) := by
              simp [Fintype.card_perm, Fintype.card_fin]
    _ = (Nat.factorial (2 * (r - 1 - k.val) + 1 + 2 * k.val) : ℝ) *
        ((Nat.factorial (2 * r) : ℝ) *
          (B_θ ^ (2 * (r - 1 - k.val) + 1) * C_curv ^ k.val)) := by
        simp [Fintype.card_perm, Fintype.card_fin]

/-- Pull back `localAnnulusForm` along `z ↦ q (ε • z)` onto `E`: records vanishing outside
`closedBall 0 2`, `C⁰` smoothness of the pulled-back form `ψ`, and the integral identity. -/
private theorem pullback_localAnnulusForm_eq_integral
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    {p : M} {R ε : ℝ} (hε : 0 < ε) (h3ε : 3 * ε < R)
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hq_sm : ContMDiffOn (𝓡 (2 * r)) (𝓡 (2 * r)) ∞
      (fun y : EuclideanSpace ℝ (Fin (2 * r)) ↦
        riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)) (Metric.ball 0 R))
    (hq_or : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * r))) (3 * ε),
      Manifold.Orientation.IsOrientationPreservingAt (stdOrientation r) o
        (fun y ↦ riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)) y)
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    (hφ_sm : IsSmoothForm (𝓡 (2 * r)) ∞ (localAnnulusForm o hr p R ε s)) :
    let E := EuclideanSpace ℝ (Fin (2 * r))
    let bE := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
    let q : E → M := fun y ↦ riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)
    let ψ : RoughForm (𝓡 (2 * r)) E ℝ (2 * r) := fun z ↦
      @ite _ (z ∈ Metric.ball (0 : E) 3) (Classical.propDecidable _)
        (mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ ↦ q (ε • ζ))
          (localAnnulusForm o hr p R ε s) z) 0
    (∀ z, z ∉ Metric.closedBall (0 : E) 2 → ψ z = 0) ∧
      IsSmoothForm (𝓡 (2 * r)) 0 ψ ∧
      integralTopForm o (localAnnulusForm o hr p R ε s) =
        ∫ z, ψ z bE.toBasis ∂bE.toBasis.addHaar := by
  intro E bE q ψ
  have h2ε : 2 * ε < R := by linarith
  let Aε := scaledBasisEquiv b hε.ne'
  have hmap : MapsTo Aε (Metric.ball (0 : E) 3) (Metric.ball 0 R) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [scaledBasisEquiv_apply, LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_of_nonneg hε.le]
    nlinarith
  obtain ⟨Φ, hΦ_src, hΦ_coe⟩ :=
    hN.exists_partialDiffeomorph_riemannianExp_comp Aε isOpen_ball hmap
  have hqε_eq : (fun ζ : E ↦ q (ε • ζ)) = ⇑Φ := by
    funext ζ
    rw [hΦ_coe, Function.comp_apply, scaledBasisEquiv_apply]
  have hψ_vanish (z : E) (hz : z ∉ Metric.closedBall (0 : E) 2) : ψ z = 0 := by
    by_cases h3 : z ∈ Metric.ball (0 : E) 3
    · simp only [ψ, h3, ite_true]
      have hnot : q (ε • z) ∉ riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε) := by
        rintro ⟨v, hv, hqv⟩
        have hvR : v ∈ Metric.ball (0 : TangentSpace (𝓡 (2 * r)) p) R :=
          closedBall_subset_ball h2ε hv
        have hAz : b.repr.symm (ε • z) ∈ Metric.ball (0 : TangentSpace (𝓡 (2 * r)) p) R := by
          simpa [Aε, scaledBasisEquiv_apply] using hmap h3
        have heq : v = b.repr.symm (ε • z) := hN.injOn hvR hAz hqv
        rw [heq, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_smul,
          Real.norm_of_nonneg hε.le] at hv
        apply hz; rw [mem_closedBall_zero_iff]; nlinarith
      ext v
      change mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ ↦ q (ε • ζ))
        (localAnnulusForm o hr p R ε s) z v = 0
      rw [mpullback_apply, localAnnulusForm_def, castForm_apply, RoughForm.wedge_apply,
        mextDeriv_localChernCutoff_eq_zero_of_not_mem_closedBall hN hε h2ε hnot]
      simp
    · simp only [ψ, h3, ite_false]
  have hψ_sm : IsSmoothForm (𝓡 (2 * r)) 0 ψ := by
    rw [isSmoothForm_def]
    intro z
    by_cases h3 : z ∈ Metric.ball (0 : E) 3
    · have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
        rw [mem_ball_zero_iff] at h3 ⊢
        rw [norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
      have hqε_sm : ContMDiffAt (𝓡 (2 * r)) (𝓡 (2 * r)) ∞ (fun ζ : E ↦ q (ε • ζ)) z :=
        (hq_sm.contMDiffAt (isOpen_ball.mem_nhds hεzR)).comp z
          (contDiff_const_smul (n := ∞) ε).contMDiff.contMDiffAt
      have hpb := (isSmoothForm_def _ _ |>.mp (hφ_sm.of_le (m := 0) (by simp))) (q (ε • z))
      have hmp := hpb.mpullback_form (f := fun ζ : E ↦ q (ε • ζ)) hqε_sm (by simp)
      refine hmp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h3] with ζ hζ
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      simp only [ψ, hζ, ite_true]
    · have hnot2 : z ∉ Metric.closedBall (0 : E) 2 := fun h2 ↦
        h3 (closedBall_subset_ball (by norm_num : (2 : ℝ) < 3) h2)
      have hmk : (fun ζ : E ↦ TotalSpace.mk' (E [⋀^Fin (2 * r)]→L[ℝ] ℝ) ζ (ψ ζ)) =ᶠ[𝓝 z]
          fun ζ : E ↦ TotalSpace.mk' (E [⋀^Fin (2 * r)]→L[ℝ] ℝ) ζ 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot2] with ζ hζ
        simp [hψ_vanish ζ hζ]
      exact (contMDiff_zeroSection (n := 0) ℝ
        (fun ζ : E ↦ TangentSpace (𝓡 (2 * r)) ζ [⋀^Fin (2 * r)]→L[ℝ] ℝ) z).congr_of_eventuallyEq
        hmk
  refine ⟨hψ_vanish, hψ_sm, ?_⟩
  have hφ_comp : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * r)]→L[ℝ] ℝ)
      (localAnnulusForm o hr p R ε s)) :=
    (isCompact_image_closedBall_exp hN h2ε).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_localAnnulusForm_subset o hr hN hε h2ε s)
  have hφ_int : IntegrableTopForm (localAnnulusForm o hr p R ε s) :=
    (hφ_sm.of_le (m := 0) (by simp)).integrableTopForm hφ_comp bE.toBasis
  have hφ_tgt : _root_.tsupport (α := E [⋀^Fin (2 * r)]→L[ℝ] ℝ)
      (localAnnulusForm o hr p R ε s) ⊆ Φ.target := by
    refine (tsupport_localAnnulusForm_subset o hr hN hε h2ε s).trans ?_
    rintro x ⟨v, hv, rfl⟩
    have hz_mem : ε⁻¹ • b.repr v ∈ Φ.source := by
      rw [hΦ_src, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
        LinearIsometryEquiv.norm_map]
      rw [mem_closedBall_zero_iff] at hv
      rw [inv_mul_lt_iff₀ hε]; linarith
    have hval : Φ (ε⁻¹ • b.repr v) = riemannianExp (𝓡 (2 * r)) M p v := by
      rw [← hqε_eq]; simp [q, smul_smul, mul_inv_cancel₀ hε.ne']
    rw [← hval]
    exact Φ.toOpenPartialHomeomorph.map_source hz_mem
  have hψ_supp : _root_.tsupport (α := E [⋀^Fin (2 * r)]→L[ℝ] ℝ) ψ ⊆ Metric.closedBall 0 2 :=
    closure_minimal (fun z hz ↦ by_contra fun hnot ↦ hz (hψ_vanish z hnot)) isClosed_closedBall
  have hψ_src : _root_.tsupport (α := E [⋀^Fin (2 * r)]→L[ℝ] ℝ) ψ ⊆ Φ.source :=
    hψ_supp.trans (by rw [hΦ_src]; exact closedBall_subset_ball (by norm_num))
  have hψ_or : ∀ z ∈ Φ.source,
      Manifold.Orientation.IsOrientationPreservingAt (stdOrientation r) o
        (fun ζ : E ↦ q (ε • ζ)) z := fun z hz ↦ by
    rw [hΦ_src, mem_ball_zero_iff] at hz
    have hεz : ε • z ∈ Metric.ball (0 : E) (3 * ε) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    exact (hq_or (ε • z) hεz).comp (isOrientationPreservingAt_smul hε z)
  have hcov :=
    Φ.toOpenPartialHomeomorph.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt
      (f := fun ζ : E ↦ q (ε • ζ)) (fun z _ ↦ congrFun hqε_eq z) hψ_or hφ_int hφ_tgt hψ_src
      (fun z hz ↦ by simp only [ψ, hΦ_src ▸ hz, ite_true])
  rw [← hcov]
  have hψ_comp : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * r)]→L[ℝ] ℝ) ψ) :=
    (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_tsupport _) hψ_supp
  rw [stdOrientation_def]
  exact integralTopForm_model_eq_integral _ _ hψ_sm hψ_comp bE.toBasis rfl

omit [T2Space M] in
/-- Scaled derivative, uniform `chernU`/`chernTheta` bounds, and pointwise `ε → 0⁺` limits on the
annulus `1 ≤ ‖z‖ ≤ 2`. -/
private theorem chernTheta_scaling_props
    {f : M → ℝ} {p : M} {R ρ c₀ MG Mconn : ℝ}
    (hR : 0 < R) (hρ_pos : 0 < ρ) (hc₀_pos : 0 < c₀) (h3ρ_lt_R : 3 * ρ < R)
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (H : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) :
    let E := EuclideanSpace ℝ (Fin (2 * r))
    let bE := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
    let q : E → M := fun y ↦ riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)
    let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (Metric.ball 0 R) b
    let G : E → E := fun y ↦
      WithLp.toLp 2 (fun i ↦ ⟪Manifold.mgradient (𝓡 (2 * r)) f (q y), e i (q y)⟫)
    let s : Π x : M, TangentSpace (𝓡 (2 * r)) x :=
      fun x ↦ NormedSpace.normalize (Manifold.mgradient (𝓡 (2 * r)) f x)
    let w : Fin (2 * r) → ∀ y : E, TangentSpace (𝓡 (2 * r)) (q y) :=
      fun j y ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) q y (bE j)
    let B_θ : ℝ := 2 * c₀⁻¹ * MG + ρ * (2 * r : ℝ) * Mconn
    ContMDiffOn (𝓡 (2 * r)) (𝓡 (2 * r)) ∞ q (Metric.ball 0 R) →
    G 0 = 0 → ContDiffOn ℝ ∞ G (Metric.ball 0 R) → HasFDerivAt G (H : E →L[ℝ] E) 0 →
    (∀ y ∈ Metric.ball (0 : E) R, ∀ i, chernU s e i (q y) = (‖G y‖⁻¹ • G y) i) →
    (∀ y ∈ Metric.closedBall (0 : E) (2 * ρ), c₀ * ‖y‖ ≤ ‖G y‖) →
    (∀ y ∈ Metric.closedBall (0 : E) (2 * ρ), ‖fderiv ℝ G y‖ ≤ MG) →
    (∀ a c j : Fin (2 * r), ∀ y ∈ Metric.closedBall (0 : E) (2 * ρ),
      |chernTheta (e c) e a (q y) ![w j y]| ≤ Mconn) →
    IsOpen {x : M | Manifold.mgradient (𝓡 (2 * r)) f x ≠ 0} →
    ContMDiffOn (𝓡 (2 * r)) ((𝓡 (2 * r)).prod 𝓘(ℝ, E)) ∞
      (fun x ↦ TotalSpace.mk' E x (s x)) {x : M | Manifold.mgradient (𝓡 (2 * r)) f x ≠ 0} →
    (∀ y ∈ Metric.closedBall (0 : E) (2 * ρ), y ≠ 0 → Manifold.mgradient (𝓡 (2 * r)) f (q y) ≠ 0) →
    (∀ ε, 0 < ε → ε ≤ ρ → ∀ z ∈ Metric.ball (0 : E) 3, ∀ j : Fin (2 * r),
      mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j) = ε • w j (ε • z)) ∧
    (∀ y ∈ Metric.ball (0 : E) R, ∀ m : Fin (2 * r), |chernU s e m (q y)| ≤ 1) ∧
    (∀ ε, 0 < ε → ε ≤ ρ → ∀ z : E, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → ∀ i j : Fin (2 * r),
      |chernTheta s e i (q (ε • z))
        ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j)]| ≤ B_θ) ∧
    (∀ z : E, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → ∀ i : Fin (2 * r),
      Tendsto (fun ε : ℝ ↦ chernU s e i (q (ε • z))) (𝓝[>] 0) (𝓝 ((‖H z‖⁻¹ • H z) i))) ∧
    (∀ z : E, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → ∀ i j : Fin (2 * r),
      Tendsto (fun ε : ℝ ↦ chernTheta s e i (q (ε • z))
          ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j)])
        (𝓝[>] 0) (𝓝 ((fderiv ℝ (fun ζ : E ↦ ‖H ζ‖⁻¹ • H ζ) z (bE j)) i))) := by
  let _ : IsManifold (𝓡 (2 * r)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  intro E bE q e G s w B_θ hq_sm hG0 hG_sm hG_fderiv0 hchernU_G hG_lower hMG hMconn
    hU_grad hs_sm hgrad_ne
  let V := riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R
  let U_grad : Set M := {x : M | Manifold.mgradient (𝓡 (2 * r)) f x ≠ 0}
  let conn : Fin (2 * r) → Fin (2 * r) → RoughForm (𝓡 (2 * r)) M ℝ 1 :=
    fun a c ↦ chernTheta (e c) e a
  have hq_mem (y : E) (hy : y ∈ Metric.ball (0 : E) R) : q y ∈ V := by
    refine ⟨b.repr.symm y, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hy ⊢; simpa only [LinearIsometryEquiv.norm_map] using hy
  have hmfderiv_qε (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) (z : E) (hz : z ∈ Metric.ball (0 : E) 3)
      (j : Fin (2 * r)) :
      mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j) = ε • w j (ε • z) := by
    have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    have h1 : MDiffAt q (ε • z) :=
      (hq_sm.contMDiffAt (isOpen_ball.mem_nhds hεzR)).mdifferentiableAt (by simp)
    have h2 : MDiffAt (fun ζ : E ↦ ε • ζ) z :=
      (contDiff_const_smul (n := ∞) ε).contMDiff.mdifferentiableAt (by simp)
    have hval := ContinuousLinearMap.ext_iff.mp (mfderiv_comp z h1 h2) (bE j)
    change mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j) =
      mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) q (ε • z)
        (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ ε • ζ) z (bE j)) at hval
    rw [hval, mfderiv_smul_model]
    change mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) q (ε • z) (ε • bE j) = ε • w j (ε • z)
    exact map_smul _ ε (bE j)
  have hu_le_one (y : E) (hy : y ∈ Metric.ball (0 : E) R) (m : Fin (2 * r)) :
      |chernU s e m (q y)| ≤ 1 := by
    rw [hchernU_G y hy m]
    calc |(‖G y‖⁻¹ • G y) m| ≤ ‖‖G y‖⁻¹ • G y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (‖G y‖⁻¹ • G y) m
      _ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          by_cases h0 : ‖G y‖ = 0
          · simp [h0]
          · rw [inv_mul_cancel₀ h0]
  have hGε_ge (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) (z : E) (hz1 : 1 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 2) :
      c₀ ≤ ‖ε⁻¹ • G (ε • z)‖ := by
    have hεz_cl : ε • z ∈ Metric.closedBall (0 : E) (2 * ρ) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    have hlow := hG_lower (ε • z) hεz_cl
    rw [norm_smul, Real.norm_of_nonneg hε.le] at hlow
    calc c₀ = c₀ * 1 := (mul_one _).symm
      _ ≤ c₀ * ‖z‖ := mul_le_mul_of_nonneg_left hz1 hc₀_pos.le
      _ = ε⁻¹ * (c₀ * (ε * ‖z‖)) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * ‖G (ε • z)‖ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hε.le)
  have hGε_d (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) (z : E) (hz2 : ‖z‖ ≤ 2) :
      HasFDerivAt (fun ζ : E ↦ ε⁻¹ • G (ε • ζ)) (fderiv ℝ G (ε • z)) z := by
    have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    have hGd : DifferentiableAt ℝ G (ε • z) :=
      (hG_sm.contDiffAt (isOpen_ball.mem_nhds hεzR)).differentiableAt (by simp)
    refine ((hGd.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul ε)).const_smul
      ε⁻¹).congr_fderiv ?_
    ext v; simp [smul_smul, inv_mul_cancel₀ hε.ne']
  have hGε_tendsto (z : E) : Tendsto (fun ε : ℝ ↦ ε⁻¹ • G (ε • z)) (𝓝[>] 0) (𝓝 (H z)) := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const z
    have hray := (show HasFDerivAt G (H : E →L[ℝ] E) ((0 : ℝ) • z) by
      simpa only [zero_smul] using hG_fderiv0).comp_hasDerivAt (0 : ℝ) h1
    rw [one_smul] at hray
    refine hray.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [hG0]
  have hθ_decomp (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) (z : E) (hz1 : 1 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 2)
      (i j : Fin (2 * r)) :
      let Gε : E → E := fun ζ ↦ ε⁻¹ • G (ε • ζ)
      chernTheta s e i (q (ε • z))
          ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j)] =
        (fderiv ℝ (fun ζ ↦ ‖Gε ζ‖⁻¹ • Gε ζ) z (bE j)) i +
          ε * ∑ m : Fin (2 * r),
            chernU s e m (q (ε • z)) * conn i m (q (ε • z)) ![w j (ε • z)] := by
    intro Gε
    have hz3 : z ∈ Metric.ball (0 : E) 3 := by rw [mem_ball_zero_iff]; linarith
    have hεz_cl : ε • z ∈ Metric.closedBall (0 : E) (2 * ρ) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    have hεz_ne : ε • z ≠ 0 := smul_ne_zero hε.ne' (norm_pos_iff.mp (by linarith))
    have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    have hmem_VU : q (ε • z) ∈ V ∩ U_grad :=
      ⟨hq_mem (ε • z) hεzR, hgrad_ne (ε • z) hεz_cl hεz_ne⟩
    have hde := chernTheta_eq_du_add_sum hU_grad b hN hs_sm i hmem_VU
    have hval := DFunLike.congr_fun hde
      ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j)]
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul] at hval
    rw [hval]
    congr 1
    · have hqε_d : MDiffAt (fun ζ : E ↦ q (ε • ζ)) z :=
        ((hq_sm.contMDiffAt (isOpen_ball.mem_nhds hεzR)).comp z
          (contDiff_const_smul (n := ∞) ε).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
      have hu_d : MDiffAt (chernU s e i) (q (ε • z)) :=
        (contMDiffAt_chernU i (hs_sm.contMDiffAt (hU_grad.mem_nhds hmem_VU.2))
          ((hN.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
            (hN.isOpen_image.mem_nhds hmem_VU.1))).mdifferentiableAt (by simp)
      rw [mextDeriv_ofFunction_apply]
      have hcomp := ContinuousLinearMap.ext_iff.mp (mfderiv_comp z hu_d hqε_d)
        (bE j : TangentSpace (𝓡 (2 * r)) z)
      change mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (chernU s e i ∘ fun ζ : E ↦ q (ε • ζ)) z
          (bE j : TangentSpace (𝓡 (2 * r)) z) =
        mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (chernU s e i) (q (ε • z))
          (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z
            (bE j : TangentSpace (𝓡 (2 * r)) z)) at hcomp
      rw [← hcomp]
      have hev_u : (chernU s e i ∘ fun ζ : E ↦ q (ε • ζ)) =ᶠ[𝓝 z]
          (fun ζ : E ↦ (‖Gε ζ‖⁻¹ • Gε ζ) i) := by
        filter_upwards [isOpen_ball.mem_nhds hz3] with ζ hζ
        have hεζR : ε • ζ ∈ Metric.ball (0 : E) R := by
          rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
        simp only [Function.comp_apply]
        rw [hchernU_G (ε • ζ) hεζR i]
        simp only [Gε, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_inv, inv_inv,
          smul_smul]
        have hsc : ε * ‖G (ε • ζ)‖⁻¹ * ε⁻¹ = ‖G (ε • ζ)‖⁻¹ := by
          rw [mul_right_comm, mul_inv_cancel₀ hε.ne', one_mul]
        rw [hsc]
      have hmf : mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (chernU s e i ∘ fun ζ : E ↦ q (ε • ζ)) z =
          mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (fun ζ : E ↦ (‖Gε ζ‖⁻¹ • Gε ζ) i) z := hev_u.mfderiv_eq
      rw [hmf]
      have hfd := ContinuousLinearMap.ext_iff.mp
        (mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun ζ : E ↦ (‖Gε ζ‖⁻¹ • Gε ζ) i) (x := z)) (bE j)
      refine hfd.trans ?_
      have hGε_ne : Gε z ≠ 0 := norm_pos_iff.mp (hc₀_pos.trans_le (hGε_ge ε hε hερ z hz1 hz2))
      have hunit_d := hasFDerivAt_unitField (hGε_d ε hε hερ z hz2) hGε_ne
      change fderiv ℝ (⇑(EuclideanSpace.proj i) ∘ fun ζ ↦ ‖Gε ζ‖⁻¹ • Gε ζ) z (bE j) = _
      rw [((EuclideanSpace.proj i).hasFDerivAt.comp z hunit_d).fderiv, hunit_d.fderiv]
      rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hmfderiv_qε ε hε hερ z hz3 j]
      have hsm_arg : ![ε • w j (ε • z)] =
          Function.update ![w j (ε • z)] 0 (ε • w j (ε • z)) := by
        funext a; have ha : a = 0 := Fin.ext (by omega); subst ha; simp
      rw [hsm_arg, (conn i m (q (ε • z))).map_update_smul, smul_eq_mul]
      have hupd : Function.update ![w j (ε • z)] 0 (w j (ε • z)) = ![w j (ε • z)] := by
        funext a; have ha : a = 0 := Fin.ext (by omega); subst ha; simp
      rw [hupd]; ring
  have hθ_bd (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) (z : E) (hz1 : 1 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 2)
      (i j : Fin (2 * r)) :
      |chernTheta s e i (q (ε • z))
        ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j)]| ≤ B_θ := by
    rw [hθ_decomp ε hε hερ z hz1 hz2 i j]
    let Gε : E → E := fun ζ ↦ ε⁻¹ • G (ε • ζ)
    have hεz_cl : ε • z ∈ Metric.closedBall (0 : E) (2 * ρ) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    have hGε_ge' : c₀ ≤ ‖Gε z‖ := hGε_ge ε hε hερ z hz1 hz2
    have hGε_ne : Gε z ≠ 0 := norm_pos_iff.mp (hc₀_pos.trans_le hGε_ge')
    have hterm1 : |(fderiv ℝ (fun ζ ↦ ‖Gε ζ‖⁻¹ • Gε ζ) z (bE j)) i| ≤ 2 * c₀⁻¹ * MG := by
      have hinv : ‖Gε z‖⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀_pos hGε_ge'
      have hop : ‖fderiv ℝ G (ε • z) (bE j)‖ ≤ MG := by
        have := (fderiv ℝ G (ε • z)).le_opNorm (bE j)
        rw [bE.orthonormal.1 j, mul_one] at this
        exact this.trans (hMG (ε • z) hεz_cl)
      calc |(fderiv ℝ (fun ζ ↦ ‖Gε ζ‖⁻¹ • Gε ζ) z (bE j)) i|
          ≤ ‖fderiv ℝ (fun ζ ↦ ‖Gε ζ‖⁻¹ • Gε ζ) z (bE j)‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (fderiv ℝ (fun ζ ↦ ‖Gε ζ‖⁻¹ • Gε ζ) z (bE j)) i
        _ ≤ 2 * ‖Gε z‖⁻¹ * ‖fderiv ℝ G (ε • z) (bE j)‖ :=
            norm_fderiv_unitField_le (hGε_d ε hε hερ z hz2) hGε_ne (bE j)
        _ ≤ 2 * c₀⁻¹ * MG := by gcongr
    have hterm2 : |ε * ∑ m : Fin (2 * r),
        chernU s e m (q (ε • z)) * conn i m (q (ε • z)) ![w j (ε • z)]| ≤
        ρ * (2 * r : ℝ) * Mconn := by
      rw [abs_mul, abs_of_pos hε]
      have hsum : |∑ m : Fin (2 * r),
          chernU s e m (q (ε • z)) * conn i m (q (ε • z)) ![w j (ε • z)]| ≤
          (2 * r : ℝ) * Mconn := by
        calc _ ≤ ∑ m : Fin (2 * r),
              |chernU s e m (q (ε • z)) * conn i m (q (ε • z)) ![w j (ε • z)]| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m : Fin (2 * r), Mconn := Finset.sum_le_sum fun m _ ↦ by
              rw [abs_mul]
              exact (mul_le_mul (hu_le_one (ε • z) hεzR m)
                (hMconn i m j (ε • z) hεz_cl) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          _ = (2 * r : ℝ) * Mconn := by simp
      calc ε * |∑ m : Fin (2 * r), _| ≤ ρ * ((2 * r : ℝ) * Mconn) :=
            mul_le_mul hερ hsum (abs_nonneg _) hρ_pos.le
        _ = ρ * (2 * r : ℝ) * Mconn := by ring
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hu_tendsto (z : E) (hz1 : 1 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 2) (i : Fin (2 * r)) :
      Tendsto (fun ε : ℝ ↦ chernU s e i (q (ε • z))) (𝓝[>] 0) (𝓝 ((‖H z‖⁻¹ • H z) i)) := by
    have hHz_ne : H z ≠ 0 := H.map_eq_zero_iff.not.mpr (norm_pos_iff.mp (by linarith))
    have hev : (fun ε : ℝ ↦ chernU s e i (q (ε • z))) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ (‖ε⁻¹ • G (ε • z)‖⁻¹ • (ε⁻¹ • G (ε • z))) i := by
      filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
      have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
      rw [hchernU_G (ε • z) hεzR i]
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_inv, inv_inv, smul_smul]
      have hsc : ε * ‖G (ε • z)‖⁻¹ * ε⁻¹ = ‖G (ε • z)‖⁻¹ := by
        rw [mul_right_comm, mul_inv_cancel₀ hε.ne', one_mul]
      rw [hsc]
    rw [tendsto_congr' hev]
    have htG := hGε_tendsto z
    exact (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp
      ((htG.norm.inv₀ (norm_ne_zero_iff.mpr hHz_ne)).smul htG)
  have hθ_tendsto (z : E) (hz1 : 1 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 2) (i j : Fin (2 * r)) :
      Tendsto (fun ε : ℝ ↦ chernTheta s e i (q (ε • z))
          ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j)])
        (𝓝[>] 0) (𝓝 ((fderiv ℝ (fun ζ : E ↦ ‖H ζ‖⁻¹ • H ζ) z (bE j)) i)) := by
    have hHz_ne : H z ≠ 0 := H.map_eq_zero_iff.not.mpr (norm_pos_iff.mp (by linarith))
    have hlim_der : (fderiv ℝ (fun ζ : E ↦ ‖H ζ‖⁻¹ • H ζ) z (bE j)) i =
        (‖H z‖⁻¹ • H (bE j) - (‖H z‖⁻¹ ^ 3 * ⟪H z, H (bE j)⟫) • H z) i := by
      rw [(hasFDerivAt_unitField H.hasFDerivAt hHz_ne).fderiv]; simp
    rw [hlim_der]
    have hev : (fun ε : ℝ ↦ chernTheta s e i (q (ε • z))
          ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j)]) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ ↦
          (‖ε⁻¹ • G (ε • z)‖⁻¹ • fderiv ℝ G (ε • z) (bE j) -
            (‖ε⁻¹ • G (ε • z)‖⁻¹ ^ 3 * ⟪ε⁻¹ • G (ε • z), fderiv ℝ G (ε • z) (bE j)⟫) •
              (ε⁻¹ • G (ε • z))) i +
            ε * ∑ m : Fin (2 * r),
              chernU s e m (q (ε • z)) * conn i m (q (ε • z)) ![w j (ε • z)]) := by
      filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
      rw [hθ_decomp ε hε hερ z hz1 hz2 i j]; congr 1
      have hGε_ne : ε⁻¹ • G (ε • z) ≠ 0 :=
        norm_pos_iff.mp (hc₀_pos.trans_le (hGε_ge ε hε hερ z hz1 hz2))
      rw [(hasFDerivAt_unitField (hGε_d ε hε hερ z hz2) hGε_ne).fderiv]
      simp [real_inner_smul_left]
    rw [tendsto_congr' hev, ← add_zero ((_ : E) i)]
    refine Tendsto.add ?_ ?_
    · have htG := hGε_tendsto z
      have hfderiv_cont : ContinuousAt (fderiv ℝ G) 0 :=
        (hG_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt_fderiv (by simp)
      have htDF : Tendsto (fun ε : ℝ ↦ fderiv ℝ G (ε • z) (bE j)) (𝓝[>] 0) (𝓝 (H (bE j))) := by
        have ht0 : Tendsto (fun ε : ℝ ↦ ε • z) (𝓝[>] 0) (𝓝 (0 : E)) := by
          simpa only [id_eq, zero_smul] using
            (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).smul_const z
        have ht := (ContinuousLinearMap.apply ℝ E (bE j)).continuous.continuousAt.tendsto.comp
          (hfderiv_cont.tendsto.comp ht0)
        rw [hG_fderiv0.fderiv, ContinuousLinearMap.apply_apply] at ht
        exact ht.congr fun _ ↦ ContinuousLinearMap.apply_apply _ _
      have htnorm := htG.norm.inv₀ (norm_ne_zero_iff.mpr hHz_ne)
      exact (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp
        ((htnorm.smul htDF).sub (((htnorm.pow 3).mul (htG.inner htDF)).smul htG))
    · refine squeeze_zero_norm' (a := fun ε : ℝ ↦ ε * ((2 * r : ℝ) * Mconn)) ?_ ?_
      · filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
        have hεz_cl : ε • z ∈ Metric.closedBall (0 : E) (2 * ρ) := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
        have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε]
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        calc _ ≤ ∑ m : Fin (2 * r),
              |chernU s e m (q (ε • z)) * conn i m (q (ε • z)) ![w j (ε • z)]| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m : Fin (2 * r), Mconn := Finset.sum_le_sum fun m _ ↦ by
              rw [abs_mul]
              exact (mul_le_mul (hu_le_one (ε • z) hεzR m)
                (hMconn i m j (ε • z) hεz_cl) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          _ = (2 * r : ℝ) * Mconn := by simp
      · simpa only [id_eq, zero_mul] using
          (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const
            ((2 * r : ℝ) * Mconn)
  exact ⟨hmfderiv_qε, hu_le_one, hθ_bd, hu_tendsto, hθ_tendsto⟩

/-- Uniform bound and pointwise `ε → 0⁺` convergence of `chernPhi` on the annulus `1 ≤ ‖z‖ ≤ 2`. -/
private theorem chernPhi_scaling_props
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    {p : M} {R ρ B_θ Mcurv : ℝ}
    (hR : 0 < R) (hρ_pos : 0 < ρ) (h3ρ_lt_R : 3 * ρ < R) (hB_θ_nn : 0 ≤ B_θ)
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hb_or : b.toBasis.orientation = o.orientationAt p)
    (H : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r)))
    (s : Π x : M, TangentSpace (𝓡 (2 * r)) x) :
    let E := EuclideanSpace ℝ (Fin (2 * r))
    let bE := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
    let q : E → M := fun y ↦ riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)
    let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (Metric.ball 0 R) b
    (∀ ε, 0 < ε → ε ≤ ρ → ∀ z ∈ Metric.ball (0 : E) 3, ∀ j : Fin (2 * r),
      mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ ↦ q (ε • ζ)) z (bE j) =
        ε • mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) q (ε • z) (bE j)) →
    (∀ y ∈ Metric.ball (0 : E) R, ∀ m : Fin (2 * r), |chernU s e m (q y)| ≤ 1) →
    (∀ ε, 0 < ε → ε ≤ ρ → ∀ z : E, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → ∀ i j : Fin (2 * r),
      |chernTheta s e i (q (ε • z))
        ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ ↦ q (ε • ζ)) z (bE j)]| ≤ B_θ) →
    (∀ a c j₁ j₂ : Fin (2 * r), ∀ y ∈ Metric.closedBall (0 : E) (2 * ρ),
      |⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor (q y)
        (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) q y (bE j₁))
        (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) q y (bE j₂))
        (e c (q y)), e a (q y)⟫| ≤ Mcurv) →
    (∀ z : E, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → ∀ i : Fin (2 * r),
      Tendsto (fun ε : ℝ ↦ chernU s e i (q (ε • z))) (𝓝[>] 0) (𝓝 ((‖H z‖⁻¹ • H z) i))) →
    (∀ z : E, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → ∀ i j : Fin (2 * r),
      Tendsto (fun ε : ℝ ↦ chernTheta s e i (q (ε • z))
          ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ ↦ q (ε • ζ)) z (bE j)])
        (𝓝[>] 0) (𝓝 ((fderiv ℝ (fun ζ ↦ ‖H ζ‖⁻¹ • H ζ) z (bE j)) i))) →
    (∀ ε, 0 < ε → ε ≤ ρ → ∀ z : E, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 →
      ∀ (k : Fin r) (idx : Fin (2 * r - 1) → Fin (2 * r)),
      |chernPhi o hr s k (q (ε • z))
        (fun j ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE (idx j)))| ≤
        (1 / 2 ^ k.val) *
          ((Nat.factorial (2 * (r - 1 - k.val) + 1 + 2 * k.val) : ℝ) *
            ((Nat.factorial (2 * r) : ℝ) *
              (B_θ ^ (2 * (r - 1 - k.val) + 1) * (ε ^ 2 * Mcurv) ^ k.val)))) ∧
    (∀ z : E, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → ∀ (k : Fin r) (idx : Fin (2 * r - 1) → Fin (2 * r)),
      Tendsto (fun ε : ℝ ↦
        chernPhi o hr s k (q (ε • z))
          (fun j ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE (idx j))))
        (𝓝[>] 0)
        (𝓝 (chernPhi (stdOrientation r) hr (linearUnitField H) k z
          (fun j ↦ (bE (idx j) : TangentSpace (𝓡 (2 * r)) z))))) := by
  intro E bE q e hmfderiv_qε hu_le_one hθ_bd hMcurv hu_tendsto hθ_tendsto
  have hq_mem (y : E) (hy : y ∈ Metric.ball (0 : E) R) :
      q y ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R := by
    refine ⟨b.repr.symm y, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hy ⊢; simpa only [LinearIsometryEquiv.norm_map] using hy
  have hphi_eq_frame {y : E} (hy : y ∈ Metric.ball (0 : E) R) (k : Fin r) :
      chernPhi o hr s k (q y) = chernPhiFrame hr s e k (q y) := by
    let b_y := ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt
      (hq_mem y hy)).toOrthonormalBasis (by
        convert hN.orthonormal_normalOrthonormalFrame b (hq_mem y hy) using 1
        funext j; exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe _ j)
    exact chernPhi_eq_chernPhiFrame_at o hr s e k (q y) b_y
      (by simpa [b_y, Module.Basis.toBasis_toOrthonormalBasis] using
        orientation_normalOrthonormalFrame o hR hN b hb_or (hq_mem y hy))
      (fun j ↦ by
        rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
        exact ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe _ j).symm)
  have hphi_eps_bd (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) (z : E) (hz1 : 1 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 2)
      (k : Fin r) (idx : Fin (2 * r - 1) → Fin (2 * r)) :
      |chernPhi o hr s k (q (ε • z))
        (fun j ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE (idx j)))| ≤
        (1 / 2 ^ k.val) *
          ((Nat.factorial (2 * (r - 1 - k.val) + 1 + 2 * k.val) : ℝ) *
            ((Nat.factorial (2 * r) : ℝ) *
              (B_θ ^ (2 * (r - 1 - k.val) + 1) * (ε ^ 2 * Mcurv) ^ k.val))) := by
    have hz3 : z ∈ Metric.ball (0 : E) 3 := by rw [mem_ball_zero_iff]; linarith
    have hεz_cl : ε • z ∈ Metric.closedBall (0 : E) (2 * ρ) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    let b_z := ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt
      (hq_mem (ε • z) hεzR)).toOrthonormalBasis (by
        convert hN.orthonormal_normalOrthonormalFrame b (hq_mem (ε • z) hεzR) using 1
        funext j; exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe _ j)
    refine abs_chernPhi_le o hr s e k (q (ε • z)) b_z
      (by simpa [b_z, Module.Basis.toBasis_toOrthonormalBasis] using
        orientation_normalOrthonormalFrame o hR hN b hb_or (hq_mem (ε • z) hεzR))
      (fun j ↦ by
        rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
        exact ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe _ j).symm)
      _ hB_θ_nn
      (fun i ↦ by simpa only [chernU_apply] using hu_le_one (ε • z) hεzR i)
      (fun i j ↦ by
        have h := hθ_bd ε hε hερ z hz1 hz2 i (idx j)
        rwa [chernTheta_apply] at h)
      (fun a c j₁ j₂ ↦ by
        rw [hmfderiv_qε ε hε hερ z hz3, hmfderiv_qε ε hε hερ z hz3]
        simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, abs_mul, abs_of_pos hε]
        calc ε * (ε * |⟪_, _⟫|) = ε ^ 2 * |⟪_, _⟫| := by ring
          _ ≤ ε ^ 2 * Mcurv := mul_le_mul_of_nonneg_left
            (hMcurv a c (idx j₁) (idx j₂) (ε • z) hεz_cl) (by positivity))
  refine ⟨hphi_eps_bd, fun z hz1 hz2 k idx ↦ ?_⟩
  by_cases hk : 0 < k.val
  · have hzero : chernPhi (stdOrientation r) hr (linearUnitField H) k z
        (fun j ↦ (bE (idx j) : TangentSpace (𝓡 (2 * r)) z)) = 0 := by
      rw [flat_chernPhi_eq_zero_of_pos hr (linearUnitField H) hk z]; rfl
    rw [hzero]
    refine squeeze_zero_norm'
      (a := fun ε : ℝ ↦ (1 / 2 ^ k.val) *
        ((Nat.factorial (2 * (r - 1 - k.val) + 1 + 2 * k.val) : ℝ) *
          ((Nat.factorial (2 * r) : ℝ) *
            (B_θ ^ (2 * (r - 1 - k.val) + 1) * (ε ^ 2 * Mcurv) ^ k.val)))) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
      rw [Real.norm_eq_abs]; exact hphi_eps_bd ε hε hερ z hz1 hz2 k idx
    · have h0 : Tendsto (fun ε : ℝ ↦ (ε ^ 2 * Mcurv) ^ k.val) (𝓝[>] 0) (𝓝 0) := by
        simpa only [id_eq, zero_pow two_ne_zero, zero_mul, zero_pow hk.ne'] using
          (((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
            (tendsto_id (x := 𝓝 (0 : ℝ)))).pow 2).mul_const Mcurv).pow k.val
      simpa only [mul_zero] using
        (((h0.const_mul _).const_mul _).const_mul _).const_mul (1 / 2 ^ k.val)
  · have hk0 : k = ⟨0, hr⟩ := Fin.ext (Nat.eq_zero_of_not_pos hk)
    subst hk0
    let constFrame : Fin (2 * r) → Π ζ : E, TangentSpace (𝓡 (2 * r)) ζ := fun i _ ↦ bE i
    let bE_fun : Module.Basis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) z) := bE.toBasis
    let bE_tan : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) z) :=
      bE_fun.toOrthonormalBasis
        (orthonormal_iff_ite.mpr fun i j ↦ orthonormal_iff_ite.mp bE.orthonormal i j)
    let v_z : Fin (2 * r - 1) → TangentSpace (𝓡 (2 * r)) z := fun j ↦ bE (idx j)
    change Tendsto _ (𝓝[>] 0) (𝓝 (chernPhi (stdOrientation r) hr (linearUnitField H) ⟨0, hr⟩ z v_z))
    rw [chernPhi_eq_chernPhiFrame_at (stdOrientation r) hr (linearUnitField H) constFrame ⟨0, hr⟩
      z bE_tan (by
        rw [Module.Basis.toBasis_toOrthonormalBasis, stdOrientation_def,
          Manifold.Orientation.orientationAt_model]; rfl)
      (fun i ↦ by
        rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]; rfl),
      chernPhiFrame_apply]
    have hHz_ne : H z ≠ 0 := H.map_eq_zero_iff.not.mpr (norm_pos_iff.mp (by linarith))
    let s_lin : E → E := fun ζ ↦ ‖H ζ‖⁻¹ • H ζ
    let s_lin' : Π ζ : E, TangentSpace (𝓡 (2 * r)) ζ := fun ζ ↦ s_lin ζ
    have hlin_fun : linearUnitField H = s_lin' :=
      funext fun ζ ↦ linearUnitField_apply H ζ
    have hlin_diff : DifferentiableAt ℝ s_lin z :=
      (hasFDerivAt_unitField H.hasFDerivAt hHz_ne).differentiableAt
    have hev_phi :
        (fun ε : ℝ ↦ chernPhi o hr s ⟨0, hr⟩ (q (ε • z))
          (fun j ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE (idx j))))
        =ᶠ[𝓝[>] 0]
        (fun ε : ℝ ↦
          1 / 2 ^ (0 : ℕ) *
            ∑ τ : Equiv.Perm (Fin (2 * (r - 1 - 0) + 1 + 2 * 0)),
              (Equiv.Perm.sign τ : ℝ) *
                ∑ σ : Equiv.Perm (Fin (2 * r)),
                  (Equiv.Perm.sign σ : ℝ) *
                    ((chernU s e (σ ⟨0, by omega⟩) (q (ε • z)) *
                      ∏ j : Fin (2 * (r - 1 - 0) + 1),
                        chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩) (q (ε • z))
                          ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z
                            (bE (idx (Fin.cast (by omega) (τ (Fin.castAdd (2 * 0) j)))))]) *
                      1)) := by
      filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
      have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
      rw [hphi_eq_frame hεzR ⟨0, hr⟩, chernPhiFrame_apply]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, chernU_apply, chernTheta_apply,
        Function.comp_apply, Matrix.cons_val_zero]
    rw [tendsto_congr' hev_phi]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun τ _ ↦ Tendsto.const_mul _
      (tendsto_finsetSum _ fun σ _ ↦ Tendsto.const_mul _
        ((Tendsto.mul ?_ (tendsto_finsetProd _ fun j _ ↦ ?_)).mul tendsto_const_nhds)))
    · have hu_eq : ⟪linearUnitField H z, constFrame (σ ⟨0, by omega⟩) z⟫ =
          (‖H z‖⁻¹ • H z) (σ ⟨0, by omega⟩) := by
        rw [linearUnitField_apply H z]
        change ⟪‖H z‖⁻¹ • H z, bE (σ ⟨0, by omega⟩)⟫ = _
        rw [real_inner_comm]
        exact EuclideanSpace.basisFun_inner (Fin (2 * r)) ℝ (‖H z‖⁻¹ • H z) _
      rw [hu_eq]
      exact hu_tendsto z hz1 hz2 (σ ⟨0, by omega⟩)
    · have hθ_eq :
          ⟪(leviCivitaConnection (𝓡 (2 * r)) E) (linearUnitField H) z
            ((v_z ∘ Fin.cast (by omega)) (τ (Fin.castAdd (2 * 0) j))),
            constFrame (σ ⟨j.val + 1, by have := j.isLt; omega⟩) z⟫ =
          (fderiv ℝ (fun ζ : E ↦ ‖H ζ‖⁻¹ • H ζ) z
            (bE (idx (Fin.cast (by omega) (τ (Fin.castAdd (2 * 0) j))))))
            (σ ⟨j.val + 1, by have := j.isLt; omega⟩) := by
        rw [hlin_fun]
        have hlc := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
          (V := s_lin') (x := z) hlin_diff
          (bE (idx (Fin.cast (by omega) (τ (Fin.castAdd (2 * 0) j)))))
        exact (congrArg (⟪·, bE (σ ⟨j.val + 1, by have := j.isLt; omega⟩)⟫) hlc).trans
          ((real_inner_comm _ _).trans (EuclideanSpace.basisFun_inner (Fin (2 * r)) ℝ _ _))
      rw [hθ_eq]
      exact hθ_tendsto z hz1 hz2 (σ ⟨j.val + 1, by have := j.isLt; omega⟩)
        (idx (Fin.cast (by omega) (τ (Fin.castAdd (2 * 0) j))))

/-- **Local annulus scaling theorem**: around a nondegenerate critical point `p` of a smooth
function `f`, the integral of `localAnnulusForm` for the unit gradient of `f` converges as
`ε → 0⁺` to `(-1) ^ manifoldMorseIndex (𝓡 (2 * r)) f p`. -/
theorem tendsto_integralTopForm_localAnnulusForm
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (2 * r)) 𝓘(ℝ) ∞ f)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint (𝓡 (2 * r)) f p)
    {R : ℝ} (hR : 0 < R) (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R)) :
    Tendsto
      (fun ε ↦ integralTopForm o
        (localAnnulusForm o hr p R ε
          (fun x ↦ NormedSpace.normalize (Manifold.mgradient (𝓡 (2 * r)) f x))))
      (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ manifoldMorseIndex (𝓡 (2 * r)) f p)) := by
  let _ : IsManifold (𝓡 (2 * r)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let bE := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  let s : Π x : M, TangentSpace (𝓡 (2 * r)) x :=
    fun x ↦ NormedSpace.normalize (Manifold.mgradient (𝓡 (2 * r)) f x)
  obtain ⟨b, hb_or⟩ := exists_orthonormalBasis_orientation o hr p
  obtain ⟨H, hH_inner, hH_int⟩ := exists_hessian_equiv hr hf hp b
  let q : E → M := fun y ↦ riemannianExp (𝓡 (2 * r)) M p (b.repr.symm y)
  let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (Metric.ball 0 R) b
  let G : E → E := fun y ↦
    WithLp.toLp 2 (fun i ↦ ⟪Manifold.mgradient (𝓡 (2 * r)) f (q y), e i (q y)⟫)
  obtain ⟨hq_sm, hG0, hG_sm, hG_fderiv0, hnorm_G, hchernU_G, hq_or_ev⟩ :=
    normal_grad_props o hf hp hR hN b hb_or H hH_inner
  obtain ⟨r_o, hr_o_pos, hr_o⟩ := Metric.eventually_nhds_iff_ball.mp hq_or_ev
  obtain ⟨ρ, hρ_pos, c₀, hc₀_pos, h3ρ_lt_R, h3ρ_lt_ro, hG_lower⟩ :=
    exists_linear_lower_bound hR hr_o_pos hG0 hG_sm hG_fderiv0
  obtain ⟨⟨MG, hMG_nn, hMG⟩, ⟨Mconn, hMconn_nn, hMconn⟩, ⟨Mcurv, hMcurv_nn, hMcurv⟩,
    ⟨Mχ, hMχ_nn, hMχ⟩⟩ := exists_normal_frame_bounds (ρ := ρ) (by linarith) hN b hG_sm hq_sm
  have hgrad_ne (y : E) (hy : y ∈ Metric.closedBall (0 : E) (2 * ρ)) (hy0 : y ≠ 0) :
      Manifold.mgradient (𝓡 (2 * r)) f (q y) ≠ 0 := by
    have hyR : y ∈ Metric.ball (0 : E) R := by
      rw [mem_closedBall_zero_iff] at hy; rw [mem_ball_zero_iff]; linarith
    rw [← norm_ne_zero_iff, ← hnorm_G y hyR]
    exact ((mul_pos hc₀_pos (norm_pos_iff.mpr hy0)).trans_le (hG_lower y hy)).ne'
  let U_grad : Set M := {x : M | Manifold.mgradient (𝓡 (2 * r)) f x ≠ 0}
  have hgrad_sm : ContMDiff (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
      (fun x : M ↦ (⟨x, Manifold.mgradient (𝓡 (2 * r)) f x⟩ :
        TangentBundle (𝓡 (2 * r)) M)) :=
    fun x ↦ Manifold.contMDiffAt_mgradient (n := ∞) (by simpa using hf x)
  have hU_grad : IsOpen U_grad := by
    have hcont : Continuous (fun x : M ↦ ⟪Manifold.mgradient (𝓡 (2 * r)) f x,
        Manifold.mgradient (𝓡 (2 * r)) f x⟫) :=
      (ContMDiff.inner_bundle (IB := 𝓡 (2 * r)) (F := E)
        (E := fun x : M ↦ TangentSpace (𝓡 (2 * r)) x) (b := id) hgrad_sm hgrad_sm).continuous
    have heq : U_grad = (fun x : M ↦ ⟪Manifold.mgradient (𝓡 (2 * r)) f x,
        Manifold.mgradient (𝓡 (2 * r)) f x⟫) ⁻¹' {0}ᶜ := by
      ext x; simp [U_grad]
    rw [heq]; exact isOpen_compl_singleton.preimage hcont
  have hs_sm : ContMDiffOn (𝓡 (2 * r)) ((𝓡 (2 * r)).prod 𝓘(ℝ, E)) ∞
      (fun x ↦ TotalSpace.mk' E x (s x)) U_grad := fun x hx ↦
    (Manifold.contMDiffAt_normalize_mgradient (n := ∞) (by simpa using hf x) hx).contMDiffWithinAt
  have hφ_sm_of (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) :
      IsSmoothForm (𝓡 (2 * r)) ∞ (localAnnulusForm o hr p R ε s) := by
    refine isSmoothForm_localAnnulusForm o hr hN hε (by linarith) hU_grad ?_ hs_sm
    rintro x ⟨v, ⟨hv1, hv2⟩, rfl⟩
    have hbv_cl : b.repr v ∈ Metric.closedBall (0 : E) (2 * ρ) := by
      rw [mem_closedBall_zero_iff] at hv1 ⊢; rw [LinearIsometryEquiv.norm_map]; linarith
    have hbv_ne : b.repr v ≠ 0 := by
      intro h0; apply hv2; rw [mem_ball_zero_iff]
      have hv0 : v = 0 := b.repr.injective (h0.trans (map_zero _).symm)
      simpa [hv0] using hε
    have hqv : q (b.repr v) = riemannianExp (𝓡 (2 * r)) M p v := by simp [q]
    rw [← hqv]; exact hgrad_ne (b.repr v) hbv_cl hbv_ne
  let ψ : ℝ → RoughForm (𝓡 (2 * r)) E ℝ (2 * r) := fun ε z ↦
    @ite _ (z ∈ Metric.ball (0 : E) 3) (Classical.propDecidable _)
      (mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ ↦ q (ε • ζ))
        (localAnnulusForm o hr p R ε s) z) 0
  let bE_z (z : E) : Fin (2 * r) → TangentSpace (𝓡 (2 * r)) z := fun j ↦ bE j
  have hpb (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) :=
    pullback_localAnnulusForm_eq_integral o hr hε (by linarith) hN b hq_sm
      (fun y hy ↦ hr_o y (ball_subset_ball (by linarith) hy)) (hφ_sm_of ε hε hερ)
  have hlim_int : (-1 : ℝ) ^ manifoldMorseIndex (𝓡 (2 * r)) f p =
      ∫ z, chernAnnulusForm hr H z (bE_z z) ∂bE.toBasis.addHaar := by
    rw [← hH_int]
    have hsm := (isSmoothForm_chernAnnulusForm hr H).of_le (m := 0) (by simp)
    have hcomp : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * r)]→L[ℝ] ℝ)
        (chernAnnulusForm hr H)) :=
      (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_chernAnnulusForm_subset hr H)
    rw [stdOrientation_def]
    exact integralTopForm_model_eq_integral _ _ hsm hcomp bE.toBasis rfl
  rw [hlim_int]
  have hev_int : (fun ε ↦ integralTopForm o (localAnnulusForm o hr p R ε s)) =ᶠ[𝓝[>] 0]
      (fun ε ↦ ∫ z, ψ ε z (bE_z z) ∂bE.toBasis.addHaar) := by
    filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
    exact (hpb ε hε hερ).2.2
  rw [tendsto_congr' hev_int]
  obtain ⟨hmfderiv_qε, hu_le_one, hθ_bd, hu_tendsto, hθ_tendsto⟩ :=
    chernTheta_scaling_props hR hρ_pos hc₀_pos h3ρ_lt_R hN b H hq_sm hG0 hG_sm hG_fderiv0
      hchernU_G hG_lower hMG hMconn hU_grad hs_sm hgrad_ne
  let B_θ : ℝ := 2 * c₀⁻¹ * MG + ρ * (2 * r : ℝ) * Mconn
  have hB_θ_nn : 0 ≤ B_θ := by positivity
  obtain ⟨hphi_eps_bd, hphi_tendsto⟩ :=
    chernPhi_scaling_props o hr hR hρ_pos h3ρ_lt_R hB_θ_nn hN b hb_or H s
      hmfderiv_qε hu_le_one hθ_bd hMcurv hu_tendsto hθ_tendsto
  have hdχ_pb (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) (z : E) (hz : z ∈ Metric.ball (0 : E) 3)
      (j : Fin (2 * r)) :
      mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (localChernCutoff r p R ε)) (q (ε • z))
          ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE j)] =
        mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun ζ : E ↦ chernCutoff ‖ζ‖)) z
          ![(bE j : TangentSpace (𝓡 (2 * r)) z)] := by
    have hεzR : ε • z ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
    have hqε_d : MDiffAt (fun ζ : E ↦ q (ε • ζ)) z :=
      ((hq_sm.contMDiffAt (isOpen_ball.mem_nhds hεzR)).comp z
        (contDiff_const_smul (n := ∞) ε).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hχ_d : MDiffAt (localChernCutoff r p R ε) (q (ε • z)) :=
      ((contMDiff_localChernCutoff hN hε (by linarith)) (q (ε • z))).mdifferentiableAt (by simp)
    let v_j : TangentSpace (𝓡 (2 * r)) z := bE j
    change mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (localChernCutoff r p R ε)) (q (ε • z))
        ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z v_j] =
      mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun ζ : E ↦ chernCutoff ‖ζ‖)) z ![v_j]
    rw [mextDeriv_ofFunction_apply, mextDeriv_ofFunction_apply]
    have hcomp := ContinuousLinearMap.ext_iff.mp (mfderiv_comp z hχ_d hqε_d) v_j
    change mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (localChernCutoff r p R ε ∘ fun ζ : E ↦ q (ε • ζ)) z v_j =
      mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (localChernCutoff r p R ε) (q (ε • z))
        (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z v_j) at hcomp
    rw [← hcomp]
    have hev : (localChernCutoff r p R ε ∘ fun ζ : E ↦ q (ε • ζ)) =ᶠ[𝓝 z]
        (fun ζ : E ↦ chernCutoff ‖ζ‖) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      have hεζR : b.repr.symm (ε • ζ) ∈ Metric.ball (0 : TangentSpace (𝓡 (2 * r)) p) R := by
        rw [mem_ball_zero_iff] at hζ ⊢
        rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
      simp only [Function.comp_apply, q]
      rw [localChernCutoff_comp_exp hN hεζR, LinearIsometryEquiv.norm_map, norm_smul,
        Real.norm_of_nonneg hε.le, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    have hmf : mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (localChernCutoff r p R ε ∘ fun ζ : E ↦ q (ε • ζ)) z =
        mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (fun ζ : E ↦ chernCutoff ‖ζ‖) z := hev.mfderiv_eq
    exact congrArg (· v_j) hmf
  -- Dominated convergence on `E` with integrable indicator bound on `closedBall 0 2`.
  let B_phi (k : Fin r) : ℝ :=
    (1 / 2 ^ k.val) *
      ((Nat.factorial (2 * (r - 1 - k.val) + 1 + 2 * k.val) : ℝ) *
        ((Nat.factorial (2 * r) : ℝ) *
          (B_θ ^ (2 * (r - 1 - k.val) + 1) * (ρ ^ 2 * Mcurv) ^ k.val)))
  let B_trans : ℝ := ∑ k : Fin r, |chernCoeff r k| * B_phi k
  let B_all : ℝ :=
    ((Nat.factorial (0 + 1) : ℝ) * (Nat.factorial (2 * r - 1) : ℝ))⁻¹ *
      ((Nat.factorial (0 + 1 + (2 * r - 1)) : ℝ) * (Mχ * B_trans))
  have hB_all_nn : 0 ≤ B_all := by
    have hB_trans_nn : 0 ≤ B_trans :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (by dsimp [B_phi]; positivity)
    dsimp [B_all]; positivity
  let bound : E → ℝ := (Metric.closedBall (0 : E) 2).indicator (fun _ ↦ B_all)
  have hbound_int : Integrable bound bE.toBasis.addHaar :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (measure_closedBall_lt_top.ne))
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
    have hsm := (hpb ε hε hερ).2.1
    have hc : Continuous (fun z : E ↦ ψ ε z (bE_z z)) := by
      rw [continuous_iff_continuousAt]; intro z
      have heval := ((isSmoothForm_def _ _ |>.mp hsm) z).continuousAlternatingMap_bundle_apply
        (v := fun j ζ ↦ bE_z ζ j) (fun j ↦ contMDiffAt_totalSpace_iff.mpr
          ⟨contMDiffAt_id, by
            simp only [trivializationAt_model_space_apply]; exact contMDiffAt_const⟩)
      exact (contMDiffAt_totalSpace_iff.mp heval).2.continuousAt
    exact hc.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz2 : z ∈ Metric.closedBall (0 : E) 2
    · dsimp only [bound]; rw [indicator_of_mem hz2, Real.norm_eq_abs]
      have hz3 : z ∈ Metric.ball (0 : E) 3 := closedBall_subset_ball (by norm_num) hz2
      simp only [ψ, hz3, ite_true]
      by_cases hz1 : 1 ≤ ‖z‖
      · rw [mpullback_apply, localAnnulusForm_def, castForm_apply, RoughForm.wedge_apply,
          smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsign_abs (τ₀ : Equiv.Perm (Fin (0 + 1 + (2 * r - 1)))) :
            |((Equiv.Perm.sign τ₀ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with h | h <;> simp [h]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ σ : Equiv.Perm (Fin (0 + 1 + (2 * r - 1))), |_ • _|
            ≤ ∑ _σ : Equiv.Perm (Fin (0 + 1 + (2 * r - 1))), (Mχ * B_trans) := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign_abs σ, one_mul, abs_mul]
              let idx0 : Fin (2 * r) := Fin.cast (by omega) (σ (Fin.castAdd (2 * r - 1) 0))
              let idx : Fin (2 * r - 1) → Fin (2 * r) :=
                fun j ↦ Fin.cast (by omega) (σ (Fin.natAdd (0 + 1) j))
              have harg1 : (fun i : Fin (0 + 1) ↦
                  ((fun j ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z
                    (bE_z z j)) ∘ Fin.cast (by omega)) (σ (Fin.castAdd (2 * r - 1) i))) =
                  ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z (bE idx0)] := by
                funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
              rw [harg1, hdχ_pb ε hε hερ z hz3 idx0]
              refine mul_le_mul (hMχ idx0 z hz2) ?_ (abs_nonneg _) hMχ_nn
              rw [chernTransgressionForm_apply]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              refine (hphi_eps_bd ε hε hερ z hz1 (mem_closedBall_zero_iff.mp hz2) k idx).trans ?_
              have hε2 : ε ^ 2 * Mcurv ≤ ρ ^ 2 * Mcurv :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hερ 2) hMcurv_nn
              have hpow : (ε ^ 2 * Mcurv) ^ k.val ≤ (ρ ^ 2 * Mcurv) ^ k.val :=
                pow_le_pow_left₀ (by positivity) hε2 k.val
              dsimp [B_phi]; gcongr
          _ = (Nat.factorial (0 + 1 + (2 * r - 1)) : ℝ) * (Mχ * B_trans) := by
              simp [Fintype.card_perm, Fintype.card_fin]
      · have hmem_ball : q (ε • z) ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 ε := by
          refine ⟨b.repr.symm (ε • z), ?_, rfl⟩
          rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_smul,
            Real.norm_of_nonneg hε.le]; nlinarith
        rw [mpullback_apply, localAnnulusForm_def, castForm_apply, RoughForm.wedge_apply,
          mextDeriv_localChernCutoff_eq_zero_of_mem_ball hN hε (by linarith) hmem_ball]
        simp [hB_all_nn]
    · dsimp only [bound]
      have h0 : ψ ε z = 0 := (hpb ε hε hερ).1 z hz2
      rw [indicator_of_notMem hz2, h0]; simp
  · refine ae_of_all _ fun z ↦ ?_
    by_cases hz2 : z ∈ Metric.closedBall (0 : E) 2
    · by_cases hz1 : 1 ≤ ‖z‖
      · have hz3 : z ∈ Metric.ball (0 : E) 3 := closedBall_subset_ball (by norm_num) hz2
        have hev_val : (fun ε : ℝ ↦ ψ ε z (bE_z z)) =ᶠ[𝓝[>] 0]
            fun ε : ℝ ↦
              ((Nat.factorial (0 + 1) : ℝ) * (Nat.factorial (2 * r - 1) : ℝ))⁻¹ •
                ∑ σ : Equiv.Perm (Fin (0 + 1 + (2 * r - 1))),
                  Equiv.Perm.sign σ •
                    (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r))
                        (fun ζ : E ↦ chernCutoff ‖ζ‖)) z
                        ![(bE (Fin.cast (by omega) (σ (Fin.castAdd (2 * r - 1) 0))) :
                          TangentSpace (𝓡 (2 * r)) z)] *
                      ∑ k : Fin r, chernCoeff r k *
                        chernPhi o hr s k (q (ε • z))
                          (fun j ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z
                            (bE (Fin.cast (by omega) (σ (Fin.natAdd (0 + 1) j)))))) := by
          filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
          simp only [ψ, hz3, ite_true, mpullback_apply, localAnnulusForm_def, castForm_apply,
            RoughForm.wedge_apply]
          congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          congr 1; refine congrArg₂ (· * ·) ?_ ?_
          · have harg1 : (fun i : Fin (0 + 1) ↦
                ((fun j ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z
                  (bE_z z j)) ∘ Fin.cast (by omega)) (σ (Fin.castAdd (2 * r - 1) i))) =
                ![mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) (fun ζ : E ↦ q (ε • ζ)) z
                  (bE (Fin.cast (by omega) (σ (Fin.castAdd (2 * r - 1) 0))))] := by
              funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
            rw [harg1, hdχ_pb ε hε hερ z hz3]
          · rw [chernTransgressionForm_apply]; rfl
        rw [tendsto_congr' hev_val, chernAnnulusForm_def, castForm_apply, RoughForm.wedge_apply]
        refine Tendsto.const_smul (tendsto_finsetSum _ fun σ _ ↦ Tendsto.const_smul ?_ _) _
        have harg1_lim : (fun i : Fin (0 + 1) ↦
            (bE_z z ∘ Fin.cast (by omega)) (σ (Fin.castAdd (2 * r - 1) i))) =
            ![(bE (Fin.cast (by omega) (σ (Fin.castAdd (2 * r - 1) 0))) :
              TangentSpace (𝓡 (2 * r)) z)] := by
          funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
        rw [harg1_lim, chernTransgressionForm_apply]
        refine Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ ↦ Tendsto.const_mul _ ?_)
        exact hphi_tendsto z hz1 (mem_closedBall_zero_iff.mp hz2) k
          (fun j ↦ Fin.cast (by omega) (σ (Fin.natAdd (0 + 1) j)))
      · have hlim0 : chernAnnulusForm hr H z (bE_z z) = 0 := by
          have hz_lt : ‖z‖ < 1 := lt_of_not_ge hz1
          have hev : (fun ζ : E ↦ chernCutoff ‖ζ‖) =ᶠ[𝓝 z] (0 : E → ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz_lt)] with ζ hζ
            exact chernCutoff_eq_zero (mem_ball_zero_iff.mp hζ).le
          rw [chernAnnulusForm_def, castForm_apply, RoughForm.wedge_apply,
            mextDeriv_ofFunction, hev.mvfderiv_eq, ← mextDeriv_ofFunction,
            mextDeriv_ofFunction_zero]
          simp
        rw [hlim0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
        have hz3 : z ∈ Metric.ball (0 : E) 3 := closedBall_subset_ball (by norm_num) hz2
        have hmem_ball : q (ε • z) ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 ε := by
          refine ⟨b.repr.symm (ε • z), ?_, rfl⟩
          rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_smul,
            Real.norm_of_nonneg hε.le]; nlinarith
        simp only [ψ, hz3, ite_true, mpullback_apply, localAnnulusForm_def, castForm_apply,
          RoughForm.wedge_apply,
          mextDeriv_localChernCutoff_eq_zero_of_mem_ball hN hε (by linarith) hmem_ball]
        simp
    · have hlim0 : chernAnnulusForm hr H z (bE_z z) = 0 := by
        have h0 : chernAnnulusForm hr H z = 0 := by
          by_contra hne
          exact hz2 (tsupport_chernAnnulusForm_subset hr H (subset_closure hne))
        rw [h0]; rfl
      rw [hlim0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT hρ_pos] with ε ⟨hε, hερ⟩
      have h0 : ψ ε z = 0 := (hpb ε hε hερ).1 z hz2
      rw [h0]; simp

end

end TauCeti

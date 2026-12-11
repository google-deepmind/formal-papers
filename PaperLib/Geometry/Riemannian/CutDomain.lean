/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromovPolar
public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import PaperLib.Geometry.Riemannian.HessianComparison
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Eikonal
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq

/-!
# Cut-Domain Structure and Distance Calculus Outside the Cut Locus

This module proves that on a complete boundaryless smooth Riemannian manifold, the cut domain
`cutDomain I M p` is an open normal domain at `p`, its complement `cutLocus I M p` is closed,
`dist p` is `C^∞` with unit gradient and radially annihilated Hessian away from `{p} ∪ cutLocus`,
and `x ↦ dist p x ^ 2` is `C^∞` at `p` with vanishing gradient and Hessian `2 g` (see Petersen,
*Riemannian Geometry*, 3rd ed., Springer GTM 171, 2016, Chapter 5).

## Main declarations
* `Manifold.isOpen_cutDomain`, `Manifold.isNormalDomain_cutDomain`, `Manifold.isClosed_cutLocus`:
  openness and normal-domain structure of `cutDomain I M p` and closedness of `cutLocus I M p` on
  a complete boundaryless smooth Riemannian manifold.
* `Manifold.contMDiffAt_dist_of_notMem_cutLocus`,
  `Manifold.norm_mgradient_dist_of_notMem_cutLocus`,
  `Manifold.hessian_dist_mgradient_of_notMem_cutLocus`:
  smoothness, unit-gradient eikonal equation, and radial Hessian annihilation of `dist p` outside
  `cutLocus I M p`.
* `TauCeti.Manifold.contMDiffAt_dist_sq_self`, `TauCeti.Manifold.mgradient_dist_sq_self`,
  `Manifold.hessian_dist_sq_self`:
  smoothness, vanishing gradient, and `2 g` Hessian of `x ↦ dist p x ^ 2` at the base point `p`.
-/

public noncomputable section

open TauCeti TauCeti.Manifold Bundle CovariantDerivative Filter Function Manifold Metric Set
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Manifold

section CutDomainStructure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem norm_smul_inv_norm_eq_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : F} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem norm_smul_smul_inv_norm_eq_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : F} (hw : w ≠ 0) : ‖w‖ • (‖w‖⁻¹ • w) = w := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem maximalGeodesic_cast_eq {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁)
    (s : ℝ) : maximalGeodesic I M q₁ u s = maximalGeodesic I M q₂ (hq ▸ u) s := by
  subst hq; rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem norm_cast_tangent {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    ‖(hq ▸ u : TangentSpace I q₂)‖ = ‖u‖ := by
  subst hq; rfl

omit [IsRiemannianManifold I M] in
private theorem contMDiffAt_dist_of_isNormalDomain {p q : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    (hq : q ∈ riemannianExp I M p '' U) (hne : q ≠ p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (dist p) q := by
  have hv_ne : riemannianLog I M p U q ≠ 0 := by
    intro h0
    have hexp := riemannianExp_riemannianLog hq
    rw [h0, riemannianExp_zero] at hexp
    exact hne hexp.symm
  have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞ (riemannianLog I M p U) q :=
    hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hq)
  have hnorm : ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ ‖riemannianLog I M p U x‖) q :=
    (contDiffAt_norm ℝ hv_ne).contMDiffAt.comp q hlog
  refine hnorm.congr_of_eventuallyEq ?_
  filter_upwards [hU.isOpen_image.mem_nhds hq] with x hx
  have hexp := riemannianExp_riemannianLog hx
  calc dist p x
      = dist p (riemannianExp I M p (riemannianLog I M p U x)) := by rw [hexp]
    _ = ‖riemannianLog I M p U x‖ := hdist _ (riemannianLog_mem hx)

omit [IsRiemannianManifold I M] in
private theorem mgradient_dist_riemannianExp_of_isNormalDomain {p : M}
    {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    {v : TangentSpace I p} (hv : v ∈ U) (hv0 : v ≠ 0) :
    mgradient I (dist p) (riemannianExp I M p v) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (‖v‖⁻¹ • v) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hv_exp : v ∈ expDomain I M p := hU.subset_expDomain hv
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hq_img : riemannianExp I M p v ∈ riemannianExp I M p '' U := mem_image_of_mem _ hv
  have hq_ne : riemannianExp I M p v ≠ p := by
    intro h
    have hd := hdist v hv
    rw [h, dist_self] at hd
    exact hv_norm_pos.ne hd
  have hdist_mdiff : MDifferentiableAt I 𝓘(ℝ) (dist p) (riemannianExp I M p v) :=
    (contMDiffAt_dist_of_isNormalDomain hU hdist hq_img hq_ne).mdifferentiableAt (by simp)
  have hexp_mdiff : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v :=
    (contMDiffAt_riemannianExp hv_exp).mdifferentiableAt (by simp)
  refine ext_inner_right ℝ fun X ↦ ?_
  let w : TangentSpace I p :=
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p v) X
  have hX : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w = X :=
    DFunLike.congr_fun (hU.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) X
  have hcomp_dist : dist p ∘ riemannianExp I M p =ᶠ[𝓝 v] fun y ↦ ‖y‖ := by
    filter_upwards [hU.isOpen.mem_nhds hv] with y hy
    exact hdist y hy
  have hnorm_deriv : HasFDerivAt (fun y : TangentSpace I p ↦ ‖y‖)
      (innerSL ℝ (‖v‖⁻¹ • v)) v := by
    have hsq := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hv_norm_pos.ne')).comp_hasFDerivAt v hsq
    have hfun : ((fun x : ℝ ↦ Real.sqrt x) ∘ fun y : TangentSpace I p ↦ ‖y‖ ^ 2) =
        fun y : TangentSpace I p ↦ ‖y‖ :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
    rw [hfun] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext y
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      real_inner_smul_left, Real.sqrt_sq hv_norm_pos.le]
    field_simp [hv_norm_pos.ne']
  have hcomp_hasMF : HasMFDerivAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ)
      (dist p ∘ riemannianExp I M p) v
      (innerSL ℝ (E := TangentSpace I p) (‖v‖⁻¹ • v)) :=
    (hasMFDerivAt_iff_hasFDerivAt (𝕜 := ℝ) (E := TangentSpace I p) (E' := ℝ).mpr
      hnorm_deriv).congr_of_eventuallyEq_abuse hcomp_dist
  have hmvf : mvfderiv I (dist p) (riemannianExp I M p v) X = inner ℝ (‖v‖⁻¹ • v) w := by
    have h1 := hasMFDerivAt_unique (hdist_mdiff.hasMFDerivAt.comp v hexp_mdiff.hasMFDerivAt)
      hcomp_hasMF
    have h2 := DFunLike.congr_fun h1 w
    change mvfderiv I (dist p) (riemannianExp I M p v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) =
      inner ℝ (‖v‖⁻¹ • v) w at h2
    rwa [hX] at h2
  rw [inner_mgradient, hmvf, ← hX]
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  change inner ℝ (‖v‖⁻¹ • v) w = inner ℝ (L (‖v‖⁻¹ • v)) (L w)
  rw [L.map_smul, real_inner_smul_left, real_inner_smul_left]
  congr 1
  exact (inner_mfderiv_riemannianExp_radial hv_exp).symm

omit [IsRiemannianManifold I M] in
private theorem norm_mgradient_dist_of_isNormalDomain {p q : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    (hq : q ∈ riemannianExp I M p '' U) (hne : q ≠ p) :
    ‖mgradient I (dist p) q‖ = 1 := by
  set v : TangentSpace I p := riemannianLog I M p U q
  have hv_mem : v ∈ U := riemannianLog_mem hq
  have hv_ne : v ≠ 0 := by
    intro h0
    have hexp := riemannianExp_riemannianLog hq
    dsimp only [v] at h0
    rw [h0, riemannianExp_zero] at hexp
    exact hne hexp.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hmain : ∀ (z : M), riemannianExp I M p v = z → ‖mgradient I (dist p) z‖ = 1 := by
    intro z hz
    subst hz
    rw [mgradient_dist_riemannianExp_of_isNormalDomain hU hdist hv_mem hv_ne]
    set u : TangentSpace I p := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := norm_smul_inv_norm_eq_one hv_ne
    have hv_eq : ‖v‖ • u = v := smul_inv_smul₀ hv_pos.ne' v
    have h1 := inner_mfderiv_riemannianExp_unit_radial (I := I) (M := M) (p := p)
      (v := u) (r := ‖v‖) (hv_eq.symm ▸ hU.subset_expDomain hv_mem) hu
    rw [hv_eq, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u)]
  exact hmain q (riemannianExp_riemannianLog hq)

omit [IsRiemannianManifold I M] in
private theorem hessian_dist_mgradient_of_isNormalDomain {p q : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    (hq : q ∈ riemannianExp I M p '' U) (hne : q ≠ p)
    (X : TangentSpace I q) :
    hessian I (dist p) q (mgradient I (dist p) q) X = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf : ContMDiffAt I 𝓘(ℝ) 2 (dist p) q :=
    (contMDiffAt_dist_of_isNormalDomain hU hdist hq hne).of_le (by simp)
  have hc : (fun y ↦ ‖mgradient I (dist p) y‖ ^ 2) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.isOpen_image.mem_nhds hq, isOpen_ne.mem_nhds hne] with y hy hyne
    rw [norm_mgradient_dist_of_isNormalDomain hU hdist hy hyne, one_pow]
  exact hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const hf hc X

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem hessian_eq_of_eventuallyEq_nhds {f g : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q) (hg : ContMDiffAt I 𝓘(ℝ) 2 g q)
    (hfg : f =ᶠ[𝓝 q] g) (v w : TangentSpace I q) :
    hessian I f q v w = hessian I g q v w := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hGf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hg)).mdifferentiableAt
      one_ne_zero
  have hgrad_ev : mgradient I f =ᶠ[𝓝 q] mgradient I g := by
    filter_upwards [hfg.eventuallyEq_nhds] with x hx
    refine @ext_inner_right ℝ (TangentSpace I x) _ _ _ _ _ fun u ↦ ?_
    rw [inner_mgradient, inner_mgradient, hx.mvfderiv_eq]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hGf hGg Filter.univ_mem hgrad_ev
  rw [hessian_def, hessian_def, hcov]

/-- **Hessian of `x ↦ dist p x ^ 2` at `p`.** In tangent coordinates at `p`, the Hessian of the
squared distance function equals twice the Riemannian metric:
`hessian I (fun x ↦ dist p x ^ 2) p X Y = 2 * inner ℝ X Y`. -/
theorem hessian_dist_sq_self (p : M) (X Y : TangentSpace I p) :
    hessian I (fun x ↦ dist p x ^ 2) p X Y = 2 * inner ℝ X Y := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  let g : M → ℝ := fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2
  have hlog_c2 : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) 2
      (riemannianLog I M p (Metric.ball 0 r)) p :=
    (hU.contMDiffOn_riemannianLog.contMDiffAt hU.image_mem_nhds).of_le (by simp)
  have hsq_c2 : ContMDiffAt I 𝓘(ℝ) 2 g p :=
    (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp p hlog_c2
  have hev : (fun x ↦ dist p x ^ 2) =ᶠ[𝓝 p] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with x hx
    exact congrArg (· ^ 2) (norm_riemannianLog_eq_dist hU hx).symm
  have hmvf : ∀ v : TangentSpace I p,
      mvfderiv I (riemannianLog I M p (Metric.ball 0 r)) p v = v := by
    intro v
    have hcomp := DFunLike.congr_fun
      (hU.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hU.zero_mem) v
    change (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
        (riemannianExp I M p 0))
        ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) v) = v at hcomp
    have htr : ∀ q : M, q = p →
        (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r)) q)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v) = v →
        mvfderiv I (riemannianLog I M p (Metric.ball 0 r)) p v = v := by
      intro q hq h; subst hq; rwa [mfderiv_riemannianExp_apply_zero _ v] at h
    exact htr (riemannianExp I M p 0) (riemannianExp_zero p) hcomp
  rw [hessian_eq_of_eventuallyEq_nhds ((TauCeti.Manifold.contMDiffAt_dist_sq_self p).of_le
      (by simp)) hsq_c2 hev X Y,
    hessian_norm_sq_comp_of_eq_zero hlog_c2 hU.riemannianLog_self X Y, hmvf X, hmvf Y]

section CompleteCutDomain

variable [CompleteSpace M]

private theorem continuous_riemannianExp_of_complete (p : M) :
    Continuous (riemannianExp I M p) := by
  rw [← continuousOn_univ, ← expDomain_eq_univ_of_completeSpace (I := I) p]
  exact (contMDiffOn_riemannianExp p).continuousOn

/-- **Openness of the cut domain.** On a complete boundaryless smooth Riemannian manifold, the
cut domain `cutDomain I M p` is an open subset of `TangentSpace I p`. -/
theorem isOpen_cutDomain (p : M) : IsOpen (cutDomain I M p) := by
  rw [Metric.isOpen_iff]
  intro w₀ hw₀
  rcases eq_or_ne w₀ 0 with rfl | hw₀0
  · obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
    refine ⟨r / 2, half_pos hr, fun w hw ↦ ?_⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · exact zero_mem_cutDomain p
    · right
      set u : TangentSpace I p := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := norm_smul_inv_norm_eq_one hw0
      have hmem : (r / 2) • u ∈ Metric.ball (0 : TangentSpace I p) r := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hr).le, hu, mul_one]
        exact half_lt_self hr
      have hmin : dist p (riemannianExp I M p ((r / 2) • u)) = r / 2 := by
        rw [hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hmem, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, hu, mul_one]
      have hw_lt : ‖w‖ < r / 2 := by simpa only [dist_zero_right] using Metric.mem_ball.mp hw
      exact ((ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).mpr hw_lt).trans_le
        (le_cutTime_of_dist_eq (half_pos hr).le hmin)
  · rcases hw₀ with h0 | hlt
    · exact absurd h0 hw₀0
    · set u₀ : TangentSpace I p := ‖w₀‖⁻¹ • w₀
      have hu₀ : ‖u₀‖ = 1 := norm_smul_inv_norm_eq_one hw₀0
      obtain ⟨t₁, hw₀t₁, hmin₁⟩ := exists_gt_dist_eq_of_lt_cutTime (norm_nonneg w₀) hlt
      obtain ⟨s, hws, hst₁⟩ := exists_between hw₀t₁
      have hs_pos : 0 < s := (norm_pos_iff.mpr hw₀0).trans hws
      have hs_cut : ENNReal.ofReal s < cutTime I M p u₀ :=
        ((ENNReal.ofReal_lt_ofReal_iff (hs_pos.trans hst₁)).mpr hst₁).trans_le
          (le_cutTime_of_dist_eq (hs_pos.le.trans hst₁.le) hmin₁)
      by_contra hnot
      push Not at hnot
      have hex : ∀ k : ℕ, ∃ w : TangentSpace I p,
          w ∈ Metric.ball w₀ (min (‖w₀‖ / 2) ((s - ‖w₀‖) / 2) / ((k : ℝ) + 1)) ∧
          w ∉ cutDomain I M p := fun k ↦ by
        have hpos : 0 < min (‖w₀‖ / 2) ((s - ‖w₀‖) / 2) / ((k : ℝ) + 1) :=
          div_pos (lt_min (half_pos (norm_pos_iff.mpr hw₀0)) (half_pos (sub_pos.mpr hws)))
            (by positivity)
        have hsub := hnot _ hpos
        rw [Set.not_subset] at hsub
        exact hsub
      choose w hw_ball hw_not using hex
      have hw_tend : Tendsto w atTop (𝓝 w₀) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let c : ℝ := min (‖w₀‖ / 2) ((s - ‖w₀‖) / 2)
        have hc : 0 < c := lt_min (half_pos (norm_pos_iff.mpr hw₀0)) (half_pos (sub_pos.mpr hws))
        obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
        refine ⟨N, fun k hk ↦ ?_⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk_nat : N ≤ k + 1 := hk.trans (Nat.le_add_right k 1)
        have hk_gt : c / ε < (k : ℝ) + 1 := hN.trans_le (by exact_mod_cast hk_nat)
        refine (Metric.mem_ball.mp (hw_ball k)).trans ?_
        rw [div_lt_iff₀ hk_pos]
        calc c = ε * (c / ε) := by field_simp [hε.ne']
          _ < ε * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hk_gt hε
      have hw_ne : ∀ k : ℕ, w k ≠ 0 := fun k hk0 ↦ by
        have hd := Metric.mem_ball.mp (hw_ball k)
        rw [hk0, dist_zero_left] at hd
        have h1 : min (‖w₀‖ / 2) ((s - ‖w₀‖) / 2) / ((k : ℝ) + 1) ≤ ‖w₀‖ / 2 :=
          (div_le_self (le_min (half_pos (norm_pos_iff.mpr hw₀0)).le
            (half_pos (sub_pos.mpr hws)).le) (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
            (min_le_left _ _)
        linarith [norm_pos_iff.mpr hw₀0]
      have hw_lt_s : ∀ k : ℕ, ‖w k‖ < s := fun k ↦ by
        have hd := Metric.mem_ball.mp (hw_ball k)
        rw [dist_eq_norm] at hd
        have h1 : min (‖w₀‖ / 2) ((s - ‖w₀‖) / 2) / ((k : ℝ) + 1) ≤ (s - ‖w₀‖) / 2 :=
          (div_le_self (le_min (half_pos (norm_pos_iff.mpr hw₀0)).le
            (half_pos (sub_pos.mpr hws)).le) (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
            (min_le_right _ _)
        linarith [norm_le_insert' (w k) w₀]
      let u : ℕ → TangentSpace I p := fun k ↦ ‖w k‖⁻¹ • w k
      have hu_norm : ∀ k : ℕ, ‖u k‖ = 1 := fun k ↦ norm_smul_inv_norm_eq_one (hw_ne k)
      have hu_tend : Tendsto u atTop (𝓝 u₀) :=
        ((hw_tend.norm.inv₀ (norm_ne_zero_iff.mpr hw₀0)).smul hw_tend)
      have hdist_lt : ∀ k : ℕ, dist p (riemannianExp I M p (s • u k)) < s := by
        intro k
        have hle : dist p (riemannianExp I M p (s • u k)) ≤ s := by
          simpa [norm_smul, Real.norm_of_nonneg hs_pos.le, hu_norm k] using
            dist_riemannianExp_le p (s • u k)
        refine hle.lt_of_ne fun heq ↦ hw_not k (Or.inr ?_)
        exact ((ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (hw_lt_s k)).trans_le
          (le_cutTime_of_dist_eq hs_pos.le heq)
      have hz_ex : ∀ k : ℕ, ∃ z : TangentSpace I p,
          riemannianExp I M p z = riemannianExp I M p (s • u k) ∧ ‖z‖ < s := fun k ↦ by
        obtain ⟨z, hz_eq, hz_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist
          (expDomain_eq_univ_of_completeSpace (I := I) p) (riemannianExp I M p (s • u k))
        exact ⟨z, hz_eq, hz_norm ▸ hdist_lt k⟩
      choose z hz_eq hz_lt using hz_ex
      obtain ⟨z_inf, hz_inf_mem, φ, hφ_mono, hz_sub⟩ :=
        (isCompact_closedBall (0 : TangentSpace I p) s).isSeqCompact
          (fun k ↦ mem_closedBall_zero_iff.mpr (hz_lt k).le)
      have hexp_inf : riemannianExp I M p z_inf = riemannianExp I M p (s • u₀) := by
        have ht1 : Tendsto (fun j ↦ riemannianExp I M p (z (φ j))) atTop
            (𝓝 (riemannianExp I M p z_inf)) :=
          (continuous_riemannianExp_of_complete p).continuousAt.tendsto.comp hz_sub
        have ht2 : Tendsto (fun j ↦ riemannianExp I M p (s • u (φ j))) atTop
            (𝓝 (riemannianExp I M p (s • u₀))) :=
          (continuous_riemannianExp_of_complete p).continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := s)).smul (hu_tend.comp hφ_mono.tendsto_atTop))
        have hfun_eq : (fun j ↦ riemannianExp I M p (z (φ j))) =
            fun j ↦ riemannianExp I M p (s • u (φ j)) := funext fun j ↦ hz_eq (φ j)
        rw [hfun_eq] at ht1
        exact tendsto_nhds_unique ht1 ht2
      have hmin_s : dist p (riemannianExp I M p (s • u₀)) = s :=
        dist_riemannianExp_eq_of_le_cutTime hu₀ hs_pos.le hs_cut.le
      have hz_inf_norm : ‖z_inf‖ = s := by
        refine le_antisymm (mem_closedBall_zero_iff.mp hz_inf_mem) ?_
        have hle := dist_riemannianExp_le p z_inf
        rwa [hexp_inf, hmin_s] at hle
      by_cases hcase : z_inf = s • u₀
      · have hinj_mf : Function.Injective
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • u₀)) :=
          injective_mfderiv_riemannianExp_of_lt_firstConjugateTime hs_pos
            (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _)
            (hs_cut.trans_le (cutTime_le_firstConjugateTime p hu₀))
        obtain ⟨V, hV_nhds, hV_inj⟩ :=
          (isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv
            (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _)
            hinj_mf).exists_mem_nhds_injOn
        have hsu_tend : Tendsto (fun j ↦ s • u (φ j)) atTop (𝓝 (s • u₀)) :=
          (tendsto_const_nhds (x := s)).smul (hu_tend.comp hφ_mono.tendsto_atTop)
        rw [hcase] at hz_sub
        obtain ⟨j, hj1, hj2⟩ :=
          ((hz_sub.eventually hV_nhds).and (hsu_tend.eventually hV_nhds)).exists
        have hzeq := hV_inj hj1 hj2 (hz_eq (φ j))
        have hnorm_eq := congrArg norm hzeq
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hu_norm (φ j), mul_one] at hnorm_eq
        exact (hz_lt (φ j)).ne hnorm_eq
      · have hgeo_univ : ∀ (x : M) (v : TangentSpace I x), geodesicInterval I M x v = univ :=
          fun x v ↦ by
            rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace,
              preimage_univ]
        let q_s : M := riemannianExp I M p (s • u₀)
        have hγ₁ : maximalGeodesic I M p u₀ s = q_s := by rw [← riemannianExp_smul]
        let v_inf : TangentSpace I p := s⁻¹ • z_inf
        have hv_inf_norm : ‖v_inf‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hz_inf_norm,
            inv_mul_cancel₀ hs_pos.ne']
        have hγ₂ : maximalGeodesic I M p v_inf s = q_s := by
          rw [← riemannianExp_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, hexp_inf]
        let u₁q : TangentSpace I q_s :=
          hγ₁ ▸ curveVelocityWithin I (maximalGeodesic I M p u₀) (geodesicInterval I M p u₀) s
        let u₂q : TangentSpace I q_s :=
          hγ₂ ▸ curveVelocityWithin I (maximalGeodesic I M p v_inf)
            (geodesicInterval I M p v_inf) s
        have hnu1 : ‖u₁q‖ = 1 := (norm_cast_tangent hγ₁ _).trans <| by
          simpa [hu₀] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := u₀)
            (hgeo_univ p u₀ ▸ mem_univ s)
        have hnu2 : ‖u₂q‖ = 1 := (norm_cast_tangent hγ₂ _).trans <| by
          simpa [hv_inf_norm] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p)
            (v := v_inf) (hgeo_univ p v_inf ▸ mem_univ s)
        have hnot_ray : ¬ SameRay ℝ ((-s) • u₂q) (-((t₁ - s) • u₁q)) := by
          intro hsame
          rw [show (-s) • u₂q = s • (-u₂q) by rw [smul_neg, neg_smul],
            show -((t₁ - s) • u₁q) = (t₁ - s) • (-u₁q) by rw [smul_neg]] at hsame
          have hu_eq : u₁q = u₂q := by
            rcases hsame with h0 | h0 | ⟨c₁, c₂, hc₁, hc₂, hce⟩
            · have hu2z : u₂q = 0 := neg_eq_zero.mp ((smul_eq_zero_iff_right hs_pos.ne').mp h0)
              rw [hu2z, norm_zero] at hnu2; exact absurd hnu2 zero_ne_one
            · have hu1z : u₁q = 0 :=
                neg_eq_zero.mp ((smul_eq_zero_iff_right (sub_pos.mpr hst₁).ne').mp h0)
              rw [hu1z, norm_zero] at hnu1; exact absurd hnu1 zero_ne_one
            · rw [smul_smul, smul_smul] at hce
              have hst_pos : 0 < t₁ - s := sub_pos.mpr hst₁
              have hc : c₁ * s = c₂ * (t₁ - s) := by
                simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hc₁, abs_of_pos hs_pos,
                  abs_of_pos hc₂, abs_of_pos hst_pos, hnu1, hnu2] using congrArg norm hce
              rw [← hc] at hce
              have hneg := congrArg ((c₁ * s)⁻¹ • ·) hce
              simp only [smul_smul, inv_mul_cancel₀ (mul_pos hc₁ hs_pos).ne', one_smul] at hneg
              exact (neg_inj.mp hneg).symm
          have hfun : (fun τ : ℝ ↦ riemannianExp I M p (τ • u₀)) =
              fun τ : ℝ ↦ riemannianExp I M p (τ • v_inf) := funext fun τ ↦ by
            have hf1 := maximalGeodesic_add (I := I) (p := p) (v := u₀) (t := s) (s := τ - s)
              (hgeo_univ p u₀ ▸ mem_univ _) (hgeo_univ p u₀ ▸ mem_univ _)
            have hf2 := maximalGeodesic_add (I := I) (p := p) (v := v_inf) (t := s) (s := τ - s)
              (hgeo_univ p v_inf ▸ mem_univ _) (hgeo_univ p v_inf ▸ mem_univ _)
            rw [add_sub_cancel, maximalGeodesic_cast_eq hγ₁] at hf1
            rw [add_sub_cancel, maximalGeodesic_cast_eq hγ₂] at hf2
            rw [riemannianExp_smul, riemannianExp_smul, hf1, hf2]
            change maximalGeodesic I M q_s u₁q (τ - s) = maximalGeodesic I M q_s u₂q (τ - s)
            rw [hu_eq]
          have hvel_eq : u₀ = v_inf := by
            rw [← curveVelocity_riemannianExp_smul_zero (I := I) p u₀,
              ← curveVelocity_riemannianExp_smul_zero (I := I) p v_inf, hfun]
          apply hcase
          rw [hvel_eq, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
        have hlt_tri := dist_riemannianExp_lt_norm_add_norm
          (expDomain_eq_univ_of_completeSpace (I := I) q_s ▸ mem_univ ((-s) • u₂q))
          (expDomain_eq_univ_of_completeSpace (I := I) q_s ▸ mem_univ ((t₁ - s) • u₁q)) hnot_ray
        have hf2 := maximalGeodesic_add (I := I) (p := p) (v := v_inf) (t := s) (s := -s)
          (hgeo_univ p v_inf ▸ mem_univ _) (hgeo_univ p v_inf ▸ mem_univ _)
        have hf1 := maximalGeodesic_add (I := I) (p := p) (v := u₀) (t := s) (s := t₁ - s)
          (hgeo_univ p u₀ ▸ mem_univ _) (hgeo_univ p u₀ ▸ mem_univ _)
        rw [add_neg_cancel, maximalGeodesic_zero, maximalGeodesic_cast_eq hγ₂] at hf2
        rw [add_sub_cancel, ← riemannianExp_smul, maximalGeodesic_cast_eq hγ₁] at hf1
        rw [riemannianExp_smul, ← hf2, riemannianExp_smul, ← hf1, hmin₁, norm_smul, norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos,
          Real.norm_of_nonneg (sub_pos.mpr hst₁).le, hnu1, hnu2, mul_one, mul_one] at hlt_tri
        linarith

/-- **Normal-domain structure of the cut domain.** On a complete boundaryless smooth Riemannian
manifold, `cutDomain I M p` is a normal domain at `p`. -/
theorem isNormalDomain_cutDomain (p : M) : IsNormalDomain I M p (cutDomain I M p) where
  isOpen := isOpen_cutDomain p
  zero_mem := zero_mem_cutDomain p
  starConvex := by
    rw [starConvex_zero_iff]
    intro w hw t ht0 ht1
    rcases ht0.eq_or_lt with rfl | ht_pos
    · simpa only [zero_smul] using zero_mem_cutDomain p
    · rcases eq_or_ne w 0 with rfl | hw0
      · simpa only [smul_zero] using zero_mem_cutDomain p
      · rcases hw with h0 | hlt
        · exact absurd h0 hw0
        · right
          have hnorm_tw : ‖t • w‖ = t * ‖w‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          have hdir : ‖t • w‖⁻¹ • (t • w) = ‖w‖⁻¹ • w := by
            rw [hnorm_tw, mul_inv, smul_smul]
            congr 1
            field_simp [ht_pos.ne', norm_ne_zero_iff.mpr hw0]
          rw [hdir]
          refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hlt
          rw [hnorm_tw]
          nlinarith [norm_nonneg w]
  subset_expDomain := fun w _ ↦ expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ w
  injOn := injOn_riemannianExp_cutDomain p
  isLocalDiffeomorphOn := by
    rintro ⟨w, hw⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · exact isLocalDiffeomorphAt_riemannianExp_zero (I := I) p
    · rcases hw with h0 | hlt
      · exact absurd h0 hw0
      · set u : TangentSpace I p := ‖w‖⁻¹ • w
        have hu : ‖u‖ = 1 := norm_smul_inv_norm_eq_one hw0
        have hwu : ‖w‖ • u = w := norm_smul_smul_inv_norm_eq_one hw0
        have hinj := injective_mfderiv_riemannianExp_of_lt_firstConjugateTime
          (norm_pos_iff.mpr hw0) (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ _)
          (hlt.trans_le (cutTime_le_firstConjugateTime p hu))
        rw [hwu] at hinj
        exact isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv
          (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ w) hinj

/-- **Closedness of the cut locus.** On a complete boundaryless smooth Riemannian manifold,
`cutLocus I M p` is closed. -/
theorem isClosed_cutLocus (p : M) : IsClosed (cutLocus I M p) :=
  (isNormalDomain_cutDomain p).isOpen_image.isClosed_compl

/-- **Smoothness of `dist p` away from `p` and `cutLocus I M p`.** -/
theorem contMDiffAt_dist_of_notMem_cutLocus {p q : M} (hne : q ≠ p) (hq : q ∉ cutLocus I M p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (dist p) q :=
  contMDiffAt_dist_of_isNormalDomain (isNormalDomain_cutDomain p)
    (fun _ hw ↦ dist_riemannianExp_eq_norm_of_mem_cutDomain hw) (not_not.mp hq) hne

/-- **Eikonal equation outside the cut locus.** Away from `p` and `cutLocus I M p`, the Riemannian
gradient of `dist p` has unit norm. -/
theorem norm_mgradient_dist_of_notMem_cutLocus {p q : M} (hne : q ≠ p) (hq : q ∉ cutLocus I M p) :
    ‖mgradient I (dist p) q‖ = 1 :=
  norm_mgradient_dist_of_isNormalDomain (isNormalDomain_cutDomain p)
    (fun _ hw ↦ dist_riemannianExp_eq_norm_of_mem_cutDomain hw) (not_not.mp hq) hne

/-- **Radial Hessian annihilation outside the cut locus.** Away from `p` and `cutLocus I M p`,
`hessian I (dist p) q (mgradient I (dist p) q) X = 0` for all `X : TangentSpace I q`. -/
theorem hessian_dist_mgradient_of_notMem_cutLocus {p q : M} (hne : q ≠ p)
    (hq : q ∉ cutLocus I M p) (X : TangentSpace I q) :
    hessian I (dist p) q (mgradient I (dist p) q) X = 0 :=
  hessian_dist_mgradient_of_isNormalDomain (isNormalDomain_cutDomain p)
    (fun _ hw ↦ dist_riemannianExp_eq_norm_of_mem_cutDomain hw) (not_not.mp hq) hne X

end CompleteCutDomain

end CutDomainStructure

end Manifold

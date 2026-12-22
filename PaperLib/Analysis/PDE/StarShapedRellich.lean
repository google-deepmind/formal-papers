module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Analysis.Sobolev.W1p.Extension

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Star-Shaped Domain Compression, Gaussian Rellich Inequality, and $C^2$ Boundary Covers

This module develops star-shaped domain compression on $W^{1,2}_0(\Omega)$, the variational
Gaussian Rellich inequality for weak Dirichlet Poisson solutions without $H^2$ regularity, and
finite star-shaped ball covers of $\partial\Omega$ for bounded $C^{2,0}$ domains.

## Main declarations

* `MeasureTheory.starConvexCompressL`: radial compression operator on `TauCeti.W1p0 volume Ω 2`
  relative to a star center $x_0$, with whole-space zero-extension identities
  `MeasureTheory.value_extendByZeroL_starConvexCompressL_ae` and
  `MeasureTheory.gradient_extendByZeroL_starConvexCompressL_ae`.
* `MeasureTheory.gaussian_rellich_le_of_starConvex` and
  `MeasureTheory.gaussian_rellich_le_of_convex`: variational Gaussian Rellich inequality for weak
  Dirichlet Poisson solutions on bounded star-shaped and convex domains.
* `MeasureTheory.exists_starConvex_ball_cover_frontier`: finite cover of $\partial\Omega$ by open
  balls centered in $\Omega$ whose dilated intersections with $\Omega$ are star-convex when
  $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) is a bounded $C^{2,0}$ domain.
* `MeasureTheory.exists_starConvex_ball_cover_unitBall3` and
  `MeasureTheory.not_starConvex_annulus3`: concrete three-dimensional unit-ball witness and
  annulus non-star-convexity sharpness witness.

## References

* Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials*,
  arXiv:1707.07744 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace MeasureTheory

section StarConvexCompress

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def compressFun (x₀ : E) (s : ℝ) (y : E) : E := x₀ + s • (y - x₀)

private def compressInvFun (x₀ : E) (s : ℝ) (x : E) : E := x₀ + s⁻¹ • (x - x₀)

private def compressHomeomorph (x₀ : E) {s : ℝ} (hs : s ≠ 0) : E ≃ₜ E where
  toFun := compressFun x₀ s
  invFun := compressInvFun x₀ s
  left_inv y := by simp [compressFun, compressInvFun, smul_smul, inv_mul_cancel₀ hs]
  right_inv x := by simp [compressFun, compressInvFun, smul_smul, mul_inv_cancel₀ hs]
  continuous_toFun := by change Continuous fun y ↦ x₀ + s • (y - x₀); fun_prop
  continuous_invFun := by change Continuous fun x ↦ x₀ + s⁻¹ • (x - x₀); fun_prop

private def compressOpens (Ω : Opens E) (x₀ : E) {s : ℝ} (hs : s ≠ 0) : Opens E :=
  ⟨compressHomeomorph x₀ hs '' (Ω : Set E), (compressHomeomorph x₀ hs).isOpenMap _ Ω.isOpen⟩

private lemma compressOpens_le {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    compressOpens Ω x₀ hs.1.ne' ≤ Ω := by
  rintro _ ⟨y, hy, rfl⟩; exact hstar.add_smul_sub_mem hy hs.1.le hs.2.le

private lemma differentiableOn_compressInvFun (x₀ : E) (s : ℝ) (U : Set E) :
    DifferentiableOn ℝ (compressInvFun x₀ s) U := by
  change DifferentiableOn ℝ (fun x ↦ x₀ + s⁻¹ • (x - x₀)) U; fun_prop

private lemma fderiv_compressInvFun (x₀ : E) (s : ℝ) (x : E) :
    fderiv ℝ (compressInvFun x₀ s) x = s⁻¹ • ContinuousLinearMap.id ℝ E :=
  (by change HasFDerivAt (fun x ↦ x₀ + s⁻¹ • (x - x₀)) _ x
      exact (((hasFDerivAt_id x).sub_const x₀).const_smul s⁻¹).const_add x₀ :
    HasFDerivAt (compressInvFun x₀ s) (s⁻¹ • ContinuousLinearMap.id ℝ E) x).fderiv

private lemma norm_fderiv_compressInvFun_le (x₀ : E) {s : ℝ} (hs : 0 < s) (x : E) :
    ‖fderiv ℝ (compressInvFun x₀ s) x‖ ≤ s⁻¹ := by
  rw [fderiv_compressInvFun x₀ s x]
  refine (norm_smul_le s⁻¹ _).trans ?_; rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hs.le) ContinuousLinearMap.norm_id_le

private lemma injOn_compressInvFun (x₀ : E) {s : ℝ} (hs : s ≠ 0) (U : Set E) :
    InjOn (compressInvFun x₀ s) U := fun _ _ _ _ hab ↦ by
  simpa [compressFun, compressInvFun, smul_smul, hs] using congrArg (compressFun x₀ s) hab

private lemma mapsTo_compressInvFun (Ω : Opens E) (x₀ : E) {s : ℝ} (hs : s ≠ 0) :
    MapsTo (compressInvFun x₀ s) (compressOpens Ω x₀ hs) Ω := by
  rintro _ ⟨y, hy, rfl⟩
  simpa [compressHomeomorph, compressInvFun, compressFun, smul_smul, hs] using hy

private lemma continuousOn_compressFun (x₀ : E) (s : ℝ) (U : Set E) :
    ContinuousOn (compressFun x₀ s) U := by
  change ContinuousOn (fun y ↦ x₀ + s • (y - x₀)) U; fun_prop

private lemma mapsTo_compressFun (Ω : Opens E) (x₀ : E) {s : ℝ} (hs : s ≠ 0) :
    MapsTo (compressFun x₀ s) Ω (compressOpens Ω x₀ hs) := fun y hy ↦ ⟨y, hy, rfl⟩

private lemma leftInvOn_compressFun (x₀ : E) {s : ℝ} (hs : s ≠ 0) (U : Set E) :
    LeftInvOn (compressFun x₀ s) (compressInvFun x₀ s) U := fun _ _ ↦ by
  simp [compressFun, compressInvFun, smul_smul, hs]

private lemma det_fderiv_compressInvFun (x₀ : E) {s : ℝ} (hs : 0 < s) (x : E) :
    s⁻¹ ^ Module.finrank ℝ E ≤ |(fderiv ℝ (compressInvFun x₀ s) x).det| := by
  rw [fderiv_compressInvFun x₀ s x]
  change s⁻¹ ^ Module.finrank ℝ E ≤ |LinearMap.det (s⁻¹ • (LinearMap.id : E →ₗ[ℝ] E))|
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma quasiMeasurePreserving_compressInvFun (x₀ : E) {s : ℝ} (hs : s ≠ 0) :
    QuasiMeasurePreserving (compressInvFun x₀ s) (volume : Measure E) (volume : Measure E) := by
  rw [show compressInvFun x₀ s = (fun z ↦ x₀ + z) ∘ (fun y ↦ s⁻¹ • y) ∘ (fun x ↦ x + (-x₀)) from
    funext fun x ↦ by simp [compressInvFun, sub_eq_add_neg]]
  exact (measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp
    ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hs)).comp
      (measurePreserving_add_right volume (-x₀)).quasiMeasurePreserving)

private def compressW1pL {Ω : Opens E} (x₀ : E) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume (compressOpens Ω x₀ hs.1.ne') 2 :=
  TauCeti.W1p.compL (p := (2 : ℝ≥0∞)) (compressInvFun x₀ s) ENNReal.ofNat_ne_top
    (differentiableOn_compressInvFun x₀ s _) (injOn_compressInvFun x₀ hs.1.ne' _)
    (mapsTo_compressInvFun Ω x₀ hs.1.ne') (fun x _ ↦ norm_fderiv_compressInvFun_le x₀ hs.1 x)
    (pow_pos (inv_pos.mpr hs.1) _) (fun x _ ↦ det_fderiv_compressInvFun x₀ hs.1 x)

private def compressSubL {Ω : Opens E} {x₀ : E} {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume (compressOpens Ω x₀ hs.1.ne') 2 :=
  ContinuousLinearMap.codRestrict
    ((compressW1pL x₀ hs).comp (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL)
    (TauCeti.w1p0Submodule volume (compressOpens Ω x₀ hs.1.ne') 2).toSubmodule
    fun u ↦ TauCeti.W1p.compL_mem_w1p0Submodule_of_leftInvOn (p := (2 : ℝ≥0∞))
      (compressInvFun x₀ s) ENNReal.ofNat_ne_top (differentiableOn_compressInvFun x₀ s _)
      (injOn_compressInvFun x₀ hs.1.ne' _) (mapsTo_compressInvFun Ω x₀ hs.1.ne')
      (fun x _ ↦ norm_fderiv_compressInvFun_le x₀ hs.1 x) (pow_pos (inv_pos.mpr hs.1) _)
      (fun x _ ↦ det_fderiv_compressInvFun x₀ hs.1 x) (continuousOn_compressFun x₀ s Ω)
      (mapsTo_compressFun Ω x₀ hs.1.ne') (leftInvOn_compressFun x₀ hs.1.ne' _) u.property

private lemma coe_compressSubL {Ω : Opens E} {x₀ : E} {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (w : TauCeti.W1p0 volume Ω 2) :
    (compressSubL (Ω := Ω) (x₀ := x₀) hs w :
      TauCeti.W1p volume (compressOpens Ω x₀ hs.1.ne') 2) = compressW1pL x₀ hs w := rfl

/-- Radial compression operator on $W^{1,2}_0(\Omega)$ relative to a star center $x_0$
and compression factor $s \in (0, 1)$, extending $u \mapsto u(x_0 + s^{-1}(x - x_0))$ from
compactly supported test functions on $\Omega$ by continuity. -/
def starConvexCompressL {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  (TauCeti.W1p0.extendByZeroL (compressOpens_le hstar hs)).comp (compressSubL hs)

private lemma value_compressSubL_ae {Ω : Opens E} {x₀ : E} {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (w : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p.value (compressSubL (Ω := Ω) (x₀ := x₀) hs w :
      TauCeti.W1p volume (compressOpens Ω x₀ hs.1.ne') 2) =ᵐ[
        volume.restrict (compressOpens Ω x₀ hs.1.ne' : Set E)]
      fun x ↦ TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) (compressInvFun x₀ s x) :=
  coe_compressSubL hs w ▸ TauCeti.W1p.value_compL_ae (p := (2 : ℝ≥0∞)) (compressInvFun x₀ s)
    ENNReal.ofNat_ne_top (differentiableOn_compressInvFun x₀ s _)
    (injOn_compressInvFun x₀ hs.1.ne' _) (mapsTo_compressInvFun Ω x₀ hs.1.ne')
    (fun x _ ↦ norm_fderiv_compressInvFun_le x₀ hs.1 x) (pow_pos (inv_pos.mpr hs.1) _)
    (fun x _ ↦ det_fderiv_compressInvFun x₀ hs.1 x) (w : TauCeti.W1p volume Ω 2)

private lemma gradient_compressSubL_ae {Ω : Opens E} {x₀ : E} {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (w : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p.gradient (compressSubL (Ω := Ω) (x₀ := x₀) hs w :
      TauCeti.W1p volume (compressOpens Ω x₀ hs.1.ne') 2) =ᵐ[
        volume.restrict (compressOpens Ω x₀ hs.1.ne' : Set E)]
      fun x ↦ (fderiv ℝ (compressInvFun x₀ s) x).adjoint
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) (compressInvFun x₀ s x)) :=
  coe_compressSubL hs w ▸ TauCeti.W1p.gradient_compL_ae (p := (2 : ℝ≥0∞)) (compressInvFun x₀ s)
    ENNReal.ofNat_ne_top (differentiableOn_compressInvFun x₀ s _)
    (injOn_compressInvFun x₀ hs.1.ne' _) (mapsTo_compressInvFun Ω x₀ hs.1.ne')
    (fun x _ ↦ norm_fderiv_compressInvFun_le x₀ hs.1 x) (pow_pos (inv_pos.mpr hs.1) _)
    (fun x _ ↦ det_fderiv_compressInvFun x₀ hs.1 x) (w : TauCeti.W1p volume Ω 2)

private lemma value_extendByZeroL_top_ae_indicator {Ω : Opens E} (w : TauCeti.W1p0 volume Ω 2) :
    (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL le_top w : TauCeti.W1p volume ⊤ 2) : E → ℝ)
      =ᵐ[volume]
      (Ω : Set E).indicator (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) : E → ℝ) := by
  rw [TauCeti.W1p0.value_extendByZeroL]
  exact (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) _).filter_mono
    (by rw [Opens.coe_top, Measure.restrict_univ])

private lemma gradient_extendByZeroL_top_ae_indicator {Ω : Opens E}
    (w : TauCeti.W1p0 volume Ω 2) :
    (TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL le_top w : TauCeti.W1p volume ⊤ 2) : E → E)
      =ᵐ[volume] (Ω : Set E).indicator
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) : E → E) := by
  rw [TauCeti.W1p0.gradient_extendByZeroL]
  exact (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) _).filter_mono
    (by rw [Opens.coe_top, Measure.restrict_univ])

/-- The whole-space zero-extension of `starConvexCompressL hstar hs w` has value
$x \mapsto \widetilde{w}(x_0 + s^{-1}(x - x_0))$ almost everywhere on $E$, where $\widetilde{w}$
denotes the zero-extension of $w$. -/
theorem value_extendByZeroL_starConvexCompressL_ae {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (w : TauCeti.W1p0 volume Ω 2) :
    (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL le_top
        (starConvexCompressL hstar hs w) : TauCeti.W1p volume ⊤ 2) : E → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL le_top w : TauCeti.W1p volume ⊤ 2)
        (x₀ + s⁻¹ • (x - x₀)) := by
  rw [starConvexCompressL, ContinuousLinearMap.comp_apply,
    TauCeti.W1p0.extendByZeroL_extendByZeroL]
  have hL := value_extendByZeroL_top_ae_indicator (compressSubL (Ω := Ω) (x₀ := x₀) hs w)
  have hR := (quasiMeasurePreserving_compressInvFun x₀ hs.1.ne').ae
    (value_extendByZeroL_top_ae_indicator w)
  have hV := (ae_restrict_iff' (compressOpens Ω x₀ hs.1.ne').isOpen.measurableSet).mp
    (value_compressSubL_ae (Ω := Ω) (x₀ := x₀) hs w)
  filter_upwards [hL, hR, hV] with x hxL hxR hxV
  rw [hxL]; change _ = TauCeti.W1p.value
    (TauCeti.W1p0.extendByZeroL le_top w : TauCeti.W1p volume ⊤ 2) (compressInvFun x₀ s x)
  rw [hxR]
  by_cases hx : x ∈ (compressOpens Ω x₀ hs.1.ne' : Set E)
  · rw [indicator_of_mem hx, indicator_of_mem (mapsTo_compressInvFun Ω x₀ hs.1.ne' hx), hxV hx]
  · have hΦx : compressInvFun x₀ s x ∉ (Ω : Set E) := fun hm ↦
      hx ⟨compressInvFun x₀ s x, hm, (compressHomeomorph x₀ hs.1.ne').right_inv x⟩
    rw [indicator_of_notMem hx, indicator_of_notMem hΦx]

/-- The whole-space zero-extension of `starConvexCompressL hstar hs w` has weak gradient
$x \mapsto s^{-1} \nabla \widetilde{w}(x_0 + s^{-1}(x - x_0))$ almost everywhere on $E$. -/
theorem gradient_extendByZeroL_starConvexCompressL_ae {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (w : TauCeti.W1p0 volume Ω 2) :
    (TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL le_top
        (starConvexCompressL hstar hs w) : TauCeti.W1p volume ⊤ 2) : E → E) =ᵐ[volume]
      fun x ↦ s⁻¹ • TauCeti.W1p.gradient
        (TauCeti.W1p0.extendByZeroL le_top w : TauCeti.W1p volume ⊤ 2)
        (x₀ + s⁻¹ • (x - x₀)) := by
  rw [starConvexCompressL, ContinuousLinearMap.comp_apply,
    TauCeti.W1p0.extendByZeroL_extendByZeroL]
  have hL := gradient_extendByZeroL_top_ae_indicator (compressSubL (Ω := Ω) (x₀ := x₀) hs w)
  have hR := (quasiMeasurePreserving_compressInvFun x₀ hs.1.ne').ae
    (gradient_extendByZeroL_top_ae_indicator w)
  have hV := (ae_restrict_iff' (compressOpens Ω x₀ hs.1.ne').isOpen.measurableSet).mp
    (gradient_compressSubL_ae (Ω := Ω) (x₀ := x₀) hs w)
  filter_upwards [hL, hR, hV] with x hxL hxR hxV
  rw [hxL]; change _ = s⁻¹ • TauCeti.W1p.gradient
    (TauCeti.W1p0.extendByZeroL le_top w : TauCeti.W1p volume ⊤ 2) (compressInvFun x₀ s x)
  rw [hxR]
  by_cases hx : x ∈ (compressOpens Ω x₀ hs.1.ne' : Set E)
  · have hadj : (fderiv ℝ (compressInvFun x₀ s) x).adjoint
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) (compressInvFun x₀ s x)) =
        s⁻¹ • TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) (compressInvFun x₀ s x) := by
      rw [fderiv_compressInvFun x₀ s x]; refine ext_inner_right ℝ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_smul_right]
    rw [indicator_of_mem hx, indicator_of_mem (mapsTo_compressInvFun Ω x₀ hs.1.ne' hx), hxV hx,
      hadj]
  · have hΦx : compressInvFun x₀ s x ∉ (Ω : Set E) := fun hm ↦
      hx ⟨compressInvFun x₀ s x, hm, (compressHomeomorph x₀ hs.1.ne').right_inv x⟩
    rw [indicator_of_notMem hx, indicator_of_notMem hΦx, smul_zero]

end StarConvexCompress

section FrontierStarCover

private lemma profile_ray_ineq {m : ℕ} {M : ℝ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcd : ContDiff ℝ 2 ψ) (h0 : ψ 0 = 0)
    (hbd : ∀ u : EuclideanSpace ℝ (Fin m), ‖iteratedFDeriv ℝ 2 ψ u‖ ≤ M)
    (y' : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ψ (s • y') ≤ s * ψ y' + (M / 2) * s * (1 - s) * ‖y'‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ ψ (t • y') + (M / 2) * ‖y'‖ ^ 2 * t ^ 2
  let f : ℝ → ℝ := fun t ↦ ψ (t • y')
  have hf1 : Differentiable ℝ f :=
    (hcd.comp ((contDiff_id.smul contDiff_const).of_le le_top)).differentiable (by decide)
  have hderiv_eq : deriv f = fun t ↦ fderiv ℝ ψ (t • y') y' := funext fun t ↦
    ((hcd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const y')).deriv
  have hfd : ContDiff ℝ 1 (fderiv ℝ ψ) := (contDiff_succ_iff_fderiv.mp hcd).2.2
  have hf' : Differentiable ℝ (deriv f) := by
    rw [hderiv_eq]; exact ((hfd.differentiable one_ne_zero).comp
      (differentiable_id.smul_const y')).clm_apply (differentiable_const y')
  have hg1 : Differentiable ℝ g := hf1.add ((differentiable_pow 2).const_mul ((M / 2) * ‖y'‖ ^ 2))
  have hg_deriv : deriv g = fun t ↦ deriv f t + M * ‖y'‖ ^ 2 * t := funext fun t ↦
    ((hf1 t).hasDerivAt.add (by
      convert ((hasDerivAt_pow 2 t).const_mul ((M / 2) * ‖y'‖ ^ 2)) using 1; ring)).deriv
  have hg2 : Differentiable ℝ (deriv g) := by
    rw [hg_deriv]; exact hf'.add (differentiable_id.const_mul _)
  have hconv : ConvexOn ℝ Set.univ g := by
    refine convexOn_of_deriv2_nonneg' convex_univ hg1.differentiableOn hg2.differentiableOn
      fun t _ ↦ ?_
    change 0 ≤ deriv (deriv g) t; rw [hg_deriv]
    have hq2 : HasDerivAt (fun u : ℝ ↦ M * ‖y'‖ ^ 2 * u) (M * ‖y'‖ ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (M * ‖y'‖ ^ 2)
    have hcomp := (hfd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const y')
    have hf2 : HasDerivAt (deriv f) (fderiv ℝ (fderiv ℝ ψ) (t • y') y' y') t := by
      rw [hderiv_eq]; exact (hcomp.clm_apply (hasDerivAt_const t y')).congr_deriv (by simp)
    have hadd := hf2.add hq2
    change HasDerivAt (fun t ↦ deriv f t + M * ‖y'‖ ^ 2 * t) _ t at hadd; rw [hadd.deriv]
    have hop := (iteratedFDeriv ℝ 2 ψ (t • y')).le_opNorm ![y', y']
    rw [iteratedFDeriv_two_apply] at hop
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hop
    rw [show ∏ i : Fin 2, ‖![y', y'] i‖ = ‖y'‖ ^ 2 by simp [Fin.prod_univ_two, sq]] at hop
    linarith [(abs_le.mp (Real.norm_eq_abs _ ▸
      hop.trans (mul_le_mul_of_nonneg_right (hbd (t • y')) (sq_nonneg _)))).1]
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  simp only [g, smul_eq_mul, mul_zero, zero_smul, h0, mul_one, one_smul, zero_add] at hineq
  linarith [show s * (ψ y' + M / 2 * ‖y'‖ ^ 2) - M / 2 * ‖y'‖ ^ 2 * s ^ 2 =
    s * ψ y' + M / 2 * s * (1 - s) * ‖y'‖ ^ 2 by ring]

/-- For any bounded $C^{2,0}$ domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), there exist a
finite set $\Lambda \subset \Omega$, a radius scale $r : \mathbb{R}^d \to (0, 1]$, and a dilation
margin $\delta \in (0, 1)$ such that the balls $B(x, r(x))$ ($x \in \Lambda$) cover
$\partial\Omega$ and each enlarged intersection $\Omega \cap B(x, (1 + 2\delta) r(x))$ is
star-convex with respect to $x$. -/
theorem exists_starConvex_ball_cover_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 Ω) :
    ∃ (Λ : Finset (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (r : EuclideanSpace ℝ (Fin d) → ℝ),
      δ ∈ Set.Ioo 0 1 ∧ (∀ x ∈ Λ, x ∈ Ω ∧ r x ∈ Set.Ioc 0 1 ∧
        StarConvex ℝ x (Ω ∩ Metric.ball x ((1 + 2 * δ) * r x))) ∧
      frontier Ω ⊆ ⋃ x ∈ Λ, Metric.ball x (r x) := by
  rcases TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ with ⟨_, hbdd, _, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨hd0, _, _, _, hr₀, hM, _, hcharts⟩
  let δ : ℝ := 1 / 4; let η : ℝ := min (1 / 2) (min (r₀ / 8) (1 / (5 * M)))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have h2η_le : 2 * η ≤ 1 := by linarith [min_le_left (1 / 2) (min (r₀ / 8) (1 / (5 * M)))]
  have h4η_lt : 4 * η < r₀ := by
    linarith [(min_le_right (1 / 2) _).trans (min_le_left (r₀ / 8) (1 / (5 * M)))]
  have hMη_lt : (9 / 2) * M * η < 1 := by
    have h1 : η ≤ 1 / (5 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (9 / 2) * M)
    linarith [show (9 / 2) * M * (1 / (5 * M)) = 9 / 10 by field_simp; norm_num]
  have hstep : ∀ z ∈ frontier Ω, ∃ x : EuclideanSpace ℝ (Fin d),
      x ∈ Ω ∧ z ∈ Metric.ball x (2 * η) ∧ StarConvex ℝ x (Ω ∩ Metric.ball x (3 * η)) := by
    intro z hz; obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
    let y_c : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 η
    let x_z : EuclideanSpace ℝ (Fin d) := C.fromCoord y_c
    have hyc_norm : ‖y_c‖ = η := by
      have hsq : ‖y_c‖ ^ 2 = η ^ 2 := by rw [norm_sq_euclideanSplitJoin hd0]; simp
      nlinarith [norm_nonneg y_c, hη_pos.le]
    have hto_in_cyl : ∀ v ∈ Metric.ball x_z (3 * η), C.toCoord v ∈ boundaryCylinder d r₀ M := by
      intro v hv
      have hdx : dist x_z z = η := by
        rw [dist_eq_norm, show x_z - z = C.rotation.symm y_c by
            simp [x_z, BoundaryGraphChart.fromCoord_apply, hcent],
          C.rotation.symm.norm_map, hyc_norm]
      exact C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le <| by
        calc dist v C.center ≤ dist v x_z + dist x_z z := by rw [hcent]; exact dist_triangle _ _ _
          _ < 3 * η + η := by linarith [Metric.mem_ball.mp hv]
          _ < r₀ := by linarith
    have hx_mem : x_z ∈ Ω := by
      have hm : C.toCoord x_z ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M := by
        rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
        exact ⟨hto_in_cyl x_z (Metric.mem_ball_self (by positivity)),
          by simpa [x_z, y_c, hd0, h0] using hη_pos⟩
      exact C.mem_image_toCoord.mp hm.1 |> fun h ↦ by simpa [x_z] using h
    have hz_ball : z ∈ Metric.ball x_z (2 * η) := by
      rw [Metric.mem_ball, dist_eq_norm, show z - x_z = -(C.rotation.symm y_c) by
        simp [x_z, BoundaryGraphChart.fromCoord_apply, hcent],
        norm_neg, C.rotation.symm.norm_map, hyc_norm]; linarith
    refine ⟨x_z, hx_mem, hz_ball, fun w ⟨hwΩ, hw_ball⟩ a b ha hb hab ↦ ?_⟩
    let u := a • x_z + b • w
    have hu_ball : u ∈ Metric.ball x_z (3 * η) :=
      (convex_ball x_z (3 * η)) (Metric.mem_ball_self (by positivity)) hw_ball ha hb hab
    refine ⟨?_, hu_ball⟩
    rcases eq_or_lt_of_le hb with rfl | hb_pos; · simpa [u, show a = 1 by linarith] using hx_mem
    rcases eq_or_lt_of_le (by linarith : b ≤ 1) with rfl | hb_lt
    · simpa [u, show a = 0 by linarith] using hwΩ
    have ha_eq : a = 1 - b := by linarith
    have hw_ineq : C.profile (tangentialCoord (C.toCoord w)) < verticalCoord (C.toCoord w) := by
      have hm : C.toCoord w ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M :=
        ⟨⟨w, hwΩ, rfl⟩, hto_in_cyl w hw_ball⟩
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1] at hm; exact hm.2
    have hto_u : C.toCoord u = (1 - b) • y_c + b • C.toCoord w := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply,
        show u - C.center = (1 - b) • (x_z - C.center) + b • (w - C.center) by
          simp only [u, ha_eq]; module, map_add, map_smul, map_smul]
      simp [x_z, BoundaryGraphChart.fromCoord_apply]
    let y' := tangentialCoord (C.toCoord w)
    have htan_u : tangentialCoord (C.toCoord u) = b • y' := by
      rw [hto_u, tangentialCoord_add]; ext i; simp [y_c, y']
    have hvert_u :
        verticalCoord (C.toCoord u) = (1 - b) * η + b * verticalCoord (C.toCoord w) := by
      rw [hto_u, verticalCoord_add]; simp [y_c, hd0, verticalCoord_apply_of_pos]
    have hy'_norm : ‖y'‖ < 3 * η := by
      rw [show y' = tangentialCoord (C.toCoord w - y_c) by ext i; simp [y', y_c]]
      refine (norm_tangentialCoord_le _).trans_lt ?_
      have hdiff : C.toCoord w - y_c = C.rotation (w - x_z) := by
        simp [BoundaryGraphChart.toCoord_apply, x_z, BoundaryGraphChart.fromCoord_apply, hcent,
          map_sub]; abel
      rw [hdiff, C.rotation.norm_map, ← dist_eq_norm]; exact Metric.mem_ball.mp hw_ball
    have hprof := profile_ray_ineq hcd h0 (fun u ↦ hbd 2 le_rfl u) y' hb_pos.le hb_lt.le
    have herr : (M / 2) * b * (1 - b) * ‖y'‖ ^ 2 < (1 - b) * η := by
      have hb1' : 0 < 1 - b := sub_pos.mpr hb_lt
      have hy2 := sq_lt_sq' (by linarith [norm_nonneg y', hη_pos]) hy'_norm
      have hmul1 : (M / 2) * b * (1 - b) * ‖y'‖ ^ 2 ≤ (M / 2) * 1 * (1 - b) * ‖y'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb_lt.le (by positivity)) (by positivity)) (sq_nonneg _)
      have hmul2 := mul_lt_mul_of_pos_left hy2 (by positivity : 0 < (M / 2) * 1 * (1 - b))
      have hmul3 := mul_lt_mul_of_pos_left hMη_lt (mul_pos hb1' hη_pos)
      linarith [show (M / 2) * 1 * (1 - b) * (3 * η) ^ 2 = (1 - b) * ((9 / 2) * M * η) * η by
        ring]
    have hm : C.toCoord u ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]; refine ⟨hto_in_cyl u hu_ball, ?_⟩
      rw [htan_u, hvert_u]; nlinarith [mul_lt_mul_of_pos_left hw_ineq hb_pos]
    change u ∈ Ω; exact C.fromCoord_toCoord u ▸ C.mem_image_toCoord.mp hm.1
  have hcomp : IsCompact (frontier Ω) := Metric.isCompact_of_isClosed_isBounded
    isClosed_frontier (hbdd.closure.subset frontier_subset_closure)
  classical
  choose xOf hxOf_mem hxOf_ball hxOf_star using fun z : frontier Ω ↦ hstep z.val z.property
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun z : frontier Ω ↦ Metric.ball (xOf z) (2 * η))
    (fun _ ↦ isOpen_ball) fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hxOf_ball ⟨z, hz⟩⟩
  refine ⟨t.image xOf, δ, fun _ ↦ 2 * η, ⟨by norm_num, by norm_num⟩, ?_, fun z hz ↦ ?_⟩
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
    refine ⟨hxOf_mem z, ⟨by positivity, h2η_le⟩, ?_⟩
    rw [show (1 + 2 * δ) * (2 * η) = 3 * η by dsimp [δ]; ring]; exact hxOf_star z
  · have hz' := ht hz; simp only [Set.mem_iUnion, exists_prop] at hz' ⊢
    rcases hz' with ⟨w, hw, hzw⟩; exact ⟨xOf w, Finset.mem_image_of_mem xOf hw, hzw⟩

/-- Concrete non-vacuity witness: the three-dimensional open unit ball satisfies
`IsBoundedCkHolderDomain 2 0` and admits a finite star-convex frontier ball cover via
`exists_starConvex_ball_cover_frontier`. -/
theorem exists_starConvex_ball_cover_unitBall3 :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    TauCeti.PDE.IsBoundedCkHolderDomain 2 0 B ∧
      ∃ (Λ : Finset (EuclideanSpace ℝ (Fin 3))) (δ : ℝ) (r : EuclideanSpace ℝ (Fin 3) → ℝ),
        δ ∈ Set.Ioo 0 1 ∧
        (∀ x ∈ Λ, x ∈ B ∧ r x ∈ Set.Ioc 0 1 ∧
          StarConvex ℝ x (B ∩ Metric.ball x ((1 + 2 * δ) * r x))) ∧
        frontier B ⊆ ⋃ x ∈ Λ, Metric.ball x (r x) :=
  ⟨TauCeti.PDE.isBoundedCkHolderDomain_ball (by norm_num) (by norm_num) le_rfl zero_le_one
      one_pos _,
    exists_starConvex_ball_cover_frontier
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (by norm_num) (by norm_num) le_rfl zero_le_one
        one_pos _)⟩

/-- Sharpness witness: the three-dimensional open annulus $\{x \in \mathbb{R}^3 : 1 < \|x\| < 2\}$
is not star-convex with respect to any center $x_0 \in \mathbb{R}^3$. -/
theorem not_starConvex_annulus3 (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ¬ StarConvex ℝ x₀ {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖x‖ ∧ ‖x‖ < 2} := by
  intro hstar; by_cases hx₀ : x₀ = 0
  · subst hx₀
    let p : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (3 / 2 : ℝ) else 0)
    have hp_sq : ‖p‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [p]
    have hp_norm : ‖p‖ = 3 / 2 := by nlinarith [norm_nonneg p]
    have h0 := hstar (by rw [Set.mem_ofPred_eq, hp_norm]; constructor <;> norm_num)
      zero_le_one le_rfl (add_zero 1)
    simp only [one_smul, zero_smul, add_zero, Set.mem_ofPred_eq, norm_zero] at h0; linarith
  · have hx_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    let p : EuclideanSpace ℝ (Fin 3) := (-(3 / 2) / ‖x₀‖) • x₀
    have hp_norm : ‖p‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos hx_pos,
        div_mul_cancel₀ _ hx_pos.ne']
    let t : ℝ := ‖x₀‖ / (‖x₀‖ + 3 / 2)
    have h0 : (1 - t) • x₀ + t • p = 0 := by
      have hne : ‖x₀‖ + 3 / 2 ≠ 0 := by positivity
      dsimp [t, p]; rw [smul_smul, ← add_smul]; convert zero_smul ℝ x₀
      field_simp [hx_pos.ne', hne]; ring
    have hmem := hstar.add_smul_sub_mem
      (by rw [Set.mem_ofPred_eq, hp_norm]; constructor <;> norm_num)
      (by positivity : 0 ≤ t) (div_le_one_of_le₀ (by linarith) (by positivity))
    have hmem' : (1 - t) • x₀ + t • p ∈
        {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖x‖ ∧ ‖x‖ < 2} := by convert hmem using 1; module
    rw [h0] at hmem'; simp only [Set.mem_ofPred_eq, norm_zero] at hmem'; linarith

end FrontierStarCover

section GaussianRellich

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def gaussWeight (x₀ : E) (μ : ℝ) (x : E) : ℝ := Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ))

private lemma contDiff_gaussWeight (x₀ : E) (μ : ℝ) : ContDiff ℝ ∞ (gaussWeight x₀ μ) :=
  ((((contDiff_id : ContDiff ℝ ∞ (id : E → E)).sub contDiff_const).norm_sq ℝ).neg.div_const
    (4 * μ)).exp

omit [InnerProductSpace ℝ E] in
private lemma gaussWeight_pos (x₀ : E) (μ : ℝ) (x : E) : 0 < gaussWeight x₀ μ x := Real.exp_pos _

omit [InnerProductSpace ℝ E] in
private lemma gaussWeight_le_one (x₀ : E) {μ : ℝ} (hμ : 0 < μ) (x : E) : gaussWeight x₀ μ x ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

variable [FiniteDimensional ℝ E]

private lemma gradient_gaussWeight (x₀ : E) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∇ (gaussWeight x₀ μ) x = -((2 * μ)⁻¹ * gaussWeight x₀ μ x) • (x - x₀) := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ -t / (4 * μ)) (-(4 * μ)⁻¹) (‖x - x₀‖ ^ 2) := by
    simpa [show -(1 : ℝ) / (4 * μ) = -(4 * μ)⁻¹ by ring] using
      ((hasDerivAt_id (‖x - x₀‖ ^ 2)).neg).div_const (4 * μ)
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / (4 * μ)))
      (-(4 * μ)⁻¹ * Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ))) (‖x - x₀‖ ^ 2) := by
    simpa [mul_comm] using hd0.exp
  have hg := hd.comp_hasGradientAt (g := fun y : E ↦ ‖y - x₀‖ ^ 2)
    (TauCeti.hasGradientAt_norm_sq_sub x₀ x)
  rw [show (-(4 * μ)⁻¹ * Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ))) • ((2 : ℝ) • (x - x₀)) =
      -((2 * μ)⁻¹ * gaussWeight x₀ μ x) • (x - x₀) by
    rw [smul_smul]; congr 1; simp only [gaussWeight]; field_simp [hμ.ne']; ring] at hg
  exact hg.gradient

private lemma norm_gradient_gaussWeight_le (x₀ : E) {μ R : ℝ} (hμ : 0 < μ) {x : E}
    (hx : ‖x - x₀‖ ≤ R) : ‖∇ (gaussWeight x₀ μ) x‖ ≤ R / (2 * μ) := by
  rw [gradient_gaussWeight x₀ hμ x, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (mul_pos (by positivity) (gaussWeight_pos x₀ μ x))]
  simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul (mul_le_mul_of_nonneg_left (gaussWeight_le_one x₀ hμ x)
      (by positivity : 0 ≤ (2 * μ)⁻¹)) hx (norm_nonneg _) (by positivity)

variable [MeasurableSpace E] [BorelSpace E]

private lemma integrable_mul_gaussWeight {Ω : Opens E} {x₀ : E} {μ : ℝ} (hμ : 0 < μ)
    {f : E → ℝ} (hf : Integrable f (volume.restrict (Ω : Set E))) :
    Integrable (fun x ↦ f x * gaussWeight x₀ μ x) (volume.restrict (Ω : Set E)) :=
  (hf.bdd_mul (contDiff_gaussWeight x₀ μ).continuous.aestronglyMeasurable (ae_of_all _ fun y ↦
    (Real.norm_of_nonneg (gaussWeight_pos x₀ μ y).le).symm ▸
      gaussWeight_le_one x₀ hμ y)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma rellich_weighted_ibp {Ω : Opens E} {x₀ : E} {μ R : ℝ} (hμ : 0 < μ)
    (hR : 0 < R) (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R)
    {u : TauCeti.W1p0 volume Ω 2} {g : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ = ⟪g, TauCeti.W1p0.valueL v⟫_ℝ)
    (w : TauCeti.W1p0 volume Ω 2) :
    ∫ x in (Ω : Set E), ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ * gaussWeight x₀ μ x =
      ∫ x in (Ω : Set E), (g x + (2 * μ)⁻¹ * ⟪x - x₀, TauCeti.W1p.gradient
          (u : TauCeti.W1p volume Ω 2) x⟫_ℝ) * gaussWeight x₀ μ x *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x := by
  let M : ℝ := max 1 (R / (2 * μ)); have hM : 0 ≤ M := le_trans zero_le_one (le_max_left 1 _)
  have hρM : ∀ x ∈ (Ω : Set E), |gaussWeight x₀ μ x| ≤ M := fun x _ ↦
    (abs_of_pos (gaussWeight_pos x₀ μ x)).symm ▸
      (gaussWeight_le_one x₀ hμ x).trans (le_max_left 1 _)
  have hgradM : ∀ x ∈ (Ω : Set E), ‖∇ (gaussWeight x₀ μ) x‖ ≤ M := fun x hx ↦
    (norm_gradient_gaussWeight_le x₀ hμ (hΩR x hx)).trans (le_max_right 1 _)
  let vW1p := TauCeti.W1p.contDiffSMul (gaussWeight x₀ μ) (contDiff_gaussWeight x₀ μ)
    hM hρM hgradM (w : TauCeti.W1p volume Ω 2)
  let v : TauCeti.W1p0 volume Ω 2 := ⟨vW1p, TauCeti.W1p.contDiffSMul_mem_w1p0Submodule
    (contDiff_gaussWeight x₀ μ) hM hρM hgradM w.property⟩
  have hweak := hpde v; rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hweak
  have hL_ae : (fun x ↦ ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient vW1p x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ * gaussWeight x₀ μ x -
        (2 * μ)⁻¹ * ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
          gaussWeight x₀ μ x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x := by
    filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae (contDiff_gaussWeight x₀ μ)
      hM hρM hgradM (w : TauCeti.W1p volume Ω 2)] with x hx
    rw [hx, gradient_gaussWeight x₀ hμ x, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_comm _ (x - x₀)]; ring
  have hR_ae : (fun x ↦ ⟪g x, TauCeti.W1p0.valueL v x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ g x * gaussWeight x₀ μ x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x := by
    rw [TauCeti.W1p0.valueL_apply]
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae (contDiff_gaussWeight x₀ μ)
      hM hρM hgradM (w : TauCeti.W1p volume Ω 2)] with x hx
    change TauCeti.W1p.value vW1p x * g x = _; rw [hx, smul_eq_mul]; ring
  rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae] at hweak
  have hint1 := integrable_mul_gaussWeight (Ω := Ω) (x₀ := x₀) hμ
    (MeasureTheory.L2.integrable_inner (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)))
  have hint_uw := (Lp.memLp (TauCeti.W1p.gradient
    (u : TauCeti.W1p volume Ω 2))).norm.integrable_mul
    (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2))).norm
  have hint2 : Integrable (fun x ↦ (2 * μ)⁻¹ *
        ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
        gaussWeight x₀ μ x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x)
      (volume.restrict (Ω : Set E)) := by
    refine (hint_uw.const_mul ((2 * μ)⁻¹ * R)).mono' (((aestronglyMeasurable_const.mul
      ((continuous_id.sub continuous_const).aestronglyMeasurable.inner
        (Lp.aestronglyMeasurable _))).mul
      (contDiff_gaussWeight x₀ μ).continuous.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * μ)), abs_of_pos (gaussWeight_pos x₀ μ x)]
    have h1 := (abs_real_inner_le_norm (x - x₀)
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x)).trans
      (mul_le_mul_of_nonneg_right (hΩR x hx) (norm_nonneg _))
    calc (2 * μ)⁻¹ *
            |⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ| *
            gaussWeight x₀ μ x *
            |TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x|
        ≤ (2 * μ)⁻¹ *
            (R * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖) *
            1 * |TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x| := by
          have hμ_inv : 0 ≤ (2 * μ)⁻¹ := by positivity
          have hgw_pos : 0 ≤ gaussWeight x₀ μ x := (gaussWeight_pos x₀ μ x).le
          have hgw_le : gaussWeight x₀ μ x ≤ 1 := gaussWeight_le_one x₀ hμ x
          gcongr
      _ = (2 * μ)⁻¹ * R *
            (‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ *
              ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x‖) := by
          rw [Real.norm_eq_abs (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x)]
          ring
  have hint3 : Integrable (fun x ↦ g x * gaussWeight x₀ μ x *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) (volume.restrict (Ω : Set E)) :=
    (integrable_mul_gaussWeight hμ ((Lp.memLp g).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2))))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring)
  rw [integral_sub hint1 hint2, sub_eq_iff_eq_add, ← integral_add hint3 hint2] at hweak
  exact hweak.trans (integral_congr_ae (ae_of_all _ fun x ↦ by ring))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sq_sub_mul_weight_nonneg (a b : E) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ (‖b‖ ^ 2 * w - ‖a‖ ^ 2 * w) - 2 * (⟪a, b - a⟫_ℝ * w) := by
  have h1 : 0 ≤ ‖b - a‖ ^ 2 * w := mul_nonneg (sq_nonneg _) hw
  rw [norm_sub_sq_real] at h1
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]; linarith

private lemma rellich_compress_diffQuot_le_of_pair {Ω : Opens E} {x₀ : E}
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R)
    {u : TauCeti.W1p0 volume Ω 2} {g : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ = ⟪g, TauCeti.W1p0.valueL v⟫_ℝ)
    (u_s : TauCeti.W1p0 volume Ω 2) {s : ℝ} (hs1 : s < 1) :
    ∫ x in (Ω : Set E), (g x + (2 * μ)⁻¹ * ⟪x - x₀, TauCeti.W1p.gradient
          (u : TauCeti.W1p volume Ω 2) x⟫_ℝ) * gaussWeight x₀ μ x *
        ((TauCeti.W1p.value (u_s : TauCeti.W1p volume Ω 2) x -
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) / (1 - s)) ≤
      (1 / 2 : ℝ) * (((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient
            (u_s : TauCeti.W1p volume Ω 2) x‖ ^ 2 * gaussWeight x₀ μ x) -
          ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            gaussWeight x₀ μ x) / (1 - s)) := by
  let w : TauCeti.W1p0 volume Ω 2 := u_s - u
  have hint_us := integrable_mul_gaussWeight (Ω := Ω) (x₀ := x₀) hμ
    (Lp.memLp (TauCeti.W1p.gradient (u_s : TauCeti.W1p volume Ω 2))).norm.integrable_sq
  have hint_u := integrable_mul_gaussWeight (Ω := Ω) (x₀ := x₀) hμ
    (Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))).norm.integrable_sq
  have hint_in := integrable_mul_gaussWeight (Ω := Ω) (x₀ := x₀) hμ
    (MeasureTheory.L2.integrable_inner (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)))
  have hsq : 0 ≤ ∫ x in (Ω : Set E),
      ((‖TauCeti.W1p.gradient (u_s : TauCeti.W1p volume Ω 2) x‖ ^ 2 * gaussWeight x₀ μ x -
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 * gaussWeight x₀ μ x) -
        2 * (⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ * gaussWeight x₀ μ x)) := by
    refine integral_nonneg_of_ae ?_
    have hgw : (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) : E → E) =ᵐ[
        volume.restrict (Ω : Set E)] fun x ↦ TauCeti.W1p.gradient (u_s :
          TauCeti.W1p volume Ω 2) x - TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x :=
      TauCeti.W1p.gradient_sub_ae (u_s : TauCeti.W1p volume Ω 2) (u : TauCeti.W1p volume Ω 2)
    filter_upwards [hgw] with x hx
    rw [hx]; exact sq_sub_mul_weight_nonneg _ _ (gaussWeight_pos x₀ μ x).le
  have hint_sub : Integrable (fun x ↦
      ‖TauCeti.W1p.gradient (u_s : TauCeti.W1p volume Ω 2) x‖ ^ 2 * gaussWeight x₀ μ x -
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 * gaussWeight x₀ μ x)
      (volume.restrict (Ω : Set E)) := hint_us.sub hint_u
  rw [integral_sub hint_sub (hint_in.const_mul 2), integral_sub hint_us hint_u,
    integral_const_mul] at hsq
  have hL_eq : ∫ x in (Ω : Set E), (g x + (2 * μ)⁻¹ * ⟪x - x₀, TauCeti.W1p.gradient
          (u : TauCeti.W1p volume Ω 2) x⟫_ℝ) * gaussWeight x₀ μ x *
        ((TauCeti.W1p.value (u_s : TauCeti.W1p volume Ω 2) x -
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) / (1 - s)) =
      (1 - s)⁻¹ * ∫ x in (Ω : Set E), ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ * gaussWeight x₀ μ x := by
    rw [rellich_weighted_ibp hμ hR hΩR hpde w, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_sub_ae (u_s : TauCeti.W1p volume Ω 2)
      (u : TauCeti.W1p volume Ω 2)] with x hx
    rw [show (w : TauCeti.W1p volume Ω 2) =
      (u_s : TauCeti.W1p volume Ω 2) - (u : TauCeti.W1p volume Ω 2) from rfl,
      hx, Pi.sub_apply, div_eq_mul_inv]; ring
  rw [hL_eq, div_eq_mul_inv _ (1 - s), mul_comm _ (1 - s)⁻¹, ← mul_assoc,
    mul_comm (1 / 2 : ℝ) (1 - s)⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sub_pos.mpr hs1).le)

private lemma integral_norm_gradient_sq_mul_eq_extendByZero {Ω : Opens E}
    (z : TauCeti.W1p0 volume Ω 2) (ψ : E → ℝ) :
    ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (z : TauCeti.W1p volume Ω 2) x‖ ^ 2 * ψ x =
      ∫ x, ‖TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL le_top z :
        TauCeti.W1p volume ⊤ 2) x‖ ^ 2 * ψ x := by
  rw [← integral_indicator Ω.isOpen.measurableSet]; refine integral_congr_ae ?_
  filter_upwards [gradient_extendByZeroL_top_ae_indicator z] with x hx
  rw [hx]; by_cases h : x ∈ (Ω : Set E) <;> simp [h]

private lemma rellich_rhs_eq_scaled {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {μ s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (u : TauCeti.W1p0 volume Ω 2) :
    ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (starConvexCompressL hstar hs u :
          TauCeti.W1p volume Ω 2) x‖ ^ 2 * gaussWeight x₀ μ x =
      s ^ ((Module.finrank ℝ E : ℝ) - 2) * ∫ y in (Ω : Set E),
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) y‖ ^ 2 *
          Real.exp (-s ^ 2 * ‖y - x₀‖ ^ 2 / (4 * μ)) := by
  let gN : E → ℝ := fun z ↦ ‖TauCeti.W1p.gradient
    (TauCeti.W1p0.extendByZeroL le_top u : TauCeti.W1p volume ⊤ 2) z‖ ^ 2
  rw [integral_norm_gradient_sq_mul_eq_extendByZero (starConvexCompressL hstar hs u)]
  have h1 : ∫ x, ‖TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL le_top
        (starConvexCompressL hstar hs u) : TauCeti.W1p volume ⊤ 2) x‖ ^ 2 * gaussWeight x₀ μ x =
      ∫ x, (s⁻¹) ^ 2 * gN (x₀ + s⁻¹ • (x - x₀)) * gaussWeight x₀ μ x := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_extendByZeroL_starConvexCompressL_ae hstar hs u] with x hx
    rw [hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.1.le), mul_pow]
  rw [h1, ← integral_add_left_eq_self
    (fun x ↦ (s⁻¹) ^ 2 * gN (x₀ + s⁻¹ • (x - x₀)) * gaussWeight x₀ μ x) x₀]
  simp_rw [add_sub_cancel_left]
  have hsmul := Measure.integral_comp_smul_of_nonneg volume
    (fun z ↦ (s⁻¹) ^ 2 * gN (x₀ + s⁻¹ • z) * gaussWeight x₀ μ (x₀ + z)) s (hR := hs.1.le)
  simp only [smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul, smul_eq_mul] at hsmul
  have hsc : ∫ z : E, (s⁻¹) ^ 2 * gN (x₀ + s⁻¹ • z) * gaussWeight x₀ μ (x₀ + z) =
      s ^ Module.finrank ℝ E *
        ∫ y, (s⁻¹) ^ 2 * gN (x₀ + y) * gaussWeight x₀ μ (x₀ + s • y) := by
    rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.1.ne'), one_mul]
  have hshift2 : ∫ y : E, (s⁻¹) ^ 2 * gN (x₀ + y) * gaussWeight x₀ μ (x₀ + s • y) =
      (s⁻¹) ^ 2 * ∫ y : E, gN y * Real.exp (-s ^ 2 * ‖y - x₀‖ ^ 2 / (4 * μ)) := by
    rw [← integral_add_left_eq_self
      (fun y : E ↦ (s⁻¹) ^ 2 * gN (x₀ + y) * gaussWeight x₀ μ (x₀ + s • y)) (-x₀),
      ← integral_const_mul]
    congr 1; ext y; rw [show x₀ + (-x₀ + y) = y by abel, show -x₀ + y = y - x₀ by abel]
    simp only [gaussWeight, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le, mul_pow]
    ring_nf
  rw [hsc, hshift2, ← integral_norm_gradient_sq_mul_eq_extendByZero u
    (fun y ↦ Real.exp (-s ^ 2 * ‖y - x₀‖ ^ 2 / (4 * μ))), ← mul_assoc, Real.rpow_sub hs.1,
    Real.rpow_natCast, Real.rpow_two, div_eq_mul_inv, inv_pow]

private def sSeq (k : ℕ) : ℝ := 1 - ((k : ℝ) + 3)⁻¹

private lemma sSeq_mem_Ioo (k : ℕ) : sSeq k ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hinv_le : ((k : ℝ) + 3)⁻¹ ≤ 1 / 3 :=
    inv_eq_one_div ((k : ℝ) + 3) ▸ one_div_le_one_div_of_le (by norm_num) hk
  exact ⟨by dsimp [sSeq]; linarith, sub_lt_self 1 (inv_pos.mpr (by positivity))⟩

private lemma sSeq_mem_Ioo01 (k : ℕ) : sSeq k ∈ Set.Ioo 0 1 :=
  ⟨by linarith [(sSeq_mem_Ioo k).1], (sSeq_mem_Ioo k).2⟩

private lemma tendsto_sSeq : Tendsto sSeq atTop (𝓝 1) := by
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  change Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 3)⁻¹) atTop (𝓝 1)
  simpa using tendsto_const_nhds.sub hlim

private lemma rellich_phi_hasDerivAt {d : ℕ} {μ : ℝ} (hμ : 0 < μ) (r : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t ^ ((d : ℝ) - 2) * Real.exp (-t ^ 2 * r / (4 * μ)))
      (((d : ℝ) - 2) * s ^ ((d : ℝ) - 3) * Real.exp (-s ^ 2 * r / (4 * μ)) -
        s ^ ((d : ℝ) - 2) * (s * r / (2 * μ)) * Real.exp (-s ^ 2 * r / (4 * μ))) s := by
  have hA : HasDerivAt (fun t : ℝ ↦ t ^ ((d : ℝ) - 2)) (((d : ℝ) - 2) * s ^ ((d : ℝ) - 3)) s := by
    convert Real.hasDerivAt_rpow_const (Or.inl hs) (p := (d : ℝ) - 2) using 2; ring_nf
  have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 2 * r / (4 * μ)) (-(s * r / (2 * μ))) s := by
    convert (((hasDerivAt_pow 2 s).neg).mul_const r).div_const (4 * μ) using 1
    field_simp [hμ.ne']; ring
  have hB : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 * r / (4 * μ)))
      (-(s * r / (2 * μ)) * Real.exp (-s ^ 2 * r / (4 * μ))) s := by
    convert hd.exp using 1; ring
  convert hA.mul hB using 1; ring

private lemma rpow_natCast_sub_le {c : ℝ} (d m : ℕ) (hc_lo : 1 / 2 ≤ c) (hc_hi : c ≤ 1) :
    c ^ ((d : ℝ) - (m : ℝ)) ≤ (2 : ℝ) ^ m := by
  have hc_pos : 0 < c := by linarith
  have hc_inv : c⁻¹ ≤ 2 :=
    (show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num) ▸ inv_anti₀ (by norm_num) hc_lo
  rw [Real.rpow_sub hc_pos, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow]
  exact (mul_le_mul (pow_le_one₀ hc_pos.le hc_hi)
    (pow_le_pow_left₀ (inv_nonneg.mpr hc_pos.le) hc_inv m)
    (pow_nonneg (inv_nonneg.mpr hc_pos.le) m) zero_le_one).trans_eq (one_mul _)

private lemma tendsto_rellich_rhs {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {μ R : ℝ} (hμ : 0 < μ)
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R) (u : TauCeti.W1p0 volume Ω 2) :
    Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient
          (starConvexCompressL hstar (sSeq_mem_Ioo01 k) u : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          gaussWeight x₀ μ x) - ∫ x in (Ω : Set E),
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 * gaussWeight x₀ μ x) /
        (1 - sSeq k)))
      atTop (𝓝 (-(1 / 2 : ℝ) * ∫ x in (Ω : Set E), ((Module.finrank ℝ E : ℝ) - 2 -
          ‖x - x₀‖ ^ 2 / (2 * μ)) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ)))) := by
  let d : ℕ := Module.finrank ℝ E; let C : ℝ := |(d : ℝ) - 2| * 8 + 4 * (R ^ 2 / (2 * μ))
  let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
  let F_k : ℕ → E → ℝ := fun k y ↦
    ((sSeq k ^ ((d : ℝ) - 2) * Real.exp (-(sSeq k) ^ 2 * ‖y - x₀‖ ^ 2 / (4 * μ)) -
        Real.exp (-‖y - x₀‖ ^ 2 / (4 * μ))) / (1 - sSeq k)) * ‖gu y‖ ^ 2
  let F_lim : E → ℝ := fun y ↦
    -(((d : ℝ) - 2 - ‖y - x₀‖ ^ 2 / (2 * μ)) * Real.exp (-‖y - x₀‖ ^ 2 / (4 * μ))) * ‖gu y‖ ^ 2
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F_k k) (volume.restrict (Ω : Set E)) := fun k ↦
    (by fun_prop : Continuous fun y : E ↦
        (sSeq k ^ ((d : ℝ) - 2) * Real.exp (-(sSeq k) ^ 2 * ‖y - x₀‖ ^ 2 / (4 * μ)) -
          Real.exp (-‖y - x₀‖ ^ 2 / (4 * μ))) / (1 - sSeq k)).aestronglyMeasurable.mul
      (Lp.memLp gu).norm.integrable_sq.aestronglyMeasurable
  have hbound_le : ∀ k : ℕ, ∀ᵐ y ∂volume.restrict (Ω : Set E), ‖F_k k y‖ ≤ C * ‖gu y‖ ^ 2 := by
    intro k; have hk_mem := sSeq_mem_Ioo k
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    let r : ℝ := ‖y - x₀‖ ^ 2; have hr_nn : 0 ≤ r := sq_nonneg _
    have hr_le : r ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hΩR y hy) 2
    let φ : ℝ → ℝ := fun t ↦ t ^ ((d : ℝ) - 2) * Real.exp (-t ^ 2 * r / (4 * μ))
    let φ' : ℝ → ℝ := fun t ↦
      ((d : ℝ) - 2) * t ^ ((d : ℝ) - 3) * Real.exp (-t ^ 2 * r / (4 * μ)) -
        t ^ ((d : ℝ) - 2) * (t * r / (2 * μ)) * Real.exp (-t ^ 2 * r / (4 * μ))
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hk_mem.2
      (fun t ht ↦ (rellich_phi_hasDerivAt hμ r
        (by linarith [hk_mem.1, ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦ rellich_phi_hasDerivAt hμ r (by linarith [hk_mem.1, ht.1]))
    have hc_lo : 1 / 2 ≤ c := by linarith [hk_mem.1, hc_mem.1]
    have hc_hi : c ≤ 1 := hc_mem.2.le; have hc_pos : 0 < c := by linarith
    have hpow2 : c ^ ((d : ℝ) - 2) ≤ 4 := by
      have h := rpow_natCast_sub_le d 2 hc_lo hc_hi; norm_num at h; exact h
    have hpow3 : c ^ ((d : ℝ) - 3) ≤ 8 := by
      have h := rpow_natCast_sub_le d 3 hc_lo hc_hi; norm_num at h; exact h
    have hexp_le : Real.exp (-c ^ 2 * r / (4 * μ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg c)) hr_nn) (by positivity))
    have hexp_nn : 0 ≤ Real.exp (-c ^ 2 * r / (4 * μ)) := (Real.exp_pos _).le
    have hterm1 : |((d : ℝ) - 2) * c ^ ((d : ℝ) - 3) * Real.exp (-c ^ 2 * r / (4 * μ))| ≤
        |(d : ℝ) - 2| * 8 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc_pos.le _), abs_of_nonneg hexp_nn]
      simpa using mul_le_mul (mul_le_mul_of_nonneg_left hpow3 (abs_nonneg _)) hexp_le hexp_nn
        (by positivity)
    have hterm2 : |c ^ ((d : ℝ) - 2) * (c * r / (2 * μ)) * Real.exp (-c ^ 2 * r / (4 * μ))| ≤
        4 * (R ^ 2 / (2 * μ)) := by
      have hcr : c * r / (2 * μ) ≤ R ^ 2 / (2 * μ) := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hc_hi hr_nn).trans_eq (one_mul r) |>.trans hr_le)
        (by positivity)
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc_pos.le _), abs_of_nonneg hexp_nn,
        abs_of_nonneg (by positivity : 0 ≤ c * r / (2 * μ))]
      simpa using mul_le_mul (mul_le_mul hpow2 hcr (by positivity) (by positivity))
        hexp_le hexp_nn (by positivity)
    have hslope_eq : (φ (sSeq k) - φ 1) / (1 - sSeq k) = -φ' c := by rw [hc_eq]; ring
    rw [show F_k k y = ((φ (sSeq k) - φ 1) / (1 - sSeq k)) * ‖gu y‖ ^ 2 by simp [F_k, φ, r],
      hslope_eq, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖gu y‖)]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add hterm1 hterm2)) (sq_nonneg _)
  have hF_tendsto : ∀ᵐ y ∂volume.restrict (Ω : Set E),
      Tendsto (fun k : ℕ ↦ F_k k y) atTop (𝓝 (F_lim y)) := ae_of_all _ fun y ↦ by
    let r : ℝ := ‖y - x₀‖ ^ 2
    let φ : ℝ → ℝ := fun t ↦ t ^ ((d : ℝ) - 2) * Real.exp (-t ^ 2 * r / (4 * μ))
    let φ'1 : ℝ := ((d : ℝ) - 2 - r / (2 * μ)) * Real.exp (-r / (4 * μ))
    have hd1 : HasDerivAt φ φ'1 1 := by
      convert rellich_phi_hasDerivAt (d := d) hμ r one_ne_zero using 1
      dsimp [φ'1]; simp only [Real.one_rpow, one_mul, mul_one]; ring_nf
    have hlim1 := ((hasDerivAt_iff_tendsto_slope.mp hd1).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sSeq tendsto_sSeq
        (Eventually.of_forall fun k ↦ (sSeq_mem_Ioo k).2.ne))).neg
    rw [show (fun k : ℕ ↦ F_k k y) = fun k ↦ (-slope φ 1 (sSeq k)) * ‖gu y‖ ^ 2 from
      funext fun k ↦ by
        simp only [F_k, slope_def_field, φ, Real.one_rpow, one_mul, r]
        field_simp [(sub_pos.mpr (sSeq_mem_Ioo k).2).ne', (sub_neg.mpr (sSeq_mem_Ioo k).2).ne]
        ring]
    simpa [F_lim, φ'1, r] using hlim1.mul_const _
  have hlim_int := tendsto_integral_of_dominated_convergence (fun y : E ↦ C * ‖gu y‖ ^ 2)
    hF_meas ((Lp.memLp gu).norm.integrable_sq.const_mul C)
    hbound_le hF_tendsto
  have heq_lhs : (fun k : ℕ ↦ (1 / 2 : ℝ) * (((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient
          (starConvexCompressL hstar (sSeq_mem_Ioo01 k) u : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          gaussWeight x₀ μ x) - ∫ x in (Ω : Set E), ‖gu x‖ ^ 2 * gaussWeight x₀ μ x) /
        (1 - sSeq k))) = fun k ↦ (1 / 2 : ℝ) * ∫ y in (Ω : Set E), F_k k y := by
    ext k; rw [rellich_rhs_eq_scaled hstar (sSeq_mem_Ioo01 k) u]
    have hint_A : Integrable (fun y : E ↦ sSeq k ^ ((d : ℝ) - 2) * (‖gu y‖ ^ 2 *
          Real.exp (-(sSeq k) ^ 2 * ‖y - x₀‖ ^ 2 / (4 * μ)))) (volume.restrict (Ω : Set E)) :=
      (((Lp.memLp gu).norm.integrable_sq.bdd_mul
        (by fun_prop : Continuous fun y : E ↦
          Real.exp (-(sSeq k) ^ 2 * ‖y - x₀‖ ^ 2 / (4 * μ))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm ▸
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
            (by positivity)))).const_mul _).congr (ae_of_all _ fun y ↦ by ring)
    have hint_B := integrable_mul_gaussWeight (Ω := Ω) (x₀ := x₀) hμ
      (Lp.memLp gu).norm.integrable_sq
    congr 1; rw [← integral_const_mul, ← integral_sub hint_A hint_B, div_eq_inv_mul,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [F_k, gaussWeight, d]; ring)
  have hlim_eq : -(1 / 2 : ℝ) * ∫ x in (Ω : Set E), ((d : ℝ) - 2 - ‖x - x₀‖ ^ 2 / (2 * μ)) *
      ‖gu x‖ ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ)) =
      (1 / 2 : ℝ) * ∫ y in (Ω : Set E), F_lim y := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [F_lim]; ring)
  rw [heq_lhs, hlim_eq]; exact hlim_int.const_mul (1 / 2 : ℝ)

private def ofTestFunctionW1p0 {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) : TauCeti.W1p0 volume Ω 2 :=
  ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩

private lemma dense_ofTestFunctionW1p0 {Ω : Opens E} (w : TauCeti.W1p0 volume Ω 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ φ : 𝓓(Ω, ℝ), ‖w - ofTestFunctionW1p0 φ‖ < ε := by
  have hmem : (w : TauCeti.W1p volume Ω 2) ∈
      (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) := w.property
  rw [TauCeti.coe_w1p0Submodule] at hmem
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  exact ⟨φ, by rwa [show ‖w - ofTestFunctionW1p0 φ‖ = dist (w : TauCeti.W1p volume Ω 2)
    (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) by rw [dist_eq_norm]; rfl]⟩

private lemma value_starConvexCompressL_ofTestFunction_ae {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) (φ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      TauCeti.W1p.value (starConvexCompressL hstar hs (ofTestFunctionW1p0 φ) :
        TauCeti.W1p volume Ω 2) x = (φ : E → ℝ) (x₀ + s⁻¹ • (x - x₀)) := by
  let w := ofTestFunctionW1p0 φ; let z := starConvexCompressL hstar hs w
  have hw_ext : (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL le_top w :
      TauCeti.W1p volume ⊤ 2) : E → ℝ) =ᵐ[volume] (φ : E → ℝ) := by
    have hw_imp := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
      (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ)
    filter_upwards [value_extendByZeroL_top_ae_indicator w, hw_imp] with x hx1 hx2
    rw [hx1]; by_cases hmem : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hmem]; exact hx2 hmem
    · rw [indicator_of_notMem hmem]; symm; by_contra hne
      exact hmem (φ.tsupport_subset (subset_tsupport _ hne))
  have hw_comp : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL le_top w : TauCeti.W1p volume ⊤ 2)
        (x₀ + s⁻¹ • (x - x₀)) = (φ : E → ℝ) (x₀ + s⁻¹ • (x - x₀)) :=
    ae_restrict_of_ae ((quasiMeasurePreserving_compressInvFun x₀ hs.1.ne').ae hw_ext)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_restrict_of_ae (value_extendByZeroL_top_ae_indicator z),
    ae_restrict_of_ae (value_extendByZeroL_starConvexCompressL_ae hstar hs w),
    hw_comp] with x hx h1 h2 h3
  have h1' : TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL le_top z :
      TauCeti.W1p volume ⊤ 2) x = TauCeti.W1p.value (z : TauCeti.W1p volume Ω 2) x := by
    simpa [indicator_of_mem hx] using h1
  rw [← h1', h2, h3]

private noncomputable def compressDiffQuotL {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {s : ℝ} (hs : s ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (1 - s)⁻¹ • (TauCeti.W1p0.valueL.comp
    (starConvexCompressL hstar ⟨lt_trans (by norm_num) hs.1, hs.2⟩) - TauCeti.W1p0.valueL)

private lemma compressDiffQuotL_ofTestFunction_ae {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {s : ℝ} (hs : s ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (φ : 𝓓(Ω, ℝ)) :
    (compressDiffQuotL hstar hs (ofTestFunctionW1p0 φ) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ ((φ : E → ℝ) (x₀ + s⁻¹ • (x - x₀)) - (φ : E → ℝ) x) / (1 - s) := by
  let hs01 : s ∈ Set.Ioo 0 1 := ⟨lt_trans (by norm_num) hs.1, hs.2⟩
  let dVal := TauCeti.W1p0.valueL (starConvexCompressL hstar hs01 (ofTestFunctionW1p0 φ)) -
    TauCeti.W1p0.valueL (ofTestFunctionW1p0 φ)
  rw [show compressDiffQuotL hstar hs (ofTestFunctionW1p0 φ) = (1 - s)⁻¹ • dVal from rfl]
  filter_upwards [Lp.coeFn_smul (1 - s)⁻¹ dVal, Lp.coeFn_sub
      (TauCeti.W1p0.valueL (starConvexCompressL hstar hs01 (ofTestFunctionW1p0 φ)))
      (TauCeti.W1p0.valueL (ofTestFunctionW1p0 φ)),
    value_starConvexCompressL_ofTestFunction_ae hstar hs01 φ,
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hfx hsub hxs hx0
  have hx0' : TauCeti.W1p.value (ofTestFunctionW1p0 φ : TauCeti.W1p volume Ω 2) x =
      (φ : E → ℝ) x := hx0
  rw [hfx, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, TauCeti.W1p0.valueL_apply,
    TauCeti.W1p0.valueL_apply, hxs, hx0', div_eq_inv_mul]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_testFunction_eq_zero_of_notMem {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) {y : E}
    (hy : y ∉ (Ω : Set E)) : ∇ (φ : E → ℝ) y = 0 :=
  by_contra fun hne ↦ hy (TauCeti.support_gradient_testFunction_subset φ hne)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasDerivAt_testFunction_line (x₀ : E) {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (x : E) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (φ : E → ℝ) (x₀ + t • (x - x₀)))
      ⟪x - x₀, ∇ (φ : E → ℝ) (x₀ + τ • (x - x₀))⟫_ℝ τ := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x - x₀)) (x - x₀) τ := by
    simpa using ((hasDerivAt_id τ).smul_const (x - x₀)).const_add x₀
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
    ((φ.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
      (x₀ + τ • (x - x₀))).hasGradientAt.hasFDerivAt).comp_hasDerivAt τ hγ

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_norm_gradient_testFunction_line (x₀ : E) {Ω : Opens E} (φ : 𝓓(Ω, ℝ))
    (x : E) : Continuous fun τ : ℝ ↦ ‖∇ (φ : E → ℝ) (x₀ + τ • (x - x₀))‖ :=
  ((TauCeti.continuous_gradient_testFunction φ).comp
    (continuous_const.add (continuous_id.smul continuous_const))).norm

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_testFunction_compress_sub_le {Ω : Opens E} {x₀ : E} {R : ℝ}
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R) (φ : 𝓓(Ω, ℝ)) {s : ℝ} (hs1 : 1 ≤ s⁻¹) (x : E) :
    |(φ : E → ℝ) (x₀ + s⁻¹ • (x - x₀)) - (φ : E → ℝ) x| ≤
      ∫ τ in (1 : ℝ)..s⁻¹, R * ‖∇ (φ : E → ℝ) (x₀ + τ • (x - x₀))‖ := by
  have heq : (φ : E → ℝ) (x₀ + s⁻¹ • (x - x₀)) - (φ : E → ℝ) x =
      ∫ τ in (1 : ℝ)..s⁻¹, ⟪x - x₀, ∇ (φ : E → ℝ) (x₀ + τ • (x - x₀))⟫_ℝ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_testFunction_line x₀ φ x τ)
      ((continuous_const.inner ((TauCeti.continuous_gradient_testFunction φ).comp
        (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 1 s⁻¹)
      |>.trans (by simp)).symm
  rw [heq]
  have h1 := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun τ : ℝ ↦ ⟪x - x₀, ∇ (φ : E → ℝ) (x₀ + τ • (x - x₀))⟫_ℝ) hs1
  refine (Real.norm_eq_abs _ ▸ h1).trans (intervalIntegral.integral_mono_on hs1
    ((continuous_const.inner ((TauCeti.continuous_gradient_testFunction φ).comp
      (continuous_const.add (continuous_id.smul continuous_const)))).norm.intervalIntegrable
      1 s⁻¹)
    ((continuous_const.mul (continuous_norm_gradient_testFunction_line x₀ φ x)).intervalIntegrable
      1 s⁻¹) fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      by_cases hy : x₀ + τ • (x - x₀) ∈ (Ω : Set E)
      · have hyR := hΩR _ hy
        rw [show (x₀ + τ • (x - x₀)) - x₀ = τ • (x - x₀) by abel,
          norm_smul, Real.norm_of_nonneg (by linarith [hτ.1])] at hyR
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((le_mul_of_one_le_left (norm_nonneg _) hτ.1).trans hyR) (norm_nonneg _))
      · simp [gradient_testFunction_eq_zero_of_notMem φ hy])

private lemma gradient_ofTestFunctionW1p0_ae {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    (TauCeti.W1p.gradient (ofTestFunctionW1p0 φ : TauCeti.W1p volume Ω 2) : E → E) =ᵐ[
      volume.restrict (Ω : Set E)] fun y ↦ ∇ (φ : E → ℝ) y := by
  change (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) : E → E) =ᵐ[
    volume.restrict (Ω : Set E)] _
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ]; exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ

private lemma norm_gradient_testFunction_sq_integral_le {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ∫ y : E, ‖∇ (φ : E → ℝ) y‖ ^ 2 ≤ ‖ofTestFunctionW1p0 φ‖ ^ 2 := by
  have hsupp : ∫ y : E, ‖∇ (φ : E → ℝ) y‖ ^ 2 = ∫ y in (Ω : Set E), ‖∇ (φ : E → ℝ) y‖ ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [gradient_testFunction_eq_zero_of_notMem φ hy]).symm
  have hcongr : ∫ y in (Ω : Set E), ‖∇ (φ : E → ℝ) y‖ ^ 2 = ∫ y in (Ω : Set E),
      ‖TauCeti.W1p.gradient (ofTestFunctionW1p0 φ : TauCeti.W1p volume Ω 2) y‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [gradient_ofTestFunctionW1p0_ae φ] with y hy; rw [hy])
  rw [hsupp, hcongr, TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_gradient_le _) 2

private lemma norm_compressDiffQuotL_ofTestFunction_le {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {R : ℝ} (hR : 0 < R)
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R)
    {s : ℝ} (hs : s ∈ Set.Ioo (1 / 2 : ℝ) 1) (φ : 𝓓(Ω, ℝ)) :
    ‖compressDiffQuotL hstar hs (ofTestFunctionW1p0 φ)‖ ≤ 2 * R * ‖ofTestFunctionW1p0 φ‖ := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hs1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).mpr hs.2.le
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  let Φ : E → ℝ := (φ : E → ℝ)
  have hpoint : ∀ x : E, (Φ (x₀ + s⁻¹ • (x - x₀)) - Φ x) ^ 2 ≤
      (s⁻¹ - 1) * ∫ τ in (1 : ℝ)..s⁻¹, (R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) ^ 2 := fun x ↦ by
    refine ((sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (abs_testFunction_compress_sub_le hΩR φ hs1 x) 2)).trans ?_
    rw [intervalIntegral.integral_of_le hs1, intervalIntegral.integral_of_le hs1]
    have hg_cont : Continuous (fun τ : ℝ ↦ R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) :=
      continuous_const.mul (continuous_norm_gradient_testFunction_line x₀ φ x)
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (1 : ℝ) s⁻¹)) := ⟨by simp⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (μ := volume.restrict (Set.Ioc (1 : ℝ) s⁻¹)) (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun τ : ℝ ↦ R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) (memLp_const 1)
      (MemLp.of_bound hg_cont.aestronglyMeasurable C (ae_restrict_of_forall_mem measurableSet_Ioc
        fun t ht ↦ hC t (Set.Ioc_subset_Icc_self ht)))
    simp_rw [one_mul] at hcs
    rwa [show (∫ τ in Set.Ioc (1 : ℝ) s⁻¹, (1 : ℝ) ^ 2) = s⁻¹ - 1 by
      simp [max_eq_left (sub_nonneg.mpr hs1)]] at hcs
  have hprod_int : Integrable (Function.uncurry fun τ (x : E) ↦
      (R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) ^ 2)
      ((volume.restrict (Set.uIoc (1 : ℝ) s⁻¹)).prod volume) := by
    let K : Set (ℝ × E) := Set.Icc (1 : ℝ) s⁻¹ ×ˢ Metric.closedBall x₀ R
    have hcont_f : Continuous fun p : ℝ × E ↦ (R * ‖∇ Φ (x₀ + p.1 • (p.2 - x₀))‖) ^ 2 :=
      (continuous_const.mul ((TauCeti.continuous_gradient_testFunction φ).comp
        (continuous_const.add (continuous_fst.smul
          (continuous_snd.sub continuous_const)))).norm).pow 2
    have hK_c : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ R)
    have hK_ind : Integrable (K.indicator fun p : ℝ × E ↦
        (R * ‖∇ Φ (x₀ + p.1 • (p.2 - x₀))‖) ^ 2) volume :=
      (integrable_indicator_iff hK_c.measurableSet).mpr
        (hcont_f.continuousOn.integrableOn_compact hK_c)
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict,
      Set.uIoc_of_le hs1]
    refine hK_ind.restrict.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p ⟨hpτ, _⟩
    by_cases hpK : p ∈ K
    · rw [Set.indicator_of_mem hpK]; rfl
    · rw [Set.indicator_of_notMem hpK]; dsimp only [Function.uncurry]
      have hp_out : x₀ + p.1 • (p.2 - x₀) ∉ (Ω : Set E) := fun hmem ↦ by
        have hle := hΩR _ hmem
        rw [show (x₀ + p.1 • (p.2 - x₀)) - x₀ = p.1 • (p.2 - x₀) by abel,
          norm_smul, Real.norm_of_nonneg (by linarith [hpτ.1])] at hle
        exact hpK ⟨Set.Ioc_subset_Icc_self hpτ, by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact le_trans (le_mul_of_one_le_left (norm_nonneg _) hpτ.1.le) hle⟩
      have hz := gradient_testFunction_eq_zero_of_notMem φ hp_out
      change 0 = (R * ‖∇ (φ : E → ℝ) (x₀ + p.1 • (p.2 - x₀))‖) ^ 2; simp [hz]
  have hRHS_int : Integrable (fun x : E ↦
      (s⁻¹ - 1) * ∫ τ in (1 : ℝ)..s⁻¹, (R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) ^ 2) volume := by
    simp_rw [intervalIntegral.integral_of_le hs1, ← Set.uIoc_of_le hs1]
    exact hprod_int.swap.integral_prod_left.const_mul (s⁻¹ - 1)
  have hLHS_int : Integrable (fun x : E ↦ (Φ (x₀ + s⁻¹ • (x - x₀)) - Φ x) ^ 2) volume :=
    (((φ.contDiff.continuous.comp (continuous_const.add
      (continuous_const.smul (continuous_id.sub continuous_const)))).sub
      φ.contDiff.continuous).pow 2).integrable_of_hasCompactSupport
      (((φ.hasCompactSupport.comp_homeomorph (compressHomeomorph x₀ hs0.ne').symm).sub
        φ.hasCompactSupport).comp_left (zero_pow two_ne_zero))
  have hint_chain : ∫ x in (Ω : Set E), (Φ (x₀ + s⁻¹ • (x - x₀)) - Φ x) ^ 2 ≤
      (s⁻¹ - 1) ^ 2 * R ^ 2 * ‖ofTestFunctionW1p0 φ‖ ^ 2 := by
    calc ∫ x in (Ω : Set E), (Φ (x₀ + s⁻¹ • (x - x₀)) - Φ x) ^ 2
        ≤ ∫ x : E, (Φ (x₀ + s⁻¹ • (x - x₀)) - Φ x) ^ 2 :=
          setIntegral_le_integral hLHS_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ ≤ ∫ x : E, (s⁻¹ - 1) * ∫ τ in (1 : ℝ)..s⁻¹, (R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) ^ 2 :=
          integral_mono hLHS_int hRHS_int hpoint
      _ = (s⁻¹ - 1) * ∫ τ in (1 : ℝ)..s⁻¹, ∫ x : E, (R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) ^ 2 := by
          rw [integral_const_mul, MeasureTheory.intervalIntegral_integral_swap hprod_int]
      _ ≤ (s⁻¹ - 1) * ∫ _ in (1 : ℝ)..s⁻¹, R ^ 2 * ‖ofTestFunctionW1p0 φ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hs1
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs1).mpr
              (Set.uIoc_of_le hs1 ▸ hprod_int.integral_prod_left))
            intervalIntegrable_const fun τ hτ ↦ ?_) (sub_nonneg.mpr hs1)
          have hτ_pos : 0 < τ := by linarith [hτ.1]
          have hshift1 : ∫ x : E, (R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) ^ 2 =
              ∫ z : E, R ^ 2 * ‖∇ Φ (x₀ + τ • z)‖ ^ 2 := by
            rw [← integral_add_left_eq_self
              (fun x : E ↦ (R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) ^ 2) x₀]
            exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [mul_pow])
          have hsc : ∫ z : E, R ^ 2 * ‖∇ Φ (x₀ + τ • z)‖ ^ 2 =
              (τ ^ Module.finrank ℝ E)⁻¹ * (R ^ 2 * ∫ y : E, ‖∇ Φ y‖ ^ 2) := by
            have hsm := Measure.integral_comp_smul_of_nonneg volume
              (fun z : E ↦ ‖∇ Φ (x₀ + z)‖ ^ 2) τ (hR := hτ_pos.le)
            rw [integral_const_mul, hsm, smul_eq_mul,
              integral_add_left_eq_self (fun y : E ↦ ‖∇ Φ y‖ ^ 2) x₀]; ring
          rw [hshift1, hsc]
          refine (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (one_le_pow₀ hτ.1))
            (by positivity)).trans ?_
          rw [one_mul]; exact mul_le_mul_of_nonneg_left
            (norm_gradient_testFunction_sq_integral_le φ) (sq_nonneg R)
      _ = (s⁻¹ - 1) ^ 2 * R ^ 2 * ‖ofTestFunctionW1p0 φ‖ ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hQ_sq : ‖compressDiffQuotL hstar hs (ofTestFunctionW1p0 φ)‖ ^ 2 =
      (1 - s)⁻¹ ^ 2 * ∫ x in (Ω : Set E), (Φ (x₀ + s⁻¹ • (x - x₀)) - Φ x) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    exact integral_congr_ae (by
      filter_upwards [compressDiffQuotL_ofTestFunction_ae hstar hs φ] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs, div_eq_inv_mul, mul_pow])
  have hfac : (1 - s)⁻¹ * (s⁻¹ - 1) ≤ 2 := by
    rw [show (1 - s)⁻¹ * (s⁻¹ - 1) = s⁻¹ by field_simp [hs0.ne', h1s.ne'],
      show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hs.1.le
  have hsq_le : ‖compressDiffQuotL hstar hs (ofTestFunctionW1p0 φ)‖ ^ 2 ≤
      (2 * R * ‖ofTestFunctionW1p0 φ‖) ^ 2 := by
    rw [hQ_sq]
    have hmul1 := mul_le_mul_of_nonneg_left hint_chain (sq_nonneg (1 - s)⁻¹)
    have hrhs := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr h1s.le) (sub_nonneg.mpr hs1)) hfac 2)
      (by positivity : 0 ≤ R ^ 2 * ‖ofTestFunctionW1p0 φ‖ ^ 2)
    nlinarith
  nlinarith [norm_nonneg (compressDiffQuotL hstar hs (ofTestFunctionW1p0 φ)),
    mul_nonneg (by positivity : 0 ≤ 2 * R) (norm_nonneg (ofTestFunctionW1p0 φ))]

private lemma norm_compressDiffQuotL_le {Ω : Opens E} {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {R : ℝ} (hR : 0 < R)
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R)
    {s : ℝ} (hs : s ∈ Set.Ioo (1 / 2 : ℝ) 1) (w : TauCeti.W1p0 volume Ω 2) :
    ‖compressDiffQuotL hstar hs w‖ ≤ 2 * R * ‖w‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; let T := compressDiffQuotL hstar hs
  obtain ⟨φ, hφ⟩ := dense_ofTestFunctionW1p0 w (div_pos hε (by positivity : 0 < ‖T‖ + 2 * R + 1))
  have h1 := norm_compressDiffQuotL_ofTestFunction_le hstar hR hΩR hs φ
  have h2 : ‖T w‖ ≤ ‖T (ofTestFunctionW1p0 φ)‖ + ‖T‖ * ‖w - ofTestFunctionW1p0 φ‖ := by
    simpa only [map_sub, add_sub_cancel] using
      (norm_add_le (T (ofTestFunctionW1p0 φ)) (T (w - ofTestFunctionW1p0 φ))).trans
        (add_le_add le_rfl (T.le_opNorm _))
  have h3 : ‖ofTestFunctionW1p0 φ‖ ≤ ‖w‖ + ‖w - ofTestFunctionW1p0 φ‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le w (w - ofTestFunctionW1p0 φ)
  have h4 : (‖T‖ + 2 * R) * ‖w - ofTestFunctionW1p0 φ‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left hφ.le (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : ‖T‖ + 2 * R ≤ ‖T‖ + 2 * R + 1)
        (div_nonneg hε.le (by positivity))).trans_eq (by field_simp))
  linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * R)]

private lemma memLp_inner_sub_gradient {Ω : Opens E} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R) (w : TauCeti.W1p0 volume Ω 2) :
    MemLp (fun x ↦ ⟪x - x₀, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ) 2
      (volume.restrict (Ω : Set E)) := by
  refine ((Lp.memLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))).norm.const_mul R).of_le
    ((continuous_id.sub continuous_const).aestronglyMeasurable.inner
      (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hR.le (norm_nonneg _))]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hΩR x hx) (norm_nonneg _))

private noncomputable def gradInnerLp {Ω : Opens E} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R) (w : TauCeti.W1p0 volume Ω 2) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (memLp_inner_sub_gradient hR hΩR w).toLp _

private lemma norm_gradInnerLp_le {Ω : Opens E} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R) (w : TauCeti.W1p0 volume Ω 2) :
    ‖gradInnerLp hR hΩR w‖ ≤ R * ‖w‖ := by
  have hsq : ‖gradInnerLp hR hΩR w‖ ^ 2 ≤ (R * ‖w‖) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    have h1 : ∫ x in (Ω : Set E), ‖gradInnerLp hR hΩR w x‖ ^ 2 = ∫ x in (Ω : Set E),
        ⟪x - x₀, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ ^ 2 := by
      dsimp only [gradInnerLp]; refine integral_congr_ae ?_
      filter_upwards [(memLp_inner_sub_gradient hR hΩR w).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [h1]
    refine (integral_mono_ae (memLp_inner_sub_gradient hR hΩR w).integrable_sq
      ((Lp.memLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))).norm.integrable_sq.const_mul
        (R ^ 2))
      ?_).trans ?_
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hΩR x hx) (norm_nonneg _))) 2
    · rw [integral_const_mul, TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_gradient_le _) 2) (sq_nonneg R)
  nlinarith [norm_nonneg (gradInnerLp hR hΩR w), mul_nonneg hR.le (norm_nonneg w)]

private lemma gradInnerLp_sub {Ω : Opens E} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R) (u v : TauCeti.W1p0 volume Ω 2) :
    gradInnerLp hR hΩR (u - v) = gradInnerLp hR hΩR u - gradInnerLp hR hΩR v := by
  refine Lp.ext ?_; dsimp only [gradInnerLp]
  have hgrad : (TauCeti.W1p.gradient ((u - v : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2) : E → E) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x -
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x :=
    TauCeti.W1p.gradient_sub_ae (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2)
  filter_upwards [(memLp_inner_sub_gradient hR hΩR (u - v)).coeFn_toLp,
    (memLp_inner_sub_gradient hR hΩR u).coeFn_toLp,
    (memLp_inner_sub_gradient hR hΩR v).coeFn_toLp,
    Lp.coeFn_sub ((memLp_inner_sub_gradient hR hΩR u).toLp _)
      ((memLp_inner_sub_gradient hR hΩR v).toLp _), hgrad] with x hx1 hx2 hx3 hx4 hxg
  rw [hx1, hx4, Pi.sub_apply, hx2, hx3, hxg, inner_sub_right]

private lemma tendsto_compressDiffQuotL_ofTestFunction {Ω : Opens E}
    (hbdd : Bornology.IsBounded (Ω : Set E)) {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {R : ℝ} (hR : 0 < R)
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k : ℕ ↦ compressDiffQuotL hstar (sSeq_mem_Ioo k) (ofTestFunctionW1p0 φ))
      atTop (𝓝 (gradInnerLp hR hΩR (ofTestFunctionW1p0 φ))) := by
  let Φ : E → ℝ := (φ : E → ℝ)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (TauCeti.continuous_gradient_testFunction φ).continuousOn
  let Cφ : ℝ := max C₀ 0
  have hgrad_bd : ∀ y : E, ‖∇ Φ y‖ ≤ Cφ := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall x₀ R
    · exact (hC₀ y hy).trans (le_max_left _ _)
    · have hz := gradient_testFunction_eq_zero_of_notMem φ fun hm ↦
        hy (by simpa [Metric.mem_closedBall, dist_eq_norm] using hΩR y hm)
      rw [show ∇ Φ y = 0 from hz, norm_zero]; exact le_max_right _ _
  let G_k : ℕ → E → ℝ := fun k x ↦
    ((Φ (x₀ + (sSeq k)⁻¹ • (x - x₀)) - Φ x) / (1 - sSeq k) - ⟪x - x₀, ∇ Φ x⟫_ℝ) ^ 2
  have hG_meas : ∀ k : ℕ, AEStronglyMeasurable (G_k k) (volume.restrict (Ω : Set E)) := fun k ↦
    (((((φ.contDiff.continuous.comp (continuous_const.add
      (continuous_const.smul (continuous_id.sub continuous_const)))).sub
      φ.contDiff.continuous).div_const _).sub ((continuous_id.sub continuous_const).inner
        (TauCeti.continuous_gradient_testFunction φ))).pow 2).aestronglyMeasurable
  let B : ℝ := (3 * R * Cφ) ^ 2
  have hB_int : Integrable (fun _ : E ↦ B) (volume.restrict (Ω : Set E)) :=
    integrableOn_const (hs := hbdd.measure_lt_top.ne)
  have hG_bound : ∀ k : ℕ, ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖G_k k x‖ ≤ B := fun k ↦ by
    have hk := sSeq_mem_Ioo k; have hs_pos : 0 < sSeq k := by linarith [hk.1]
    have hs1 : 1 ≤ (sSeq k)⁻¹ := (one_le_inv₀ hs_pos).mpr hk.2.le
    have h1s : 0 < 1 - sSeq k := sub_pos.mpr hk.2
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hq_bd : |(Φ (x₀ + (sSeq k)⁻¹ • (x - x₀)) - Φ x) / (1 - sSeq k)| ≤ 2 * R * Cφ := by
      rw [abs_div, abs_of_pos h1s]
      have hg : Continuous (fun τ : ℝ ↦ R * ‖∇ Φ (x₀ + τ • (x - x₀))‖) :=
        continuous_const.mul (continuous_norm_gradient_testFunction_line x₀ φ x)
      have hint_le : |Φ (x₀ + (sSeq k)⁻¹ • (x - x₀)) - Φ x| ≤ ((sSeq k)⁻¹ - 1) * (R * Cφ) :=
        ((abs_testFunction_compress_sub_le hΩR φ hs1 x).trans
          (intervalIntegral.integral_mono_on hs1 (hg.intervalIntegrable 1 (sSeq k)⁻¹)
            intervalIntegrable_const fun τ _ ↦ mul_le_mul_of_nonneg_left (hgrad_bd _)
              hR.le)).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
      have hinv : (sSeq k)⁻¹ ≤ 2 :=
        (show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num) ▸ inv_anti₀ (by norm_num) hk.1.le
      calc |Φ (x₀ + (sSeq k)⁻¹ • (x - x₀)) - Φ x| / (1 - sSeq k)
          ≤ ((sSeq k)⁻¹ - 1) * (R * Cφ) / (1 - sSeq k) :=
            div_le_div_of_nonneg_right hint_le h1s.le
        _ = (sSeq k)⁻¹ * (R * Cφ) := by
            rw [mul_div_right_comm, show ((sSeq k)⁻¹ - 1) / (1 - sSeq k) = (sSeq k)⁻¹ by
              field_simp [hs_pos.ne', h1s.ne']]
        _ ≤ 2 * R * Cφ := (mul_le_mul_of_nonneg_right hinv
            (mul_nonneg hR.le (le_max_right _ _))).trans_eq (by ring)
    have hl_bd : |⟪x - x₀, ∇ Φ x⟫_ℝ| ≤ R * Cφ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hΩR x hx) (hgrad_bd x) (norm_nonneg _) hR.le)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hG_tendsto : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      Tendsto (fun k : ℕ ↦ G_k k x) atTop (𝓝 0) := ae_of_all _ fun x ↦ by
    let ψ : ℝ → ℝ := fun t ↦ Φ (x₀ + t • (x - x₀))
    have hd : HasDerivAt ψ ⟪x - x₀, ∇ Φ x⟫_ℝ 1 := by
      simpa [ψ] using hasDerivAt_testFunction_line x₀ φ x 1
    have hinv_t : Tendsto (fun k : ℕ ↦ (sSeq k)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_sSeq.inv₀ one_ne_zero
    have hne : ∀ k : ℕ, (sSeq k)⁻¹ ≠ 1 := fun k ↦
      (one_lt_inv₀ (by linarith [(sSeq_mem_Ioo k).1]) |>.mpr (sSeq_mem_Ioo k).2).ne'
    have hq_t : Tendsto (fun k : ℕ ↦ (Φ (x₀ + (sSeq k)⁻¹ • (x - x₀)) - Φ x) / (1 - sSeq k))
        atTop (𝓝 ⟪x - x₀, ∇ Φ x⟫_ℝ) := by
      rw [show (fun k : ℕ ↦ (Φ (x₀ + (sSeq k)⁻¹ • (x - x₀)) - Φ x) / (1 - sSeq k)) =
          fun k ↦ (sSeq k)⁻¹ * slope ψ 1 (sSeq k)⁻¹ from funext fun k ↦ by
        simp only [ψ, slope_def_field, one_smul, add_sub_cancel]
        field_simp [(by linarith [(sSeq_mem_Ioo k).1] : 0 < sSeq k).ne',
          (sub_pos.mpr (sSeq_mem_Ioo k).2).ne', hne k]]
      simpa using hinv_t.mul ((hasDerivAt_iff_tendsto_slope.mp hd).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_t
          (Eventually.of_forall hne)))
    simpa [G_k] using (hq_t.sub_const ⟪x - x₀, ∇ Φ x⟫_ℝ).pow 2
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x in (Ω : Set E), G_k k x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ B) hG_meas hB_int
      hG_bound hG_tendsto
  have hnorm_sq : (fun k : ℕ ↦ ‖compressDiffQuotL hstar (sSeq_mem_Ioo k)
      (ofTestFunctionW1p0 φ) - gradInnerLp hR hΩR (ofTestFunctionW1p0 φ)‖ ^ 2) =
      fun k ↦ ∫ x in (Ω : Set E), G_k k x := by
    ext k; rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    dsimp only [gradInnerLp]
    filter_upwards [Lp.coeFn_sub (compressDiffQuotL hstar (sSeq_mem_Ioo k) (ofTestFunctionW1p0 φ))
        ((memLp_inner_sub_gradient hR hΩR (ofTestFunctionW1p0 φ)).toLp _),
      compressDiffQuotL_ofTestFunction_ae hstar (sSeq_mem_Ioo k) φ,
      (memLp_inner_sub_gradient hR hΩR (ofTestFunctionW1p0 φ)).coeFn_toLp,
      gradient_ofTestFunctionW1p0_ae φ] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Real.norm_eq_abs, sq_abs]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact ((Real.continuous_sqrt.tendsto 0).comp (hnorm_sq ▸ hlim_int)).congr'
    (Eventually.of_forall fun k ↦ Real.sqrt_sq (norm_nonneg _)) |>.trans (by simp)

private lemma tendsto_compressDiffQuotL {Ω : Opens E}
    (hbdd : Bornology.IsBounded (Ω : Set E)) {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {R : ℝ} (hR : 0 < R)
    (hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R) (u : TauCeti.W1p0 volume Ω 2) :
    Tendsto (fun k : ℕ ↦ compressDiffQuotL hstar (sSeq_mem_Ioo k) u)
      atTop (𝓝 (gradInnerLp hR hΩR u)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; let δ : ℝ := ε / (4 * R + 1)
  obtain ⟨φ, hφ⟩ := dense_ofTestFunctionW1p0 u (by positivity : 0 < δ)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_compressDiffQuotL_ofTestFunction hbdd hstar hR hΩR φ)) (ε / 4) (by linarith)
  refine ⟨N, fun k hk ↦ ?_⟩
  let Q := compressDiffQuotL hstar (sSeq_mem_Ioo k); let G := gradInnerLp hR hΩR
  have h1 := norm_compressDiffQuotL_le hstar hR hΩR (sSeq_mem_Ioo k) (u - ofTestFunctionW1p0 φ)
  have h2 : ‖G (ofTestFunctionW1p0 φ) - G u‖ ≤ R * ‖u - ofTestFunctionW1p0 φ‖ := by
    rw [norm_sub_rev, ← gradInnerLp_sub]; exact norm_gradInnerLp_le hR hΩR _
  have h3 : ‖Q (ofTestFunctionW1p0 φ) - G (ofTestFunctionW1p0 φ)‖ < ε / 4 := by
    rw [← dist_eq_norm]; exact hN k hk
  have htri : ‖Q u - G u‖ ≤ ‖Q (u - ofTestFunctionW1p0 φ)‖ +
      ‖Q (ofTestFunctionW1p0 φ) - G (ofTestFunctionW1p0 φ)‖ +
      ‖G (ofTestFunctionW1p0 φ) - G u‖ := by
    rw [show Q u - G u = Q (u - ofTestFunctionW1p0 φ) + (Q (ofTestFunctionW1p0 φ) -
      G (ofTestFunctionW1p0 φ)) + (G (ofTestFunctionW1p0 φ) - G u) by rw [Q.map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hfrac : 3 * R / (4 * R + 1) < 3 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hbd : 2 * R * δ + ε / 4 + R * δ < ε := by
    calc 2 * R * δ + ε / 4 + R * δ = (3 * R / (4 * R + 1)) * ε + ε / 4 := by dsimp [δ]; ring
      _ < (3 / 4) * ε + ε / 4 := by nlinarith
      _ = ε := by ring
  rw [dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_left hφ.le (by positivity : 0 ≤ 2 * R),
    mul_le_mul_of_nonneg_left hφ.le hR.le]

/-- Variational Gaussian Rellich inequality on any bounded star-convex open set
$\Omega \subset E$: for any weak Dirichlet Poisson solution $u \in W^{1,2}_0(\Omega)$ of
$-\Delta u = g$ with $g \in L^2(\Omega)$ and any $\mu > 0$,
$$\int_\Omega \bigl(g + (2\mu)^{-1}\langle x - x_0, \nabla u\rangle\bigr)
  \langle x - x_0, \nabla u\rangle e^{-\|x-x_0\|^2/(4\mu)}\,dx
  \le -\frac{1}{2}\int_\Omega \bigl(d - 2 - \frac{\|x-x_0\|^2}{2\mu}\bigr)
  \|\nabla u\|^2 e^{-\|x-x_0\|^2/(4\mu)}\,dx.$$ -/
theorem gaussian_rellich_le_of_starConvex {Ω : Opens E}
    (hbdd : Bornology.IsBounded (Ω : Set E)) {x₀ : E}
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) {μ : ℝ} (hμ : 0 < μ)
    {u : TauCeti.W1p0 volume Ω 2} {g : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ = ⟪g, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∫ x in (Ω : Set E),
        (g x + (2 * μ)⁻¹ * ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ) *
          ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ)) ≤
      -(1 / 2 : ℝ) * ∫ x in (Ω : Set E),
        ((Module.finrank ℝ E : ℝ) - 2 - ‖x - x₀‖ ^ 2 / (2 * μ)) *
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ)) := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall x₀
  let R : ℝ := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩR : ∀ x ∈ (Ω : Set E), ‖x - x₀‖ ≤ R := fun x hx ↦
    (dist_eq_norm x x₀ ▸ Metric.mem_closedBall.mp (hR₀ hx)).trans (le_max_left R₀ 1)
  have hsum : MemLp (fun x ↦ g x + (2 * μ)⁻¹ *
      ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ) 2
      (volume.restrict (Ω : Set E)) :=
    (Lp.memLp g).add ((memLp_inner_sub_gradient hR hΩR u).const_mul (2 * μ)⁻¹)
  have hF_mem : MemLp (fun x ↦
      (g x + (2 * μ)⁻¹ * ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ) *
        gaussWeight x₀ μ x) 2 (volume.restrict (Ω : Set E)) :=
    hsum.of_le (hsum.aestronglyMeasurable.mul
      (contDiff_gaussWeight x₀ μ).continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussWeight_pos x₀ μ x)]
        exact mul_le_of_le_one_right (abs_nonneg _) (gaussWeight_le_one x₀ hμ x))
  let FLp : Lp ℝ 2 (volume.restrict (Ω : Set E)) := hF_mem.toLp _
  have hLHS_tendsto : Tendsto (fun k : ℕ ↦ ⟪FLp, compressDiffQuotL hstar (sSeq_mem_Ioo k) u⟫_ℝ)
      atTop (𝓝 ⟪FLp, gradInnerLp hR hΩR u⟫_ℝ) :=
    tendsto_const_nhds.inner (tendsto_compressDiffQuotL hbdd hstar hR hΩR u)
  have hle_k : ∀ k : ℕ, ⟪FLp, compressDiffQuotL hstar (sSeq_mem_Ioo k) u⟫_ℝ ≤
      (1 / 2 : ℝ) * (((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (starConvexCompressL hstar
        (sSeq_mem_Ioo01 k) u : TauCeti.W1p volume Ω 2) x‖ ^ 2 * gaussWeight x₀ μ x) -
        ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          gaussWeight x₀ μ x) / (1 - sSeq k)) := fun k ↦ by
    have hk := sSeq_mem_Ioo k; have hs01 := sSeq_mem_Ioo01 k
    rw [show ⟪FLp, compressDiffQuotL hstar hk u⟫_ℝ = ∫ x in (Ω : Set E), (g x + (2 * μ)⁻¹ *
        ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ) * gaussWeight x₀ μ x *
        ((TauCeti.W1p.value (starConvexCompressL hstar hs01 u : TauCeti.W1p volume Ω 2) x -
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) / (1 - sSeq k)) from by
      rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hF_mem.coeFn_toLp, Lp.coeFn_smul (1 - sSeq k)⁻¹
          (TauCeti.W1p0.valueL (starConvexCompressL hstar hs01 u) - TauCeti.W1p0.valueL u),
        Lp.coeFn_sub (TauCeti.W1p0.valueL (starConvexCompressL hstar hs01 u))
          (TauCeti.W1p0.valueL u)] with x hxF hxs1 hxs2
      have hQ : compressDiffQuotL hstar hk u x =
          (TauCeti.W1p.value (starConvexCompressL hstar hs01 u : TauCeti.W1p volume Ω 2) x -
            TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) / (1 - sSeq k) := by
        change ((1 - sSeq k)⁻¹ • (TauCeti.W1p0.valueL (starConvexCompressL hstar hs01 u) -
          TauCeti.W1p0.valueL u)) x = _
        rw [hxs1, Pi.smul_apply, smul_eq_mul, hxs2, Pi.sub_apply, TauCeti.W1p0.valueL_apply,
          TauCeti.W1p0.valueL_apply, div_eq_inv_mul]
      rw [hxF, hQ]; simp only [RCLike.inner_apply, conj_trivial]; ring]
    exact rellich_compress_diffQuot_le_of_pair hμ hR hΩR hpde
      (starConvexCompressL hstar hs01 u) hk.2
  have hlim_le :=
    le_of_tendsto_of_tendsto' hLHS_tendsto (tendsto_rellich_rhs hstar hμ hΩR u) hle_k
  have hlim_lhs : ⟪FLp, gradInnerLp hR hΩR u⟫_ℝ = ∫ x in (Ω : Set E),
      (g x + (2 * μ)⁻¹ * ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ) *
        ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ)) := by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_; dsimp only [gradInnerLp]
    filter_upwards [hF_mem.coeFn_toLp, (memLp_inner_sub_gradient hR hΩR u).coeFn_toLp]
      with x hxF hxG
    rw [hxF, hxG]; simp only [RCLike.inner_apply, conj_trivial, gaussWeight]; ring
  rwa [← hlim_lhs]

/-- Variational Gaussian Rellich inequality on any bounded convex open set $\Omega \subset E$
relative to any base point $x_0 \in \Omega$. -/
theorem gaussian_rellich_le_of_convex {Ω : Opens E}
    (hbdd : Bornology.IsBounded (Ω : Set E)) {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E))
    (hconv : Convex ℝ (Ω : Set E)) {μ : ℝ} (hμ : 0 < μ)
    {u : TauCeti.W1p0 volume Ω 2} {g : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ = ⟪g, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∫ x in (Ω : Set E),
        (g x + (2 * μ)⁻¹ * ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ) *
          ⟪x - x₀, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ)) ≤
      -(1 / 2 : ℝ) * ∫ x in (Ω : Set E),
        ((Module.finrank ℝ E : ℝ) - 2 - ‖x - x₀‖ ^ 2 / (2 * μ)) *
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * μ)) :=
  gaussian_rellich_le_of_starConvex hbdd (hconv.starConvex hx₀) hμ hpde

end GaussianRellich

end MeasureTheory
